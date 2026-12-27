import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2652660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981408) (lf 57349) (lf 57349)) (lf 10920940888539839889416) (lf 121510330671253) (lf 3326247)) (node (lf 95118293082253) (lf 12953460909) (lf 122610177917086) (lf 3440993)) (node (lf 47832447049751) (lf 4228341815) (lf 1941739) (lf 105563317338136)) (node (lf 18144022437905) (lf 1477237857751449608) (lf 16980598971) (lf 138549740404776))) (node (node (lf 4630814725) (lf 1433773) (lf 9076798002144061472918) (lf 3244337)) (node (lf 1812127763) (lf 12550856883) (lf 13134568226422339960868) (lf 3539303)) (node (lf 118208171532423) (lf 4362592305) (lf 7449927727) (lf 105563585773596)) (node (lf 303139) (lf 5436448837) (lf 1024097) (lf 12214599734))) (node (node (lf 11208302727) (lf 15906218149) (lf 1810525) (lf 3326269)) (node (lf 46730922074117) (lf 1396149973036711974) (lf 128108608413863) (lf 3506553)) (node (lf 972861642219094152) (lf 5704884293) (lf 811059) (lf 117658348077086)) (node (lf 125906229469349) (lf 7449747535) (lf 3350935) (lf 136352327729216))) (node (node (lf 22541666230281) (lf 16040452263) (lf 139103053717661) (lf 3375445)) (node (lf 117110136316053) (lf 12819325083) (lf 7047258153) (lf 98965710602256)) (node (lf 85837127663781805736280084) (lf 6912794631) (lf 16577781975) (lf 1925155)) (node (lf 88859811084653856798556166) (lf 14027448465) (lf 3408153) (lf 14227865684)))) (node (node (node (node (lf 1204357) (lf 15772450916) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 990909030104334484) (lf 3457321)) (node (lf 87420906365063) (lf 11879653521) (lf 6510321697) (lf 3228003)) (node (lf 100615582834835) (lf 96111964126363120197550110) (lf 1941613) (lf 117657945423896)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 139105000063196) (lf 116560312827956))) (node (node (lf 13221568645) (lf 1417261) (lf 136903762043033) (lf 3391797)) (node (lf 10403094675) (lf 1387141674136125476) (lf 1062977070778040484) (lf 3244399)) (node (lf 1253401) (lf 1581246) (lf 16040714415) (lf 125354795368476)) (node (lf 1351717) (lf 7315628109) (lf 794689) (lf 15772074038))) (node (node (lf 13355901063) (lf 7449485359) (lf 51133398294557) (lf 3342663)) (node (lf 46732801187861) (lf 11437260579116744491030) (lf 9076843046387410583718) (lf 3416479)) (node (lf 50029725442067) (lf 6778560517) (lf 2023635) (lf 136350046027806)) (node (lf 125906229436549) (lf 14027448519) (lf 3547567) (lf 14362001475))) (node (node (lf 79790579942186610048679940) (lf 26941189333009) (lf 53332690034775) (lf 3490133)) (node (lf 6641530511650192507012) (lf 33539064504349) (lf 128108608659625) (lf 9664462864)) (node (lf 120956816408724) (lf 127008023109831) (lf 25233924200) (lf 100066832859176)) (node (lf 127005338443943) (lf 14698586323) (lf 3244315) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 188022797295638) (lf 3244331)) (node (lf 82208726765350394861289480) (lf 3959857203) (lf 106993846205060452603936802) (lf 3391845)) (node (lf 118208171548823) (lf 106115691372703) (lf 15906676941) (lf 10201423896)) (node (lf 35736342732817) (lf 1925325) (lf 16980476124) (lf 126455917625396))) (node (node (lf 13221666949) (lf 4094009381) (lf 136354006220952) (lf 3359031)) (node (lf 15944596496403) (lf 12148162724) (lf 1892455) (lf 3359091)) (node (lf 1261025489527685140) (lf 565315) (lf 15906709681) (lf 138548935098396)) (node (lf 55528894308389) (lf 15906513101) (lf 3162371) (lf 13087801408))) (node (node (lf 22541129293831) (lf 4228243471) (lf 68725987057693) (lf 3457353)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 66527500755045) (lf 3506559)) (node (lf 120407194837147) (lf 125908377182341) (lf 2056371) (lf 12214255651)) (node (lf 1368103) (lf 16040714439) (lf 3326221) (lf 15301640259))) (node (node (lf 84122371432581) (lf 11879702697) (lf 6510338079) (lf 3473751)) (node (lf 30238650343447) (lf 33538661785629) (lf 16712016101) (lf 136349106503696)) (node (lf 86441664369572064459407374) (lf 1035941177349128326) (lf 16712122584) (lf 116559507521576)) (node (lf 127005875364007) (lf 186923151433796) (lf 3211553) (lf 126458199326806)))) (node (node (node (node (lf 2483101701) (lf 16644923512) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 9076798002144061571270) (lf 3457325)) (node (lf 936845489248256136) (lf 92484965266054652776169490) (lf 57731139018789) (lf 3359079)) (node (lf 100615985488019) (lf 864796144299262110) (lf 139104127590573) (lf 10469269532)) (node (lf 53328528744465) (lf 1794243) (lf 8255168575) (lf 105565330604086))) (node (node (lf 2617434119) (lf 90673421238059478307602444) (lf 12765696389844770185242) (lf 3522871)) (node (lf 46732801122323) (lf 12148048020) (lf 13208364209916567371846) (lf 3375481)) (node (lf 119307280507029) (lf 1630403) (lf 130857454665904) (lf 100066161770526)) (node (lf 88255274378863047984037892) (lf 14832738445) (lf 3252619) (lf 125357211287616))) (node (node (lf 22541129293829) (lf 11879702695) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 99516339658901) (lf 4094124083) (lf 66527500754985) (lf 83572547584016)) (node (lf 51131384569883) (lf 5839118407) (lf 1126035161941164210) (lf 14362001443)) (node (lf 56628540153895) (lf 6510223439) (lf 3178773) (lf 16644595832))) (node (node (lf 9887797121270329483268) (lf 106114751766697) (lf 52232641437727) (lf 3178845)) (node (lf 47832447000599) (lf 1564735) (lf 893035) (lf 10200834072)) (node (lf 999903581552427150) (lf 7047012361) (lf 1024123) (lf 126455112319016)) (node (lf 26940786663461) (lf 1531274456545656852) (lf 3211559) (lf 15301640288))))) (node (node (node (node (node (lf 155655) (lf 16912449632) (lf 155655) (lf 155655)) (lf 10920940892388331929608) (lf 990910679573217476) (lf 3375401)) (node (lf 112710479126669) (lf 11879686289) (lf 53332690051153) (lf 3514795)) (node (lf 47832446984199) (lf 4228309039) (lf 1958123) (lf 10201096216)) (node (lf 35736342749209) (lf 1477237857751433224) (lf 2072701) (lf 100067638165556))) (node (node (lf 9463472261) (lf 1532077) (lf 9076798001593970114710) (lf 3277107)) (node (lf 3422740499) (lf 12282388627) (lf 130307766132933) (lf 3178861)) (node (lf 118209782210711) (lf 4362477601) (lf 13503516619794991923246) (lf 13087506460)) (node (lf 319523) (lf 6241787981) (lf 1024065) (lf 125356540198966))) (node (node (lf 13355786375) (lf 1062946280693858444) (lf 53332555817045) (lf 3211583)) (node (lf 46732801155093) (lf 1396149973036711958) (lf 9076870068535266394310) (lf 3539321)) (node (lf 118757524684936) (lf 6778626117) (lf 203417839222834) (lf 10603986974)) (node (lf 125905424130181) (lf 6375989319) (lf 3416479) (lf 138551351017536))) (node (node (lf 1677860873) (lf 16040583343) (lf 139103053652125) (lf 3391829)) (node (lf 99516339626117) (lf 16845889723) (lf 8121032745) (lf 100065222246416)) (node (lf 85837127663781805736230924) (lf 56630687948871) (lf 16577781943) (lf 16643981347)) (node (lf 88859811120685952352403462) (lf 14027432081) (lf 3473689) (lf 125358553464916)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 1761367) (lf 3506473)) (node (lf 96217938927759) (lf 12953460881) (lf 6510223393) (lf 3309923)) (node (lf 118207768879251) (lf 106115691405495) (lf 68726792429613) (lf 10201333784)) (node (lf 18143888220177) (lf 1695949) (lf 16980590828) (lf 117659824472116))) (node (node (lf 11074117765) (lf 3288703013) (lf 136903762026649) (lf 3473717)) (node (lf 14161191059) (lf 1387141674136125460) (lf 1044961022799544484) (lf 3285391)) (node (lf 18143619768341) (lf 12953567408) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 29140078370853) (lf 6241755149) (lf 8389599297) (lf 136351656640566))) (node (node (lf 13356032135) (lf 4228243495) (lf 53332555767885) (lf 3375433)) (node (lf 46732801122309) (lf 855784546461073558) (lf 9076870068535266164902) (lf 3359103)) (node (lf 10404369013426366930962) (lf 55531042086981) (lf 2023603) (lf 138549069316126)) (node (lf 810742502202318980) (lf 14966989007) (lf 3383707) (lf 14362894422))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 53332690001999) (lf 3539285)) (node (lf 1237015) (lf 68723570860085) (lf 16712016103) (lf 125353990062096)) (node (lf 120956816359564) (lf 118211393151111) (lf 136905775456473) (lf 105564391079976)) (node (lf 100616656707719) (lf 14698602707) (lf 3391773) (lf 138552693194836)))) (node (node (node (node (lf 106662426886276) (lf 136354877866086) (lf 106662426886276) (lf 106662426886276)) (lf 1044931881915941000) (lf 188022327394326) (lf 3260715)) (node (lf 82209907429028706310520840) (lf 3557187603) (lf 15504023779) (lf 3457381)) (node (lf 100615582834823) (lf 106115691307167) (lf 15906676909) (lf 136349643374616)) (node (lf 53328528777233) (lf 1695939) (lf 909407) (lf 12080472116))) (node (node (lf 13221798021) (lf 3020201997) (lf 136354006204568) (lf 3408183)) (node (lf 46730922074131) (lf 12148162708) (lf 57731273482279) (lf 3391859)) (node (lf 1261021641035644936) (lf 581699) (lf 130857723298000) (lf 10603487262)) (node (lf 55528088969221) (lf 14832738501) (lf 3187075) (lf 116561118134336))) (node (node (lf 22541666164743) (lf 7449600047) (lf 51132995575837) (lf 3490121)) (node (lf 117108257235091) (lf 1107989974220062870) (lf 7047274597) (lf 3539327)) (node (lf 981886983818403986) (lf 954875284410613892) (lf 1859795) (lf 12885426211)) (node (lf 30239724216359) (lf 16040845519) (lf 3211535) (lf 15302418532))) (node (node (lf 92918464454789) (lf 106114751783057) (lf 6376087639) (lf 3490135)) (node (lf 47830836387863) (lf 68723570810909) (lf 15638241449) (lf 138548129792016)) (node (lf 855771350710796430) (lf 1035945575395639430) (lf 136905708339416) (lf 117659019165736)) (node (lf 819750800968704134) (lf 186923151433748) (lf 3178789) (lf 15772336214)))) (node (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 8191327264458147414166) (lf 3457327)) (node (lf 936845489248239752) (lf 12282405043) (lf 13134568226422340206660) (lf 3408231)) (node (lf 118208171532435) (lf 1581121) (lf 9298226494919463764140) (lf 92369446043676)) (node (lf 53330676293657) (lf 1925339) (lf 7449862207) (lf 12214362166))) (node (node (lf 4764917767) (lf 11879686309) (lf 14967087323) (lf 3178813)) (node (lf 29139004497941) (lf 1499191) (lf 13208364209916567371814) (lf 3408249)) (node (lf 84122707067016) (lf 1728707) (lf 129757943038128) (lf 105563719991326)) (node (lf 88255274414894044026257412) (lf 1695823) (lf 3260675) (lf 126456722931776))) (node (node (lf 22541666164741) (lf 12819243183) (lf 139103053766869) (lf 3260747)) (node (lf 117108525703317) (lf 8254890043) (lf 7047274537) (lf 85771570872336)) (node (lf 33537319477269) (lf 6912860231) (lf 16712130791) (lf 786467)) (node (lf 56627600613383) (lf 6510223437) (lf 3211543) (lf 16912449603))) (node (node (lf 9887797121271134789636) (lf 97318390276241) (lf 6376054815) (lf 3277149)) (node (lf 47830836371475) (lf 35738356244535) (lf 909419) (lf 92369177608216)) (node (lf 18144022470681) (lf 7046995977) (lf 1007707) (lf 11275165736)) (node (lf 22542605918217) (lf 121510599237829) (lf 3227943) (lf 15435874400))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 990910679573217428) (lf 3408169)) (node (lf 918828891648401540) (lf 106114751733905) (lf 53332689952801) (lf 3539297)) (node (lf 84022336846697872777953286) (lf 4228309023) (lf 1925347) (lf 13087473688)) (node (lf 53328528793625) (lf 745551) (lf 68727732019293) (lf 105565196386356))) (node (node (lf 10000343173) (lf 1532079) (lf 136903762043093) (lf 3309875)) (node (lf 10109040946669330530323) (lf 1482805) (lf 130307766132901) (lf 3244397)) (node (lf 118209782145159) (lf 12953567408) (lf 16040911055) (lf 116558702215196)) (node (lf 417827) (lf 7315529805) (lf 991329) (lf 126456051843126))) (node (node (lf 11208351879) (lf 3288719399) (lf 53332555816989) (lf 3350935)) (node (lf 29139004465157) (lf 1396146124410372118) (lf 9076870068535266394278) (lf 3187075)) (node (lf 118757524668552) (lf 6778691653) (lf 2056439) (lf 125354929586206)) (node (lf 125906229502117) (lf 7449731143) (lf 3482023) (lf 14227767363))) (node (node (lf 2751602697) (lf 8781505959783715618958) (lf 995415378645057692) (lf 3424597)) (node (lf 117110136348821) (lf 1126004372998078618) (lf 15638257893) (lf 105562780467216)) (node (lf 121506572230797) (lf 56630687883271) (lf 16577650871) (lf 16912449571)) (node (lf 100617059377319) (lf 114912791199888) (lf 3490073) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 52232641372183) (lf 3522857)) (node (lf 113810124972175) (lf 1466419) (lf 12986944728738600452128) (lf 3342691)) (node (lf 87421443301511) (lf 106115691405471) (lf 13429788191944845393964) (lf 125354526933016)) (node (lf 35736342732825) (lf 1679555) (lf 16980590812) (lf 12080382004))) (node (node (lf 13221601413) (lf 4094042157) (lf 136354006221012) (lf 3506485)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 1062975421309026468) (lf 3342703)) (node (lf 13745439023113) (lf 12953567408) (lf 16040960209) (lf 10469859356)) (node (lf 55528357437477) (lf 14027432133) (lf 8389402689) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 3154436111) (lf 68725987057749) (lf 3408201)) (node (lf 83417800140907063963435012) (lf 1107989974220161190) (lf 9076870067985174806694) (lf 3383707)) (node (lf 87421711769747) (lf 55531042021381) (lf 2056419) (lf 11274616867)) (node (lf 1026915284316102788) (lf 16040730831) (lf 3178761) (lf 786499))) (node (node (lf 92918464454791) (lf 11215908654132681342992) (lf 6510338135) (lf 3359063)) (node (lf 30238247673875) (lf 35738221977645) (lf 15638257833) (lf 126453501706256)) (node (lf 1302559) (lf 127008023044231) (lf 136905708339416) (lf 11274838056)) (node (lf 127005875314855) (lf 1744981) (lf 3440925) (lf 14362083414)))) (node (node (node (node (lf 872488965) (lf 138553901154406) (lf 872488965) (lf 872488965)) (lf 385069) (lf 1540282755446259734) (lf 3309867)) (node (lf 792713258540826760) (lf 3959873587) (lf 1053968771944571074) (lf 3506533)) (node (lf 118207768879239) (lf 105015911309471) (lf 16980484301) (lf 138548666662936)) (node (lf 53330676293661) (lf 1794255) (lf 909375) (lf 136351522422836))) (node (node (lf 1543577607) (lf 7315234853) (lf 6376104027) (lf 3473719)) (node (lf 29139004465171) (lf 99517749035156) (lf 61029808365607) (lf 3506547)) (node (lf 1261025489527685128) (lf 811075) (lf 130857723297968) (lf 92369580261406)) (node (lf 55528894341157) (lf 15906480325) (lf 3195139) (lf 117660629778496))) (node (node (lf 1677795335) (lf 7449468943) (lf 68725718556701) (lf 3539273)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 57731273498665) (lf 3211649)) (node (lf 1286173) (lf 1026932878448541828) (lf 1859763) (lf 1597475)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 3522833) (lf 15435874371))) (node (node (lf 92919001325701) (lf 12953460911) (lf 52232909938719) (lf 3539287)) (node (lf 30238247673863) (lf 95509714830349899919687708) (lf 136904835899561) (lf 85772107743256)) (node (lf 999886538786652302) (lf 5436399685) (lf 16712007896) (lf 11275075624)) (node (lf 1035923583082487942) (lf 186922681532436) (lf 3309861) (lf 136353804124246)))) (node (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 9076798002144061571222) (lf 3178801)) (node (lf 1543675923) (lf 12550840499) (lf 13134568226422340206628) (lf 3457383)) (node (lf 118209782145171) (lf 35738356260897) (lf 1957999) (lf 98966515908636)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 1720442135247568958) (lf 116560447045686))) (node (node (lf 4765048839) (lf 15906250925) (lf 14967070875) (lf 3244349)) (node (lf 46731190542357) (lf 30239992635415) (lf 13208337187768711561254) (lf 3449251)) (node (lf 972861642219094152) (lf 1859779) (lf 1007715) (lf 13087522846)) (node (lf 99517413531813) (lf 5436465223) (lf 3293443) (lf 12885778496))) (node (node (lf 1677795333) (lf 12819226791) (lf 139103053766813) (lf 3293515)) (node (lf 99516071190661) (lf 4228341811) (lf 8121032805) (lf 86871082516496)) (node (lf 51131384602653) (lf 6912925767) (lf 16712130775) (lf 15301640227)) (node (lf 56628540203047) (lf 5436448785) (lf 3277079) (lf 16913031292))) (node (node (lf 86321394720901) (lf 11879686313) (lf 122610245099679) (lf 3342685)) (node (lf 47832446984211) (lf 35738356211759) (lf 876643) (lf 98966247473176)) (node (lf 35736342749213) (lf 1477237857751449668) (lf 1007675) (lf 15771959336)) (node (lf 26940786663433) (lf 121510599237781) (lf 3260711) (lf 876640))))) (node (node (node (node (node (lf 1106053) (lf 15301697636) (lf 1106053) (lf 1106053)) (lf 128104984289417) (lf 972894631594852500) (lf 3424553)) (node (lf 9961593105864873598982) (lf 12953460905) (lf 53332555735073) (lf 3162467)) (node (lf 84023517546408279781031942) (lf 4228243487) (lf 2056427) (lf 116558433779736)) (node (lf 35736342749201) (lf 876635) (lf 8389501021) (lf 12080144436))) (node (node (lf 11074084997) (lf 128655344124076) (lf 119311441764505) (lf 3375413)) (node (lf 10134659219) (lf 29140480991253) (lf 1062977070778040516) (lf 3342701)) (node (lf 6715326495144419672198) (lf 12953567408) (lf 16040911023) (lf 10469769244)) (node (lf 811043) (lf 6241755205) (lf 991297) (lf 12214689846))) (node (node (lf 11208417415) (lf 4228259887) (lf 68725718605909) (lf 3547567)) (node (lf 46731190509573) (lf 1396149973036613654) (lf 8781695141208057757862) (lf 3219847)) (node (lf 50029859676187) (lf 5704818693) (lf 2023651) (lf 126454441230366)) (node (lf 125905692565637) (lf 7449862223) (lf 3514795) (lf 14228676692))) (node (node (lf 2751668233) (lf 1450033) (lf 1826911) (lf 3473749)) (node (lf 117110136283269) (lf 35738222026805) (lf 136904835916005) (lf 9664225296)) (node (lf 86321998758028) (lf 98531217821735768159698950) (lf 2039929) (lf 98967321215016)) (node (lf 96218610196615) (lf 14430150867) (lf 3522841) (lf 15772319828)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 1044928033423917192) (lf 188022797295686) (lf 3162411)) (node (lf 113810124955783) (lf 3691421747) (lf 6913040483) (lf 3375461)) (node (lf 100615985504407) (lf 106115691372719) (lf 16980484325) (lf 126454038577176)) (node (lf 53328528777241) (lf 1794253) (lf 139105000063196) (lf 125356405981236))) (node (node (lf 11074183301) (lf 7315267629) (lf 119311374647448) (lf 3522869)) (node (lf 1220629) (lf 1387141674136010772) (lf 1062977070777794724) (lf 3482023)) (node (lf 10330320810210796666888) (lf 1581232) (lf 16040960177) (lf 136349911810076)) (node (lf 29139809902597) (lf 14832771277) (lf 1729450434685042752) (lf 12885450816))) (node (node (lf 1122313) (lf 7449468967) (lf 53332555767837) (lf 3424585)) (node (lf 86321931657363) (lf 1107989974220161174) (lf 1908841) (lf 3408255)) (node (lf 102815008792731) (lf 125908377247941) (lf 2056403) (lf 12080021539)) (node (lf 1026919682631049348) (lf 14966972615) (lf 3178765) (lf 1597536))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 53332690001951) (lf 3408215)) (node (lf 47830433718291) (lf 35738221977629) (lf 136904835915945) (lf 15771762704)) (node (lf 86441664369572614550798358) (lf 963883583311200390) (lf 16712122600) (lf 13087604776)) (node (lf 127004935774343) (lf 51132995510293) (lf 3490079) (lf 125358687682646)))) (node (node (node (node (lf 1409359877) (lf 16643981419) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 1540282755446259734) (lf 3326251)) (node (lf 936845489248256140) (lf 3691405331) (lf 1876069) (lf 3539301)) (node (lf 118209782161559) (lf 105015642808479) (lf 16980484269) (lf 86871887822876)) (node (lf 35736342700049) (lf 1925327) (lf 778303) (lf 138550545711156))) (node (node (lf 4764803079) (lf 7315365933) (lf 8255152219) (lf 3506487)) (node (lf 46731190509587) (lf 99517749035156) (lf 61029808136231) (lf 3252619)) (node (lf 1261025489527668744) (lf 1614019) (lf 130857723101360) (lf 98966650126366)) (node (lf 55528894275589) (lf 13758931085) (lf 3227907) (lf 12885688384))) (node (node (lf 2751537159) (lf 91277957943850287122137102) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 117110136283283) (lf 4228358203) (lf 8121032807) (lf 3342721)) (node (lf 33537051025429) (lf 1630279) (lf 1728691) (lf 14227767331)) (node (lf 30239321546759) (lf 1712209) (lf 3490067) (lf 16643981379))) (node (node (lf 92919001391241) (lf 11879702673) (lf 6376054863) (lf 3359067)) (node (lf 47830433718279) (lf 95509714830349899919622172) (lf 16712016041) (lf 86871619387416)) (node (lf 999903581552459926) (lf 4765294601) (lf 2056315) (lf 125355600674856)) (node (lf 1384489) (lf 1531274456545656852) (lf 3326245) (lf 138552827412566)))) (node (node (node (node (lf 4630683653) (lf 138555109113976) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 9076770979996205891734) (lf 3211569)) (node (lf 3422724115) (lf 12148170899) (lf 13134550210374361710628) (lf 3506535)) (node (lf 100615985488007) (lf 4362592317) (lf 7449927759) (lf 100066027552796)) (node (lf 87046201075363972919820304) (lf 1679437) (lf 1024121) (lf 117659958689846))) (node (node (lf 10134560903) (lf 11611185293) (lf 9224371956933029675162) (lf 3277117)) (node (lf 29138736029701) (lf 34638307581975) (lf 13208364209916567142438) (lf 3473785)) (node (lf 118757524684948) (lf 1613893) (lf 1007667) (lf 116558836432926)) (node (lf 99517145063557) (lf 6376005711) (lf 3326211) (lf 15772155968))) (node (node (lf 2751537157) (lf 11745419407) (lf 139103053717709) (lf 3342667)) (node (lf 117108257235077) (lf 3959840795) (lf 66527500738601) (lf 92368640737296)) (node (lf 85837127537679366701088780) (lf 5839052807) (lf 16712130743) (lf 15435874339)) (node (lf 56628540137479) (lf 6510223377) (lf 3375385) (lf 117661971955796))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 122609976598687) (lf 3318163)) (node (lf 47830836371463) (lf 4362592311) (lf 1007723) (lf 100065759117336)) (node (lf 53328528793629) (lf 1477237857080344584) (lf 16980599003) (lf 136350717116456)) (node (lf 10920940892388331929636) (lf 119311307415701) (lf 3309863) (lf 1925216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a410c35d081d 0x1a02165c2cb0a96 0xa6c16742d38d7a 0x1a4636486909047) (w 0x177c2e5866d0829 0x209e2378825826a 0xaaa1dbc3b70109 0x20ae14788298186)) (q (w 0x192c416c6cd0cd9 0x12f42a082c4905f 0x17142e3869d0c6e 0x76420a86710ce6) (w 0x18c22e2c35d09b6 0x20c62ef85c78d9a 0x20ce14781310586 0x74c16048358186))) (q (q (w 0x18440dc821f0606 0x16dc2d985b90be6 0x13120dcc0050b62 0xd5241bc54b0aaa) (w 0x100c202850f0062 0x20e61f4857f0b12 0x104441dc82d0bbd 0x18c41fc135107b)) (q (w 0x16242a784049083 0x40414782c29087 0x1b2e36686ca908b 0x106e20d85490841) (w 0x1672210c6ab0bf9 0x143c3c745fd8a7a 0x15142c448478f2e 0xc3418982269093)))) (q (q (q (w 0x213624784b89097 0x19822f5c6c90bd5 0x12e2427c66d0d9a 0x213c1fa45fd8bfa) (w 0x150a429c40f10a3 0x19c2358c5cb0d62 0x189a42ac69d0d5e 0x1b2433148578b8e)) (q (w 0x216e28784a690b3 0x17b4332c6bd0cc9 0x21760b183f787ee 0xaca2edc5db0209) (w 0x9e4113485f8a96 0x94412682c084f3 0x2186143832e84a3 0xab2431c6310581))) (q (q (w 0x143c2c84865851e 0x21a62a8858a90cf 0xe2430a867f0cb9 0x15742b8486b843e) (w 0x21be0f582d090db 0x207a438c55f0ae1 0xa7c15948738b42 0xa1c193487581ae)) (q (w 0x113c1fb815e90ef 0xfde220858c82bf 0x185e10f85c10c2d 0x127a43cc55d0ae5) (w 0x1604113487b8a82 0x21fe230840490fb 0x18a2440c23b044d 0x1f6400948838d92))))) (q (q (q (q (w 0x118c28a85908fb3 0x19a4341862c910b 0x22261fa82ad110f 0x1abc333488b851e) (w 0x127c1fa888d8d26 0x19a63418668911f 0x1642448c44d0e29 0x8f411348938a12)) (q (w 0x1a62186c313061a 0x225e34788958d9a 0x22662a4855705a1 0x1eda30ac615043d) (w 0x1cf4009489b8b4e 0x227614d82b28e7b 0xc9244fc2ff0581 0x228e12e88a184b2))) (q (q (w 0x18a4452c6c90c09 0x22a6236840e914f 0x193a455c1890ded 0x1b62327c6810d7a) (w 0x1adc2db468180ca 0x22b600286110d7b 0xe2400286bd0cb1 0x22be2ad856e8d7b)) (q (w 0xa3c15444c18982 0x22ce14d82b49163 0x22d62e5866d1151 0x22de33186c90c99) (w 0x22e60a8845d087d 0x127a45dc28f0581 0x17042df48bd8362 0x173c36286568b7f)))) (q (q (q (w 0x198c1f845c18712 0x1a0c33945c38b86 0x7fa460c637117f 0x38c44e48c38362) (w 0x231e17f88ba918b 0x232622780c907e5 0x1ee2465c30b0651 0x10942b648cd868a)) (q (w 0x23464608414919f 0x1054469c8c10589 0x209a46ac0f9051e 0x1a0c329482781e6) (w 0x179e2e485e68ca7 0xd141f848d7826e 0x236e05e871c91b3 0x16de2dc85b70009))) (q (q (w 0x4da2dcc5cb10c5 0x213c45448638bc2 0x198a46fc3f311bb 0x13841fc8201114a) (w 0xf5c29948a5868a 0x14e41d8851a91c3 0x13841bf451b8a6a 0x23961eb853891c7)) (q (w 0x1d02473c0610269 0x238a3a0c46d08e2 0xd143c748e380ce 0x23ae1a287a291d3) (w 0x181a476c29b0561 0x172430642d385a6 0x18362e486388c0f 0x219231cc1e9044d)))))) (q (q (q (q (q (w 0x172431748ef8186 0x18be456821e8b93 0x87a456c1c511d9 0x150416046118c22) (w 0x196632c838891e3 0x17820a8c151087d 0x4dc21fc6290d92 0x23ce348864c8c53)) (q (w 0xaca47ac6910c09 0x30c15648f7805e 0x3c4182883491f3 0x23ee2d48784906b) (w 0x178c328c6af0ca1 0x236e06188da91fb 0xada47fc8b707e9 0x14642544901851a))) (q (q (w 0x241607882c69207 0x1c82483c5a90ed5 0x4d2484c19b031e 0x21642f0490b9062) (w 0x243e22583f0921b 0x16c62d985b10009 0xfca2d9c3051209 0x1822488c731089e)) (q (w 0x244e2f186098d5e 0x104a48ac83b0825 0xc44194491791a6 0x246e2e488f89233) (w 0x24760d081a511f1 0xab2413c185104d 0x16a43d9491f887e 0x248e1a884aa9243)))) (q (q (q (w 0x4da492c5a10fd5 0x13841004927817e 0x18c416249298362 0x23f409a45cb8b96) (w 0x24ae033892891fb 0x192a496c46d0ee5 0x1b34301492f8d9a 0x104a318c6311263)) (q (w 0x2304209493381d6 0xf9c20342c98592 0x24d6366868e9183 0x24de15685410939) (w 0x24e618281010591 0x24ee29c83b10a69 0xbfc078890b1209 0x242e4898136920b))) (q (q (w 0xcba49ec23b0399 0x25060e6893f8476 0x250e1ae847b0829 0xac24a2c45507e5) (w 0x15142a5858b094a 0x15ba252c5750ae2 0x8ec158494789e2 0x252611e858b0aa2)) (q (w 0xcb24a5c1c51095 0x23dc476494d8516 0xa0419748f78536 0x2546275856e929f) (w 0x88c18c49538ab6 0x22dc1c149558442 0x89c49f88ec916f 0x255e1a283f4927f))))) (q (q (q (q (w 0xaca4acc11d0fb1 0x12b24adc3f5015e 0x23341fa495d867e 0xa740e682b092bf) (w 0x1b2434d42238446 0x12402582d092c3 0x29c01787d88097 0x258e14d82b311da)) (q (w 0xaca4b2c82f06fd 0x19c420b496781b2 0x1a0c34f84bc92d3 0x89a339c6730a82) (w 0xcbc14082751196 0x104c33982c89197 0x19ce4a7884a8593 0x25a6080847b12d1))) (q (q (w 0x126a4b5c6830d29 0x14242c5496d911a 0x19ce339832892df 0x198a34ec6af0d39) (w 0x24c434c466392c2 0x25862ad85709263 0x4fa349c6af0d25 0x15ca4b8c143004a)) (q (w 0x212a4b9c55b09ce 0x25d6194832f04fe 0xaca4bbc08b04c9 0x2bc4bcc58d0aa2) (w 0x25ee1f883f50882 0x6a42a8896f0941 0xb324b7c2b90566 0x167c38a497d83e2)))) (q (q (q (w 0x260641686b892ff 0xae24c1c30b044d 0x162a012c025004e 0xc3c49f49858a1e) (w 0x24d4336493f8616 0xd741a28413093e 0x167c3d6466d891e 0x261e05782b8926b)) (q (w 0xcbc440c25b1101 0x262615982b9053a 0x2bc06c89450e5d 0x263607084069317) (w 0x263e1f9884f0821 0xad24c8c5550561 0xf9c4c649938aaa 0x16fe2df8004931b))) (q (q (w 0xca24cac0650705 0x2284166499785f2 0x99c19748a1861e 0x266e0e482b49333) (w 0xa6c411825d05a1 0x15142c08227133b 0x26862cf87c2933f 0x25f24d1c48f0975)) (q (w 0x23fc1bf497d8ac6 0xd7424784bc91ff 0x269e1208590934b 0x2524b5c96b0bc9) (w 0x15624d4c041008a 0x212c19640ab8156 0x1a64497837e8ab3 0x24be02382cc8d33))))))) (q (q (q (q (q (q (w 0x130a4d5c59f0f2d 0x20bc1c049ad8926 0x5140148406905f 0x26be2a480df0053) (w 0x1eb24d8c3110595 0x12b24d9c74b0202 0x162a4dac5890a9a 0xacc4c485510a02)) (q (w 0x4043d249898652 0xd1440649b78e8e 0xac11f81cc9373 0xede01683b69377) (w 0xdc2281c5030a55 0xcf424a43718672 0xdbe19c836e892b 0xd521a9c33706a5))) (q (q (w 0xce41b94355866e 0x14ae2af882286e7 0x15ba467c55d119d 0x109c4c649bd8abe) (w 0x143627c850c931b 0x7820f1c1a303c5 0x69414c41e18346 0xd9e19983668533)) (q (w 0x1242291c4fb0a45 0x6840dd449189fa 0x269626989a48377 0x20e24a1c0f31285) (w 0x6840dc48398732 0x16f62de80048373 0x122dac5b50009 0x175c05240058b76)))) (q (q (q (w 0x16ee307821e814b 0x8e210fc613043d 0x186c12b42398c32 0x175e311829884af) (w 0xe2214cc6250531 0x196c1c4460f8cae 0x186632e83888c27 0x10e21c4c65f0711)) (q (w 0x1a2424844398cee 0x188e34684908c37 0x1242312c68b0921 0x1acc2a144918d0e) (w 0x150e35a85428caf 0x195a21cc6cd0871 0x1abc11c46578d92 0x95e35782568473))) (q (q (w 0x17ba2f2c6830bc9 0x1a0c05245ef8d06 0x175632385d4814b 0x183a2ddc6c50b75) (w 0x1b14248460f8d8a 0x16d636385b48923 0x186a2fdc6b70bf5 0x1aac002461b8d6e)) (q (w 0x87e355821e800b 0x16f2309c6ab0c25 0x19fc30c45bd8cfe 0x17de32285f68c33) (w 0x1902300c6450c01 0x19142e846418c8a 0xe4e1c980128ba3 0x4a19dc33b0025))))) (q (q (q (q (w 0x1d540094337866e 0xce619c80128c8b 0x4a19ec33d0025 0xe64009438d871a) (w 0x191e3b780128733 0x4a32dc7d30025 0x1ec4009465d8f8e 0x19de3ee80128cbf)) (q (w 0x4a33fc7cb0025 0x1f3c00946838e0a 0x4e39180128d0f 0xe72008c0110739) (w 0x3c1ce400b8016 0xe760d38622801f 0x1242311c1a70c49 0x69c30d4491834e))) (q (q (w 0xe3e1c788388c37 0x24da312c4d30cd9 0x6c4250466d8362 0x6c443d82a88d13) (w 0xa4c148862e8d17 0x1a3615782ab035e 0x1a2e44186910d15 0x2c00780110fb1)) (q (w 0x158c26446ab9032 0x183416146af83da 0x1ad60e082b88d67 0xad235bc3051089) (w 0x1e42362c1c1053e 0x13743c746c786ba 0x1b3626e880c8d93 0xca4139827f1305)))) (q (q (q (w 0xbc1584705865e 0x88e111829d0e47 0xca44a4825b044e 0x5aa3aac989065e) (w 0xfe23b7c2b91376 0x24341fc47b1817a 0x113c05e87c7826e 0x1f3e42c83f48f97)) (q (w 0x16442c6823d10f9 0x1f4e2128570847b 0x9040e647dd8aba 0x154415882b3005e) (w 0xaca41cc5910b1a 0x89a111c29d0446 0x16da139c27f04e6 0x7644d1427f81da))) (q (q (w 0x6cc14a862e90fb 0x7fa49bc2010582 0x22e24c1c1a30342 0x22e62bf847d07d6) (w 0x26fe37187a904e5 0x41e08380050bb9 0x3b44e0c2970585 0x271618882ce9387)) (q (w 0x17844e3c85907e5 0x272e2c0858c9393 0x10124e6c1d90979 0x1aaa4e7c46101ca) (w 0x197a4e8c47f08fa 0x274e005800f0022 0x275603383450705 0x2524ebc1d70589)))))) (q (q (q (q (q (w 0xc9204ac0890102 0x12743ae49d98622 0x9fa4edc1a1034e 0x19c09a427f81ea) (w 0x277e07882c293bb 0x106a4f0c2f90655 0x4843ec49e388fe 0x4944ac49e58236)) (q (w 0x279e19883f092b3 0x13e430786a30a19 0x27ae0d4820093d3 0x187613685bb0c39) (w 0x25da4f6c22f0a19 0x6a44804977862e 0x27c627e849c93df 0x8024f9c2470581))) (q (q (w 0x12f24fac1a30342 0x9144d149f78076 0x30409b49a38492 0x1a4c35f405b80b6) (w 0x27e62478569093a 0x27da4fdc3c70971 0xe944f649f78072 0x91c48082c093fb)) (q (w 0x6cc2db862104da 0x18860d4822b03f2 0x802480c48f0935 0xea425049ff80ce) (w 0x2c422c4a01874e 0x184c2db867b0166 0x3b42da40b18cb2 0x15442c6445981ea)))) (q (q (q (w 0x185c3534a03856e 0xb12502c4f913da 0x9b414a861f08b2 0xea424d426d8c3a) (w 0x187e1f3840888b3 0xe02503c5090b11 0x13e44f84a0980ce 0x282e019833693e3)) (q (w 0xe0a506c067026d 0x145c0e64a0f87be 0x284e00e82009423 0x81250ac0e70ced) (w 0x274a50bc1371226 0x6a425049d38f7e 0xe861d085c29433 0x286e27c84fd0935))) (q (q (w 0x25a50ec223044d 0x11fc1f0817502ca 0x5960908089001e 0xf84292836907a9) (w 0x131250fc47f011a 0x19fa510c52703e2 0x1fcc008800b001e 0x289618783269447)) (q (w 0x154e21185530985 0x289e231845d0d55 0x28a62d285a90f81 0x76424f88f50401) (w 0x9d419548f5891e 0x28b60ec82009457 0x1782517c3010c29 0x207a518c1350b86))))) (q (q (q (q (w 0x20640fb85a10eaa 0x16ca40cca290b4a 0x89a2d9c1351062 0x160426484c304c2) (w 0x16442c685170a9a 0x132629286aa84c3 0x28ba2d9c0f10b65 0x9a40d989370b7a)) (q (w 0x183430382030402 0x101c1d98354926f 0x2406b8a2f880a 0x28ce2c0858a8013) (w 0x23b24e1c8311385 0x732462c8c5039a 0x80a51ac8ed11ee 0xc862f186090642))) (q (q (w 0x6a409b89130401 0x145c2c54a37815e 0x1240934a39844e 0x1094004841d0832) (w 0xdfa51dc55d07ce 0x39c3288407067e 0xd5c09a83390bc6 0x107420c80eb0242)) (q (w 0x15741f384250012 0x18244f588b28013 0x4d432f85e301c6 0x3ac092811d03a2) (w 0xa6c2ae8823059a 0x1c844aa88c493d7 0x74451b48c58f96 0x48c168889d11da)))) (q (q (q (w 0x1f2c39089eb118a 0x1f7414d87b3119a 0x16a43dc879909c2 0x2064033855d03ee) (w 0x25560058354918b 0x25524f5c5a90f31 0x255620284070766 0xb1a51bc60d0d41)) (q (w 0x4d251ec1351062 0x270e13f85b71386 0x1ecc27080091475 0x206409485a90f72) (w 0x2646282bb00ce 0x18442f3827f0269 0x28ee0d981ad0d42 0x194424d89fd13a9))) (q (q (w 0xb0431986350d22 0x270c3528611052a 0x138424788f50366 0x28fe51e80f5068a) (w 0xa542dcc5b90c05 0x6b451f86110406 0x138447a81b31386 0x270e51e80f5068a)) (q (w 0x154e29283690aa5 0x11044ea864f0919 0xda4372826107be 0x1efc2ae84eb143e) (w 0x28ec43e464f89c2 0x165432787bb11ea 0x1d4c18083030b2e 0x274c27087bd0f5e)))))))) (q (q (q (q (q (q (q (w 0x16843e188b9110a 0x154a327c7cb0e42 0x18822a9c55d09d6 0x24dc09b8203015e) (w 0x1a8430685e70c0e 0x270c0d6852110fa 0x3d42a987bb11ea 0x193c51e80eb01da)) (q (w 0x1f0c45c888513a6 0x1d4c2d985a10e76 0x1ee427087bd0f5e 0x274a310c7cb0e42) (w 0x2214130857f06d2 0x110422687c30b1a 0x98627587bf0aba 0x154c39d88b913a5))) (q (q (w 0x221451880eb01e2 0x1eec13085a10f86 0x1f2c390862103b2 0x206400485a9119a) (w 0x1012004c8c500ce 0x1eca2a9c3e7084a 0x188640c85a90fba 0x193e23e847f13a5)) (q (w 0x1eec42c826107e1 0x16cc09a81d90bc2 0x2214327873b01e2 0x1f2c39085a10f86) (w 0x2431085a9119a 0x260338819118a 0x98610189130269 0x18863ce87e71195)))) (q (q (q (w 0x1f3c2f047bf8fba 0x244e05788c5826e 0x9d41134937913a 0x1d543d649c38502) (w 0xd142d089370f52 0x1e8a3d4c06703ee 0x1ea449bc8091196 0x261c3e347a98f7e)) (q (w 0xcba3dfc44d0352 0x28ee3f38a319386 0x162c47a87bf1039 0x28c428385011022) (w 0x28c23dfc067068a 0x88c51d87bf1012 0x133c3ee87a903ee 0x1574004856f09d6))) (q (q (w 0x270c19340099032 0x1efe1ab84228f53 0x2292404c44d0f59 0x74405788ed0352) (w 0xa6c09182d1113a 0x21f4124826c9023 0x183430388950406 0x126a136c6550c96)) (q (w 0x27a432686558d22 0x121c221844b13aa 0x9b2243c34509c2 0x198c43e426d83b2) (w 0xd5c1ea851d07e2 0x6b4243826d11c6 0x1eec24788f50366 0xeec04683e1143e))))) (q (q (q (q (w 0x22e4442864f13a6 0x1d4c48485a10f86 0x61439d87bd0f5e 0x13840cc819b0dca) (w 0x1f0a136c067068a 0x2044220844d1072 0x121e3dc855d03ee 0x19c243826d0f31)) (q (w 0x66c3dc873b0f66 0xcba136c7dd030a 0x193e36e84878516 0xcbc339828b0ddd) (w 0x9b40cc81850c9e 0x1252004c8190012 0x16843e1426d8a0a 0x141639182b2892b))) (q (q (w 0x193e13b808b012d 0x1bbe00485a90f69 0x1ea2200c401056d 0xff421747238446) (w 0x1ea62af889d0ae2 0x162c2828a110561 0x802408c5450a96 0x6a416086318c62)) (q (w 0x76415982b9051a 0x10bc3f8806707fa 0x15bc2b884cf09d6 0xbe43d4879f1022) (w 0x16843fb88390e46 0x243f981f70252 0x283a004c8190dde 0xed41aa46ef80c6)))) (q (q (q (w 0x1a5433483f08e47 0xf041de84b88f53 0x1b4039865e8783 0x1fce0d482b480e7) (w 0x2066199833106f9 0x8e04c8023012d 0x157404bc4290ae1 0x283e4c28810914b)) (q (w 0x28464c4859f0f01 0x16223bec77d1195 0x45c09f4a318a1e 0xd741a2837e9477) (w 0xcbc298858a947f 0x1c40a24a418a8a 0x29162d287749487 0x226608b8899083d))) (q (q (w 0xcbc194830d0b15 0x29065208574861b 0xdc22e0c5c100f1 0x50a1b8c41d079e) (w 0x1042035c06b021a 0x135c3bc4a478202 0x4fc01f81449493 0x97c2b181f4828b)) (q (w 0x144c0e284a89497 0x293641684108a27 0x130626184c10989 0x127a261c4930951) (w 0x129a527c6670d26 0x107a528c4e70926 0x3543234a5387ce 0x157c497852a94ab)))))) (q (q (q (q (q (w 0x22544d2492f8536 0x1ec61a287b094af 0x15ba023c04703e9 0xc9a52cc55b09ce) (w 0x8d44f445318a62 0x3bc07b85be846b 0x12e252dc3890822 0x251a52ec41510aa)) (q (w 0xcba52fc50f1092 0x15442c44a6184e6 0x299642a84bc94c7 0x223a533c5c30c99) (w 0x123c2698a69868a 0x29b64b683f494d7 0x294a537c9530ef1 0x38c52a4a71824a))) (q (q (w 0x29ce21a83f294ab 0x29d60d181a50581 0x220253bc0f90825 0x29e6197832905c2) (w 0x101253dc2ff0585 0x1f2a53ec4030062 0x11344f347cb831e 0x2a06217857094ff)) (q (w 0xae4159829f1415 0x2a0e05d81309417 0xfe2542c4cf0add 0x1db2543c0bd089e) (w 0x13ac27b87d5139a 0x1a7419a8333099e 0x22a4338856f1513 0xccc53b4a8b8666)))) (q (q (q (w 0x221e44382aa951b 0x20b4547c6b90ad1 0x2a4e2d287cc9523 0xae2016c02d02d5) (w 0x3ac09d4a7994f2 0x2a5e06482aa952b 0x72a54cc561083d 0xccc4e64a9b8482)) (q (w 0x11842c74a9d866a 0x1ace3598674953f 0x1f22550c54f0b19 0xccc21483f111ba) (w 0x172434b48dd8662 0x2a962a484069547 0xf3e20e83cf083d 0x2a9e2ae84250839))) (q (q (w 0x2aa635886270555 0x15c24efc28f13bd 0x136c54e4aab8856 0x1a7c32988e2953b) (w 0x105e07c8416955b 0x10724efc30513bd 0x106a20ec4190092 0x15742b74aaf86d6)) (q (w 0xf9c212841c9563 0x17bc31b4ab38aba 0x2ade28784a8956b 0x1f343e4855b1515) (w 0x2ae62bb86569517 0x22a255dc0630269 0x14e255ec69f117e 0xf7c28e86e70512))))) (q (q (q (q (w 0xccc1be84b907ae 0x842373c3350662 0xdac2114abf80de 0x109c06d887e86d7) (w 0x2ad4161487f87ce 0xa3c32b416f82de 0x2b0614782aa956b 0x28ca561c4df0ad1)) (q (w 0x4545574ac58a1e 0x2b1e057813c955f 0xfd2564c4930955 0x2a743ea4887910e) (w 0x13dc2ba4acb89d6 0x1f242368820959b 0x2b2c34f88bf114a 0x13dc275876d0faa))) (q (q (w 0x2b3e3e6879b0aea 0x236432984831031 0x199c338869f1042 0x2a2456587d50fa2) (w 0x15bc26784eb09e2 0x1f2421587c50f9a 0x120e3cd8acf0852 0x1db440cc4f70add)) (q (w 0x110446e44838906 0x1b9c26987d114be 0x29fc54e87db0eda 0x19c442c86510d3a) (w 0x15ac3ea88a90cde 0x1f243e284830ab6 0xccc56784290856 0x15d2241c7cd0f36)))) (q (q (q (w 0x23761f6856b885e 0xffe25583ff0569 0x1b9c26987d10382 0x152c2ad85750faa) (w 0x1eba373c56f0a8e 0xb0c17c85a910ee 0x1e1c33a860d051e 0x102c46e87c50dce)) (q (w 0x19c4328869d1512 0x1e6c07c87cd151a 0x26a373c4830e06 0x1f5204dc3e30106) (w 0x1b9c3b68a9d1516 0x102c54686710d3a 0x1b9e24187030f36 0x1f2246ec90d0265))) (q (q (w 0x2b2a486c6e71562 0x19c48684cf0d32 0x1c0c3cd83310666 0x157440c44838906) (w 0x1db437387c90d33 0x2a4c3eb44838906 0xf3429a44838906 0x6a425746e78a76)) (q (w 0x243606c81688f37 0x2a262558a9b094d 0xccc2b489810825 0x2a2e2af89469303) (w 0x2a3654987d70906 0x281e24d8441140d 0x15dc549c2a70cad 0x6a445985890f0e))))))) (q (q (q (q (q (q (w 0x110405787db0a12 0xfd453f849b093e 0xcc455587c513ce 0x19bc241855f066a) (w 0xccc330868f1152 0x1f162698333116a 0x157c3e289510fa9 0x1f4424185a50fae)) (q (w 0x15942b847c5951a 0x16943eb84290906 0x1f163e687c50f92 0x22623e4c1ed05a1) (w 0x1f462b280410086 0xad244cc55f1555 0x19724a8c1c101a2 0x1f9c007800b0022))) (q (q (w 0x70414e82b08fcf 0x9be137827893cf 0x9e60f482710421 0x26941ae81fb06fd) (w 0xd4c1d9886694ff 0x2a3625384a90066 0x2aea54dc0330395 0x2a760cc879901f2)) (q (w 0x1b72565c4930d5d 0x22aa36ec19d0312 0x32c2df48ab8336 0xb840a94acf8172) (w 0x20b407c841082a7 0x2b460bd8a8285c3 0x2b2a0a9c15302e9 0x15342c5417589d2)))) (q (q (q (w 0xb1401e84129597 0x1b0c35c860d105a 0x22fc53b4ad38206 0x18dc45f841095ab) (w 0x2b66422810115af 0xd744d288550829 0x191256ec46d15b7 0x24bc47b82b3014e)) (q (w 0x1d7a497c29b0a56 0x2b7e0d184ef15b6 0x2b8623d855f0ade 0x1d6a4cdc0dd1335) (w 0xc3c571c7530b52 0xc64570822295cb 0x1ccc075875d0636 0x19140928759023e))) (q (q (w 0x23dc14d82b3014e 0x24fc3a9422395ca 0x2aa111c7610446 0x89c322826d05c6) (w 0x1d840de81eb03da 0x2b8a055c55f0536 0x2ac50e823b065e 0xac42af822305a2)) (q (w 0x1d8457282b311ee 0x24bc2af89470536 0x19c1ae88268157 0x9b62d0875a8447) (w 0x69c0d1835d0979 0xc66092886e85c7 0x69c0d08345093d 0x209e3b088ca8c8b))))) (q (q (q (q (w 0x1d4c05585a70ec5 0x16943ad40ab904e 0x21be0308136904f 0x130a3e8c7d10285) (w 0x1d743af81c10a1e 0x130e26784dd09ae 0x227e0d281a3113d 0x1d3247bc5c7151d)) (q (w 0x29d2261c4c309c6 0x15a4361860d132e 0x169c3a980ab0ea2 0x3e416244c38986) (w 0xd7456a869e925f 0x2b743af469f934a 0x2b7a50ec1a30ab6 0x287650e856f08da))) (q (q (w 0x151c2a583ff085d 0x13d40e0856f0aea 0x102c07c8a1d0eba 0x1d6c09480ab0ea2) (w 0x287634c875887ff 0x70455b43ff87fe 0x1a744d2875d15ab 0x11b41ae840f0ce2)) (q (w 0x15bc2a3855b0ebe 0x1be4452875909ee 0xffe3ad81a307fe 0x136c1ae8abd05c5) (w 0x15742ad87590ebe 0xffc3a6875b0ade 0x13ac171875e957b 0x2af426786350d3a)))) (q (q (q (w 0x227c194875295bb 0x1d4456e8a7505f2 0x13c400440ab8156 0x1d343ad88a50df2) (w 0x2ac3ac8abd07fe 0x2ac26187628157 0xffe1da83528157 0x1d6c05585a10ec9)) (q (w 0x130e2d487528157 0x1d7255ec18b026d 0xf441b74add89e2 0x13b41084adf898a) (w 0x2b7c3574ae1850e 0x6840d189fe95bf 0x6940d1892e93ff 0x2b8e2158574925f))) (q (q (w 0x1d7c4d288970c89 0x68c27884eb0eba 0x209c3b14897899e 0x1cca413c8970ec7) (w 0x1d7c1ae8939061a 0x209c2b785450ab6 0x1d8c3b081a50346 0x1d6c261826d0eca)) (q (w 0x157c44b856e861b 0xc363b1830d0ea2 0x2352261c4610e31 0x1be4236873386ba) (w 0x156c21587510ebe 0x68c2b785750abe 0xc343ab80ab0e9e 0xfec528475b8eb6)))))) (q (q (q (q (q (w 0x10262a784088ec3 0x1c6638c8461153e 0x157c1868aab0ead 0x142419f8718904f) (w 0x276c24f80af0176 0x1a6c2e48691055a 0x1d743af89a50d42 0x6940d184f509de)) (q (w 0x2ac3a781a70342 0x9b43b2830d0eae 0x164238cc75b099e 0xab428480bb0986) (w 0x139c3ae84c3893a 0x1a4444a82e30ebe 0x27fc30286031106 0x6840d287190e9a))) (q (q (w 0x1d94055874f034e 0x133c186875704da 0xb8e41386f90eb6 0x2bc19f8aa51555) (w 0x172434882ad093e 0x269421586a10d36 0x1c643ae875f0df2 0x6940d184f509de)) (q (w 0x2ac3a781a70342 0xc343ab875b099e 0x3ac0278ac68e33 0x172416289f5055a) (w 0x6940d1860d0c0e 0x133c055874f0342 0x1d343ad82e30ea2 0xc343ab842b0e32)))) (q (q (q (w 0x1d5c2a48aaa8347 0xcb43a9475f861a 0x260c17c8267113e 0x18ac2e3860914ea) (w 0x101c05782ad0c4e 0x1a5c24f833f0ebe 0x6840d2842b0346 0x1d341868757034e)) (q (w 0x133c17187510e32 0x68e055874f0eb6 0x18cc44186910985 0x6940d186f9125e) (w 0x2ac3a781a70342 0xb8c3a8830d0eae 0x1d6c267826d0eca 0x16320d0c75b15ba))) (q (q (w 0x15ec32b41a388c2 0x6860d08762834b 0x28720d3c4e10c89 0x229437c426d8342) (w 0xc363ee875685c7 0xcb60d08ab10eb1 0xb8c055891d0e9d 0x1d740d386970b92)) (q (w 0x6843ac832d09e2 0x1d64186826d0e9a 0xd4a055c7630342 0x1f1438141a18066) (w 0x9b619a8622834f 0xe72171c3350c35 0xcd4248430d866a 0xe761f38aa6865b))))) (q (q (q (q (w 0x29c2248c55b0981 0x159418c44c18aca 0x9e627682788633 0x27e21c7c45b071d) (w 0x13844ea44c389a2 0x186e26a88f489a3 0x131e26385470995 0x21f2265c29f12a1)) (q (w 0xe8c1d0462389aa 0x19160de88ec8743 0x112e221844b0711 0x25e237cc48f1179) (w 0x2922381c46101ca 0x19c340471989c6 0x1d3654983f48d03 0xb5c04e89f70c5d))) (q (q (w 0x7fc15682a9048e 0x181c2e488bb058a 0x2ac0ec828f0c1a 0x7fc11682a88c5f) (w 0xa3c30385c90c5e 0x16e40ff462f83b2 0x76426a89a304a6 0x2742de42538c46)) (q (w 0x127c162801f13ee 0x220c34885c7055a 0x120c14786050c06 0x13540d8848f0576) (w 0xab22dcc0ab03b2 0xa3c2e4862f002e 0x127a317c2bb0906 0x18be317869706ee)))) (q (q (q (w 0x12f430a85b90402 0x94c24781d909aa 0x188c27d81b1051e 0x13ec31742538156) (w 0x135425e82010c46 0x1ac22dcc48f03b2 0x6dc156462f861a 0x1d4645b83f08e9f)) (q (w 0x1e6438080f9131d 0x1d5e2a2856e8ea7 0x12423acc85f0ae1 0x16323adc9d30a4a) (w 0x20e23aec57f08ba 0x163443385451032 0x229400487008ebf 0x1e640ec89a50f6a))) (q (q (w 0xfe23b1c7b90ed6 0x23b405781a9149e 0x170c34d8763113a 0x1eec3dc88cd091e) (w 0x133c27b84eb09e2 0x36423687528ec7 0x157442f87b5015e 0x1ecc3b189bd0ade)) (q (w 0x1d7c22084610f6e 0x198e33189a48ea7 0x1d7e1c5839508c9 0x1a4c3b1ca7f093d) (w 0x198433388950ca2 0x57a3b2c48f11b2 0x1edc48486ef00f2 0x1a9c2d885d10292))))))))) (q (q (q (q (q (q (q (q (w 0x6b44f4850d0d46 0xe941de83610366 0x1344471849f0936 0x2f433386510d26) (w 0x1ed445287010f62 0x160c3d784410eca 0x1dac26787530e42 0x13ac3dd848f09ee)) (q (w 0x13c43dc87b3119a 0x224c24d40798156 0x1c043d886670d26 0x123c3b287b5114a) (w 0x52422787b68293 0x1c843d988cd00f2 0x13dc3b584cf0ea6 0x13c43dc84eb0f76))) (q (q (w 0x5261da859080f3 0x20e20afc7dd0f69 0x157c44e857107fa 0x11b441280f90f32) (w 0xd743a987b71212 0x1eec278807902be 0x13dc3b5806709d6 0xd861fe82b282bf)) (q (w 0x1d620afc15f0e01 0x57c1d2c42b01c2 0x19c41f407980f2 0x1edc23687531212) (w 0x1e6446787b501f2 0x1c043b58079137a 0x7044d287b882bf 0xed6108821303a2)))) (q (q (q (w 0x29741c0851d11c9 0x1b143dc848f09a6 0xed4027807301ae 0x1a7454e86e50512) (w 0x19d433885e70ca2 0x156c3dd835d082a 0x11b407c815f0ade 0x1e6446787b70f6a)) (q (w 0x1ce3808079137a 0x19bc42c8ad512bd 0x1eec3da835d14ee 0x15bc2a3855b0aba) (w 0x2f403c89bd0f32 0x1d4c39080730f66 0x20ec53b415f8e02 0x3e4033835d0266))) (q (q (w 0x1dac3a98721017a 0x1e44de879902be 0x57e38080730f66 0x1eec2ad842f0ad9) (w 0x1e4039840b02be 0x1cc55887b480e7 0xecc0d0407380f2 0x143c52f84a70952)) (q (w 0x216446c87b902bf 0xd7422788a90cde 0x10ac3dd87b70f66 0x15d43da85470ab6) (w 0x1e403988a50ade 0x112a039c7530e42 0x2ac46c83f5159e 0xed627b89bc80f3))))) (q (q (q (q (w 0xef61568aa3093d 0xb022e8c83d0261 0x12ea16bc2d705b2 0xb66124824711e2) (w 0x1dd2351c35d0971 0x188e3d087fb0c46 0x4ca362c48f0d45 0x145c2c8475381f2)) (q (w 0x1ec607784108eb3 0x103c07783630d79 0x104a35ec0ab0822 0x28dc16247c586ba) (w 0xa5c1624827934a 0x1764066483b81fa 0xe02066c0ab0b62 0x17661ac840f077e))) (q (q (w 0x290a115c22b0375 0x293435c487d81ba 0x104244bc0f91586 0x168440a489f9522) (w 0x22f60f38208916f 0x33246ac59f1005 0x238e07c80fd0206 0xb1a472c6910cd9)) (q (w 0x1042478c3050202 0x21aa23ac0f308ea 0x23d6055847308ee 0x1a32414c2911051) (w 0x2ac2d8468d8156 0x1605580048b63 0x16fa2dac0ab0b69 0x2ac2db45bf8156)))) (q (q (q (w 0x16f605585bc8b6f 0x185a30ac0ab0c29 0x2ac30846178156 0x16ee05585ba8c23) (w 0x41a10fc0ab043d 0x2ac43541078156 0x1876055861c90d7 0x2812058c0ab0161)) (q (w 0x2ac13f491d8156 0x24be0558a5a84ff 0x1fd2055c0ab159d 0x1c2249cc713084e) (w 0x1c2649c84250856 0x1c243ef84290e0d 0x13a426249398ace 0x1bca4a8c49303da))) (q (q (w 0x794113498387be 0x15142a8858105a2 0x27562478a689347 0x1a1a4edc0f90ba1) (w 0x1ffc008800b001e 0x27d62df83888fff 0x27de1ec835906f9 0x11920a4c3b30291)) (q (w 0x11962c585910afe 0x82a4fcc1b10559 0x103a4ffc211004e 0xc32502c47706b2) (w 0x28761ae835f0156 0x3322edc5b50bb5 0x11a432c4a37813a 0xbbc54b446988d6)))))) (q (q (q (q (q (w 0x29261a089f49487 0xb0a3e4c5630f91 0x1332527c28f01f2 0x141c2c541f383e6) (w 0x68425444cd8a02 0x158c4a841a1894e 0x141e021836e8a03 0xac24a8c1b10409)) (q (w 0x16843ff4a518352 0x20741cd83970722 0x76445d4391899a 0xe6e0618132872f) (w 0x80a266c5e70265 0x8dc129481d83b2 0xa3c1cb82a90602 0x180c44a85c71106))) (q (q (w 0x6c43028691093a 0xb3a129c4d5091e 0x2b42023c2cd008e 0x19c0994a5b8bca) (w 0x29d612981fe94e3 0x129a548c03106a5 0x196254dc4a91536 0x16dc066844908a6)) (q (w 0x13be27788ae953b 0x13540ec81b114e9 0x1be61a286f894eb 0x2a7e1b281030825) (w 0x2082551c54b0561 0x136c3b24aa5905a 0x2b1e0d882a8954f 0x105a567c27f0c21)))) (q (q (q (w 0xd143e7441788da 0xd1422383f08f9f 0x6cc1a6849e95ab 0x2b7623b83888367) (w 0x16da572c0670705 0x16fa573c61103ae 0xdba574c0ef01ee 0x40c2db40498092)) (q (w 0x2bae06585b686df 0x2bb602980f70265 0x28da577c03d0405 0x20b444f840f0076) (w 0x28de0d385690d72 0x97e022825f03e9 0xfc216fc2df0871 0x1ac221cc34b08b2))) (q (q (w 0x87627f821d0bae 0x196435e836313f5 0x20b400285b7043a 0x19ec22b4459912a) (w 0x19c51f45d78c26 0x104c0298aee8c27 0x87233dcae90b7e 0x10d4058421d89fa)) (q (w 0x23641af83a11436 0x1a4442c84d1068a 0x30436086530d76 0x2b541c440b18786) (w 0xd2c1f846bd8b7e 0x15a43e786ba93f7 0xe8450d86bc8f9f 0x216426883450162))))) (q (q (q (q (w 0x1b0432986bb0d22 0x2c605980c10786 0xe8610184b70b39 0xe844f68a510985) (w 0x20e21d0c28d0d4e 0xa2c4ec44b7892e 0x1eb43e186f30e96 0xb741d08061096e)) (q (w 0x10dc22386b10532 0x169c15283f30882 0x3bc36586c30c0e 0x20b4207889f01e6) (w 0x1a4424784390d72 0xb762b486bb10b2 0x10dc24f89ef0d61 0x1aec34886b907de))) (q (q (w 0xb7c14c43a1815e 0x15ec35842df8a7e 0xa941d082df096f 0x116416e85690d72) (w 0x6cc21c8ae90b7a 0x216435c82a5091e 0x3bc2b486bb0d22 0x208a0d9c89f01ee)) (q (w 0x1f0c3a585630622 0x78a16ec8150f5a 0xb7e1008205048a 0xb7c1d0c1a9130d) (w 0x3bc06085b50bf2 0x3dc0d987cf025a 0x15a43618607113e 0x11662cf84568367)))) (q (q (q (w 0x15a436086530c25 0x14fe2cf881a8987 0x104c309c03d0401 0xb7a35ec0f700a6) (w 0x16d420985f9025a 0x1b0c30386bd0162 0x2cc06086b9105a 0x6cc26187cf0742)) (q (w 0x11b43d041b38ad2 0xe8424f44c3913a 0x2164198833507ea 0x10e447a43358d22) (w 0xa5410181ad048e 0x14c35e82c70a82 0x183405881d715a6 0x1a4442c86c30c0e))) (q (q (w 0x104453b87cf0d76 0x15a435c882d01f2 0x2c61a28a1a80a7 0x1a4419a81b300a6) (w 0x1e02029c5690d76 0x29e40b341b38b1a 0xe4424b82b91376 0x1f3c05780bd0e36)) (q (w 0x14e02985a70ed6 0x85e0dd82170531 0x17d421b82df0d62 0x19c1ac892f0bf2) (w 0x2ba42da85bd061a 0xccc07b80ef01f2 0x91e1d3882d081e 0x181c1ae87bd068e))))))) (q (q (q (q (q (q (w 0x103c1f982a50d86 0x21641fa86b9105a 0xa6644f85690d76 0x8402d83230409) (w 0x87412343358036 0x3dc07780f9000a 0x91e416840f0666 0xfd414c835d066a)) (q (w 0x181c2f382a507e6 0x103c35d88590d86 0x227c2b486b9105a 0xcd622088668533) (w 0x6a41d0c35d05bd 0x17e436186070572 0x20b420783330b6a 0x78a21cc5690d72))) (q (q (w 0x8ac0dd8203042a 0x4b421c41e385be 0x14c14c80af0182 0x227c07b80ef01f2) (w 0x10e64cc82048533 0x1ae24c3c01b0042 0x91a4ddc569154a 0x181c15289bb130e)) (q (w 0xfd435c889f0d86 0x15a435d885907e6 0x103c1ae8246930f 0x26c43a54247905a) (w 0x26fc19549b18f5a 0xa74043884b0122 0x8cc15b8229042a 0xa940d4822b0376)))) (q (q (q (w 0x227439c86c30baa 0xd8c2e984390722 0x17e42de85f503c6 0x1b0c30383330b6a) (w 0x1ae4416840f054a 0x304095812d0ad2 0x3cc14c8987015e 0x227c07c80ef01ee)) (q (w 0xefc1c4408780a6 0x2ba4002821d1412 0x103407780f90662 0x29cc57683a7068e) (w 0x1ae4360865307ea 0xfcc36185e7054a 0x21c2b486bb10b2 0x15a436185e714e2))) (q (q (w 0x2bc2618086800b 0x1af2048c00501f2 0x17dc33d85bf0456 0x4b62d587bc8257) (w 0x16f42fc85f503c5 0xd041c441bb8b6a 0xe8c33e8458842b 0x194c1f7843515ca)) (q (w 0x260409580bd0d82 0x1ae441680c10166 0xa942b486c30c0e 0x8a63fe8388843b) (w 0x8741f8834108e6 0x104c1e186bb10b2 0x30405989810256 0x1b0c30386b9105a))))) (q (q (q (q (w 0x80a059c2a50ad2 0x2ca095c2010456 0x21c002809108da 0xddc099400580a6) (w 0x53c0b940878826 0x295412c8045044e 0xc444ec82cb115a 0x3cc3b48735113a)) (q (w 0x2461c880eb01f2 0x6ca043c08707e9 0x1c6c41189450a8a 0x1da439a80910622) (w 0x21c07580f901e6 0xfcc22085a70ed6 0x1b0c2f380530eee 0x1ae441686bb10b2))) (q (q (w 0x1daa059c0050ad2 0x14c3bb80910b4e 0x1405980bd0e36 0x24b4002877480a7) (w 0x1ae441680530822 0x1620580050ad2 0x1f0a029c24f0405 0xfcc2d387b9066a)) (q (w 0x2462b486bb10b2 0x244223812d125d 0x103c19987cf06b2 0xfd41d386b9105a) (w 0x15a435d885907e6 0xbdc10f863e8123 0xabc148822d0167 0x4b63de878511f2)))) (q (q (q (w 0x1e14096815d055d 0xfcc36185c90646 0x9142b486bb10b2 0x16c10082050b3e) (w 0xfd4048801b0042 0x216436186070bce 0x1e1202dc5690d76 0x16c06180918b4e)) (q (w 0x8dc286405b800a 0x934049412d855e 0xa4430a82690406 0x67c1c384370d62) (w 0x167203dc45700f6 0x13fc10d84fb0612 0x11240ae892f1052 0x9b416f81ab00f6))) (q (q (w 0x4dc1ae837506b2 0x179c3e7824706ee 0x1b0c2ea85c90c0e 0xc6c07980f90d96) (w 0x17c4574867d0b7a 0x173c2da86430bf2 0x103c19980ef0b62 0x227c07b86b9105a)) (q (w 0x21641f983f5074e 0x1ee2cf85690d76 0x1ec049c0c30f19 0x3041a383f480f7) (w 0x216402d807b0183 0x16e00285690d76 0x2ba450483bf0451 0x20b40438331081a)))))) (q (q (q (q (q (w 0xfcc1fa83a714e6 0x1aec42c86c10ca6 0x15a435c86c30bce 0x11cc56e405b80b6) (w 0x14049805a80f7 0x1aec42c80c0800b 0x162d280050ad2 0x1dd202dc0c312ad)) (q (w 0x26e2060c5a5000a 0x3643b7415d9072 0x17cc2fd81e282e7 0x22720cfc60f0cb2) (w 0xaf409541b381b2 0x18040f1421b8d62 0x876196830d0be6 0x8743588437033d))) (q (q (w 0x86a0cfc1bb0146 0x86e18685f5086e 0x8761a3835913e9 0x1ae41a38359033d) (w 0xe9c2b486c30c0e 0x103c4dd83770076 0x227c2b486b9105a 0x16fc2de821a833f)) (q (w 0xd741bb8347043a 0x67c1d3803b01fa 0x20b420786c30c0e 0x69c44f85690d72) (w 0x21641f983f50182 0x67e3e785690d76 0xac419485811101 0x206c10dc58d065e)))) (q (q (q (w 0x1ef44b3872d128a 0x1e4c358828d0b4e 0x67c27f84fd0e22 0x21641f984410182) (w 0xe442b486b90d76 0x1c840d98798833f 0xd8c0ea886a843f 0x8ce16d86b08453)) (q (w 0x267a10fc21f0e01 0x142450c42478722 0x27d2126c5911406 0x31e063844908a6) (w 0x5c509426986b2 0x5c00e82048533 0xb6e1f7897a803b 0x15a435d8859033e))) (q (q (w 0x1ac2184c5a71342 0x1eb2191c4ff09fa 0x2bc2cf832d913a 0xc92198c2a5033e) (w 0x26cc15c81731296 0xcc415d859f0e62 0x74133897b12fe 0x110405780c1146e)) (q (w 0xc2444f819f07de 0x21643618607054a 0x761c885690d76 0x115416d881b04d1) (w 0x20b4207803b003a 0x1aec35c809d10b2 0x3040d38569113e 0x1e6200ec2a5033e))))) (q (q (q (q (w 0xb6e2d38269913a 0x1aec42c837707e1 0xc2635c882d081e 0xd04358857b0439) (w 0x8040ec82bd061a 0x1b0c30383450456 0x16fc35d885907e2 0x103c01d85bd0bea)) (q (w 0x20b418487bd113e 0x1672115c5690d72 0xe142bd82bd8a46 0xfc404e821c8663) (w 0x69c00e86bb10b2 0x1ae4416840f0076 0xa940cf889f0ad2 0xcc41a087bd0182))) (q (q (w 0x80c40e81d3057e 0x16fc35683090456 0x103c01d86cb05b6 0x21641f8801f034e) (w 0x1b0c303801d0d76 0x67c057889f013a 0x1ae441680c1054a 0x2682115c5a70ad2)) (q (w 0x262411542db8b4e 0x8ae152819f015e 0x26e20fcc1f90741 0x7e409584970b3e) (w 0x181c075813b009e 0x1aec42c83f10d86 0x1ae4416840f0076 0x26ca0fcc89f0ad2)))) (q (q (q (w 0x8140d4859f1166 0x181c075813b009e 0x5b40fc85690d86 0x16d42fc82a50bb6) (w 0xec4bf85bd0bea 0x69c44f882d081e 0xcc20b6c5690d72 0x4ac10e81d3057e)) (q (w 0x181c1a2834106ba 0x16fc35686cb0d86 0x103c01d85bd0bea 0x227c2b486b9105a) (w 0x227c075813b009e 0x1aec29f885907e2 0x8ac4bf816d0ad2 0x27442c83f1003e))) (q (q (w 0x69c2b4889f0d76 0xa940cf80af0182 0x246048801d803a 0x5b60d5822d055d) (w 0xcc20cfc5a70f79 0x6e410e82190602 0x6c40d586ad06ba 0xa3c07e88650b7e)) (q (w 0x1b2c36185c90c1a 0x1ae4416840f0076 0xfcc1fa83a7113e 0x7e62b486bb10b2) (w 0x1284345823705ed 0x287425b422b8d22 0x2e41a28341043a 0x12844fe82048613)))))))) (q (q (q (q (q (q (q (w 0x10dc3588a1d0362 0xfc41c183a308ae 0x2bc09d804f0612 0x2ac353867d0192) (w 0x3ac06081a7051e 0x1a4442c86c30c0e 0xec36086530d76 0x67c44f882d081e)) (q (w 0x24604885690d72 0x67e00f83450375 0x16740ec83c50a45 0xc0414a857d0582) (w 0x743c641bb8432 0x6c4096866c803b 0x21940d781f8825b 0x1674124805283f3))) (q (q (w 0x1ac41488611060e 0xb7c18684370356 0x4b41bb835d043a 0x1a4436185c90c0e) (w 0xfcc1fa83a70d96 0x1a9c2db86bb10b2 0xec2da85f90b7e 0x15a435c882d081e)) (q (w 0xec0d385db113e 0x15a435c882d081e 0xddc1d04053913e 0xa3c0d581b88493) (w 0xab41498052860f 0x1b0c2e481b1069a 0x15a435d885907ea 0xdd628c84ac8663)))) (q (q (q (w 0x1aec42c833507e5 0xcc43fc8569070b 0x69c0fc85830ffa 0x1ff42b486c30b92) (w 0xe4446587a08663 0xc1e0d88306870f 0x814027842d0279 0xc1c15482f7045a)) (q (w 0x18f41c3828f0376 0x2e405585b70d5a 0xcc405780c90196 0xc6c00e87fd0e16) (w 0xfb42b385831136 0x3ac06081a70816 0x1b0c2e486070c1a 0x20b4207803b0d96))) (q (q (w 0x4f644f85690d72 0x1d2a029c59f00a5 0x3ec2cf87ad1232 0x167c22482f68663) (w 0x17ec31d82df0452 0x9140b686110b76 0xabc10082050522 0x181c0d7801b055a)) (q (w 0x103c01d86c30b92 0xe9c44f86b9105a 0x1aec42c83f307ea 0xcc402942298ad2) (w 0x69c16d831b0452 0x1962029c53f113e 0x1ac41d182298af6 0xc2450e83f10706))))) (q (q (q (q (w 0x1c5409d804f06b2 0x32c05c85b7015e 0x6c4153859f034e 0x1b04329885901d6) (w 0x103c029803b0a7e 0x15a435d86b9105a 0x13c1d04331913e 0xcc42cf87150276)) (q (w 0x32c05c85b50bf2 0x3ac0d38053015e 0x103c01d86c30c0e 0x15a435c889f105a) (w 0x1b0c2e481f880a7 0x24438a41f98ad2 0x4f429f805303f2 0x24606081a7003a))) (q (q (w 0x1f433b80890099 0x11040b4816b029a 0xddc03283f10de6 0x8140ff804f03a2) (w 0x24418d82f7045a 0xaa42cf874b0e62 0x1ab431e81bb060e 0x32406580ab0b6e)) (q (w 0xa3c07e81f9015e 0x7429f8053148e 0x103c1ab803b027a 0x172442c882d0d96) (w 0x1ae4075860d0c0e 0x15a444f86c30d76 0x1e1200ec0c1034e 0x8b40ff404d843e)))) (q (q (q (w 0x14e17f82bf05ee 0x183a00ec5a50039 0xe9c22b867906b2 0xd7430c826c8113) (w 0xddc0cf409186b2 0x6bc432413d86ba 0x24dc3dc419f8196 0xd041af821c8377)) (q (w 0x87601b861283f3 0x104c01c80350401 0x28044fd421d843a 0x219c0dd421f8712) (w 0xfcc2208803045b 0xe8656584ac8663 0xe24055821d0352 0x69c3fc87fd0a1e))) (q (q (w 0x11041f88341067e 0x232c3d6422d845a 0x11dc198822d0f86 0xe44416846d08e6) (w 0x4b42db86a4845b 0xab4500834d0526 0x4b60d883f307ea 0x2ac2398477043d)) (q (w 0x6c44f8821d025a 0x3040d385a7045a 0x1b0c2e48607003a 0x20b435d869110b2) (w 0xe02096c5690d72 0xbc4157421f80ae 0x3f42d8422d8356 0x115c04486790826)))))) (q (q (q (q (q (w 0x3f40524331874e 0x1b041748159060e 0x1ae4191819f0c1a 0xfcc14782ab15a6) (w 0x172443286bb10b2 0xcc2052c5690d86 0xfd453980a508da 0x20b435d885907e6)) (q (w 0xc8c36185c9033e 0x15a41478ad30d72 0xe5c2cd84be814b 0x11dc10a415983b2) (w 0x2ac147832308e6 0x16643174331834e 0xf1616282c303b2 0xe8c1e2840d06f9))) (q (q (w 0xcc41f8843508ae 0x194c35d88590c1a 0x19f406486b90d82 0x1b0c00e80a50156) (w 0x4b42b4828f15a6 0x7423680c1034e 0x280421a8456814b 0xfc41a5807a8663)) (q (w 0x6c414783230662 0x69c055867d0192 0x11a422589fa80f7 0x2ac2db807b08d6) (w 0x2940d888650172 0xa3c0cf832315a6 0x7406081a7025a 0x216436185c90d72)))) (q (q (q (w 0x167c2b486bb0d22 0xd7c02b837e80f7 0x4b60ec84be814b 0x104c3e2837703c5) (w 0xd1c2df80a3033f 0x18641c485f50bfe 0x1b0c303882d034e 0xfcc1fa83a714e6)) (q (w 0x78e2b486bb10b2 0x8400d842105bd 0x28c08285db0bba 0xf1c23c84130972) (w 0x15040d381e30786 0x1b0c3038895105a 0x15a435d885907ea 0x4162fa82168147))) (q (q (w 0x18641e183bf043d 0xc000821d020a 0xfd453983a70146 0x181c42c865307e6) (w 0x15a436186bb0d82 0x72001c82d034e 0x30400140a388da 0x206a001c07b003a)) (q (w 0x4164038569070a 0xe0828003151d 0x6a412382491265 0x143c3ac8a31136a) (w 0xd41c04105867e 0x78e1e183bf0826 0x15c09580390825 0x78c30c85f506be))))) (q (q (q (q (w 0x151416740018002 0x1624188810f14c6 0x1e0c42387370f0a 0x4143dc40398dfa) (w 0x41449f8328820b 0x219c3d141058722 0x18642ff8039020a 0x194c1d3800108f6)) (q (w 0x69c35c882d0646 0xfd453983f30882 0x1b0c30386bb10b2 0x292a01cc5690d82) (w 0x26c44118045808a 0x1f0c188810f02f2 0x1e5c38a87ad0e96 0x169c233847b0072))) (q (q (w 0x30400e807b0006 0x67a001c01d08ee 0xe604e85f50bfe 0x69c2ed813d0825) (w 0x430c8039003e 0xe60d3801f0682 0x31a082c54d094d 0x1e4c01c413d816e)) (q (w 0x26243de8038833f 0x87201cc0af033e 0x1ef409e829b0fe6 0x1e344c4804d0f32) (w 0x69c2d3803907e2 0x21643618607015e 0x194c35c882d0d76 0x11cc23d85690d82)))) (q (q (q (w 0xcb43cb403988ee 0x1e3201cc0af0072 0xe2026c7a1113a 0xc03d801d0182) (w 0x1ac2001c01d08da 0xb0c04880398b32 0x16fc07e82970826 0x41a384770712)) (q (w 0x18340d387930123 0x1ae441686c30c0e 0xe9c53986c10ca6 0x1aec42c83f307ea) (w 0x1394253419f8ad2 0x85e07e89c083c7 0x16fa01cc2970072 0x87e1368039068e))) (q (q (w 0x16fc010801b0401 0x76410f40219076 0x430c83890042 0x87e23b882d034e) (w 0xc8c3de828d0435 0x18340cf85a7043e 0x194c35c86c30c0e 0xe9c2208a730d82)) (q (w 0x1aec42c83f307ea 0x2420cfc3910ad2 0x29cc1d3819f1036 0x18340d383f307ea) (w 0x1aec42c86c30c0e 0x1b0432986b9105a 0x5c1c140918ad2 0x78e24981e2833f))))))) (q (q (q (q (q (q (w 0x86e3c78791108e 0x212a10fc391044d 0xe4428d42278722 0x9261c88672848f) (w 0x220214bc3911195 0xe444ba42df8722 0xcc61c88558865b 0x1d52005c3910015)) (q (w 0xe4438243858722 0x8f61c8823c878f 0x3a139c39104e5 0xe44008400f8722) (w 0x10861c88a388023 0x25520b2c39102c9 0xe444e1442d8722 0x115e1c88a60886f))) (q (q (w 0x18e2137c39104dd 0xe444d144598722 0x11ae4c487bc8723 0xe413683410c31) (w 0x69c10d846b03f2 0x2bc361860d0d72 0x24423b8473067e 0xe8c0cf426d8ad2)) (q (w 0x31c2eb88e3033f 0x2742c181a70f26 0x20b420989790206 0x2bc36086530d72) (w 0x11cc002807b0122 0xfc4220801d08ee 0xc2b486bb10b2 0x332063c1f70b06)))) (q (q (q (w 0x29409e85d7033e 0x1b04329819f834e 0x21641f8847708e6 0x169c23585690d76) (w 0x160c0018091015e 0x7dc002801d00f6 0x7f40fd823888f3 0x190430b82f50706)) (q (w 0xc041d583a90746 0x85c2eb83c503a6 0x11e405b809f1076 0x1afc35c81a708d6) (w 0x1b0432986c30c1a 0x1ec04880af0b4e 0xfc423b8473000a 0xc2b486bb10b2))) (q (q (w 0x74063840d0b06 0x165c10b409f83ee 0xfc404f8793033e 0x1aec42c86c30c1a) (w 0x2442b486c10ca6 0x160c002807b0006 0x7dc00e847708e6 0x31e2358214813f)) (q (w 0x7c04e85bf015e 0x104c081821b034e 0x20b404f833f04da 0xc04885690d72) (w 0x160c2d3800500f6 0x7dc00e847708e6 0x2bc2d380c6813f 0x2a7c010847708e6))))) (q (q (q (q (w 0x18340d386b9105a 0x1ec048809f03b2 0x1b0c3038005003a 0x7dc2c180030ad2) (w 0x31c3c98214818f 0x1ec30381a70042 0x7423b8473000a 0x76454f86c30c1a)) (q (w 0x15a435c882d013e 0x31e0fb85830006 0x33409e846b0f25 0x2a7c06383f10532) (w 0x11dc04f81d91076 0x7404885a7015e 0x183400281a700f6 0x1aec42c86c30c0e))) (q (q (w 0xc2b486b9105a 0x7423681f70b06 0xa54119409f83ee 0x28e0fb80a2818f) (w 0x2760d3809d0bb5 0x3360fb859f0005 0x19642df82e30071 0x11cc23b80010712)) (q (w 0x69c03d859f1036 0x27c0fb801d000a 0x20b436186070c1a 0x15a436086530d72) (w 0x61a0801f019a 0x1ec2eb80b7033d 0x1b043298005034e 0x1aec42c83f1086a)))) (q (q (q (w 0x7e0fb801d0ad2 0x8fc04282730661 0x5ac15c814f0056 0x114c3988797121a) (w 0x1f0c3a5801f073e 0x1ec002859f0e2a 0x28c057809f03ee 0x216400083f10882)) (q (w 0x7423b85690d76 0x7dc00e847b03ee 0x11544b3872c803f 0x1e4c191881b051a) (w 0x41f8801f0e22 0x15a435d86b910b2 0x27c0fb807b000a 0x4ec07587c48003))) (q (q (w 0x16c42f9812b009e 0x20b441d8299153e 0x1b0c35c860d0c0e 0xc38a81d90ad2) (w 0x1ec05780010b3e 0x27c0fb8005034e 0xb3c02281788003 0xa6c08783110596)) (q (w 0xae08f82ca803f 0x42cf80910005 0x7dc03d801d000a 0xe17e86148003) (w 0x1e32000c5a70001 0x201cc8031312 0x1aec42c83f1068a 0xc0c47a40458ad2)))))) (q (w 0x87414a82c7035a 0x2460818ad303ae 0x26c40bc84b104bd 0x1d2c087831105ba) (w 0x27e41c87150f5a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464580495180378578985),(1,122105418783589787358388268),(2,50779349004302458756079641),(4,8412530502476195242009),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,50779349004306307181355049),(15,67102504256082619969822873),(16,556753465871342752221904209435695251767302),(17,936845489248256133),(18,12147826821),(20,7969952822022145998981),(21,855784545655709831),(22,990900230454149253),(28,869276100265246772),(34,4464580490782332067881),(35,74357424264358147099312296),(36,117661570228375),(37,1107994922022486151),(38,81370303348788),(41,3523920656295416308767243135123811084408160279),(45,1531279404347858969),(53,972864940955279495),(57,1139547607808778304),(60,56494340006370119198547019447044317190),(61,50779349004302458756177961),(67,846853755896435892686703214612),(68,20605184107796781495978786224519790620),(72,282136135098676570642286207833822315569282835810689031),(73,810700715189280789),(74,53199119352651849338519687),(75,136905708200089),(77,923334691171475592),(78,16321605477540953281576964),(79,310374409171386922462694374730480088236056),(81,4464580493531111137321),(82,12101532534548031938567),(85,15089819494550180372486),(88,1603340298196131925),(89,307041168638452088749129302044),(96,6198651001501764984857),(99,1860040526267899959),(130,1130533264413204676),(131,212945636025492529259076435972),(150,108202919607636518030991401),(158,262471398990104467994314973190),(162,118757524668551),(164,16980222149),(168,75566055071195379098968221),(169,549711270947250233615007760526),(172,7261870192367526714683547325997097),(174,68916889100670195013951557),(175,9335174025162966974676),(178,4482952329251437458081546318782599),(182,11363433067126389547028),(183,232751467765222564116929134614),(185,8412706189046654935193),(186,1040457421293019305),(208,8707908163813708038348),(209,139104999874717),(210,229254751805490),(211,548888),(217,100617461932185),(220,3456759802112509794809503356636015011421011972),(221,125351036977206),(240,10847144907794660253702),(241,129757876101316),(249,4990062091780815668180820811907206),(252,262470492369558261266127536146),(267,1396163717401862163),(271,12483674284),(273,3800466176179530096665),(275,106115691282591),(276,14610375307411482837058),(277,4650135511410566546577432805108820656108371996),(278,11363433064927097757716),(282,37480722203628425615786021),(286,139102986313902),(291,9298230997419579277484),(292,1581215),(294,881489780646664006359073988676),(296,1396146124410445839),(297,10957829906074121445417),(299,128452426897000134244352014),(304,257506036793998641153001570312),(308,864790644190085174),(311,106115355779241),(316,127005338443912),(319,14647012062339038109700),(331,1581239),(350,945896811227990241421820411950),(356,257522661221262928768196198422),(357,104465886920854),(361,2892073),(363,1396149423549374502),(364,886458763716739078921877053478),(365,16913006713),(367,105015844151461),(368,1860038328989442073),(387,421967748591690496340153399992239440052228),(388,562164084189114598562163914559529102254086),(390,224307217989731),(396,968374537145360519),(400,84930876043463644256976904),(406,12953313425),(408,106114684649631),(410,16980418653),(411,108311694327940),(412,109411205955716),(413,116008275722372),(414,124804368744580),(425,116561924366468),(426,125358017388676),(432,995414828956164274),(435,12027736550504854511622),(437,74357129229057803783684231),(439,119989097627488584571437060),(440,609136020532996765652402487430),(441,126458200121478),(442,9335083949869669654692),(450,1139536063003795624),(451,12952797238),(452,15053020595190753755202),(454,112709740839044),(455,139102919524565),(456,9335183005420361162902),(457,113809252466820),(459,11437445230550093045801),(460,120406322233476),(461,10330559516384411435016),(462,1121518367436087446),(464,1139540463466348708),(466,136903493329049),(474,16711606441),(475,108313439240333),(478,257522057164172478927826354196),(480,13208337187768711651407),(482,8377645419075637552215239942283286),(483,12953510033),(487,9076770979996205965462),(507,16980590685),(511,130306356584580),(512,8154420255614295228580),(516,1130524467044843668),(523,12618009843414642122777),(525,999917878962077846),(526,9076798002144061571207),(528,139104999653550),(534,68916815471344631917691028),(539,12953534641),(540,10921341743541493465096),(543,2531609),(549,123314344747336099095494722),(555,12953534609),(556,1040433780048076967),(562,1139540462325563548),(564,119687567288493311217205314),(570,1540281106178498585),(577,1491011),(579,1581201),(584,1121527164670107874),(586,138551350796352),(594,1139547610292093109),(608,7969961830873688367239),(611,1071984270166769830),(612,9150661547879103561848),(613,1031423831812808851),(614,1950072384023330824),(616,12101519022650443505689),(631,16711999657),(640,1071983720276615337),(641,131407076245678),(642,12148162693),(643,117661570228361),(649,1044961022799421613),(657,1648378493358686254),(661,1121500773102297238),(664,130307765838014),(673,235303676428338),(681,1121517267924459668),(693,1121523864927109272),(728,1751936540138848260),(729,2029313002488157380616),(730,1769950938648330244),(731,1787965337157812228),(732,886454532439467932373360123940),(734,1823994134176776196),(735,1842008532686258180),(736,2150158270771006118234128973406212),(737,229254349103172),(738,3800452665381587591190),(739,3383607),(740,3547445),(741,1860016886029533206),(744,3468379716618840883220),(747,2515281263158786803703400460992540),(748,12619050184275554590728),(754,3514649),(755,3547417),(757,3416349),(759,3514655),(766,945894392933638166542572634174),(771,3547433),(772,3481897),(774,3547447),(776,1783483730447679532),(778,1819512527466643500),(779,1842030525603495980),(780,14942340130748496445506),(781,31133566403654604560826376),(782,32038895664264827462058000),(783,990910129817288852),(784,116561185243190),(785,108207347177530716070912096),(786,3800484190580992409622),(788,1391629878721413128),(792,11474343210751126437896),(802,100617462063273),(803,756685010740740136),(807,936844940431990924),(808,3481929),(809,3514697),(810,15385071003414905503812),(811,229256362475570),(813,1026900988382969956),(814,954843394345042004),(815,864771401797632064),(817,1535784104560877606),(818,3449173),(820,3514709),(822,881506399244266231986032812052),(827,1134987379439861884),(831,963850593599782998),(832,83572547723273),(833,684627416702812184),(835,80273342496864),(836,107598382910851808959569961),(837,126034354072493372836585513),(838,51177427936563469212387987541813526534),(840,3416421),(841,3481957),(844,16711868585),(846,3481959),(847,3800484190578979160089),(849,13208364209916567371863),(853,1117012568181407864),(855,8560329705973257527465),(856,227057339220018),(857,1544768760739938326),(858,125906229469332),(859,1396163716932083743),(866,13208364209916567396439),(867,1035926876180766772),(868,1026919679208005684),(869,3383679),(870,1135032458745421929),(878,711647912471830561),(883,129757943029936),(887,12101532540045589946385),(892,107598235332395620796637225),(897,139102516584605),(900,977398225181523992),(908,126455112474729),(913,130307430326404),(921,31133308234805966352465945),(926,711649014467035166),(928,117658348167263),(934,1032544755960121346228140548133),(935,11363649242107861958661),(936,3837337145231918268424),(937,10330568524683177787400),(939,16846364904),(940,16980345005),(941,616564265785070720821954609216),(942,16980336797),(943,121510263644316),(944,75264340174670879870623957),(945,59490174161313986950119928489811935273),(946,257522661737870855769774653481),(958,106115154378792),(973,1062977070777794597),(980,196269000269892),(984,1540282755445891091),(991,9076798001593969721415),(994,188023401275414),(995,27808430103891370167140360),(996,1040432131183288470),(997,3579051193653321211912),(1000,7969961814377993781383),(1001,136905708200149),(1004,1116972980930379896),(1006,16711868629),(1011,981901280825409620),(1023,119860593524832),(1028,9297978721614351212598),(1032,1139546510713069736),(1036,16712122537),(1040,188023401332823),(1041,1107989974220185750),(1042,28412966809682178847457288),(1043,31133566489222998084861974),(1045,11363577188362450542617),(1046,3383639),(1047,1544791852162007048),(1048,2547993),(1049,18740379584583234373206036),(1050,3136194219649335025689),(1051,1071984270166614182),(1052,1139536064815734952),(1053,1396163716931960851),(1054,154487692648470),(1055,3468379716618840883208),(1056,3468379716618840883217),(1057,9335115471769868869780),(1058,11437373172956055117855),(1059,1067452076055625780),(1060,139104798736604),(1062,13208364209916567396422),(1063,2810197),(1064,188571948974100),(1065,3468379745758919294996),(1066,2941271),(1067,2548021),(1068,3416405),(1069,1139538264443338948),(1070,227806659411204209047674978316),(1071,16577372308),(1072,1581225),(1073,1873515038850056200),(1074,1387138925356941332),(1075,16980418780),(1076,16980476083),(1078,16711876823),(1079,10330361346455935025169),(1080,16711876791),(1081,138555109081185),(1082,14295670931),(1083,12953567401),(1084,136904768684247),(1085,13134550210372348305444),(1086,972877035583185029),(1087,1139528917520195737),(1089,3416373),(1090,16980222109),(1091,3136252770294190981140),(1092,3136252766445698842644),(1093,3136252767545411797012),(1094,2924885),(1095,31435797993682745161973780),(1096,9297843613625530097688),(1097,16980344941),(1098,3383655),(1099,36573732709031619284246553),(1100,136903493345433),(1101,12885893216),(1102,12282405012),(1103,544992735825420310),(1104,1107991623487602863),(1105,12953444519),(1106,16711868569),(1107,2531625),(1108,188022998622278),(1109,711652310518341665),(1110,125906363785389),(1111,16712007911),(1112,1387141674270367780),(1113,100617461989524),(1114,227055661408326),(1115,138553900974177),(1116,1139531116677685405),(1117,1396149973036736550),(1118,6494042136800291520647),(1119,3514711),(1120,972895731307806868),(1121,89464348029142593159110694),(1122,3136252754899148898312),(1123,1396151622304178214),(1124,1531277205324603421),(1126,1026926273861558336),(1127,136904768676053),(1128,1400671166997774358),(1129,1544764912113598486),(1130,16912425056),(1131,1950076232515354632),(1132,186923755470933),(1133,810733700538114069),(1134,1535741218305245192),(1135,3579082729299831734292),(1136,130857723297873),(1138,1032535084037082625523725967380),(1139,10330361346455935041553),(1140,1026919676791791668),(1141,1026920776303419446),(1142,12282405028),(1143,11363577185613537116185),(1144,1396163716931960863),(1145,2924873),(1147,20871848040),(1149,105565196656692),(1150,1481701871268839432),(1151,3837305611787383767048),(1152,13134568226422474448964),(1153,9335097462319832473764),(1154,19647073881740212246355976),(1155,105564391350312),(1156,864776896871931929),(1157,1337586683192967176),(1159,1531277205324800068),(1160,102767992528886347565015060),(1161,5497512577319315906568),(1162,154487222747158),(1163,3210048751039303434262),(1164,12953510047),(1165,15975263202941212065817),(1166,37480722140567033904218156),(1167,1265540635704983572),(1168,116561118240852),(1169,8560320698775009263749),(1170,138552692973652),(1171,10330415389651463372805),(1172,10920927384338228887560),(1173,10920927384338228887577),(1174,963862685744357416),(1176,2941225),(1178,138550679904310),(1180,1121515609998917656),(1181,130857454641328),(1182,1026918033095172228),(1184,1026926829188194436),(1185,1540287703248265241),(1186,1531292598487195668),(1187,16712122597),(1188,139100369068205),(1190,12953567377),(1191,1581229),(1192,89464348029142593159110664),(1193,2040039),(1195,186923755413524),(1196,9150553435095270719608),(1197,1531323391054356548),(1198,1062975421308764229),(1199,12544812896396356616212),(1200,16711999704),(1201,9150409318807683252344),(1202,1544791851490902024),(1203,99517748977817),(1204,1909574075458969631),(1205,2924825),(1206,12581165904211053658180),(1207,107603732813436196976631876),(1208,118757524684933),(1209,136904701681880),(1211,71937838568131166416920721),(1213,1531362973674283076),(1214,1040435979809603759),(1217,1134986279256858705),(1218,16980590821),(1220,139101174407316),(1221,841874186793285181288087486549),(1222,968391031027835033),(1223,3468402264857574031380),(1224,15235195044),(1225,124806717800596),(1226,12101532530699741241361),(1227,1581119),(1228,1581105),(1229,1031423832416788613),(1230,1107986125795221654),(1234,1612345298226176038),(1235,139102986281125),(1236,792725353370058887),(1237,138550545686580),(1238,9076870068535266418886),(1239,1112507869511753861),(1241,9297978755151536250903),(1243,8486322015906839584791),(1244,1135032458745126981),(1246,16712007863),(1250,9076667379610442522774),(1251,229254349103124),(1252,154487558414356),(1253,16980345019),(1254,108202698242201285109932073),(1255,9335025395928627847325),(1256,9150589481488032718968),(1257,981897982156210240),(1258,3837386693624247648276),(1259,11437229051169969717255),(1260,106115154444447),(1261,3468379729263694389268),(1262,1261030437799796758),(1263,1396146124611641369),(1264,12953452607),(1265,7969961827575153287318),(1266,9150553421901131186296),(1267,125906632220841),(1268,37480722203628425615786028),(1269,105565330874422),(1273,11437229051170506792998),(1274,262470492037476332790507159556),(1275,12101532540046865457220),(1276,11363649242107862130708),(1279,1044931881915957381),(1281,1139531664151838868),(1282,22951944271),(1283,881489781753121847771413585988),(1284,12101532530699875459097),(1285,108314043252870),(1286,1261030437799796756),(1287,1139548161255579816),(1288,7121258456353350819880),(1290,76170185763930494244798588),(1291,257506036793989633953746812936),(1293,1603340298196131908),(1295,1040449725315408017),(1296,9076843046387410460847),(1297,981902380337037398),(1298,106115154444463),(1299,9335169515514481582200),(1300,16644571233),(1301,12953567407),(1302,89464348038150891455676424),(1303,8412688192243149996164),(1304,139105000005852),(1305,16980476091),(1306,1026921332502528168),(1309,972895729294188692),(1310,18740379517029239962648584),(1312,1139547611500052673),(1313,11363577191111095369757),(1314,11275280424),(1315,1540282755446136863),(1316,2150158272886700103058918511525892),(1318,227055460081686),(1319,11437373172956055117849),(1321,9076770979996407218326),(1323,1860043277731553318),(1324,16711999717),(1325,15827545123067422515222),(1326,272378244514564324466885181462),(1327,139104932896988),(1330,12654934865557425012774),(1331,180875837481028),(1332,3837377684775725465620),(1333,463926292660912148),(1334,32644834507279763442794516),(1335,136900472782888),(1338,3800484172986658979881),(1339,1540278906014588953),(1341,1396151622304153622),(1342,990910679573217413),(1343,7261914758208941015404388179845157),(1344,1121531561508503704),(1345,10330415389651731947542),(1346,16712122473),(1347,12544222866020157857817),(1348,70126147164355531113824388),(1349,16711983287),(1350,9335115478367811158228),(1352,116561924366485),(1353,15385134050507932082197),(1354,84122572750871),(1355,11363577188362316300317),(1356,8523368657784919343254),(1357,71335183677961894102401192),(1358,144295177574126863061208438789530416365572),(1360,16980345043),(1361,16577372324),(1362,227056064118871),(1363,31133566511758590756814889),(1364,4501446939737518915604),(1365,136905708183705),(1366,13245217146973293191193),(1367,8191327264457945718919),(1368,16712007895),(1369,1121518367436087431),(1370,1878068121399910453),(1371,1139538264443338916),(1372,229265019519026),(1373,1261025489527685137),(1374,10330307299411780313096),(1375,8560081976655523029127),(1376,1387141674270367764),(1377,206716307021865),(1378,16980418747),(1379,11363649245956354228265),(1380,1044962122512498852),(1381,16980476131),(1382,16711876777),(1383,2150098843603716468584700197396484),(1384,10330415389101976133654),(1385,1697904891965882375),(1387,170980367065110),(1388,3468379733113528819743),(1389,3800484194429417340950),(1391,4990047236500344315675665480597638),(1392,1040437628137422984),(1393,136904768659609),(1395,17613609726801645310645872814238875652),(1397,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652660,get4 s2652660 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652660 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c3c189190e6d 0x1aec42c895a813f 0x1e143cc829b0ad2 0x1423d8345013e) (w 0x7dc00e846700f6 0x11042cf8001092e 0x4f41fa409f808a 0xfd4048813c816f)) (q (w 0x5cc398845302ba 0x167c24b81a70e2a 0x181c30680450882 0x20b435d88590d86) (w 0x404f8ac30d72 0x7dc002801d08ee 0x110400084971072 0x1ec3c681f7008a))) (q (q (w 0x25da002c1f70146 0x760f882770a4e 0x2c2002c5a70009 0x142b486bb0d22) (w 0x30437d40018002 0xa3c56940058002 0xf0c1df837c808b 0xa1c4a7833080f7)) (q (w 0x27e42787c48123 0x28e113826f0649 0x30600580110c8d 0xcbc194830b04dd) (w 0x4ae247849c819b 0x434047815302f1 0x54e2748ac8811f 0x12ba049c0930e15)))) (q (q (q (w 0x104a0aec4f30a1e 0x123c24f417386be 0x1bd406486fc82f3 0x30c386419f91b6) (w 0x5ce081817283fb 0x87a0a9c1c102a5 0x21a10ac27104fa 0x3cc568421b81f2)) (q (w 0x8ce0e088ec843b 0x8e618b8315043d 0x227a04ec0cb0139 0x5340b4423f81f2) (w 0x354071868284bf 0x7e405b426d8dea 0x30205bc44906b2 0xc2c10f40c1801e))) (q (q (w 0x9c61938a2504df 0x782139c645050e 0x92e41d82170496 0x9f600080af1421) (w 0x16fc07e87c50495 0x7c2ff876902e6 0x11cc39a86190712 0x7e3b6846708f6)) (q (w 0x1c6c3c080d91311 0x3f40fc80b7088e 0x103c01d877d0ed2 0xe9c1a3801f113e) (w 0x281413e83f507e6 0x1ae43068859105a 0x1d9c2b486c30d76 0x43b680050ed6))))) (q (q (q (q (w 0x7e0a780a2800b 0xa14042403b82d2 0xec0b383250772 0x7e3a1801f044e) (w 0x6fc00f89890e61 0x1c5200fc2b9037a 0x2bc00f80bd1312 0x20b410d401f8f6e)) (q (w 0x1aec35c85e710b2 0x1201dc5690d86 0x7ac015408590c2 0x29c05481768057) (w 0x6f411c802b0cbe 0x227414d88ed0a0a 0x1c0439d803b0f32 0x1694002801f010a))) (q (q (w 0x1e342cf847b08ce 0x2bc134401f8b4a 0x29c1c8403b847e 0xa6c282858d0cbe) (w 0x11043ac82390056 0x87a051c89d131e 0x197c0f280a905ca 0x8e41c8802b0596)) (q (w 0xa6c4768505037a 0xae05180eb113a 0x19bc42c823312bd 0xac39d80f30822) (w 0x1e6401d859f0f86 0x140428701047e 0x3343c2402b803e 0xac37e823f0f06)))) (q (q (q (w 0x4ea00fc005003e 0x197a015c06f021a 0xae415981bf053e 0x11ec39d802b0077) (w 0x23340e0815c8147 0x160410f40a9867e 0x1eec28482790b16 0x7043dc86c50942)) (q (w 0x22f2086c1a9037a 0x154414e8421042a 0x2254349810d0562 0x2a41fa86610cce) (w 0x37432f806f0b26 0x1f0c05180af01a2 0x7c00280850b3e 0x1e1404887368147))) (q (q (w 0x28e002847b0146 0x25ea086c30f04dd 0x1cec523866f10b2 0x2274466802b0f32) (w 0x167c3e186b50076 0x1400f80a3010a 0x8542978a328057 0x7bc27684c70422)) (q (w 0x214c1ab835d0f76 0x197c3e1806f0152 0x2bc06880dd0b3e 0x7c00280850056) (w 0x16943c6401f8146 0xee43087848057 0x782002c005003e 0x5c1bf401f849e)))))) (q (q (q (q (q (w 0x2922042c34707ea 0x47c34340a3868e 0x216404240a98232 0x21636086530d76) (w 0x1208cc30d0349 0xa5c3db40058b4e 0x155427686ae829f 0x2bc09d415d8f92)) (q (w 0x5de027813a82cf 0xb6a0d2c965081d 0xd740d241e18b22 0x169c2d2814e834b) (w 0x7964308798829f 0x143c08241eb8b4e 0x7aa082ca3109e6 0xa5c3b5414f829e))) (q (q (w 0x40a787690b4e 0x28c2df8118829f 0xe2208cc347068a 0x2141be85bf0746) (w 0x11436086530146 0x11dc23982bb0906 0x165c161840d042e 0x15a4361860d051e)) (q (w 0xfc2042c005029e 0x165c10b80850146 0x120c022847308ee 0x183435d88590576) (w 0x53c00285690d86 0x22ec00f859c810b 0xc0c1808610803f 0x128429e81b5003e)))) (q (q (q (w 0x142428787b90936 0x6d62d382db03c2 0x175c2bd8997003d 0x59c02783830746) (w 0x16dc2da85f9036a 0x1a4400080cb07de 0x167c36086530d96 0xd74502844101d6)) (q (w 0x103c35d8859016e 0x3f402286b9105a 0xaec2418085113e 0x15a4361860d0b4a) (w 0xfd4385814f000a 0xa3c502835d0232 0x216415d8483008a 0x103c11f85a50d76))) (q (q (w 0x3f42b486b9105a 0x53c0028085113e 0xfc418483f2803f 0x20b4042840f003e) (w 0x120c35d86b910b2 0xaec1478569008a 0x1ef2002c005029e 0x143bd85a710c2)) (q (w 0x21544d240018002 0x2f438940058f8a 0x2f4385401f8e5e 0x141c10840458e4e) (w 0x6a4057888e810b 0x131205bc2b10566 0x23741fa414f8a4e 0x786027837e836b))))) (q (q (q (q (w 0x175a0f5ca6514ed 0x145435542118696 0x85e2c685910afe 0x21a04fc09f11b1) (w 0x18dc42c85e5117e 0x1b404a421b8c66 0x143c27984a8812b 0x8fe481821e8467)) (q (w 0x8fa125c3b306a5 0x84c12c89e71322 0xffc254423f841e 0x96606c82b8849f) (w 0x25ea134c5b708d1 0x2a72137c96f111a 0xdfc46c807b002e 0x20b43298669081e))) (q (q (w 0x3f4081868f0d2a 0xd744ea8625093e 0x127a00bc345091e 0x70411f407b8f52) (w 0x83e0e8820e847f 0x238213cc5a10f41 0xd74362837d0a3a 0xa16266867484fb)) (q (w 0xd1440c854b016d 0xa5627787a5091e 0x12ac254803107fd 0x151c2a582b50063) (w 0xd940ef82c88533 0x25613d80948593 0x163213dc35714ed 0x25943e242cb8eae)))) (q (q (q (w 0x83a16ec7910d8e 0x1894002820f8352 0xb964b683f085c7 0x194446c89f70895) (w 0x19bc33885bf10b2 0x5c41081a50032 0x129c0e1824a802f 0x297c4a385470466)) (q (w 0x13d424b8583108e 0xbd650383f08497 0x17f217ec6510701 0x19c445f869d0da2) (w 0xd8c23b851f081e 0xc961da87a08647 0x15ba198c0011001 0xa6627a81c10532))) (q (q (w 0xcc41da82950f46 0x9cc3e0429587da 0xed400087ab0b52 0x9cc2d481e484e7) (w 0x161c32a41e5852a 0x9f428482e484e7 0x198444a8345091e 0x9f646c86670ca2)) (q (w 0xcf214ac8610f81 0x8fc119807500de 0x8fe0e084cb09e6 0xc2172c5a90661) (w 0xa52198c6b51322 0x200a14ac00105ca 0x78417142e58b46 0x19441ae880d1372))))))) (q (q (q (q (q (q (w 0x19ba1a5c7c50ce2 0x123c05b427384e6 0x152c3fd87f9068a 0xa542778819047e) (w 0xfb421740b785ca 0x2dc56683638816 0x115439340b7852a 0xa644b387f904fa)) (q (w 0x13bc1f687fb1006 0xe4627b856f0a96 0x1c021cfc8610f75 0x9cc1a543a390c2) (w 0x9f41d180f914ee 0xd141cf835d091e 0x9f643087b884e7 0x13bc1f6829904e6))) (q (q (w 0xa5405b839109ee 0x2184039427383ca 0xa5405b82730723 0x3f4081801684e7) (w 0xd2c40689b9002f 0x120c1f681290532 0x205423681e50576 0x9cc2d084f709de)) (q (w 0x13dc2ba842f052a 0x79614a840b07da 0x9cc0f285a90721 0x13c17141e5852a) (w 0x23a43c7879105ba 0x1e5c2d1803a84e7 0x16a43c6403b83ca 0x23a4094801685bb)))) (q (q (q (w 0x102c1f6842f04e6 0x11b43c787910f0e 0x1e0c2778acd0f1a 0x43ca84f7076a) (w 0xec1f6824b03ca 0x5e00081e50f2a 0x162c1948519044d 0x19bc42c874c8077)) (q (w 0x123c1a287c50c4a 0xfd4153849e83cb 0x92e42c86910cae 0x20dc1e882150109) (w 0x7b43e4815d0542 0x5760db888a810b 0x27d2139c0af14d9 0x19a404342e386be))) (q (q (w 0x189c316882d0bca 0xd2e21f8130810f 0xce21d1c2ff149d 0x83c477404b8096) (w 0x86c04384e9058a 0x83e14780c31016 0x15ca1d3c60d149d 0x235c33543a989ea)) (q (w 0xee610d8a4e8757 0xefe2d185a10f6d 0x200a1e1c4f50add 0xefc3e183ef8b52) (w 0x278452743ff90c2 0x641bf44358436 0xb9c30686510372 0x221c335866705da))))) (q (q (q (q (w 0x66147888b07ea 0xfca173c44303f1 0x216452183f50422 0x22420942119106) (w 0x22fc52183f507e6 0x18cc31b888310b2 0x572044c28f0586 0x1acc208415d869a)) (q (w 0x77c1b28916869b 0x104e1478a7a86cb 0x1eaa001c2fb0005 0xbfc04442fb819a) (w 0x854373408988e6 0x856279850f158a 0x1554150814f043d 0x53e2b1823905aa))) (q (q (w 0xc7433a85c91055 0x30c4ed8411069a 0x2ca18ec0f9051e 0x145c13840b38462) (w 0x11043a84271850e 0x11ae07c8088888f 0x1fea0a5c14b02e1 0x22fc3e2817189de)) (q (w 0xed43d084130c6e 0xf74223825e88f3 0x1a1c37487270e86 0x13c03a806f00ee) (w 0x24c06480af02ce 0x3ac08180ab0712 0x11ec0d382a508f2 0xed43d0847308ee)))) (q (q (q (w 0xa5400b80c308da 0x19d4306841280ef 0x1dc05181730206 0x11cc23b81a70172) (w 0x30c23683b50f42 0x2b203bc295002e 0x53440c85490a96 0x1bc34387270e86)) (q (w 0x324057816700ea 0x2b6152809280eb 0xd34075810100ea 0x1e84147807705fe) (w 0x16a400b8295076a 0xdf41ee806880eb 0x19342e6838906fe 0x57410885b10b7e))) (q (q (w 0xa3c0d380a30032 0x40c07e840d0033 0x7dc23b84730112 0x1d41ff8583002e) (w 0x12d44634069834e 0x183436886570b3a 0x19d433788bf0af6 0xd74191840f0032)) (q (w 0xd3408180fd02e2 0xc9414782ff00d2 0x160c00b81f70252 0x6603a83ff052a) (w 0xa541da80690f41 0xfcc19a88ea80d3 0xa5203bc85907ea 0xed42414089864a)))))) (q (q (q (q (q (w 0x1a42358088829b 0x53403a8583002e 0xc32034c3ff052a 0x2aa41a383450b7e) (w 0x643854075910e 0x6418e83248033 0x16a414a801700d2 0x216434882f48033)) (q (w 0x1f140f2866f0aee 0xbd2034c48f068a 0x2164348824b0aee 0x19340f0813a8113) (w 0xd14034808901d6 0x21c20a6c35d091e 0xd14044415d885e 0x15144c24089891e))) (q (q (w 0x22413e83c302e7 0xd7400b88a90cde 0x1eda0f0c4ef073e 0x263a0f0c1e110c2) (w 0x16e20f2c0c307ee 0xab43138211912a 0x92e14781b104a6 0x104212fc1af060d)) (q (w 0x40c1b242f591a6 0xc760b98946860f 0x16541cb43258eee 0x22434e8325025a) (w 0x19d433786710c1a 0x103a096c35d1152 0x171c416889502b2 0xca412d823c82b3)))) (q (q (q (w 0xd962208325865e 0x2664101439f87e6 0xe7c0498167009e 0x3ac0ac86030cc2) (w 0x4b43ba81d9122e 0xa3c15281e106ba 0x6c41a28888825b 0x59e4a987fa82b3)) (q (w 0x22a21cfc9530e1d 0x189c2bd882d03f2 0x1d6155888700ea 0x22a41f982e707e9) (w 0x189c316882d0cd2 0x1834063825e85cf 0x103a063c66b0cc2 0x15f40fc8543117e))) (q (q (w 0xfcc1fa82f70886 0xc3431d80c71192 0x8c40d785bf0b62 0x40c03a82e7055a) (w 0xa3c0ac846d01fa 0xaac05982ac80eb 0xc0418186750b92 0x263c1a68411089e)) (q (w 0x1d6236828f00ea 0xc241c483db0705 0x194445485d90af6 0x1984333882d0d62) (w 0x148a059c0ab051e 0x15ec160859d03a6 0x46405186330d9e 0x31e356844b07e2))))) (q (q (q (q (w 0xd641ec882f081d 0x2cc19482f9018e 0x11b4147813b009e 0x2ac07580b9015e) (w 0x25cc38640b38206 0xc34059842f0e1e 0x40c055840b07da 0x176403c40b3834e)) (q (w 0x182c42c882d0ca6 0x99c10286050c06 0x2bc09d804f065e 0x1c3a03cc3450362) (w 0x2ca063c42f12c2 0x69c075810300f2 0x1e61f6840b018e 0x1d403c89970699))) (q (q (w 0x160c0b3846d14de 0x4b414781a703c2 0x75c1af891680f3 0x97c02982a88167) (w 0x181c2e483970602 0x8aa029c28f0c1a 0x16c4180866f0c76 0xa3c059834d0822)) (q (w 0x6c405c80cb0192 0xc0415e40b3868a 0x1a2411b82f70432 0x172436586930552) (w 0x1984333853d0776 0x236403d89d30cd6 0x160c220846308ba 0xd140d88721051e)))) (q (q (q (w 0x2214275875a80f7 0x1ec2c6854d0afe 0x2ac2d886ad0c76 0x1dac2c180b30206) (w 0x2e406587bb03c2 0x1ee23680c90e42 0x1ee203ac0750f6d 0x22bc27387b700f6)) (q (w 0x1dac2c187bb00ea 0x19d4410407583c2 0x76423682f500a6 0x32c2d8863b0192) (w 0xa3c3b58307034e 0x1d42c187b70172 0x14e0f08079034e 0x1ee41ae833511bd))) (q (q (w 0x1d402987b70496 0x69c0f080790ed6 0x1d61b1857080a7 0x275203cc6ff0abe) (w 0x157c3d2407b8362 0x1e92059c56f115e 0x14c14b80b309d6 0x31e1ef89948167)) (q (w 0x46641080890cdd 0x15142af89850f45 0x15bc27881ba825b 0x14c2368119025a) (w 0x25740d241198166 0x1464032847b1596 0x43437482df0e86 0xca41e3830b0622)))))))) (q (q (q (q (q (q (q (w 0x1dd40a6832f0ff2 0x1e405781190f42 0x1e605981e100a6 0x15bc03d84f10ff1) (w 0x4643d0855f0eea 0x14c0f080b300f2 0x22427887b880f3 0x1ee23688210cde)) (q (w 0x15bc03d84eb0f75 0x1e43cc855f0f6e 0x181c108405380a6 0x6c424e86970d1e) (w 0xd141374079891e 0x194434e876280f7 0x123c33786710d22 0x1e343c788e91152))) (q (q (w 0x1e42059c35d0ece 0x251c1c280b309d6 0x1d943c840b38ade 0x20443c788e90ece) (w 0x15142c68441130a 0x14c0f080b30ab6 0x46603987848167 0x263a029c0530166)) (q (w 0x11b407c89db0912 0x66447340b38186 0x3cc0c285d08377 0x7e60cc886e83af) (w 0x846375832d0e89 0x223a115c0f90b89 0xee2118c1590a82 0x56211bc0c301f2)))) (q (q (q (w 0x4ca0acc28f0186 0x19d447785e703f6 0xa3c208808705ea 0x1042125c0c301f2) (w 0xf142ef425f850a 0x6ac0fd86170266 0xc0418182c511de 0xa3c11b821b010e)) (q (w 0x8c2043c0c301f2 0x92a118c1b1068a 0x1dc3374087810e 0x1de1ae80c3081e) (w 0x1da125c2850f89 0x11cc0514077810e 0x3bc47f807708ee 0xd74033824b01ee))) (q (q (w 0x3cc23d825e80ef 0x1e0c0ec869e8147 0x4a403a40f78f22 0x1544450823c80eb) (w 0x1d4029423d865e 0x1da4118812c80eb 0x14c0f080c30166 0x1e0a059c0750abe)) (q (w 0x283c23687910456 0x7842af855b0a8a 0x4b6059807500a6 0x2bc0eb803b0e69) (w 0x4b43b382b31022 0x14c0f0846d0166 0x2ce03a854b0a8a 0xfca096c159010d))))) (q (q (q (q (w 0x127434a866907ee 0x6c4247858b0a12 0x30c09687a50f46 0x120c0618076825b) (w 0x4b424b80870f4a 0x1d42af855b0a8a 0x3e4034407780a6 0x21c01d8776810f)) (q (w 0x3e40f2847b0e6a 0x78403b87690ef2 0x157c2ad854500a6 0x3dc3c7403b80ea) (w 0x1de2af855b1022 0x21e23d83050699 0x7842a2898500ed 0x1dd401d807500a6))) (q (q (w 0x11a01dc1e10166 0x1a32023c2cd1146 0x86c1624077845a 0x19b2059c0f9051e) (w 0x30c05940f79126 0x1eec3cc81d90232 0x1dac03a855b0abe 0xee0f080530076)) (q (w 0x1a7435184eb101d 0x13ec23684110ce2 0x14e01d856f09fa 0x181c32b82a70409) (w 0x16743bd86d30d9e 0x99c17c804f040e 0x2bc19783290276 0x1d627e84fb09fe)))) (q (q (q (w 0x251c403834514d9 0x13f427c856f00ea 0x102c1f68a8108da 0x14c075803b0f7a) (w 0x1ec1a2827280a7 0x13f427c8947100e 0x1ff401d80530f26 0xafc2ce40538076)) (q (w 0x1a6c36784110976 0x2bc1f940758cde 0x110442c854b0566 0x1e9c55a87930b1a) (w 0x151427f84fd0abe 0x13ec27f846d00ea 0x1e9c2ad880f09fa 0x12941c240758abe))) (q (q (w 0x14c03a87fc8167 0x14e542803b8076 0x2164477849907e9 0x104433a866f0b92) (w 0x1de203ac0c301f2 0x4b62ad84e110c2 0x162c1938517044d 0xec269812c82b3)) (q (w 0x57c402412d80a6 0x156c2a384cf07da 0x133c0af877683af 0x7840af827c83c3) (w 0x133c1f681d709b6 0x4b402985470076 0x1ee4267815e825b 0x151c01d83ed09a6)))))) (q (q (q (q (q (w 0x14c096855b0f76 0x139444281a08077 0x21a029c4930a1e 0x5241a940878202) (w 0x143c2728a8c825b 0x9243a4415f8926 0x401d828f010e 0x75e14b87aa8343)) (q (w 0x68601d80010342 0xa540d083850f29 0x68624b803b0002 0x87a0f0c28f010d) (w 0xcbc12d8949158a 0xfb40af41e58652 0x440981a11016 0x138440541a18076))) (q (q (w 0xfb4430877f02be 0xec40981a10076 0x21840f28384840f 0x129c0e4812c8437) (w 0x202c249850f0952 0x1dfa125c4cf09c2 0x137c3fc426f90c2 0x57c3bb42738eea)) (q (w 0x4b4253427d8e32 0x124c119850f0386 0x1374430827c825b 0x6840e1c3ed09c6) (w 0x1a742dc41a1840e 0x81e0d886350c12 0x9243d581e10e91 0x1d92119c03b052e)))) (q (q (q (w 0x125c1a288390882 0x202a142c4db03ee 0x202a0f2c28503ca 0x1dfc00b84d3047e) (w 0x684119879503ca 0x79601d8713102e 0x6840f284d70001 0x1d2403080a28343)) (q (w 0x1eac1e383110de2 0x30c19482f9046e 0x79623688008147 0x1d412f804f041d) (w 0xa5406180f903ca 0x684051879480eb 0x2ae42c640a38076 0xbd4220866f0966))) (q (q (w 0x3e4147898f0822 0xec14a82fb0186 0x83e01d81e50342 0x8c2119c43f055d) (w 0x1d4409423789c2 0xbec0d0803b041e 0xec3ca80a30efe 0xdec1bc885280eb)) (q (w 0x28e07c800104be 0x30c05185970771 0x4b43c840a381f2 0x1e92107c4cf0d92) (w 0xfb406687a3025a 0x9f426b8001099e 0xfb400084dd09c6 0x135c13e820f0146))))) (q (q (q (q (w 0x1d400084e309ba 0x93203ac1a107da 0x216434888d90882 0x121440040a3868a) (w 0x19bc09a84d10822 0x2bc05185e10c9a 0x3e40338345036a 0x7c02988128147)) (q (w 0x4a41f6825f0b8a 0x202c0f280f900ce 0x68401d80750146 0x136c125881280a7) (w 0x33656284368147 0x23b40e2810d064e 0x28c02987ab070a 0xec03a83ed03ee))) (q (q (w 0x1d60e0833080a7 0x14e01d805304dd 0x14e02981c30001 0x14d42bf852513a5) (w 0x129c11d8149130a 0x143c24984a91536 0x137c26c87b90f76 0x1cea051c4cf03ee)) (q (w 0x52607580f3029e 0x135c3dc812d0f75 0x28c3b584cf09ba 0x14c3e0800107da) (w 0x145429d40a38076 0x1f0426e8000825b 0x1eea0a7c0530076 0x704254849309ae)))) (q (q (q (w 0x1ee428784e30ed6 0x1f0400084cf029e 0xee051803b00a6 0x149c10f40538b52) (w 0x145c2a685810922 0x53e28b821e8147 0x15342c08a210b22 0x16a43fc41a18b1a)) (q (w 0x70e1038396836b 0x135409541e585fe 0x83e0c687268257 0x8ee54d823b0951) (w 0x294207847b0139 0x1a4044864d0cde 0x26f427587fb06ba 0x138411883450186))) (q (q (w 0x59a034c7f90576 0xec3d082ff0386 0x14c3fc805300d2 0x2261ab882480d3) (w 0x1a602980690f19 0x143c4c2854d1519 0xc74034409d89e2 0x296029877480d3)) (q (w 0x14c400406980d2 0x1642034c0690463 0xb842ef423f8a32 0x80e02b82028497) (w 0x2472126c29b1335 0x138437c425f845e 0x28e27580a284df 0xb22047c00d011d))))))) (q (q (q (q (q (q (w 0x77416c427d8206 0x1e626a8078850b 0x29fa042c4ed0109 0x6c42dc429589a6) (w 0xabe26986c4854f 0x23a15ec345154d 0x19c3a9408f872a 0x19840fd8a56857f)) (q (w 0xb264ab8a6b11fe 0x255a16cc0d910bd 0x16a43fd42e78cc6 0x29ac0fd82e685ef) (w 0x6d41a282c883f7 0x26f426782f706ba 0x254c1f6809d0076 0x13840fd81a48593))) (q (q (w 0x1e8c47587a508da 0x2744a982c90f42 0x1ec0da41a587da 0x36416c856f099e) (w 0x1ee1f6809d0076 0xbdc0ec82e70369 0xec1f6809d12a6 0x53a052c0a5034a)) (q (w 0x53e2c685910b02 0x6d200cca1b0031 0x254c3c841a5813a 0x134c2d48170836b) (w 0x199c34980190076 0x6601d834512ae 0x6401d83ed0349 0x18241534019814a)))) (q (q (q (w 0x5cc2b840a5912a 0x6600c823082e7 0x7ee2a2855105a9 0x122164c5a91001) (w 0x14040ba808507a2 0x2160c681308093 0x1bd20bac5cb0bbd 0x245a16cc1950336)) (q (w 0x7ae07c81eb0a82 0x1fe43fd81d90009 0x3e41f6809d12c2 0x14c38587750f42) (w 0xfb4205842f10e2 0x2bc44e8068800b 0xc8c09e42e78032 0x1c9c26d82bd04fa))) (q (q (w 0x27403d87fb0ff2 0x4a40d383ed12a6 0x1e8401d82ff0ffa 0x1a417380530eea) (w 0x161188019000a 0x11ec0808ad711e1 0x1a631882c680a7 0xec00c85a90125)) (q (w 0x2bc269814c80f7 0xec1f681a50032 0x1403d84ef05ee 0x6601d82dd0076) (w 0x5c43fc84d3016d 0x641f682990b52 0x16118803b000a 0x6600285a70075))))) (q (q (q (q (w 0x87a01dc26d1139 0x740a7407b9396 0x1a4407b401d88c2 0xd2c15640939106) (w 0x174205bc29301de 0x220c47240ef81de 0x219c3b0842e81ef 0x30209ec9610a1e)) (q (w 0x1b92060c45b08be 0x1e64484873b003a 0x218a00ec199030a 0xf1c374414d8126) (w 0x11842c841718316 0xe3c1a784c8834b 0x10c4253823b0a6a 0x8c624984e50a1e))) (q (q (w 0x73a11dca2b029d 0x73e10589ff0482 0x9f622d845f0d55 0x2b7a051c0a30b19) (w 0x178a0f6c1ed0ac6 0xbc430a429385fa 0xd2443d429985d2 0x10420dbc1b70e9e)) (q (w 0x3e42ef882d08da 0x3c0088336857b 0x53a163c351069e 0xd0c17141f183e2) (w 0x54216ec3830702 0x546230857f07d2 0x28e23080a30349 0x8ea171c1971575)))) (q (q (q (w 0x104211dc14f0626 0x22ea07fc5b701fe 0x275a173c30303a6 0x6c424e41038206) (w 0xbde284850f0ff2 0xa6405a80c50b79 0xbf61478ac685f7 0x18cc0ab888313f1)) (q (w 0x404147884502de 0xc2e062874e8613 0xa3c0ec81750261 0x1824010430d81f2) (w 0x3143a783bd0c56 0x81c081883b0b6a 0xa3c0d884d5091e 0xf2c29b402183b2))) (q (q (w 0x4042e2877e818b 0x204c236874910c2 0x2a9432543238492 0x178444180768663) (w 0x63c05d8067026e 0xc8e19181d680ef 0xd241ac844505b9 0xf7c0638381091a)) (q (w 0x2b6216ec4e100ca 0x1d240eb8343860a 0x118411d434988da 0x3e415e81308697) (w 0x194434282dc857b 0x7e41a6c5e30bce 0x1eac188894d0de2 0x63c40580ef057a)))))) (q (q (q (q (q (w 0x102c38982310176 0x1cbc40b87d7054a 0x7ca118c77f0696 0x15341e583c9011e) (w 0x145c2c585370a8a 0xa5c19582270626 0xb4c246408f8a4a 0x13841ef8065040a)) (q (w 0x1bc440581930362 0x23c133828b019a 0x8c411d844104fa 0xd2c39780910efe) (w 0x169423683230692 0x296c31b408f9452 0xc320c9c101149e 0x21120f9c0bb031e))) (q (q (w 0x8c6182810111a2 0x6ea133c46d0685 0x6f415842bd81f2 0xb4e20084ac837b) (w 0x56411385510379 0x7320acc28710ee 0x1bc20dec949019a 0x3844c441cd80c6)) (q (w 0xc8e0ec8052861b 0xd0e17085df13b9 0x1c0c397817f08de 0xc3438981d701e6) (w 0x85a1a4c7490efe 0x21841a4421784fa 0x23c2d287951452 0x276428281bc8693)))) (q (q (q (w 0x6f60ac88ed0536 0x3e41f08681107d 0x253442086f086bf 0x63c29b8517044e) (w 0x1bc441e81ba86c7 0x14941af83630516 0x1eac07c822b1026 0xc34389818f037a)) (q (w 0x56410b846d0efe 0x1c0c39783491452 0x23e04785a50f2a 0x1cd40acc35d0461) (w 0x85e13387468377 0x162a0acc1590e89 0x2904555430d8a62 0xc140c943498856))) (q (q (w 0x6ec03c81588327 0x1d042c58509042e 0x5662ad85450816 0x1c7c095896b15a1) (w 0x16342c584610a12 0x1e943b480f30362 0x56439c86ff0f46 0x4ae2a2855f0ab6)) (q (w 0x1cd438d81930df5 0x64e13386f682b3 0xd0a10bc43f13f1 0xd7e07c8343830a) (w 0x2ec0c782170269 0xd7c38b821780ce 0x3e4147840b0e82 0xd7c133874486bf))))) (q (q (q (q (w 0x1de20acc1590326 0xc8c3a241938376 0x26dc1a141bb80f2 0x64c0dd87470e1e) (w 0x118405185910a12 0x102c3a082bb02b2 0x20b44a1877882b3 0x3cc56885df12a6)) (q (w 0x64e39a871b0df6 0xb3c0e880eb15b5 0xa5c37f41bb859a 0x874079883c84cf) (w 0x4dc45a85de843b 0x2ec0c7835d00ce 0x99c1118717059b 0x1caa0c9c1590326))) (q (q (w 0x8764a98747043a 0xe7a133c9531009 0x102c3a08193043a 0x87608680468327) (w 0x87437f43238ed2 0x1e9411187388687 0x15441918343043a 0x28c2c8858d0a2e)) (q (w 0x4ac0ac819308c2 0x276a095c349063a 0x1c6c37d80bb031e 0x16da0acc40b125a) (w 0xc04308861d00b2 0x20ec08182e7045e 0x81c03c88bb0402 0x7641298a7509aa)))) (q (q (q (w 0x6c415d8483051e 0x1c44386839f00b3 0x81c39441038636 0xa3c0ec81f3058a) (w 0x85c395419381f2 0x3e40c98953100a 0xd2c14781590206 0xd7414981368207)) (q (w 0x1de4267806307be 0xf1c4a9856f0dbe 0x1bec05d818f0abe 0xc320acc71b0ed2) (w 0xc442b781bb0aa2 0x1bfc236855f0327 0x7e437141bb8e1a 0x3dc11385e1129a))) (q (q (w 0x2ec2c585090a2e 0x13542a2855f0e3e 0x1c7c236819283e7 0x64e0ac81f3059a) (w 0xf7c0fc835d0525 0x15bc3758067099e 0x1e8c05d855f078e 0x5640dd81930e52)) (q (w 0x91430e41938206 0x5b410082dd0522 0x1824328868513f2 0x17842f185e71106) (w 0x19c09b8a1702db 0x120c3d3846d09c2 0x6c40c780bb016e 0x4dc236834c8377))))))))) (q (q (q (q (q (q (q (q (w 0x19c37687d5101e 0x2dc0dd83c712a6 0xe7c18d80bb031e 0x254c39541bb8362) (w 0x7cc0dd826683e7 0xd2c08181590326 0x40e18e83490256 0x2b6c08082490e6d)) (q (w 0x21c40da878303b2 0x11b43c7808f0856 0x63c12581348257 0x1e44051871d00ce) (w 0x2822051c0f90456 0x135437083df0662 0x254c0da83c70d8e 0x4ac37e80a30f06))) (q (q (w 0x40c3b3878f08da 0x1ee2051c08f063a 0x16a43dd41038b52 0xe5c18f8ac68257) (w 0x566147860d0b92 0x1e427c85a900b1 0x23c215887113d6 0x64c0b981028327)) (q (w 0x23c21589610256 0x1c020b9c0a3120e 0x7642d4846d0e66 0x241c04789530256) (w 0x1c020c9c1730146 0x6d62d4873b0446 0x24a20ddc1fb0b19 0x6da0f9c9a51262)))) (q (q (q (w 0x17842de88830d22 0x1dc07781370532 0x135439089090176 0x7540ed87af0f7a) (w 0x282203bc06703e6 0x105424586710ca2 0xc5c0dd80eb104a 0x74403b8461029e)) (q (w 0x1c041ae806703e6 0x13540da85a908da 0x129c2a6898480ef 0x143c278856d07f6) (w 0x241c03b810310ce 0x23c0c989eb0abe 0x4da03bc0a302e6 0xbbc05d80ef8466))) (q (q (w 0x285c05b816c836b 0x13840d880bb026e 0x22426340b780ce 0x7c411085270292) (w 0x2dc3908461029e 0x1ebc380801d00ce 0x40c2d4846d0f7a 0x1dc09584eb027a)) (q (w 0x102c0b9819313d6 0x23ec0518907011e 0x73c2c5401d8146 0x297c1fd84a680ef) (w 0x10ac56640898a1e 0x2de47e83808147 0x297433a8595074d 0x123c269835d082e))))) (q (q (q (q (w 0x16a438080f908da 0xed443089eb0206 0x40e047801d0146 0x4f639089091505) (w 0x28c4082857f058d 0x179c09e8461042a 0x3e41ae84170cea 0x27ac08185a90e02)) (q (w 0x7405183b510c2 0x254c0954103811e 0x23c00e88610206 0x7600e886111f6) (w 0x40e09a83211479 0x13c44a385470111 0x1ce03980b3070a 0x22600e808f0b52))) (q (q (w 0x152c059c3610595 0x7427b8acd1032 0x1ada00ec08f0112 0x22614782a910ae) (w 0x9243d086b70e85 0x56c184408f852e 0x22423d888313f2 0x1d0c17c8633051e)) (q (w 0x924194808f0f42 0x27e2044c1b1052e 0x224393408f82ae 0x1dd43fc832508c2) (w 0xcba044c01d0f1a 0xf4c29b4105819a 0x22608280888257 0x22400e889b1001)))) (q (q (q (w 0x4f60ec89a48113 0x1dd43118593112d 0x20e404441498f42 0x160c070803882af) (w 0x89c4a64039854a 0x5ec0c587430dd2 0x1e8407c89dd02b7 0x1c0c3938775146a)) (q (w 0x1c2c2b486c30bce 0x9cc2d387b70072 0x3cc098416d803a 0x22740b88743015e) (w 0x62c09a4171837a 0x14dc1f080670dd2 0x1e840a480f90a4a 0x5b4140851702e2))) (q (q (w 0x1b0c35c85e7112a 0x1ffc01c870b0ad2 0x1dd40ab845b08be 0x1fe413987030e4e) (w 0x200404485a70f6e 0x3841594039803a 0x1fec1ae80b68293 0x14dc07c84e507ae)) (q (w 0x289429487a10a6a 0xb4c0e2815b043e 0x1ffc0a4870b00ce 0x15342a8857f08be) (w 0x334562886709c6 0x143c3818727130a 0x20043ba80391136 0x226c4308089003a)))))) (q (q (q (q (q (w 0x1ffa01cc01d1002 0x8c2044c45b08be 0xdcc1ea40b788f6 0x20842c9884c8293) (w 0x4d20abc4d306ba 0xd740f5415b922a 0x29c074416d83b2 0x1e8402c816682e3)) (q (w 0x1dd41c2878d052e 0x16618d87f90ffa 0x1640b9c4f70595 0x4f202cc01d0072) (w 0x1e343fd81590d42 0xe421583a512c2 0x1fea0acc01d0eea 0x6c44a9806903b2))) (q (q (w 0x131a034c7750f1a 0x13ac293819384f6 0x7642ef87fb105a 0x634081813503a2) (w 0x1c0c3ac807b0e4e 0x1c2c07c806700d2 0xe43ba82ff02b2 0x1a600e87b70ff2)) (q (w 0xd7415785930829 0x18dc45f86350d3a 0xe43c68a4f02ce 0xbfc00e870b01f2) (w 0x1640b98068836f 0x22540ab40698072 0x164417b868f105a 0x6820abc01d091e)))) (q (q (q (w 0x1e340ab87fb09d6 0x1e841da87750abe 0x7401c87f900d2 0x3ac1ae815a82af) (w 0x13ac4ce818d0ff6 0x1d644de807b0e4e 0x1c2c03381570e06 0xed42af87751132)) (q (w 0x1edc01c80690f42 0x1fea02cc01d00b2 0x25843ba878d0042 0x1f3421580a3074a) (w 0xafa010c6d70daa 0xa3c0d880bb123e 0x1a63ba80730f1a 0x1dc14781d1122d))) (q (q (w 0x152c1ae80b30f1a 0x2b3440c87fb0a8a 0x1a427784f7050e 0x1fe4010870b01f2) (w 0x1edc2d783870f6e 0x7401c85670b06 0xe405181588043 0x13ac292819280d3)) (q (w 0x7642ef87fb105a 0x19c081813503a2 0x1a438580f90072 0x1a40db4073803a) (w 0x2b341fe885e8147 0x1dd427b80a30ade 0x1a4385818d00e6 0x118439380890072))))) (q (q (q (q (w 0x6c40da4069803a 0xa6c1b04073831a 0x19c039878d10e2 0xed444c87750e16) (w 0xe401080690f42 0x7423087270ff2 0x8601c831d00b2 0xe400e84d302cd)) (q (w 0xc743fc40218042 0x7601c801d0042 0x1a744b482490e7d 0x1dc43f2835d027a) (w 0x188400e80190fc6 0x1f842d287e912a6 0x1f844908019003a 0x2b6a010c019003a))) (q (q (w 0x1dc39f81d10202 0x151423683910122 0xa1c27788190fca 0xed43ce84f70636) (w 0x1f842d287e90042 0x248400e80190fc6 0x8600c801d0fc2 0x5b201cc9530fc9)) (q (w 0x274010405989b6 0x1f842d287e90043 0x82034c019003a 0x63c387401d803a) (w 0x9dc10f40218e56 0x1de199840e80e7 0x28e20880fb01fd 0xdba059c2990555)))) (q (q (q (w 0xeb425340fb81fa 0x269c03d40ff8762 0x7241a884ac80f7 0x6540ce86da8203) (w 0x6c42708a688207 0x56629289ac82af 0x1fac0adc5a10fc1 0x5ce0e98ae682db)) (q (w 0xaca0c6c47b148d 0x21c3ca828d1316 0x2164002881f03c2 0x1eac3a4818d0cde) (w 0x24a41228204800b 0x24020c6c1b100ce 0xf4429b4193868a 0x288c00c87e68343))) (q (q (w 0x6de0348872836b 0x6ee0e489931245 0x1faa0dec5a70cbd 0x4a449c85a100d2) (w 0x10da0e7c8710fc2 0x102c0ae41d58542 0x20b43e2415d839e 0x2ec04285df03b7)) (q (w 0x7ae2788a88810b 0x7c61e0835b06f9 0x1f6205cc0b915d5 0x29431541f98b4a) (w 0xc4416a40a58c4e 0x101a0fdc5650246 0x19c1cd4205884a 0xca416f832e842b))))))) (q (q (q (q (q (q (w 0x876034881e842f 0x245a0acc36902b1 0x4d2111c1d906ba 0x15602a81df02ea) (w 0xf9c019802f0409 0xf441e9841a805f 0x5d60338a2c826b 0xa3c0ec82070589)) (q (w 0x816143820a83bf 0x29614780a5158d 0x4b2115c0690f2d 0x1a643c5412d87c6) (w 0x19c1d542318456 0x23a2119c2310ece 0x1e5c1198a87013a 0x4a40cf83ed031e))) (q (q (w 0x1c074419f8e3a 0x67c3e9878881d3 0x67e115878b0aba 0x15740cf80970df9) (w 0x69204bc22b0f16 0x100c0cfca7d0e46 0x8ce21283e708c2 0x692122c09d0f2d)) (q (w 0x118420188cf0946 0x1e5c122842507ce 0x25e04b822b0f16 0x162c2c08437065d) (w 0x193434881930a12 0x1e1424386e1018e 0x1d9c4a9879109b6 0x1e2447487970462)))) (q (q (q (w 0x1e3c115878b084a 0x12f204bc5a9012e 0x69624784db155a 0x1e2c2ae80970ae1) (w 0x140a04bc78d0456 0x25a115c53304ea 0xc9a04bc78d0b42 0x13c42b641d583aa)) (q (w 0x8ae115853a8463 0x78a0acc56102b1 0x108a122c2c70a22 0x1062091c1230aca) (w 0x92e2b083e7084e 0x157421283e70831 0x9de1a0890e84cf 0xd9a0acc4e502b1))) (q (q (w 0xde1be8383006e 0xb4213dc36d1531 0xa462b282a3023a 0x2acc1ce80a70671) (w 0xac3ca40a784ce 0x34074402b812e 0x29f40538552812f 0x2322053c3e7084a)) (q (w 0x1c2420240e990b2 0xa4e16487c084cf 0x1dca150c8ad0219 0xdd2154c7710032) (w 0x61c3a142ab838a 0x643fa41878dd2 0x37c1c942af8fd2 0x2ec55e42bf81a6))))) (q (q (q (q (w 0x6ee07381ba859b 0x1f4216ac55f1389 0x136c0ba42dd8226 0xbde1a285c282eb) (w 0x15203bc0770145 0x135c40a405581ea 0x1c5406187968147 0x279c22c820485ff)) (q (w 0x81624985130382 0x93a184c0f90869 0x54e24981530382 0x6449a840b0091) (w 0xbfc18487148093 0x167c16d8287157e 0x1c0a981ef0032 0x1241f68001099e))) (q (q (w 0x641f681531356 0x1260038001099e 0x167c0a9c4e30f01 0x12600080190092) (w 0x124127c59f0d99 0x2024c0010032 0x1d2a127c019049e 0x8143cb81e10122)) (q (w 0x54c0f687ad05b6 0x12412784930b3e 0x426780190816 0x1242cf80a28093) (w 0x1ed4000c0010032 0x7fa024c7c10f66 0x143c1d0409193e6 0x54e42887c48147)))) (q (q (q (w 0x9820f0c4e112a1 0x246a0f6c061032e 0x16c0ab866b0a82 0xbd202dc0c30362) (w 0x664379415788da 0x816000881e83ff 0x207a127c5a51005 0x156c54242618b4a)) (q (w 0x8143c084d5102a 0xbd626d881485b7 0x81416d8a591019 0x1bca16dc78105ea) (w 0x177c3a582bd065a 0x7640ab8802857b 0xe5c18081b882af 0x6c40d5828f1036))) (q (q (w 0x20820dcc7db035e 0x216445f827708d2 0x3ec0dc86330c6e 0x1f6c40d815701fa) (w 0x6bc401828f060e 0x55a07dc7970f02 0x1c54057804f152a 0x182447782ad0402)) (q (w 0xb6c31986351106 0x1e5c147878103b2 0xbb4001415781f6 0xe40d82490f86) (w 0x18ac30481770401 0x32c2de80031162 0x2a92001c7db015e 0x189c1a3834104d2)))))) (q (q (q (q (q (w 0x1c540018889055a 0xb1407580f91366 0x1f6c40d8157072e 0x1e040ec82bb05b6) (w 0x200c3cb828f060e 0x3f4111400381f6 0x1e5c14787810006 0x20544a982048007)) (q (w 0x1f0a001c0030197 0x16a40298a4d057a 0x3e40ec880308da 0x2442029c0cb0f02) (w 0x260a07dc0af01b2 0x4ec0278381065a 0x198407d83ef0f86 0x26cc1ae8aa50c96))) (q (q (w 0xaec16d880301d6 0xc02987150196 0xc2e287808007 0xe401846d0196) (w 0x1f0c00182970f59 0x21843e1400387de 0xe40180030b52 0x14e45882fb10c9)) (q (w 0x32e40183a504c1 0x1fdc12788a5103d 0x32e06587eb0006 0x3ee34a866912ad) (w 0x242039c28300e5 0x2460e9860d0c0e 0xaa0abc4090345 0x16943f641778436)))) (q (q (q (w 0x6e643a8a148347 0x1faa0e9c8f70585 0x45413d4205889e 0x642d080028437) (w 0x1fdc00187ea849f 0xb5c030861c84c3 0x80427c822f05ce 0x29d41298207014a)) (q (w 0x7640d884d500f2 0x8be2ae823080c3 0x95a118c5a10fd9 0x94429081dd050a) (w 0x75402342518606 0x3de05d80f6808f 0x139428780cd0a75 0x95e065871483ab))) (q (q (w 0x9a622684510e49 0x68a13bc5a511a9 0x1a43f6427b80d2 0x73e0e787068507) (w 0x1eca142c0190fd9 0x25f215ec7b900b6 0x16c39442d7861e 0xbb602d880c85b7)) (q (w 0xaa17ac62913f1 0x1a440140098012 0xc1e03482e485f7 0x1c0216dc2db0de9) (w 0x5743ef42bd857a 0x14941b484c682bb 0xa7c06b82b68613 0xa3c0d883bc81af))))) (q (q (q (q (w 0xf9c2128402856f 0xa1614287e0861b 0xc3e06382f70c99 0xf3a188c11113c5) (w 0x116c2c7431781d6 0xd143b8431f8afe 0x1edc18387ec8643 0xc8e0c28834860f)) (q (w 0x174493843f0e9d 0x18dc2f28132864b 0xbd603382f48663 0x852192c0bf0649) (w 0x85607889df1062 0x5ec098843f1581 0xcce1df87c282f7 0xd0600c89450005))) (q (q (w 0x1cd419182970ed1 0x1f743b943438492 0x299a1a4c78100d2 0x1b7c41c86ef0882) (w 0x1bec1a184870056 0x1dc41548321114a 0x1de424b84d30692 0xaa63c0877512a6)) (q (w 0x14d41e680c10139 0x297c28780cd0a76 0x1e04154877709e2 0x4fa060c7750b42) (w 0x2fc099413f8222 0x30c1f940bf80ba 0x396072802a8267 0x78e28782c703c5)))) (q (q (q (w 0x29143bf80c1120d 0x36401540c18eea 0xaa6295802a81b3 0x1d214fc29f0055) (w 0xac4015407589d2 0xad615a802a8563 0xaa163c8230055 0x38401542b38566)) (q (w 0xae615c802a81c3 0xaa071c0e30055 0x34401540d581aa 0x37606e802a81a3) (w 0xaa073c0e70055 0xa6c01541bf837e 0xa7614e802a8537 0xaa0e0c1c10055))) (q (q (w 0x72401541c5838a 0x72e15281ca8393 0xaa190c89d0055 0x22cc015434391da) (w 0x96012802a8693 0xaa1a6c98d0055 0x2644015435f92c6 0xd8e4e7802a86c3)) (q (w 0xaa1b3c9890055 0x22b4015436d9406 0xdce505802a86df 0xaa1bac87d0055) (w 0x2a8c01543798e06 0x936126802a86f7 0xaa0d9c1b30055 0x964015426d84da)))))))) (q (q (q (q (q (q (q (w 0xb4e169802a84b3 0xaa01dc03b0055 0x6ec01541018202 0x7ae15281ea8377) (w 0xaa0b8c2a502e1 0xa9417f42a18542 0x25e152809685ff 0xaa152c2ab0055)) (q (w 0x95c01540cb8196 0x35e06b802a84af 0xaa0dcc1b90055 0xe43f4402b80ea) (w 0x1600287f48073 0xb3203ac28f152d 0xb9c56742ab80c6 0xb12166c28f058a))) (q (q (w 0xc0416642c58662 0x6ae0d781ab1176 0x1fc2166c31d0fdd 0x16f2180c0390032) (w 0x1aaa101c1730406 0x273218ec43b075e 0x183444a82c10a82 0xad2198c6c30d72)) (q (w 0x28c1d985511522 0xa1c0c867130a 0x76419840038032 0xcc62d487ec8033) (w 0xb321c2c8610f6a 0x1fc40bb8397040e 0x1fd41c2877312a6 0x85e14e8216859b)))) (q (q (q (w 0xca43cf82f90599 0x1fb42d087f7052e 0x68c166c3310f6a 0xe1614f82b28347) (w 0xe2638f82f30f59 0x9ec1c8c0690599 0xe6e4398800872b 0x6dc3fa439d84ee)) (q (w 0x7fe0ff8714873f 0xa1d2c28304ed 0x7141d043a78b46 0x33419582270a32) (w 0xe860d588ee8657 0x201a1d5c2150e89 0x7241a940b18162 0x1852195c3810656))) (q (q (w 0x80e15d84830406 0xaba1a9c8610181 0x2f407d427b84f6 0x2341f08022817b) (w 0x3c418288328047 0x134c0c940fb830a 0xec6404879c8327 0x81613482050e61)) (q (w 0xece033890b02e9 0xdfa1dac5670599 0xdcc1a6403d807a 0x3840a2434d81c2) (w 0x5160d1834d084e 0x74a1a6c0dd0571 0xacc400828d04e6 0xc141a681bf114a))))) (q (q (q (q (w 0x1e84075813f0e86 0x4fe06e8141022e 0xae20a0c2130181 0x9406e813f0392) (w 0x9dc06e8366804b 0x68c01284291002 0x4fe2cf80ca804b 0x9434380d10709)) (q (w 0x135c00c8568804b 0x30401587f88033 0x135c27184dd0ff6 0x6fe43b80c08057) (w 0x6a41fa83770401 0x181c15982b1015e 0x15a435d88590d86 0x1b0c30682c1051a))) (q (q (w 0x3040ec80190ad2 0x229440082f910c2 0x72602784388033 0x36412c813b0352) (w 0x72409d41d3822a 0x1ec06541c9822a 0x2bc1f989450882 0x1aec42c81a90392)) (q (w 0x1b0c30381d30e4e 0x1ee45288010ad2 0xc61b084e50061 0x2bc01889570ff1) (w 0x1aec42c807b0572 0xac00c87fb0ad2 0x1f8419488a51002 0x1bc0f78ae08063)))) (q (q (q (w 0x643fd80310182 0x2294400802b0652 0x70406040198fc2 0x6412d832e8057) (w 0x25041a140198652 0x1e8414d82a10632 0x9419480070032 0xad2003c1a3028a)) (q (w 0x5dc0654019853e 0x1e00380258b42 0xc608581150fb1 0x1ee2708345061d) (w 0xaca085c3a90181 0x120a2c2b9042e 0x32a000c40b0002 0xa5c00040058b42))) (q (q (w 0x943f040018492 0x237a012c14501c2 0x1d0a0d1c00304d2 0x208423d81c18492) (w 0x1c9c1a08661105a 0x38406c80af0346 0x1c1ae8025028a 0x1be03780c0804b)) (q (w 0x4fa000c001000d 0x401c800700d2 0x6012814501c2 0x1206cc2490e8d) (w 0x159c20580e10602 0x943fd8007028a 0x302000c00112a6 0xe1a002c28f0446)))))) (q (q (q (q (q (w 0x93c0e040078b42 0x4003828f010e 0x1a3c44a82a6800f 0xb32012c26f04a6) (w 0x159c0038087914a 0x159c0018086800f 0x9244d94007800e 0x22643d68acd000a)) (q (w 0x413088150856 0x159c45282cd12a6 0x159c4528390800b 0x1c0ad8005800a) (w 0x24430e8202800f 0x17c03282eb0c0e 0x7cc05286a101fa 0x134c147813d104e))) (q (q (w 0x1e428581b103b2 0x1962d0800480bf 0x144a985a10ff5 0x36c4d78a2e810f) (w 0x13c455585490856 0x1fe206dc00715c6 0x19400087a1014a 0x10ac56680c110e2)) (q (w 0x21c0038ae309e2 0x1ca4396805e80cb 0x13c403282f30712 0x1f7457180c1059a) (w 0xc6c4388acd01b6 0x142c185670002 0x1604380070856 0x3a003c1150285)))) (q (q (q (w 0x1ffa02fc45f08b6 0x90a032c47f08fa 0xb5c02340878502 0x1d640a78271021a) (w 0x1d0c0c1870a808f 0x65400940a59156 0x83c38540138d0e 0x168c06540db85b2)) (q (w 0x6240d9872681fb 0x18943a2410d82fa 0x9343a381cf0352 0x1cf44a9842b0692) (w 0x4a409c810d0e92 0x424089810f01d6 0x1cf208ac1170662 0x61a09cc6870312))) (q (q (w 0xa0c09f413d8dba 0xdd408a81170312 0x44c0848139027a 0x16a43a14109821e) (w 0x1c9a084c10f0212 0x96408186e90322 0x37409d8071004e 0xa1407e40278212)) (q (w 0x10a42d3880080e3 0x344009806b00e2 0x644374832101c2 0x9c3a181b30e4e) (w 0x1ba2009c10d0b52 0x1c2a013c6d90336 0x26a2035c197033a 0x204343834305be))))) (q (q (q (q (w 0x8e418a80e301aa 0x157c154832105a2 0xd0a038c29b1002 0x20404a89a9127a) (w 0x8e4071826d06de 0x157c154832105a2 0xa6c038819b0e26 0x9c05285a702aa)) (q (w 0xea038c01300d6 0x38c159403b82aa 0x47c01d819b0152 0x4c14d80a500e2) (w 0x1c60d48a6a8077 0x4e009803b01b5 0x1a1a01dc4f310b5 0x140c29940818b4a))) (q (q (w 0x2a6034867e812b 0x4dc2f084e10125 0x34623081568127 0x20435587dd0151) (w 0x19dc1c683990726 0xee01d81ea8153 0x16c06ec8190181 0xec32d88a50d06)) (q (w 0xcf404086ab0aba 0x2a40da865d066e 0xe4c1c686770732 0xc00486868077) (w 0x30445286830cba 0x2a40da855d1032 0xec1c9838d0732 0x1a41da40818cee)))) (q (q (q (w 0x3862d281b680d3 0x9a07ec3cb0639 0xe2c122402780d6 0x40e270818c80d7) (w 0x27c0c985851525 0xa540608017091e 0x2c4338869d0ca2 0x1a440bc8153092e)) (q (w 0xc26987c50cde 0x13dc0604017868a 0x2c614380c0813f 0x302084c4f30181) (w 0xa24060410d89da 0x1b603680c0821f 0x302089c1e70181 0x82c060411583d2))) (q (q (w 0x4e610480c0823f 0x7d2060c20d0181 0x7dc0e5413b83ee 0x1a1c04081f8827b) (w 0x289419581268103 0x10cc10f8545083e 0x40668ac5130a 0xe640da833b0672)) (q (w 0xa941c680a90726 0xcdc28784a709e2 0x6f401d8677067a 0x143c25384f10fb2) (w 0x20433b833d066e 0x47a01dc6870b42 0x74429a82470482 0x27c2ba40818a3a))))))) (q (q (q (q (w 0x49e2ae80dc8153 0x4fe31686691191 0x4dc01a81071056 0x28406189c70bc2) (w 0x6c00a885c806b 0x17b433288c8802b 0x4dc00a803502c2 0x5606189c70bc2)) (q (w 0x774060810d1025 0xb9c45d80b103a2 0x6a4099866b0c1a 0xc0c0618137009e) (w 0xbbc3e085bd0532 0x18b433481328037 0xd400d82ac806b 0x2164099401b8186))) (q (q (w 0x18c37640358c66 0x254c3dd8747065a 0xd445d81dd0036 0xc0c2d2828f05de) (w 0x4dc17482f10c22 0x3a42f0401b8186 0x3b407a827f0036 0x56078818f002a)) (q (w 0x254c38780050f75 0xd618d8a288037 0x181402b803d0401 0x33c01d403d8c9a) (w 0x45c51d897105ba 0x1e0378006809f 0x18202bc0d30075 0xdc4529406f83ca)))) (q (q (q (w 0x3061a888c08143 0x1074557805f1091 0xf4c062405f87ce 0x33402f8481018b) (w 0x130401d405f8a1e 0xbc1a4404b8096 0x1f743f0402f81ce 0x2861f380a0819f)) (q (w 0xfe01f804314a5 0xa44167825d0275 0xc1a021c2a3023a 0xe92074c40b000a) (w 0x3a607488010816 0x1ffc2bf852d0b15 0x143c0ac80ff0a6a 0x124c13b828303aa))) (w 0x137405887fb0ff2 0x1edc26784e309ae 0xf18b4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953264180),(1,8322211925),(2,16711688345),(3,972895727280775208),(4,8412152194057900466201),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,100609676443681),(10,1182071540368354799847419423767130289849163780),(11,463926292795531286),(12,90169886793780),(13,136896043286552),(14,16980582487),(15,9150287705672744869909),(16,8486204919017993150497),(17,932341890560434309),(18,3800484189479467655209),(19,83572547919905),(20,7969952822022145998981),(21,125905154768936),(22,990900230454149253),(23,9187446939737511731252),(24,9150553418602596302968),(26,16643792961),(27,812187197062890234389511913540),(28,116556286443604),(29,9798992004),(30,15348159481073740578823),(31,9076770979996406718599),(33,74357424376948135702872105),(34,702645111196655637),(35,76473634956183631318933682),(36,1117010369560707136),(37,609131789255725604258800877700),(38,81370303348788),(39,972895729294221465),(41,6247244621162348395399592877989894),(42,3800277004653611393031),(43,959350843269759108),(44,463918594066292761),(45,454910295165706265),(47,42041480578304347768854296562576334983),(48,31133566385640206856691737),(50,1004420928095117408),(52,16980582614),(53,1040457422635442381),(54,79723788034088),(55,3800484172986658922521),(56,743150570143653908),(57,12483698833),(58,11363577188362450542621),(59,14648255077280829923332),(60,3984960646211910934569),(61,3726679202636423831569),(64,76170886951889318751567911),(66,31133049881308641494245398),(67,1062955626542694540),(68,1139532216055480416),(71,762601591827481013987880181787),(72,130870057143776410199203876),(73,5131994353868490669385988649943048),(74,8707908164362255843502),(75,702645114753835061),(77,923334691171475592),(78,139104932896980),(79,16712015912),(80,74357424381469331945603206),(81,139103590449316),(82,86871619674145),(83,1121518367771648213),(84,16711876648),(85,15089819494550180372486),(86,684599925623136277),(88,12953460776),(89,1000348642941646050462498267156),(91,391851654179627039),(92,14647097636781151133702),(94,1607840598012960793),(95,1261037034399776773),(96,8449581681490282053765),(98,129757339050160),(99,12101532540045590077457),(101,138548733771828),(102,139103590424753),(103,136903626850388),(104,1139527816867717268),(106,86321663205428),(107,117108995416116),(108,126456790040606),(109,85772108046369),(110,16712122408),(112,16643792983),(113,86321663090740),(114,117108525670452),(115,117107988668468),(116,10268442711),(119,18135842811238431282331656),(120,8121032800),(123,1032474637598514404287347662873),(125,3578916077418297106452),(126,1117015317967151224),(127,1044961022799651021),(128,8707894651364685422644),(129,10920927384338631565337),(130,16980418753),(132,15638241320),(133,1121531562515169320),(134,15638257704),(135,11879456808),(137,96218475716648),(138,127005338427432),(140,1139547607807819828),(143,1044931881714614312),(145,8191322758108935544991),(147,16711868456),(149,1062972121566273712),(150,1139538262832316561),(154,1076479072627450006),(156,792724804889280552),(158,774709854475821097),(159,1391665616876118045),(160,1044931881580167208),(164,589328980125787105439928926342),(165,389329884951174371177438964367626783047694),(166,42041297754332823351920070234126581768),(167,16980345006),(168,9335052420825128099997),(172,127008962699471),(174,1121513969188003924),(175,139103724937428),(178,4482952329251437458081546318782599),(179,16710942816),(182,16913170516),(183,232751467765222564116929134614),(184,5756068781163868618805),(185,2150098843603716459575852614696964),(186,10920936392636995239961),(187,16980123700),(188,13134550211474074664996),(189,148569429399759833485304578068),(201,1603340847884836949),(207,626466576767660740025712681117),(208,1062963875161890992),(210,31133566412668950641164313),(211,548888),(213,6287809440369651736244738735775769),(220,9298118361792853803060),(221,1044961021926613044),(223,12953567272),(224,12952797214),(225,3800484176835083935785),(226,125905692565556),(230,1116971880478351369),(235,136352394838070),(237,227056064061462),(239,3800484172986658922518),(240,10920927384338698674184),(241,9335092958719668560078),(242,3800484178484351377449),(246,257511174986999934456344789009),(248,108210962388052657274740804),(253,7932969247040450379935),(254,8412399899736201928725),(255,9297843639466133823521),(258,1135023664799686749),(259,11474338740137988890665),(264,1026926824623685648),(266,3136194219649939005465),(269,8523368657784918974599),(270,136347764326487),(271,12483674284),(275,106115691282591),(276,14610375307411482837058),(277,8707908164362255843521),(278,11363433064927097757716),(279,136904567357655),(280,14362320982),(281,9335174022963004088477),(282,37480722203628425615786021),(283,454910295165706260),(285,139102986444959),(286,9335183040058198859959),(287,139103590645933),(292,1581215),(293,8523395679382884892825),(296,1052357243690878499665100554287),(299,138546787024920),(303,4575283464424686755886),(304,138552828133500),(307,66498779337617298539855896),(315,2064505),(316,12214837302),(317,139104865665236),(318,9335169515514951745656),(321,16980295776),(329,16644571256),(331,1581239),(333,12282388532),(334,12550823988),(336,1031430430359216180),(341,1261037034668236817),(343,1139547059529613432),(344,11946721332),(345,11946590260),(346,97867541938228),(347,257522057164172480027539349524),(348,11007066164),(350,68916594002295811442384937),(351,959380530352267398),(354,16624574865259053319356424),(355,1107989974219931700),(356,16643981377),(357,139104932921564),(361,584376917884796161216939851828),(362,9187347844052699832470),(365,68914527786778736499957788),(366,972895729294188679),(368,1860038328989442073),(369,1261043631469543441),(370,16912220225),(371,1396146124611772457),(374,76170738909512336157253657),(378,30527332525343723378384916),(379,229254953140309),(381,8322285655),(382,11363649245956488470569),(383,9297843628468399939605),(388,1044962121573064870),(389,11363649242107862032389),(390,1121517267924459716),(392,7969961827575153287321),(395,9076770979996205965335),(399,139104060399829),(400,12282134580),(401,3579051186508106293273),(402,3726481021159518445573),(406,12953313425),(409,16913006656),(410,16980418653),(417,12282265652),(421,1139527816666407069),(425,1581096),(426,125358017388676),(431,9150409302313867870260),(433,9335025395928627650612),(434,16980123741),(437,74357129229057803783684231),(438,1139531663010857012),(444,139102516387892),(445,16577232948),(448,1139536614034538548),(451,12952797238),(455,139102919524565),(458,2072790),(459,11437445230550093045801),(461,16913465464),(462,2064632),(463,136353804124257),(464,51513832081292395226898473336812388377),(465,11437373174605322559513),(467,5839167553),(469,564548414173739834156765224985),(472,9298113876332685008950),(473,31131869181592187378540564),(474,16711860310),(475,108313439240333),(479,1572989),(483,12953510033),(487,9076770979996205965462),(503,16912449601),(525,999917878962077846),(528,139104999653550),(534,68916815471344631917691028),(539,12953534641),(549,123314344747336099095494722),(555,12953534609),(562,1139540462325563548),(570,1540281106178498585),(577,1491011),(579,1581201),(586,138551350796352),(641,131407076245678),(657,1648378493358686254),(681,1121517267924459668),(693,1121523864927109272),(729,2029313002488157380616),(734,1823994134176776196),(736,2150158270771006118234128973406212),(737,229254349103172),(739,3383607),(740,3547445),(754,3514649),(755,3547417),(757,3416349),(759,3514655),(771,3547433),(772,3481897),(774,3547447),(781,31133566403654604560826376),(782,32038895664264827462058000),(783,990910129817288852),(784,116561185243190),(807,936844940431990924),(808,3481929),(809,3514697),(832,83572547723273),(835,80273342496864),(836,107598382910851808959569961),(837,126034354072493372836585513),(840,3416421),(853,1117012568181407864),(883,129757943029936),(900,977398225181523992),(940,16980345005),(942,16980336797),(943,121510263644316),(973,1062977070777794597),(984,1540282755445891091),(991,9076798001593969721415),(995,27808430103891370167140360),(997,3579051193653321211912),(1006,16711868629),(1049,18740379584583234373206036),(1057,9335115471769868869780),(1068,3416405),(1075,16980418780),(1076,16980476083),(1078,16711876823),(1080,16711876791),(1081,138555109081185),(1084,136904768684247),(1087,1139528917520195737),(1089,3416373),(1090,16980222109),(1096,9297843613625530097688),(1097,16980344941),(1098,3383655),(1101,12885893216),(1106,16711868569),(1107,2531625),(1115,138553900974177),(1116,1139531116677685405),(1119,3514711),(1120,972895731307806868),(1121,89464348029142593159110694),(1122,3136252754899148898312),(1127,136904768676053),(1143,11363577185613537116185),(1145,2924873),(1154,19647073881740212246355976),(1161,5497512577319315906568),(1170,138552692973652),(1173,10920927384338228887577),(1180,1121515609998917656),(1181,130857454641328),(1185,1540287703248265241),(1187,16712122597),(1190,12953567377),(1193,2040039),(1196,9150553435095270719608),(1218,16980590821),(1246,16712007863),(1252,154487558414356),(1256,9150589481488032718968),(1260,106115154444447),(1263,1396146124611641369),(1266,9150553421901131186296),(1268,37480722203628425615786028),(1276,11363649242107862130708),(1286,1261030437799796756),(1295,1040449725315408017),(1298,106115154444463),(1299,9335169515514481582200),(1300,16644571233),(1303,8412688192243149996164),(1304,139105000005852),(1326,272378244514564324466885181462),(1342,990910679573217413),(1349,16711983287),(1360,16980345043),(1365,136905708183705),(1368,16712007895),(1371,1139538264443338916),(1378,16980418747),(1389,3800484194429417340950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652660 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6fa07ac3c90341 0x145c3fc822713f2 0x277c3a1828f0a1e 0x1b0c2e480c30c1a) (w 0x1fe2083c1770ad2 0xfe419f80a3068a 0x6a408385910882 0x21642e480c311de)) (q (w 0x5dc2b486c30d76 0x1ba401186868147 0x108c15581210236 0x1604032843701ea) (w 0x162c22f80890a8a 0xd2c39383e70b22 0x253415586e88047 0x1c9c0118517044e))) (q (q (w 0x1d0c05187e10696 0x1b0c30685e713be 0xa0c07881770ad2 0x22609584228047) (w 0xbda011c023070d 0xa0c43f87e10882 0x14241a284a08147 0xd4c0d880a30b22)) (q (w 0x1a44141887f0fc2 0x15a408287f90d76 0x8c385800101e2 0x804028861c8147) (w 0x14c05a81731186 0x27e404882f105d2 0xc2c30382fd0362 0x1c9c1a9828f0b92)))) (q (q (q (w 0x1b0c08287f90146 0x1f3414b87a10ad2 0x418d80f10ffa 0x226c13b80230e16) (w 0x5e40f882348047 0x4e2028c48f0326 0x108408983fd007e 0x154414e803b0b1a)) (q (w 0xdec15c82b101ce 0x22201fc0b101ae 0x1694011405381ea 0x3c008803a8047) (w 0xcc09e400b8016 0x1eb417f83b2801f 0x4640a87eb0e2a 0xce3f582ed0e29))) (q (q (w 0x22640a80590f59 0x24638781df0e19 0x2a051c0e90fd9 0x28c385408d811a) (w 0x2d614e82b08147 0x2a073c12106d5 0x23404c40e988b6 0xf84005408d8136)) (q (w 0x236087809b011a 0x26636c805b0dd5 0x153429480ff0015 0xea04dc53b0a6a) (w 0x3c61f380d30436 0x28207fc09f10f1 0x1aaa04bc171012e 0x202c035c15900d6))))) (q (q (q (q (w 0x3c25340a189c2 0x3e518854d156e 0x10942a98a7d012d 0x25e2ae895307ce) (w 0x3a083c4f1119d 0x8ba007c4f10a1e 0x10940cf41138852 0x88400783e7061a)) (q (w 0x1f8208bc7e1029e 0x45e08b809f119e 0x42e212855d0215 0xb942d48441022d) (w 0x16c3fc41178b52 0x37408ec00f0237 0x4860a782210aba 0x1e8400781e50ff1))) (q (q (w 0x1c2c214887101fe 0x8844a987fb0242 0x16a408b8441029e 0x14443278094822f) (w 0x10a041c3e30106 0x362ae8953001a 0x10e2d4811705c9 0x1fe204ac0970fc1)) (q (w 0x45e08e805b047e 0x1c2c22a81211005 0x110404a84410e4e 0x2aaa04ac0430b52) (w 0x1fe208ec7e10aba 0x10a443c84f1046e 0x10a439380ff0192 0x16a40218095023a)))) (q (q (q (w 0x1e8a021c5a91002 0x1f0a04ac70d0756 0x1c2a07fc7b7089a 0x46e019844d0236) (w 0x88406e800f0579 0x4762ae8441029e 0xe43f181c30f39 0x1a2447983828243)) (q (w 0x26404a83df068a 0x11c34082f90242 0x14e42678457064e 0x154423f83cb07a6) (w 0x1d742c685090016 0x10942ae8591110a 0x3c0a78275044a 0x113c16d40478eb2))) (q (q (w 0x136c0c7814c8243 0x1f8c39280bb00ce 0x11c09089390072 0x1d642058425001e) (w 0x45c3f040478882 0x47406e80470e16 0x10942ae80430882 0x3fc3d9404790da)) (q (w 0x45e212892481ff 0x7fc1d6879b0021 0x2c28880830456 0xc8c3a5847d08fe) (w 0xcc2788a8b0762 0x81408b844d0e2a 0x5d2008c42512a6 0x12bc0d488ef114e)))))) (q (q (q (q (q (w 0x11fc288822b075a 0x1e8410a874300ca 0x16c3fc84f11516 0x4438587fb0fc2) (w 0x109402380ff12a6 0x157406e804310da 0x28c4287809a8023 0x1f8c03086208067)) (q (w 0x163201cc9390072 0x9437f4047847a 0x8ec04a805b0e1e 0x1d640078953008e) (w 0x374007803901ba 0x10c205811d0eb2 0x110400880a70aba 0x251c08d400f90da))) (q (q (w 0x29c00780dd02da 0x3e2ae84410022 0x1c1a008c89300f1 0x19c04940399122) (w 0x20e07a8422808f 0x3c02183650f81 0x25607d87488127 0x28c4084857f0065)) (q (w 0x21ca019c14f0162 0x3e00788010126 0x15a049c3530f81 0x1c241338a7d000e) (w 0x4a420587e907ce 0x135415b87aa80af 0xcfc40982dd091e 0x2bc06980f10076)))) (q (q (q (w 0x1c241338a7d0806 0x110420587e907ce 0x1efa04dc00f0252 0xdf41f580a7887a) (w 0x112c1dd83d90d56 0xf416180ab01d6 0x1a440b4860d0ca6 0x128405786970d2a)) (q (w 0x11042708345046e 0x6c440b8129034e 0xa3c007844f0e5e 0xc1403c88130ac2) (w 0xa5c28487490f56 0x1cbc44285910476 0xcd4405809b089e 0x1f04220881f06a6))) (q (q (w 0x20042d088010086 0x1bc2007c00f114a 0x12341ef8043929a 0x20cc2f385970d0a) (w 0x1e605d818f0262 0x42428786e704f9 0x2ca019c0b10066 0x220c2e3889504a2)) (q (w 0xa3c2f085df0bc6 0x26c15580428137 0x3c03c80ed0b7a 0x15405d87d7102e) (w 0x108a021c28f031e 0x162c4e880f50a8a 0x145c075845f04fa 0xc4c1138833029e))))) (q (q (q (q (w 0x10a02ac3e705f2 0x202c147832509a6 0x3ec3a480550066 0x2c4397818f0176) (w 0xd1c02e87ca8087 0x20cc17c807880bb 0x3c205805d002a 0x2ec0c787d7102e)) (q (w 0x1cbc02180158fd2 0x200440981d710e6 0x22c1f240438e26 0xc2449d853904ca) (w 0x17608681150a4e 0x108c0e880eb0589 0x7344e883690612 0x53c4a6845f04fa))) (q (q (w 0x15841f3805500ba 0x27643d5828f021a 0x20040c780150162 0x2c44ec87ab0176) (w 0x5602187130e5e 0x1d2414b80fb0f55 0x1cbc05d8801002a 0x5640088730e26)) (q (w 0x5ac1aa807d076d 0x118401980d10eb2 0x221405780c30fd2 0x10c12480948087) (w 0x75c3898801002a 0x564008a290736 0x219c30f802d06a9 0xeca016c88508c2)))) (q (q (q (w 0x48c3d581d90356 0x1ac4e880f51026 0x219c22d845f04fa 0x1f5c40b850f019a) (w 0x19c09b85df0b8e 0x7ec3d5404387ce 0x24ac146828f03a2 0x1824021880b05ea)) (q (w 0x10e03381370bc6 0x58c0d781470b81 0x8b42f580ef02c2 0x2ec09b85e11106) (w 0x71c03f808680ab 0x14c2948959043e 0x14dc4338ac504fa 0xa2c2b283e70a1e))) (q (q (w 0x40c12f81e080a7 0x14c40584e101ee 0xf7c378805505d2 0x1eac1eb83db07b2) (w 0x1d2423880fb091a 0x1f5c40b800f0086 0x1a142f186090bc2 0x63c03381370bce)) (q (w 0x1fa2021c5830176 0x2164007804307e6 0x63c03381370bc2 0x1cbc3e088730176) (w 0xd43898801002a 0x61402340439002 0x219c3a480af1016 0x1c4c124802d08c2))))))) (q (q (q (q (q (q (w 0x1f0402180151002 0x1062016c80110e6 0x15142a780f5018a 0x3344338985144e) (w 0x202c43980478a1e 0x1fa4219805b00a7 0x200402187c1005a 0x200401a8713002a)) (q (w 0xb64e48a0c802b 0x10e2168a7d01e1 0x28ba02ac0df0181 0xcc13e82bf0052) (w 0xf9c3e0800700ae 0x5409487e90e12 0xd3c40540078816 0xa622f80110806))) (q (q (w 0x4d420d80fd0a6d 0xafc01880f51086 0x17c02a80cd0a1e 0xc141cb82071016) (w 0xa435582490e92 0x1eac3e0838f000e 0x1fa438483e71026 0x21cc20580150252)) (q (w 0x4fc03a40079002 0x140c13183268053 0x11943af83af0a6e 0xc6066850f10ce) (w 0xa401882f3103d 0xfb404980251016 0x20043e0872f000e 0x10a003c8130f56)))) (q (q (q (w 0x4a438483e704fa 0x23c34540298816 0x5bc16186331106 0x1d2419f817f060a) (w 0xc4407588c108ce 0xda41e782bf0496 0x86c050880b0052 0xf9c384838f00d6)) (q (w 0x54094840b0fd2 0xa62b0828f0e5e 0x3240af82371015 0x21cc397802907da) (w 0x20043d580070126 0x20042d487c1052e 0x15142a78082800f 0x143c4c289d10d56))) (q (q (w 0xa644288b9019a 0x16844058105103d 0x109c3f481d7004a 0x24c00a87c11026) (w 0xce43f88728063 0xcc3f4802500a5 0x54018804f0f56 0x24c3e08813000e)) (q (w 0x24a018c801006a 0x1bc2019c801006a 0x1aac4058a1f00f6 0x3c44288b90052) (w 0x540888031000e 0x1c00a887f0fd2 0xa4c019880110e6 0xf6c114859c8053))))) (q (q (q (q (w 0xde35480370a46 0xdf40b48aa1014d 0xeec1ec8a270d56 0xb0c32480eb006e) (w 0x2bc05c80ab05ce 0xf4319864d0d9e 0x13841a282f7046e 0xa3c18284710362)) (q (w 0x1fa40af87ab1016 0x102c43f8297110a 0x12c440b87d7001e 0x5400380310ac2) (w 0xa43a487c110e6 0x1e16488010066 0x172430681d90741 0xa63ee8006802b))) (q (q (w 0x5600a866b07e5 0xaec24188070fc6 0xce2ae89468063 0xbd201bc127000d) (w 0x86010872b0176 0x20140108233116d 0xa3c27889530036 0x2c18b82c48043)) (q (w 0xe3c394845f0176 0x20340338233012e 0xdc147855d0e1a 0xf6003842507ce) (w 0x117c04883170015 0x18438a8011071e 0xf9c2ae8953007a 0xdc0ec8007084a)))) (q (q (q (w 0x1c27880210b42 0x16c3f24011806e 0x6e4a9801b100a 0x1c343f180c30061) (w 0x1bc01287068043 0x4400dc01b0042 0x1c2788037001e 0x6140cc82108023)) (q (w 0x1c343f181fd005a 0x8402d86208043 0x1ec1e38098804b 0x8401287070dfe) (w 0x13c400880290043 0x460038037001e 0x5615d84830029 0x6e46780330035))) (q (q (w 0x233c00d89470041 0xdc2ae800f0022 0x1843fc4011800e 0x21c43fd87a10e16) (w 0x1f8200dc953084a 0x6c010c7f900b6 0x5200dc70b09e2 0x1ff43f087a1015a)) (q (w 0x844a98a8b0ff6 0x4400d870b119e 0x3e01b8007001e 0xa415e809d0929) (w 0x1edc003800f006e 0x82007c5a9001e 0x3c01481270066 0x3c3854011800e)))))) (q (q (q (q (q (w 0x1e00388a50022 0x8743fa400f873e 0xbcc05d817a8023 0x86412a814a802b) (w 0x1dc2f486a90a46 0x2fc23a87b10b3a 0x177c2f788bf0da6 0xd6417086370c1a)) (q (w 0x2dc00a830513be 0x5623d857901e6 0x1a2007c00f1001 0xed200dc00f000e) (w 0x1f0a010c00f000e 0x1f0a002c715000a 0x5743ce402580d2 0x1c03487ac8053))) (q (q (w 0xd4c012402d801e 0x362012c007001e 0x840078953002a 0x2dc2d081c0802b) (w 0x9e4010801506ba 0xefc007809f137a 0xf840a44015804a 0x2c045806d0a52)) (q (w 0x4b40a8814f011a 0x119c4018461021e 0x168c39387430dd2 0x2144a182e3082a) (w 0x3e404f800706ba 0x16a44a987fb0bca 0x841d18637117e 0x16a43f0800f002a)))) (q (q (q (w 0xb60168025802a 0x1e8401685ad0029 0x6c1724025804a 0x27c4de8024805b) (w 0xe9c00a4025801e 0x22200ac0250042 0x3c4a9800700d2 0x962d08021002a)) (q (w 0x1e82018c167001d 0x54010803100b2 0x125400ac297004a 0x543db401b8036) (w 0x16a401640158036 0x1a40024015802a 0x1c00a800f0b42 0x1c00a80a30b52))) (q (q (w 0x1e23f80e6800b 0x78a002c0230009 0x117c074400f82b2 0x44528a28802b) (w 0x8c4528801000a 0x6c1ca80ca8037 0x6401d4021800a 0x47c0a080410372)) (q (w 0xac08480b10376 0xc7c0074019800a 0x1401f400f8a1e 0x8c3ee881e804b) (w 0xc60858a28805b 0xc4002802b0049 0x8c0858801005a 0xc60118292804b))))) (q (q (q (q (w 0x27943a44037820e 0x76407e85b30846 0x289429487ab0a6e 0x40416981c5043e) (w 0x15142a680f5031e 0x21a440980150e5e 0x219c1bc8ac50b16 0xf9c287800f019a)) (q (w 0x1c4c002880100ce 0xb401b80250042 0x42007c7dd0046 0x1f0a008c00f0046) (w 0x22200ac3ef0032 0x1c5400a89531516 0x3c00883b50042 0x440078068802b))) (q (q (w 0x462d1800f802a 0x35a00ac5a1001d 0x16844004019800a 0xea010c023001e) (w 0x50408f81bb0082 0xac00c81090162 0x41c0104019800a 0x1eda007c00f0462)) (q (w 0x1643fd40198032 0x844a980190146 0x4400780150816 0x3c00a87a0801f) (w 0x3c5458020801f 0x1c4c00087c0801f 0x4600280350046 0x3c1578433008d)))) (q (q (q (w 0x4a401a87c110e6 0x204a00ac0230022 0x57c0d4802b0766 0x21cc002800f0702) (w 0x54397801f031e 0x3c3f480110252 0x1faa008c0230f56 0x2d200ac00f013a)) (q (w 0x2ac41da4019800a 0x4427880150006 0x15742b540118b42 0xc1da40158ade) (w 0x7e00282b48007 0xae2010c0050565 0x140724025800a 0xb6002829a8057))) (q (q (w 0xd7a01ac0050641 0x141b14037800a 0xfe00282c6807b 0xdb2020c0050685) (w 0x1408c4043800a 0x136002804c808f 0x22027c0050541 0x1412b4009800a)) (q (w 0x156002817680a7 0x38a02bc00501a9 0x14000405b800a 0x4e00280128003) (w 0x2002002c005005d 0x4405180230226 0x2412017c0110e16 0x1760948743014a)))))))) (q (q (q (q (q (w 0x8c40084f10029 0xbc0948011001e 0x5602d803a8023 0xb22017c0af0041) (w 0x982019c0330046 0x168c019800f04f6 0xda019c0111516 0x13c2b2803f024a)) (q (w 0x4401187c10fea 0xa5c02440378066 0x4400780370816 0x3e0088a8b0066) (w 0x82008c5a100a5 0x15c00a402b8056 0x19442698050802b 0x1541ce4033912a))) (q (q (w 0xed409380318062 0x1f7401840378062 0xb4002804a8077 0xcca002c4250aba) (w 0xfe01885a9008e 0x64c22088930071 0x31c32686910b86 0x121c26a83450db2)) (q (w 0x254c383870d0e1e 0x3c004800f0002 0xdc018803b007e 0x109401e82e48013) (w 0xe6018800907ce 0x2a8402180070029 0x108c2ab801e800f 0x7b446280eb015e)))) (q (q (q (w 0x1c2c374802704d6 0x1cc0b28014803f 0x640038025003e 0x6940d4806506ae) (w 0x19c1a2861b00ba 0x200c3ae88850016 0x13542ae81d90b46 0x1f8401889530ff6)) (q (w 0x6c38587f90072 0x1e00780370012 0x19c1a289130069 0x1c2c00387a10026) (w 0x1fe401c87e10036 0x3c00487b7006e 0x114c1ad89e8800f 0x6940c981ad0892))) (q (q (w 0xd1405e861b0f8e 0x1c9c3e687f9008a 0x3c385806703b2 0x254c3fd85a3019e) (w 0x6c00380db0062 0x2e01b80090f6e 0x178c22484530065 0x168c09b87c70bbe)) (q (w 0x1141a280bd00ce 0x1e8400680050fc2 0x6c38580db0016 0xdc3db80070e4e) (w 0x243fd87cd0ff2 0x16007803112a6 0x1c2003c1d90b65 0x1e840268041015e))))) (q (q (q (q (w 0x1d0c3748181000e 0x1fec3fc8249090e 0x1c2c01b806712a6 0x143ee87e10002) (w 0xed400780090062 0x1607080018062 0x82003c01d0021 0x2972004c2cb07fa)) (q (w 0x2c404f800b8102 0xd7424784d315b6 0x1a440688150112 0x3e415d89530816) (w 0x4003846d001e 0x2b6a006c03f000a 0xd7424784d30016 0x1684006400b801e))) (q (q (w 0x157c00487ac801b 0x374054809f0a96 0x1a414b80888013 0x1c00489530816) (w 0x1420580030052 0x16840068001007e 0xc17d80008007 0x4ba003c3bf000b)) (q (w 0x18c0ed85df005e 0x1d0c19686e90316 0x2c015847b0e4e 0x374058809f0a96) (w 0x102c05180f900b2 0x1fec00080050b06 0xc400187f912a6 0x1d0a002c00f000e)))) (q (q (w 0x28c07580f305aa 0xe1a004c02d0816 0x160018007000a 0x20044a980170ff5) (w 0x102c05180f90046 0xc00287e10ff2 0x5a005c00f0002 0x254c3fd80070012)) (q (w 0x2c3d080231002 0x143f087f90002 0xf0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h36 h41 h44 h58 h59 h63 h64 h80 h81 h92 h94 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4138 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1013 u28 28),Z2161,Z3506⟩,⟨Z287,(R u120 Z1223 120),(R (R Z2432 u112 112) u127 127),Z3760⟩,⟨Z531,(R u63 Z1566 63),(R u101 (R u85 Z2736 85) 101),Z3925⟩,⟨Z782,(R (R u36 Z1843 36) u44 44),(R u121 Z3138 121),Z4032⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1060 85),Z2221,Z3547⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),(R Z2567 u58 58),Z3792⟩,⟨Z556,(R u64 Z1615 64),(R u63 Z2824 63),Z3946⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),(R u64 (R u63 Z3267 63) 64),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),Z2329,Z3604⟩,⟨Z474,(R (R Z1363 u28 28) u59 59),Z2630,Z3863⟩,⟨(R Z615 u92 92),(R u36 Z1723 36),(R u57 Z2927 57),Z3971⟩,⟨Z924,(R u37 Z1961 37),Z3328,Z4076⟩⟩,⟨⟨Z158,(R u85 Z1168 85),Z2374,Z3707⟩,⟨Z501,(R u85 Z1487 85),(R u36 Z2663 36),Z3901⟩,⟨Z694,(R u36 Z1775 36),(R u121 Z3039 121),Z4006⟩,⟨Z959,(R u120 Z2047 120),Z3433,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),(R Z2168 u122 122),Z3512⟩,⟨Z331,(R u120 Z1227 120),(R u64 Z2451 64),Z3769⟩,⟨Z541,Z1574,Z2753,Z3930⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),(R (R Z3205 u122 122) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z65 65),Z1076,Z2259,Z3564⟩,⟨(R u65 Z437 65),(R (R Z1310 u28 28) u58 58),(R Z2589 u122 122),Z3821⟩,⟨Z565,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u120 Z2842 120),Z3953⟩,⟨Z883,(R u37 Z1913 37),(R u64 (R u63 Z3274 63) 64),Z4060⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1133 21),Z2336,Z3651⟩,⟨Z478,(R Z1367 u59 59),Z2644,Z3875⟩,⟨Z625,(R u36 Z1728 36),(R u121 Z2937 121),Z3978⟩,⟨Z929,(R u101 Z1985 101),Z3339,Z4083⟩⟩,⟨⟨Z162,Z1188,Z2383,Z3713⟩,⟨Z506,Z1506,Z2677,(R Z3909 u112 112)⟩,⟨(R (R Z720 u80 80) u94 94),Z1808,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4018⟩,⟨Z969,(R u121 Z2096 121),Z3445,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1040 u92 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3521⟩,⟨Z374,(R u57 Z1242 57),Z2511,Z3776⟩,⟨Z545,Z1585,(R u120 Z2791 120),Z3934⟩,⟨Z791,(R u101 Z1892 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1081 21),(R (R Z2274 u100 100) u112 112),Z3572⟩,⟨Z460,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2594,Z3833⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2898 120),Z3959⟩,⟨Z898,(R u101 Z1934 101),Z3317,Z4066⟩⟩,⟨⟨Z147,(R u21 Z1143 21),Z2345,Z3656⟩,⟨Z488,(R Z1391 u92 92),Z2649,Z3885⟩,⟨Z648,Z1758,(R u121 Z2941 121),Z3985⟩,⟨Z936,(R u101 Z1996 101),Z3380,Z4087⟩⟩,⟨⟨Z178,(R u120 Z1215 120),(R u63 Z2392 63),Z3721⟩,⟨Z518,Z1517,(R u120 Z2684 120),Z3915⟩,⟨Z750,(R Z1814 u100 100),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4023⟩,⟨Z980,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3470,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),Z2217,Z3531⟩,⟨(R Z404 u80 80),Z1256,Z2557,Z3784⟩,⟨Z550,(R Z1603 u127 127),Z2797,Z3941⟩,⟨Z795,(R u101 Z1898 101),(R u63 Z3227 63),Z4050⟩⟩,⟨⟨(R u1 Z102 1),Z1102,(R Z2299 u41 41),Z3579⟩,⟨Z469,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2615 u59 59),Z3858⟩,⟨Z595,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2910 120) u128 128),Z3965⟩,⟨Z906,(R u101 Z1940 101),Z3322,Z4071⟩⟩,⟨⟨Z153,(R u85 Z1156 85),Z2354,Z3665⟩,⟨Z497,(R u21 Z1452 21),Z2656,Z3895⟩,⟨Z681,(R u36 Z1770 36),(R (R u121 Z2945 121) u122 122),Z3997⟩,⟨Z945,(R u36 Z2016 36),Z3412,Z4098⟩⟩,⟨⟨(R Z270 u5 5),Z1219,Z2400,Z3742⟩,⟨Z522,Z1553,(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨(R Z775 u80 80),(R u36 Z1828 36),(R u63 (R u57 Z3106 57) 63),Z4027⟩,⟨Z990,(R (R Z2143 u44 44) u58 58),Z3500,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4139 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1014 u28 28),(R Z2164 u122 122),Z3508⟩,⟨Z288,(R u120 Z1224 120),Z2437,Z3763⟩,⟨Z532,(R u63 Z1571 63),(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z783,(R (R u36 Z1844 36) u44 44),Z3158,Z4034⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1062 85),Z2222,Z3559⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),Z2579,Z3810⟩,⟨Z557,(R u64 Z1626 64),(R Z2829 u56 56),Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R u64 (R u63 Z3268 63) 64),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R Z1128 u94 94),Z2330,Z3608⟩,⟨Z475,(R (R Z1364 u28 28) u59 59),Z2641,Z3864⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1724 36),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3972 u112 112)⟩,⟨Z925,(R u37 Z1969 37),Z3331,Z4077⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1170 85),Z2375,Z3708⟩,⟨Z502,(R u85 Z1488 85),(R u36 Z2667 36),Z3902⟩,⟨Z697,Z1782,(R u121 Z3040 121),Z4011⟩,⟨Z962,(R u120 Z2053 120),Z3436,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1037 u92 92),Z2170,Z3514⟩,⟨Z334,(R u120 Z1228 120),(R u64 Z2455 64),Z3773⟩,⟨Z542,Z1580,Z2771,(R Z3931 u112 112)⟩,⟨Z788,(R u101 Z1889 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1077 21),Z2265,Z3568⟩,⟨(R u65 Z441 65),(R (R Z1311 u28 28) u58 58),(R Z2591 u122 122),Z3823⟩,⟨Z566,(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z2858 u127 127),Z3954⟩,⟨Z894,(R u37 Z1914 37),(R u64 Z3277 64),Z4062⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1140 21),Z2340,Z3652⟩,⟨Z479,(R Z1388 u92 92),Z2645,Z3880⟩,⟨(R Z643 u5 5),Z1729,(R u121 Z2938 121),Z3979⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),Z3341,Z4084⟩⟩,⟨⟨Z172,Z1199,Z2387,Z3715⟩,⟨Z512,Z1507,(R u120 Z2678 120),Z3910⟩,⟨(R (R Z723 u80 80) u94 94),Z1809,Z3086,Z4019⟩,⟨Z970,(R u121 Z2102 121),Z3452,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4151,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1041 u92 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3522⟩,⟨Z376,(R u57 Z1245 57),(R u121 Z2516 121),Z3780⟩,⟨Z546,Z1587,(R u120 Z2792 120),Z3937⟩,⟨Z792,(R u101 Z1894 101),(R u64 (R u63 Z3219 63) 64),Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1082 21),(R (R Z2275 u100 100) u112 112),Z3574⟩,⟨Z463,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2598,Z3835⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2906 120) u128 128),Z3961⟩,⟨Z899,(R u101 Z1936 101),Z3318,Z4068⟩⟩,⟨⟨Z149,(R u21 Z1144 21),Z2347,Z3658⟩,⟨Z489,(R Z1392 u92 92),(R u36 Z2650 36),Z3886⟩,⟨(R Z669 u69 69),(R Z1760 u100 100),(R u121 Z2942 121),Z3987⟩,⟨Z941,(R u101 Z1998 101),Z3384,Z4088⟩⟩,⟨⟨Z179,Z1216,(R u63 Z2394 63),Z3722⟩,⟨Z519,Z1519,(R u120 Z2686 120),Z3916⟩,⟨(R Z771 u80 80),(R Z1815 u100 100),(R (R Z3102 u92 92) u122 122),Z4024⟩,⟨(R Z983 u81 81),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3488,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),Z2218,Z3540⟩,⟨(R Z405 u80 80),(R u121 Z1265 121),(R Z2562 u58 58),Z3786⟩,⟨Z551,Z1606,Z2804,Z3943⟩,⟨Z796,(R u101 Z1901 101),(R u63 Z3231 63),Z4051⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),(R u101 Z2304 101),Z3598⟩,⟨Z471,Z1341,(R Z2616 u59 59),Z3859⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2911 120) u128 128),Z3966⟩,⟨Z908,Z1958,Z3323,Z4072⟩⟩,⟨⟨Z155,(R u85 Z1157 85),Z2361,Z3666⟩,⟨Z498,(R u21 Z1456 21),(R u36 Z2657 36),Z3896⟩,⟨Z683,(R u36 Z1771 36),(R u121 Z3027 121),(R Z3999 u112 112)⟩,⟨Z946,(R u36 Z2022 36),Z3424,Z4099⟩⟩,⟨⟨(R Z272 u5 5),Z1220,(R u63 Z2401 63),Z3746⟩,⟨Z525,Z1554,(R u37 (R u21 Z2716 21) 37),Z3922⟩,⟨Z778,(R u36 Z1834 36),(R u63 (R u57 Z3117 57) 63),Z4028⟩,⟨Z992,Z2154,Z3501,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),(R Z2166 u122 122),Z3509⟩,⟨(R Z296 u69 69),Z1225,Z2444,Z3764⟩,⟨Z533,(R u63 Z1572 63),(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨Z784,(R u37 Z1879 37),Z3166,Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1066 85),Z2252,Z3560⟩,⟨(R Z429 u41 41),Z1288,Z2580,Z3813⟩,⟨Z558,(R (R (R Z1653 u80 80) u92 92) u94 94),(R u120 Z2838 120),Z3950⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u64 (R u63 Z3270 63) 64),Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),Z2333,Z3613⟩,⟨Z476,(R (R Z1365 u28 28) u59 59),Z2642,Z3866⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1726 36),(R u121 Z2935 121),Z3973⟩,⟨Z927,(R u37 Z1970 37),Z3335,Z4081⟩⟩,⟨⟨(R u36 Z160 36),Z1180,(R Z2377 u112 112),Z3710⟩,⟨Z504,(R Z1496 u94 94),(R u120 Z2674 120),Z3903⟩,⟨Z706,Z1785,(R u121 Z3041 121),Z4013⟩,⟨Z967,(R (R Z2059 u100 100) u112 112),Z3437,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2188,Z3515⟩,⟨Z335,Z1235,(R Z2457 u44 44),Z3774⟩,⟨Z543,Z1582,(R Z2777 u56 56),Z3932⟩,⟨Z789,(R u101 Z1890 101),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1078 21),(R (R Z2270 u100 100) u112 112),Z3569⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R Z2592 u122 122),Z3825⟩,⟨Z567,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2888 120),Z3955⟩,⟨Z896,(R u101 Z1932 101),(R u64 Z3280 64),Z4063⟩⟩,⟨⟨Z139,(R u21 Z1141 21),Z2341,Z3653⟩,⟨Z480,(R Z1389 u92 92),Z2646,Z3881⟩,⟨Z645,Z1732,(R u121 Z2939 121),Z3981⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),Z3351,(R Z4085 u112 112)⟩⟩,⟨⟨Z173,(R Z1206 u56 56),(R u63 Z2388 63),Z3716⟩,⟨Z515,Z1511,(R u120 Z2680 120),Z3911⟩,⟨Z724,Z1811,(R (R Z3099 u122 122) u128 128),Z4020⟩,⟨Z971,Z2117,Z3454,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1044 21),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨(R Z400 u80 80),(R u57 Z1248 57),(R Z2537 u81 81),Z3782⟩,⟨Z547,Z1591,(R u120 Z2793 120),Z3938⟩,⟨Z793,(R u101 Z1895 101),(R u64 (R u63 Z3220 63) 64),Z4047⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R u37 Z2278 37),Z3577⟩,⟨Z465,(R (R Z1338 u92 92) u122 122),Z2607,Z3840⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2907 120) u128 128),Z3963⟩,⟨Z901,(R u101 Z1937 101),Z3319,Z4069⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1145 21),Z2348,Z3660⟩,⟨Z491,Z1393,Z2651,Z3888⟩,⟨Z671,(R Z1761 u100 100),(R u121 Z2943 121),Z3990⟩,⟨Z943,Z2009,Z3399,Z4089⟩⟩,⟨⟨Z181,(R u120 Z1217 120),Z2395,Z3724⟩,⟨Z520,Z1523,Z2688,Z3918⟩,⟨(R Z772 u80 80),(R u36 Z1819 36),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4025 u112 112)⟩,⟨(R Z985 u81 81),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3495,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),Z2219,Z3545⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R Z2563 u58 58),Z3789⟩,⟨Z554,Z1609,Z2806,Z3944⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),(R u63 (R Z3237 u59 59) 63),Z4054⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),(R u101 Z2317 101),Z3601⟩,⟨Z472,Z1355,(R Z2618 u59 59),Z3861⟩,⟨(R Z613 u80 80),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3968⟩,⟨Z920,(R u37 Z1959 37),Z3325,Z4073⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1166 85),Z2365,Z3668⟩,⟨Z499,(R u21 Z1458 21),(R u36 Z2661 36),Z3897⟩,⟨Z687,(R u36 Z1773 36),(R u121 Z3028 121),Z4001⟩,⟨Z954,(R u36 Z2024 36),Z3427,Z4100⟩⟩,⟨⟨Z284,(R u120 Z1221 120),Z2421,Z3749⟩,⟨Z528,Z1558,(R u37 (R u21 Z2719 21) 37),Z3923⟩,⟨Z780,(R (R u36 Z1839 36) u44 44),(R u63 (R u57 Z3118 57) 63),Z4029⟩,⟨Z995,Z2156,Z3503,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1034,(R Z2167 u122 122),Z3510⟩,⟨(R Z326 u5 5),(R u120 Z1226 120),Z2450,Z3765⟩,⟨Z538,(R u63 Z1573 63),(R u101 (R u85 Z2746 85) 101),Z3929⟩,⟨Z785,(R u37 Z1885 37),(R u64 Z3172 64),Z4036⟩⟩,⟨⟨(R u65 Z64 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2253,Z3563⟩,⟨(R u65 Z434 65),Z1296,(R Z2588 u122 122),Z3817⟩,⟨Z559,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u120 Z2839 120),(R Z3952 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R u64 (R u63 Z3271 63) 64),Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1131 21),Z2335,Z3620⟩,⟨Z477,(R (R Z1366 u28 28) u59 59),Z2643,Z3868⟩,⟨Z622,(R u36 Z1727 36),(R u121 Z2936 121),Z3974⟩,⟨Z928,(R u37 Z1972 37),Z3337,Z4082⟩⟩,⟨⟨(R u36 Z161 36),Z1182,Z2382,Z3712⟩,⟨Z505,Z1501,Z2675,Z3904⟩,⟨(R (R Z718 u80 80) u94 94),Z1791,Z3052,Z4017⟩,⟨Z968,(R u121 Z2093 121),Z3439,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u92 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3517⟩,⟨Z344,(R u57 Z1239 57),(R u57 Z2490 57),Z3775⟩,⟨Z544,Z1584,(R u120 Z2790 120),Z3933⟩,⟨Z790,(R u101 Z1891 101),(R (R Z3209 u94 94) u122 122),Z4042⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1080 21),(R (R Z2271 u100 100) u112 112),Z3570⟩,⟨Z459,(R (R Z1314 u28 28) u58 58),(R Z2593 u122 122),Z3830⟩,⟨(R Z587 u44 44),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u120 Z2889 120),Z3958⟩,⟨Z897,(R u101 Z1933 101),(R u64 (R Z3290 u56 56) 64),Z4065⟩⟩,⟨⟨Z141,(R u21 Z1142 21),Z2342,Z3654⟩,⟨Z486,(R Z1390 u92 92),Z2647,Z3882⟩,⟨Z647,Z1755,(R u121 Z2940 121),Z3983⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),Z3372,(R Z4086 u112 112)⟩⟩,⟨⟨Z175,Z1213,Z2389,Z3718⟩,⟨Z516,Z1512,Z2682,Z3913⟩,⟨Z747,(R Z1813 u100 100),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4021⟩,⟨Z972,Z2135,Z3465,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R (R Z2196 u41 41) u59 59),Z3525⟩,⟨(R Z403 u80 80),(R u57 Z1251 57),Z2541,Z3783⟩,⟨Z548,Z1596,(R u120 Z2794 120),Z3940⟩,⟨Z794,(R u101 Z1896 101),(R u64 (R u63 Z3221 63) 64),Z4048⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1085 21),(R u37 Z2284 37),Z3578⟩,⟨Z466,(R (R Z1339 u94 94) u122 122),Z2613,Z3854⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2909 120) u128 128),Z3964⟩,⟨Z903,(R u101 Z1938 101),Z3321,(R Z4070 u112 112)⟩⟩,⟨⟨(R u36 Z151 36),Z1154,Z2353,Z3661⟩,⟨Z495,(R u21 Z1449 21),(R u36 Z2655 36),Z3892⟩,⟨Z677,Z1765,(R u121 Z2944 121),Z3995⟩,⟨Z944,Z2011,Z3408,Z4097⟩⟩,⟨⟨Z184,(R u120 Z1218 120),(R u63 Z2399 63),Z3733⟩,⟨Z521,Z1524,(R u120 Z2691 120),Z3919⟩,⟨(R Z773 u80 80),(R u36 Z1822 36),Z3105,Z4026⟩,⟨Z989,(R (R Z2142 u41 41) u58 58),Z3496,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4165,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2220,Z3546⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),(R Z2565 u58 58),Z3791⟩,⟨Z555,(R u64 Z1610 64),(R u63 Z2823 63),Z3945⟩,⟨Z801,Z1905,(R u64 (R u63 Z3265 63) 64),Z4055⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),Z2325,Z3602⟩,⟨Z473,Z1358,(R Z2619 u59 59),Z3862⟩,⟨(R (R Z614 u80 80) u92 92),Z1712,(R u57 Z2925 57),Z3970⟩,⟨Z923,(R u37 Z1960 37),Z3327,Z4074⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1167 85),Z2372,Z3670⟩,⟨Z500,(R u21 Z1464 21),Z2662,Z3900⟩,⟨Z693,(R u36 Z1774 36),(R u121 Z3029 121),Z4003⟩,⟨Z956,(R u36 Z2029 36),Z3432,Z4114⟩⟩,⟨⟨Z285,Z1222,Z2426,Z3756⟩,⟨Z530,(R u63 Z1560 63),(R u37 (R u21 Z2720 21) 37),Z3924⟩,⟨Z781,(R (R u36 Z1842 36) u44 44),(R u121 Z3137 121),Z4031⟩,⟨(R Z1011 u28 28),Z2158,Z3505,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
