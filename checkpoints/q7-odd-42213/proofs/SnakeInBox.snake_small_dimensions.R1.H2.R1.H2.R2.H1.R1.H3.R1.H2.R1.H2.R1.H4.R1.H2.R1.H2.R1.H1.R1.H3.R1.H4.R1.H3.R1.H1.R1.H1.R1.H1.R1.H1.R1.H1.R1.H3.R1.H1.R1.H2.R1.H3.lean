import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (lf 11879686309) (lf 1540282755446358038) (lf 3416479)) (node (lf 112710479093893) (lf 136901614280857) (lf 121510733455517) (lf 3162443)) (node (lf 47830836387863) (lf 21475344432) (lf 129757741859012) (lf 13087408144)) (node (lf 123705863905425) (lf 6376005711) (lf 2056315) (lf 548899))) (node (node (node (lf 1409359877) (lf 15772336214) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 136904298930391) (lf 3522841)) (node (lf 10134659219) (lf 12819325083) (lf 53332690034775) (lf 3473751)) (node (lf 13745439023113) (lf 125907840311429) (lf 1007723) (lf 13087473688)) (node (lf 125905424130181) (lf 16040714383) (lf 1711436586065559612) (lf 1925283))) (node (node (node (lf 2617319431) (lf 17047519358) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 14967070931) (lf 3227943)) (node (lf 46731190542357) (lf 95509714816837451367415836) (lf 105784551419033653416149022) (lf 3309923)) (node (lf 7969822190145161560200) (lf 5436383241) (lf 8523735087) (lf 10469531676)) (node (lf 101716168335525) (lf 6107603027) (lf 1720444884832075870) (lf 1925288))) (node (node (lf 1122313) (lf 101716973740181) (lf 68725987057741) (lf 3424567)) (node (lf 99516339658901) (lf 516127) (lf 123710025212121) (lf 3416479)) (node (lf 88521223397525) (lf 6241787981) (lf 1007667) (lf 548894)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 141304358969569) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 119311441748167) (lf 3547567)) (node (lf 113809185431687) (lf 1531963) (lf 123709890928797) (lf 3293515)) (node (lf 2080563219) (lf 581699) (lf 131407143526599) (lf 15302000656)) (node (lf 417827) (lf 5302181903) (lf 8523833435) (lf 14227767331))) (node (node (node (lf 9463472261) (lf 15302656096) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 123709622493337) (lf 3326235)) (node (lf 12013723795) (lf 1548349) (lf 69825498701911) (lf 3277149)) (node (lf 153933305790472) (lf 1630279) (lf 2056427) (lf 15302066200)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 141304224768189) (lf 16912769148))) (node (node (node (lf 2617434119) (lf 16913318012) (lf 2617434119) (lf 2617434119)) (lf 483379) (lf 16846119067) (lf 3195179)) (node (lf 29139004465157) (lf 103915996946589) (lf 140202833862871) (lf 3482023)) (node (lf 102814874558611) (lf 12175328519692063703106) (lf 140203773452463) (lf 123155772080156)) (node (lf 97318121808009) (lf 14430150867) (lf 141304358985967) (lf 12080144436))) (node (node (lf 92918464454791) (lf 846777897163571364) (lf 51132995575837) (lf 3277117)) (node (lf 117110136316053) (lf 8523341855) (lf 141302345474257) (lf 3359103)) (node (lf 6936696433977169445004) (lf 100344827939109294114897932) (lf 2056403) (lf 15033171998)) (node (lf 1433763) (lf 117112149942421) (lf 141304291852512) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 999917878962176198) (lf 3178773)) (node (lf 7674638247921714299016) (lf 4228341787) (lf 139103053717709) (lf 3375445)) (node (lf 47830836371463) (lf 1630403) (lf 130857387704518) (lf 139647641436176)) (node (lf 1466531) (lf 14027448519) (lf 16980598971) (lf 15033172003))) (node (node (node (lf 11074117765) (lf 16644833376) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1117015867454570648) (lf 3359007)) (node (lf 1220629) (lf 4094074925) (lf 69825498701855) (lf 3375457)) (node (lf 101715094462601) (lf 127007486173319) (lf 139104127590605) (lf 16644243480)) (node (lf 3154436103) (lf 663569) (lf 141304224653501) (lf 1376323))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 12550824083) (lf 68725987057755) (lf 3326251)) (node (lf 83418980840616371454885892) (lf 851282596235411612) (lf 1008928926708973774) (lf 3506547)) (node (lf 119857237680274) (lf 1925325) (lf 1144045712696787118) (lf 15771861020)) (node (lf 792726454291169416) (lf 14430134419) (lf 140204578824383) (lf 123157382692916))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 105181121531399715726983196) (lf 3440961)) (node (lf 117110136283269) (lf 12819316910) (lf 8302034753247350751392) (lf 3506559)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 1728691) (lf 1925150)) (node (lf 1053944579064430754) (lf 990910679573217428) (lf 3195139) (lf 1884227)))) (node (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 3288719375) (lf 999917328870719638) (lf 3408153)) (node (lf 1204243) (lf 12685107379) (lf 9298167940976811344076) (lf 3539285)) (node (lf 118207768879251) (lf 5704884293) (lf 1071983720075411622) (lf 10939990040)) (node (lf 99517413531813) (lf 14966972615) (lf 9372081034554964132026) (lf 1884195))) (node (node (node (lf 13221798021) (lf 1867883) (lf 13221798021) (lf 13221798021)) (lf 401453) (lf 14967087323) (lf 3227941)) (node (lf 29139004465171) (lf 8389107757) (lf 69825364418639) (lf 3490145)) (node (lf 7969714099905612644488) (lf 581701) (lf 1067481769849749676) (lf 10469269532)) (node (lf 127004935774343) (lf 123159329751244) (lf 1153060609606779068) (lf 15033761888))) (node (node (node (lf 11208417415) (lf 16913465468) (lf 11208417415) (lf 11208417415)) (lf 1387141674136125460) (lf 68725718605853) (lf 3506485)) (node (lf 99516339626131) (lf 516155) (lf 1585320401457348688) (lf 3187075)) (node (lf 51129237069845) (lf 1794243) (lf 893009) (lf 286750)) (node (lf 385069) (lf 1531274456545771588) (lf 1153061708313116862) (lf 15772057652))) (node (node (lf 86321394720901) (lf 170428463366166) (lf 123709890978005) (lf 3375433)) (node (lf 1677910035) (lf 175926021685296) (lf 1594332548849745954) (lf 10939924496)) (node (lf 10551960982613777367054) (lf 15906611405) (lf 17181909176) (lf 1376291)) (node (lf 7315267629) (lf 1761367) (lf 3293443) (lf 1597547))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 12685025453) (lf 1540278906820018198) (lf 3449251)) (node (lf 918828892453707908) (lf 136901614182553) (lf 139103053766813) (lf 3195211)) (node (lf 1677910023) (lf 21475328048) (lf 129757741858980) (lf 116557896908816)) (node (lf 1335331) (lf 7449747535) (lf 8523849851) (lf 1597475))) (node (node (node (lf 2483101701) (lf 16644751446) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 123709622509721) (lf 3244315)) (node (lf 10403094675) (lf 16845889723) (lf 69825498701915) (lf 3490135)) (node (lf 1261021641035644936) (lf 125908377182341) (lf 1941739) (lf 116558433779736)) (node (lf 99517413499013) (lf 6510223439) (lf 1711436585126035516) (lf 2031651))) (node (node (node (lf 4764803079) (lf 1884267) (lf 4764803079) (lf 4764803079)) (lf 434227) (lf 16846151899) (lf 3309863)) (node (lf 29138736029701) (lf 103916399665309) (lf 123710025195735) (lf 3285391)) (node (lf 1269787) (lf 565257) (lf 69826438094895) (lf 13087506460)) (node (lf 92919941079177) (lf 5704933395) (lf 1720444884832075838) (lf 2031784))) (node (node (lf 1677795335) (lf 99517816152213) (lf 53332555702301) (lf 3506487)) (node (lf 117108525703317) (lf 1040447) (lf 123710025113761) (lf 3441021)) (node (lf 103914654638235) (lf 6241755205) (lf 679987) (lf 1597470)) (node (lf 1433773) (lf 121510599237843) (lf 141304224751841) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 15302557780) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 122610110881991) (lf 3383707)) (node (lf 113261375774854) (lf 4228358203) (lf 139103322218701) (lf 3342667)) (node (lf 47830836371475) (lf 680003) (lf 131407143526567) (lf 15436218384)) (node (lf 811043) (lf 7449862223) (lf 8523833403) (lf 14228414548))) (node (node (node (lf 10000343173) (lf 15436873824) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 136903762026649) (lf 3440925)) (node (lf 12013756563) (lf 4094124085) (lf 53332690001951) (lf 3293533)) (node (lf 153933305774088) (lf 5839118407) (lf 1941613) (lf 15436283928)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 139105067180253) (lf 17046683683))) (node (node (node (lf 4765048839) (lf 17047535742) (lf 4765048839) (lf 4765048839)) (lf 417811) (lf 9224371956933029675162) (lf 3244331)) (node (lf 46732801187861) (lf 139100905971885) (lf 140202833862863) (lf 3539313)) (node (lf 120407060603027) (lf 1695949) (lf 131407143362735) (lf 15302098972)) (node (lf 101716168319113) (lf 14698586323) (lf 141304358985951) (lf 13087703092))) (node (node (lf 92919001325703) (lf 846777897163571348) (lf 68725718556701) (lf 3350935)) (node (lf 99516339626117) (lf 8523341883) (lf 141302345474209) (lf 3383707)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 2056371) (lf 1867806)) (node (lf 1532079) (lf 121510599237829) (lf 141304157634784) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 16644735060) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 999917878962176150) (lf 3277077)) (node (lf 7674638256168252850316) (lf 8254873627) (lf 121510330736797) (lf 3391829)) (node (lf 5838725143) (lf 1728707) (lf 130857387704486) (lf 85772107743256)) (node (lf 1859747) (lf 14966989007) (lf 17114816731) (lf 15033720928))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1117015867454554264) (lf 3490079)) (node (lf 15944596496403) (lf 4094074909) (lf 69825364451415) (lf 3408225)) (node (lf 119307280507017) (lf 127008023044231) (lf 139104127590573) (lf 138548666662936)) (node (lf 1324083581831888902) (lf 6510223377) (lf 141304224522429) (lf 1597608))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 837768498751226002) (lf 53332555816989) (lf 3375413)) (node (lf 86321931657363) (lf 1135011022429913260) (lf 1144037465621479630) (lf 3539315)) (node (lf 119859250954395) (lf 1695939) (lf 7449976881) (lf 16644276252)) (node (lf 828755251310133384) (lf 14698569875) (lf 1153061709118554334) (lf 15302295604))) (node (node (lf 92919001391241) (lf 170428463464486) (lf 105181121531399715726917660) (lf 3506497)) (node (lf 6641530511650192507012) (lf 17047216314) (lf 9445746397716005191840) (lf 3539327)) (node (lf 10551816850382935736334) (lf 14832738501) (lf 137454121795762) (lf 2031646)) (node (lf 1417261) (lf 972894631594852500) (lf 3227907) (lf 1884355)))) (node (node (node (node (lf 873787397950718084) (lf 15302574166) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 123709622509781) (lf 3424537)) (node (lf 1543675923) (lf 12685107355) (lf 8265136760400524181660) (lf 3359063)) (node (lf 118207768879239) (lf 5704818693) (lf 893035) (lf 11275534360)) (node (lf 125905692598437) (lf 16040714439) (lf 2072701) (lf 1884323))) (node (node (node (lf 1105927) (lf 1925348) (lf 1105927) (lf 1105927)) (lf 401425) (lf 14832853203) (lf 3309861)) (node (lf 46732801122323) (lf 8389107741) (lf 52232641437727) (lf 3514795)) (node (lf 7969822190145161576596) (lf 4765294601) (lf 1135037413930401964) (lf 10940022812)) (node (lf 127005338427527) (lf 114912791199888) (lf 1139548160517701820) (lf 1867944))) (node (node (node (lf 13355901063) (lf 17047683198) (lf 13355901063) (lf 13355901063)) (lf 1387137825643986964) (lf 53332555767885) (lf 3522869)) (node (lf 117108525670547) (lf 4228341791) (lf 193520556818524) (lf 3219847)) (node (lf 51131384569877) (lf 1053962173398220994) (lf 892977) (lf 1335326)) (node (lf 876589) (lf 1531274456545771540) (lf 1148555359906676926) (lf 16644472884))) (node (node (lf 112709673787525) (lf 1396149972701069334) (lf 139103322218715) (lf 3408201)) (node (lf 47830433718291) (lf 175926021685296) (lf 15504023779) (lf 11275468816)) (node (lf 88521223381137) (lf 15906480269) (lf 140754200232120) (lf 1376419)) (node (lf 4094009381) (lf 52232641470487) (lf 3318163) (lf 2031683))))) (node (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (lf 15906250925) (lf 1540282755446259734) (lf 3482023)) (node (lf 1171471) (lf 101716906541208) (lf 123709890928845) (lf 3244363)) (node (lf 47830433718279) (lf 1597507) (lf 125909249589412) (lf 117657408552976)) (node (lf 303139) (lf 5436465167) (lf 8389615707) (lf 1335363))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 136903762043033) (lf 3277083)) (node (lf 12013707411) (lf 12550824091) (lf 53332690034719) (lf 3539287)) (node (lf 153933305790484) (lf 954875284410613892) (lf 1958123) (lf 117657945423896)) (node (lf 125906229502117) (lf 663631) (lf 141304224768237) (lf 2031779))) (node (node (node (lf 1543626759) (lf 1925350) (lf 1543626759) (lf 1543626759)) (lf 3959857203) (lf 14967070875) (lf 3326247)) (node (lf 46730922074117) (lf 139100906021045) (lf 140202833862875) (lf 3309935)) (node (lf 10404369013426366930962) (lf 1477224662940811272) (lf 13503584176538449985582) (lf 116558702215196)) (node (lf 101716705222823) (lf 6107619411) (lf 1720444884831944766) (lf 16912810108))) (node (node (lf 1677795333) (lf 103916265447589) (lf 68725987057693) (lf 3522871)) (node (lf 99516071190661) (lf 4228243487) (lf 141302345490593) (lf 3506557)) (node (lf 121508719730843) (lf 7315497029) (lf 1666398938913718322) (lf 14227767326)) (node (lf 1532077) (lf 119311307530437) (lf 141304291885304) (lf 14362001475)))) (node (node (node (node (lf 1335429) (lf 15436775508) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 119311441649815) (lf 3293453)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 123709890863261) (lf 3457357)) (node (lf 5838659603) (lf 811075) (lf 127008828350631) (lf 16644177936)) (node (lf 1351843) (lf 7449731087) (lf 17114833147) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 136904298930329) (lf 3490077)) (node (lf 14161240211) (lf 4094124061) (lf 69825498701903) (lf 3211615)) (node (lf 101715094462613) (lf 5839052807) (lf 8389501005) (lf 10201423896)) (node (lf 8412526040113556504708) (lf 794705) (lf 139105067180221) (lf 17046986878))) (node (node (node (lf 9597689991) (lf 2031723) (lf 9597689991) (lf 9597689991)) (lf 12550840499) (lf 1810525) (lf 3260715)) (node (lf 46732801122309) (lf 139100905971869) (lf 140202699612375) (lf 3359091)) (node (lf 120409073885339) (lf 1679555) (lf 140203773255855) (lf 15436316700)) (node (lf 6789194545579406164104) (lf 14295916691) (lf 141304358887647) (lf 116560312827956))) (node (node (lf 84122371432581) (lf 828761849185206420) (lf 68725718491165) (lf 3375425)) (node (lf 117108525670533) (lf 8523341871) (lf 141302345441441) (lf 3408255)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 1859795) (lf 1884190)) (node (lf 1925295) (lf 119311307415701) (lf 3162371) (lf 1867843)))) (node (node (node (node (lf 1597575) (lf 138552693194836) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 972895731106496662) (lf 3277079)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3424597)) (node (lf 5838659591) (lf 1859779) (lf 127008761233574) (lf 10200793112)) (node (lf 1351717) (lf 16040730831) (lf 17114816699) (lf 1867811))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 6376104027) (lf 3522847)) (node (lf 29138736029715) (lf 8389107765) (lf 52232909938719) (lf 3440993)) (node (lf 119307280490633) (lf 963883583311200390) (lf 130307497500845) (lf 139648178307096)) (node (lf 96218610196615) (lf 123709085573265) (lf 1153060609606910172) (lf 14228455508))) (node (node (node (lf 11208351879) (lf 17046683755) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 68725718605909) (lf 3391797)) (node (lf 99516071190675) (lf 1135011022429847708) (lf 1843297) (lf 3252619)) (node (lf 119859250946194) (lf 1794255) (lf 909361) (lf 138548935098396)) (node (lf 828759099802173576) (lf 8043744303020015894674) (lf 1153061709118554302) (lf 15436513332))) (node (node (lf 756688309476966532) (lf 170428463464470) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 1237015) (lf 17047216302) (lf 9445746396616225063072) (lf 9663922192)) (node (lf 10551960982613777399830) (lf 15906480325) (lf 141303956054201) (lf 16912449566)) (node (lf 3288703013) (lf 990909030104334484) (lf 3252619) (lf 876611)))) (node (node (node (node (lf 1089541) (lf 15436791894) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 136903762043093) (lf 3473689)) (node (lf 1812111379) (lf 16845873339) (lf 9298167940976811278492) (lf 3408215)) (node (lf 83573018345606) (lf 125908377247941) (lf 909419) (lf 98966247473176)) (node (lf 99517145063557) (lf 13893165199) (lf 1711436586065690716) (lf 1925155))) (node (node (node (lf 1006706695) (lf 2031844) (lf 1006706695) (lf 1006706695)) (lf 97318390276241) (lf 16846135515) (lf 3326245)) (node (lf 15944596496389) (lf 68723570810925) (lf 69825364418591) (lf 3539297)) (node (lf 7969822186296669536392) (lf 5436399625) (lf 1957999) (lf 11275567132)) (node (lf 783718705347707014) (lf 1728595) (lf 1153060608667254972) (lf 1884328))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (lf 1387141674136010772) (lf 68725987057749) (lf 3359031)) (node (lf 117110136283283) (lf 8523341883) (lf 193520556818512) (lf 3375485)) (node (lf 10478164998020038606868) (lf 1679437) (lf 1657385143260282928) (lf 1376286)) (node (lf 483375) (lf 1531270608053633044) (lf 141304359002361) (lf 138550545711156))) (node (node (lf 95118293082253) (lf 101716973658265) (lf 123709890977949) (lf 3424585)) (node (lf 17044108140551) (lf 21475344444) (lf 8634112179769926238370) (lf 98965710602256)) (node (lf 123705863938201) (lf 1695823) (lf 16711876792) (lf 12080021539)) (node (lf 7315234853) (lf 52232641372183) (lf 3326211) (lf 2031811))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 12617996332616565440534) (lf 3514795)) (node (lf 9961593105863934074886) (lf 136351858458776) (lf 139103322218709) (lf 3260747)) (node (lf 5838675991) (lf 565315) (lf 129757741613220) (lf 123154966773776)) (node (lf 319523) (lf 6375989319) (lf 8389615675) (lf 1597603))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 136904298930389) (lf 3293467)) (node (lf 10403111059) (lf 16845856923) (lf 53332690001999) (lf 3178845)) (node (lf 1261021641035644936) (lf 1026932878448541828) (lf 1925347) (lf 123155503644696)) (node (lf 125906229436549) (lf 6510223439) (lf 141304224768221) (lf 16912449571))) (node (node (node (lf 2617368583) (lf 2031846) (lf 2617368583) (lf 2617368583)) (lf 3557187603) (lf 14698569883) (lf 3162411)) (node (lf 46732801155093) (lf 139100906021021) (lf 123710025162959) (lf 3457393)) (node (lf 10404369013426501148690) (lf 745549) (lf 140203773452495) (lf 117658213859356)) (node (lf 101716168335497) (lf 5839151123) (lf 1720444884026638398) (lf 17047027838))) (node (node (lf 1677860873) (lf 101716973625493) (lf 68725718556749) (lf 3391803)) (node (lf 117108257235077) (lf 8523341871) (lf 141302345474265) (lf 3539325)) (node (lf 103914654638229) (lf 7315628109) (lf 2056419) (lf 14362001438)) (node (lf 1925293) (lf 121510330785989) (lf 141304291885280) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 118211661586583) (lf 3326223)) (node (lf 7674566190327676371080) (lf 4094124059) (lf 139103322218653) (lf 3359055)) (node (lf 2080563207) (lf 1614019) (lf 131407143297191) (lf 138548129792016)) (node (lf 1368227) (lf 100949364644900102929432590) (lf 16980599003) (lf 14362632278))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 1008925627905638552) (lf 3522845)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 53332689936415) (lf 3318163)) (node (lf 101715631349911) (lf 127008023109831) (lf 8389500973) (lf 15771828248)) (node (lf 1368103) (lf 6510223377) (lf 141304224653533) (lf 12080971828))) (node (node (node (lf 10134560903) (lf 2031851) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 53332555817045) (lf 3309867)) (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 140202699579599) (lf 3391859)) (node (lf 102265051635858) (lf 1794253) (lf 1076488969238724782) (lf 10469859356)) (node (lf 828759099802173604) (lf 14698602707) (lf 141304358887615) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3408193)) (node (lf 117110136348821) (lf 8523341855) (lf 9445746397716005191888) (lf 3441023)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 1859763) (lf 876574)) (node (lf 1925307) (lf 990910679573217476) (lf 3187075) (lf 1867971)))) (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 999917878962077846) (lf 3375385)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 139103053652125) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 130857387475110) (lf 10200834072)) (node (lf 1315075282931302404) (lf 14027448463) (lf 16846119099) (lf 1867939))) (node (node (node (lf 13221666949) (lf 1884388) (lf 13221666949) (lf 13221666949)) (lf 401455) (lf 8255135771) (lf 3178789)) (node (lf 46730922074131) (lf 4094009373) (lf 69825364451359) (lf 3473761)) (node (lf 6789122479188201341064) (lf 1035941177349128326) (lf 139104127393965) (lf 10469228572)) (node (lf 127005338443943) (lf 123709085556881) (lf 1153060609606910140) (lf 14362673238))) (node (node (node (lf 13355835527) (lf 17047576702) (lf 13355835527) (lf 13355835527)) (lf 1387141674136125476) (lf 51133398294557) (lf 3424565)) (node (lf 117108257235091) (lf 1564735) (lf 1585320401457348688) (lf 3449251)) (node (lf 1286173) (lf 1925327) (lf 7449747505) (lf 139648446742556)) (node (lf 828759099802157192) (lf 1744981) (lf 1153061709118423230) (lf 12080472116))) (node (node (lf 9887652997286160605188) (lf 170427658059798) (lf 105181121531399715324264476) (lf 3547567)) (node (lf 17044108140563) (lf 4228358193) (lf 1859683) (lf 9663963152)) (node (lf 10551960982613777399822) (lf 13758931085) (lf 17181909208) (lf 17046683678)) (node (lf 4094042157) (lf 990910679573102740) (lf 3260675) (lf 1925187)))) (node (node (node (node (lf 872488965) (lf 14362173526) (lf 872488965) (lf 872488965)) (lf 3154436111) (lf 119311441764505) (lf 3490073)) (node (lf 1812127763) (lf 12819325107) (lf 1826911) (lf 3424599)) (node (lf 1253401) (lf 117111747289221) (lf 876643) (lf 10201096216)) (node (lf 125906229469349) (lf 16040845519) (lf 1711436586065690684) (lf 1335403))) (node (node (node (lf 1543577607) (lf 16913301628) (lf 1543577607) (lf 1543577607)) (lf 97318457409704) (lf 14832853147) (lf 3211559)) (node (lf 29139004497941) (lf 68723570810909) (lf 69825364353055) (lf 3228003)) (node (lf 7969822190145161576584) (lf 581641) (lf 8523735119) (lf 98966515908636)) (node (lf 1035923583015338118) (lf 5839167571) (lf 2089087) (lf 1376363))) (node (node (lf 7305658333200028598407) (lf 101716973740197) (lf 53332555767837) (lf 3408183)) (node (lf 86321931657349) (lf 516143) (lf 193520556802128) (lf 3391869)) (node (lf 10478164998020038557708) (lf 5436448837) (lf 1007699) (lf 12080021534)) (node (lf 876591) (lf 12544200348022960848916) (lf 141304359002337) (lf 139650057355316))) (node (node (lf 112710479126669) (lf 136901614280873) (lf 139103053766869) (lf 3457353)) (node (lf 2080579607) (lf 175926021685296) (lf 130307497435301) (lf 9664225296)) (node (lf 123705863938193) (lf 5436465223) (lf 140754200232120) (lf 12080930868)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3350935) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2242fc2e105f9 0x137c26d83ab0942 0x16ec24a875290c3 0x1ad2431c2a90566) (w 0x9c2432c61b0dae 0x21a60758867833a 0xbbc435c5830b89 0x21be1df840090db)) (q (w 0x21c62ce855f07b1 0x1012439c55f0b89 0x4a430b860b0d36 0x21de255840490eb) (w 0x21e612180c704b1 0x1a6a43dc4cf0821 0x1bac32e487d8dd6 0x9d4440c61710ff))) (q (q (w 0x31c441c243024a 0x221e258886c910b 0x1acc444c6e10dbd 0x22362b785129117) (w 0x242447c1070249 0x20e1ad80830112 0x53a448c5690ba5 0x5520b0c1610146)) (q (w 0x5ac0b888938536 0x225e43e8616912b 0x22662e2856104e9 0x180c30386ef0cc6) (w 0x100244dc69f0d46 0x36c00d489d8ac6 0x227e1f783f1006e 0x2286089824304e9)))) (q (q (q (w 0xf6a451c58d0b69 0x39400d48a5877e 0x1bac37448a781aa 0x16842e286dd1153) (w 0x100a455c583097a 0x22be1df88ad8226 0x44c25e889b0801 0x2fc12c48b1877e)) (q (w 0x22d62b182b31167 0x6fa43bc10110ed 0x177445148b78456 0x1f6c3ee87df1173) (w 0x22f613f857c9177 0xfc245fc19f03a5 0x1bac34848c181d2 0x1b5c31548c38d36))) (q (q (w 0x1b84337462b8cae 0x1a0e36d8682918b 0x1ac2463c58d0b71 0x232e37488c98dd6) (w 0x230c1ee48cd89ba 0x182c3668564919f 0x9f414087c28d9b 0x234e2ee857691a3)) (q (w 0x194a46ac6d70cad 0x1b8434948d790fe 0x1a6a46dc6b311b3 0x1aec35c48dd9192) (w 0x1952470c67311bf 0xbe617c88e3918a 0xa4e21b8293028d 0x10de300865504b5))))) (q (q (q (q (w 0x1702472c6d70d29 0x23a61ff88e78abe 0x1362475c6e10d65 0xa0c3ed44d991b6) (w 0x16da476c8d10f5e 0xb8c2e248ef8b1a 0x23ce375866c91e3 0x19b247ac5df118d)) (q (w 0xc0413988f790fe 0x23ee0cc81f091f3 0x23f639f80e90e89 0x96a47fc65d04e5) (w 0x23dc18049018486 0x18b6303862c9207 0x1a22482c6b109b9 0x7841a4864f0d5e))) (q (q (w 0x2426052801a920f 0x6a485c24f04d5 0xe34474490d81ba 0xaa42dc43898712) (w 0x7842ff8650871b 0x23a61e483f08ca3 0x137a487c87307fd 0xb342dc49118d66)) (q (w 0x38407187cc9227 0x12541f848fd91fa 0x1204249835a922b 0x24664708300922f) (w 0x1b8432a491b89ba 0x1e943fe801a923b 0x247e35d86588ffb 0xf7412d89218d2e)))) (q (q (q (w 0x137a492c2431247 0x23cc374492791b6 0x24a6471830291e7 0x1a5a495c92707c1) (w 0x17742bc492d8d76 0x24c613f8578925f 0x24ce0c6818f03a5 0x112a49ac5890b89)) (q (w 0x120c1ad49378b1e 0x24ee2b183dc9273 0x17ec49ec64f03c1 0x121c47a493f83e6) (w 0x1ee414188309283 0x25160dc81d49287 0xd6a4a3c48f1225 0x112a4a4c43906e6))) (q (q (w 0x10021e9c3d30296 0x46400d494b90e6 0x1d8c00d494d8236 0x46c08c87638eb6) (w 0x11940af494f8ece 0x254e47b82fc92a3 0x96446ac8d50dc5 0x2fc23282bf0b42)) (q (w 0x245e48b889e92ab 0x24324abc8d50b41 0x35c00d490d81e2 0x8d4181495981ce) (w 0xc7c21e849c92b7 0xc7e1f983f1122e 0x25261f9894907e1 0x172c2cc495992b2)))))) (q (q (q (q (q (w 0x172e0f681eb0886 0x1b724aec5031015 0x2564209495f90fe 0x257c13949618792) (w 0x257e2c182e30b42 0xf24096831f1299 0x94c2d38572863f 0x2584096811907e2)) (q (w 0xb8c139412d8792 0x37c069801a92c7 0x259e4a9827292cb 0x140c394496985c6) (w 0x217c38a496b8a56 0x168c36f86010cde 0x1774399846512d6 0xacc12189690e6a))) (q (q (w 0x9fc0e087130e3a 0x63c397871b122e 0x25b62be83c9035e 0xbf4462c8c50dbd) (w 0x25c611d830292df 0x14ea4b9c2e10ec9 0x169c1f8497586ea 0x165c2b949778ae6)) (q (w 0x25ee30486e692f3 0x176c39a497d8b42 0x158c12c497f8952 0x17744b487349303) (w 0xfc401b89089307 0x9044c1849d07de 0x6bc0c784d50ae6 0xb5c4bf490982ae)))) (q (q (q (w 0x197434d827307fe 0x168c0ca896a92ff 0x182c32986dd04ae 0x260c399846512fe) (w 0x24241de82430aee 0x1740d783290622 0x195412e49098aee 0x1acc2818601032a)) (q (w 0xeb401b84dd064e 0x1cd405883ef0952 0x17744bb85a50b4e 0x15ac2b485770566) (w 0x261625587149307 0x195c12c856307fe 0x1b8c30586030d36 0xfc42d080b10dba))) (q (q (w 0x260c399849d08ca 0xe6448485690b02 0xc441fc833506aa 0x55c02e84d50652) (w 0xcbc4b649098566 0x17418889090e4a 0x1c742bb850d0a1e 0xd2c4b683349213)) (q (w 0x143402e83111212 0xb8438a49098aee 0x182c32e827312db 0x90c15a85a10dba) (w 0x1c743998581035e 0x15a444f844d092a 0x1c4c02e818f0622 0x176c2f349839212))))) (q (q (q (q (w 0xcd41e48916930f 0x262602e818f0622 0x181c37786a3121d 0x9cc33086630c06) (w 0x259a487c2e30952 0x176c39982d7056a 0x90c48787350bba 0x262419783990e4a)) (q (w 0x1c7448487131306 0x1cbc28781af0652 0x9fc38d49098aee 0x1a7a4c5c57d1307) (w 0x2636377869f8dae 0x15842b188f107fe 0x2422487c4a9121e 0xba418049099316))) (q (q (w 0x263e36b867c9317 0x6bc48749918d6a 0x19944bd859e9327 0x90c139896b12f7) (w 0x9fc0e0871d056a 0xb5c1158733037a 0x174c2ec85810b1a 0x6bc0c789930e6a)) (q (w 0x26562c685d29327 0x1bbc330c6d70cc1 0x26662e28273132f 0x264a4cdc1130e29) (w 0x1b542f949938aea 0x267e003864b133b 0x1404282820b0a75 0x81410581d69343)))) (q (q (q (w 0x5240b749a38a76 0x16c41f682708293 0x26960cf85030a0a 0x243a4d3c2cb03e1) (w 0x26ae0d789a98652 0x1c924d3c2c5134d 0x26b6484841d1356 0xd24003899d0d09)) (q (w 0x180436f85a0933b 0x26c644585a0935f 0x232432e49b389be 0x12ac13d84dd1193) (w 0x6bc38a827b85c2 0x23ec13649b58ac6 0x26de19189a091f7 0xeb4392899b1369))) (q (q (w 0x26e61218256936b 0x6540cf871d056a 0x18438d89a30a06 0x1ccc3298679068a) (w 0x26ee39789a1062e 0x7c4121859512fd 0x1cbc0cf819b0e3a 0x160436f859e937b)) (q (w 0x90c33d897f0c02 0x18438e8345056a 0x14ec10689a304e2 0x6dc4de896b0a06) (w 0xc5c39981af031e 0x26ec305872f1342 0x26841f6871b075a 0x1cbc286850f0652))))))) (q (q (q (q (q (q (w 0x1cd42ee89b50e52 0xe644c98579135a 0x107439283350696 0x17419483111212) (w 0xffa484c50d0a1e 0x249c1ec497f8952 0x117439789a1062e 0xeb439487230e66)) (q (w 0x1cd24c9c723077e 0xd2c4c985dd121e 0xca418883f9066a 0x2424286805d035e) (w 0x23e617188f89327 0x1c5247fc60b11fd 0x26d626e89ad8962 0xb8c4da88ff0d61))) (q (q (w 0xf3c2c785730482 0x14340d7831106b6 0x264c392832f0e5e 0x23fe1d685dd0e6a) (w 0xc024dac24d03e1 0x14c428149bb85c6 0x1c6c0e08729137b 0x26fe28684090afa)) (q (w 0x9444e0c5910ae5 0x66c00d81f11387 0x14c428085030642 0x271e1218272938b) (w 0xc440db89c50e51 0x1434397805d031e 0x1c9447f89bf0e36 0xb3c0f848ff9326)))) (q (q (q (w 0x125c49c42cf858e 0x26fe116808a9273 0x12c426e88cb0b89 0x17fc2fe49c985d2) (w 0x141410289748bfb 0x9fc0cf850303ae 0x94c2c985728bff 0x2c29d81e50bce)) (q (w 0xd6c4d083cf064a 0x16542f349cb8bfe 0x6c20482510ae6 0x7040d0857d139b) (w 0x14d41ba81f10a0a 0x63c26a83111396 0x27340f849cf80ba 0x27360cd81a10afa))) (q (q (w 0x273c28189d18382 0x1740c784d50622 0x2c449549cf8e5e 0x273e4e7872893a7) (w 0xf642af896b0b39 0x19ec30086930dbe 0x273c03081c3068a 0x1c8c399845d0652)) (q (w 0x1ca44e885048387 0x135418881c3062e 0xeb4397805d031e 0x1c94197850d036e) (w 0x264c47f871b1212 0xf6418b85008387 0x25ae35984da91ff 0x198c4c9c6bb0d45))))) (q (q (q (q (w 0x274635884da939f 0x1a6c1ff49d588ba 0x27561df89d50c16 0x242a4ebc25f0509) (w 0x21a400d890b81b2 0x1a6c30589d093b3 0x271a4eec3ff13b7 0x141439449df85c6)) (q (w 0x278e2c7857293c3 0x279622f80cb07b5 0x16441ad853703e1 0xb3c2de85b90b1e) (w 0x10bc2bb49399272 0xfe40e184d513cf 0xc5c4f049e99212 0x260c38e49e187b2))) (q (q (w 0x1c4a4c1c1c30af2 0xad415987331272 0xa140db89690e5e 0x90c12a81af031e) (w 0x23ae475865493d7 0x27aa4f6c3ad09b9 0x27a4392832f0622 0x1cd44c181c30af2)) (q (w 0x222e44584de9307 0x182c15a86dd0b41 0x9cc13f865d0e3a 0x176416b822b037a) (w 0x1c942bb85790816 0x63c2af8563077e 0x27a622e805d035e 0x1b8c301869513c1)))) (q (q (q (w 0x102c2e985810b42 0x70438e82b5085e 0x117428684d504fe 0x2424391898313d2) (w 0x70c2bc85770a1e 0xe64205833493c3 0xc440de822b0bb2 0x260c4f0805d031e)) (q (w 0x27860e185770a1e 0x1a8c3038663138d 0xbf24f4c2d707fe 0x9fc38e49eb91c2) (w 0x1c940de83bf13d2 0x1754205849f0456 0x16342bb85790ba6 0x1740d7818f0652))) (q (q (w 0x27a44f0873293d3 0x242439181c31306 0xad443c41c38a1e 0x102c2bb49098cb2) (w 0x278615a82589307 0xffa475c8eb04b1 0x25bc2d049e9877e 0x238e47182fc93df)) (q (w 0x90c15a89f184b2 0x27d63e989f3818e 0x27de305865d138d 0x1acc4fcc3ad09bd) (w 0x27f636f89fb8c02 0x1674295850313e9 0x1f4a4fac45d13fa 0x16842958501056a)))))) (q (q (q (q (q (w 0x26c426d49ff8b3a 0x165411582f09403 0xcd41cc85d30bb2 0x1762501c05d0622) (w 0x260c2e94a059306 0x8ac17882a31307 0x15da151ca03140a 0x27dc3364a03883a)) (q (w 0x2424fbc2b505fa 0x1bf439f8a0780fa 0x4a417e80670576 0x197430586170cda) (w 0x28264fb810704f2 0xa8a505c9cf0809 0x7140de42a38a1e 0x16540f84a0d8446))) (q (q (w 0x2846462859e941f 0x284e12182b512d1 0x63c0de827f0f9e 0x6dc3db4a15835e) (w 0x285602e8827142a 0x101450bc9cf04ed 0x12a450cc1070486 0x2876297859e9437)) (q (w 0x287e3e389ab1429 0x1dda510c5530b3d 0x1f7c50c8a238956 0x287c13f8a25921e) (w 0x28560d78329142a 0x6bc13f8a130f99 0x18863048620943f 0x280c40b8a1f0f69)))) (q (q (q (w 0x285615181c3142a 0x15e250fc3b309b9 0x30439f4a15942a 0x70417189f4944f) (w 0x14343ef85830af2 0x28a647286e293eb 0x28ae2d0855f07b5 0x180c30386e30d2e)) (q (w 0x21e432bc6570cb2 0x28b6063845d056a 0x1a4fac93113ea 0xf6a517c5f50be6) (w 0x1b8c2b186030d2a 0x1a5632b85a104b2 0xefc1ed88c312fd 0x28c615a86949187))) (q (q (w 0x6c2cc8449015d 0x97c13381a70ae6 0x6f414281ed03d6 0x2be2bc859b031e) (w 0x7b428189750a09 0xc440de80af03c6 0x2be2cd805d031e 0x2ba4bac4b10ebd)) (q (w 0x15dc2178409081a 0x1eec1eb850d09aa 0x70c1518a1513ea 0x12a44ed897e815f) (w 0x103625489d48547 0x1d9a4edc90f0f6d 0x285625489f58962 0x6a24bcc3cf12f1))))) (q (q (q (q (w 0x31c5184a338072 0xc5c28287d29463 0xd961b2859c946b 0x199251bc2350601) (w 0x26441a246658c12 0x93c00d499189be 0x28ee13588691473 0x179a51ec1b703e1)) (q (w 0x29062cd8a3f89aa 0x9da480c0c71201 0x182432d4a438242 0x196e4cf81e08c13) (w 0x141401783750649 0x267e0cf85ff0a06 0x1664522c1eb0379 0xf44127834f0ae6))) (q (q (w 0x140c01c801b064a 0x1740c783110a02 0xeb40338990948f 0x8b411180910df6) (w 0x15cc523859503e2 0x93c1a8836b06ee 0x6c192807507a2 0xc5c01c819f034a)) (q (w 0xca418885010a06 0x167203ac05d031e 0x93c2b9858113fa 0xc440d3801b07a2) (w 0x8b6295805d031e 0xdd40de81e30a75 0x148c4cf822d0a0a 0x1740c7831100ea)))) (q (q (q (w 0x195c12c40758b36 0x31c32bc561045b 0x1ebc4c8ca31056a 0x9442b94a3188ba) (w 0x157c4ff4a478b2a 0x1a4c49583db062e 0x137c35986010dbe 0xaa40a449ff88ba)) (q (w 0xdec2d181f10036 0x14ac10581a106f2 0x166c28085051342 0xd142b18a428293) (w 0x1cfc0a4831707b2 0x19f44ff80b10182 0x180c32e86930dbe 0x1acc35a860b0c02))) (q (q (w 0x1f641d684df0d62 0x1740c78311145a 0xca40d78a3108ba 0x143403a8a31036e) (w 0x1d622e83d70386 0x52622e89910385 0x78233ec3ad1255 0xb7c2fa864b8c96)) (q (w 0x18c00382730be6 0x1e5418d8307035e 0x7fc157812b1072 0x158c1e1859d0b42) (w 0x1b7c30d83db0abe 0x1804301865d0d26 0x1ac435986b50c16 0x11741d6892b09be)))))))) (q (q (q (q (q (q (q (w 0x17d651483da8be7 0x70a342c6850691 0x7c22f9c0750be6 0x28ec161c2c90586) (w 0x67451c49ff84fe 0x168a514c27104d6 0xb0c3a548c5918a 0xa7447d4a319076)) (q (w 0x28a214ec5290ad6 0xc440db827f1462 0x168247dc05d031e 0x1b7c1ec8a318abe) (w 0x1b1a51cc6010d26 0x23ec3dd46c78d92 0x17cc3e980c10162 0x1d60e180750292))) (q (q (w 0x17ce41f85dd1081 0x20fc47dc58d1305 0xbc22f9c5f31082 0x3fc3ba498383ca) (w 0x1f7c13f8a289477 0x17ca521c0b1018e 0x14d428145f38a1e 0x7041ad81f11493)) (q (w 0x174c0de85930b2a 0x15e4502840b0456 0x1740c783110aee 0x14141ba89ca9497) (w 0x63c0e081c70a06 0xc9401789ca949b 0x272e281850506ea 0x66c00d8a4703e1)))) (q (q (q (w 0x15f420489cb0342 0x292c3e281b7149a 0x1354188885310ba 0x1434287805d031e) (w 0xf444e14a47865e 0x6840cd801b03e2 0x293e22f892a9387 0x15cc152816f0eae)) (q (w 0xc941e780370066 0xc5c52181f106b6 0x16bc2d285330a62 0x270c28185050b62) (w 0x215c1d687c7036e 0x1740c783110bba 0x17cc523832f0a1a 0x117c33e4a4387ae))) (q (q (w 0x14143ab80c7062e 0x24c40e089390fbe 0x215c2bc818f036e 0x195437086188cfb) (w 0x23ec33e87c694a3 0xc442f98a471486 0xcbc1eb850d0a1e 0x99410381a88be7)) (q (w 0xe419283730b7a 0x7044eb467d8a02 0x1eec298867c93af 0x15cc2c7852906b6) (w 0xf5c0c7831113ae 0x15dc20485790382 0x1d7233ec32f0a1a 0x16041d68a439392))))) (q (q (q (q (w 0x1d42f9850d0ae6 0x291e0e181c113ae 0x6c01c85010f75 0x63c1888a4707a2) (w 0x291e0e0850d00ba 0xf3c1ad85310f75 0x291c29185a50ae6 0x143418881c113ae)) (q (w 0x290a33ec67d065e 0x1d724ebc5730b02 0x1ac426e8a438962 0x904139865d0c16) (w 0xeb40d782e313ae 0x17cc33e857d0812 0x275e28681c300ea 0x7c2523c20704d5))) (q (q (w 0x27060cc824f1382 0x90c48088d712c5 0x1402529c1af0fa6 0x270c1a88523064a) (w 0x270429485729387 0x6c4e18a53049e 0x143402e818f0622 0x27060db819507ae)) (q (w 0x27040ce81a114a5 0x19f42be840913ae 0x70c03a85f3032a 0x2706063825a8cfb) (w 0x270e07f82ef1109 0x16a613485a90ae5 0x6bc4ebc2a912d1 0x2956481896294a7)))) (q (q (q (w 0x75a52bc1af11f1 0x295c51482350056 0x1740c7831114a6 0x16a4120824f0036) (w 0xae02e818f0622 0x1d2a2d4c6c90cfd 0xd1422f83170a0a 0x180c35a83ad09be)) (q (w 0x1874302867f0c36 0x18160638a268c07 0x180e30286030255 0x84233fc0ab04a5) (w 0x18430182cf00fa 0x2952108c23d03ae 0x75c513c2e3046a 0x904128801b00de))) (q (q (w 0x8440f885910ae6 0x242108c3290622 0xdec1b7806f144e 0x79412885390036) (w 0x289e12081af031e 0x19fc29b844b06b5 0x16942b98a2703e2 0x63c18882110b5e)) (q (w 0x6dc045850d035e 0xa940f8421180ba 0x1694299844b0ae6 0x2714281835b0b5e) (w 0x27141088708938b 0x6dc015831100ba 0x1dc2108c18f0a1a 0xac10887d91386)))))) (q (q (q (q (q (w 0x90c47c42118a1a 0x90c3e947098fb2 0x1c244e2877191f2 0x102401582110476) (w 0x63c188857d0816 0xcbc286805d035e 0x22143e9402b836e 0x148c4e2421185c6)) (q (w 0x104c07a82110a06 0x18dc0cb47098622 0xc1c00385ed0bde 0x1a444e083dd030a) (w 0x197411c860b0ca6 0x271c47c80f90206 0xb8c0638243110a 0x84407f875e938b))) (q (q (w 0x22c04842118a0a 0x6c03d821106d6 0x1ee188805d031e 0x1bf411d89bd0ee1) (w 0x27143ec835b00f6 0x63c00d801d035e 0xf441e7831100ba 0x1740c78709077a)) (q (w 0x1ee0db832f0a1a 0x1ba44b1856111e1 0x1ac4108c60b0cba 0x1dc61d6870989ba) (w 0x15d403d849f035e 0xac0e281c704fe 0x70c03a85f30cfa 0x1ce43a7865a8057)))) (q (q (q (w 0x8dc11c82ab0566 0x23e44b480f90616 0xb8c1218885138a 0x28d4527873e80f7) (w 0x18c032807a938b 0xeb430289c50c06 0x16dc12189d680f7 0x24e429185290fb2)) (q (w 0x6dc015893100f6 0x6bc0c783290622 0x1d42f9832f0a1a 0x5c2015c67d0386) (w 0x290c384407b80f2 0x19c41804603875a 0x17cc0d786028cfb 0xae01581c300ea))) (q (q (w 0x180e095886509bd 0xf724e2c5330a05 0x220409549d7862e 0x1712513c0c7138e) (w 0x236430c4a358ac2 0x293e22d83d89487 0x17b62f785ed000d 0x196a2f7c27f13b1)) (q (w 0x3e415882ab046e 0x25a447c806300ca 0x196e1218a27110a 0x15e43e2827f0fba) (w 0x6bc26a85e705c6 0x1ffc3d388510b7e 0x70c03a802b0be6 0x1d617087748057))))) (q (q (q (q (w 0x1a8c303866304f2 0x6bc19481070806 0x10bc2be45f3877e 0x20942f981c293b3) (w 0x21f432945f38056 0x223c44b8402944f 0xca4529c3bf020e 0x285c2014a55818e)) (q (w 0x2966083824314af 0x241a52dc4ab0ebd 0x16742d0851b03fe 0x6242b0824905be) (w 0xc1c25384a106be 0x136c26f827704f2 0x1ac436e866307b2 0x1a8c30586070d22))) (q (q (w 0x117408384030d36 0x14a450741ff877e 0x6bc19481fe86bf 0xf6c521812483ff) (w 0x6140c489c0941f 0x297e13f89d894bb 0x5243e783d709aa 0x70c01585f303fe)) (q (w 0x180424f896a8293 0x7fc0a487b692d7 0x5260e1802b0be6 0x7fe0c789ff0379) (w 0x206c295855f11fd 0x1b7c34985a30b42 0x196e171865a8be7 0x19c430dc6d70c35)))) (q (q (q (w 0xc0447fc1250daf 0x207c32d882693ff 0x6bc52a87e50f1a 0x243c3ef465b8bba) (w 0x6bc19487cf14ab 0x298e058812494c3 0x9e24d4c9a90eed 0x181c3318a6585c2)) (q (w 0x26a443b81010d46 0x5242ee81af0652 0x155c26f49a98386 0x180433786b30602) (w 0x15841ed85c30d26 0x209c0d782e312c6 0x52401589a90bba 0x19740e180c108be))) (q (q (w 0x158c4b146938dd2 0x177441381af0d26 0x19740a4802b1352 0x1ba62b182768d27) (w 0x4ac1f0834109bd 0x185c34886b10683 0x117c06086930c16 0x17bc4ed46938386)) (q (w 0x209c3498747059a 0x177432d8a611352 0x6bc0c783290622 0x70c015814900ba) (w 0x196e2c685d48293 0x1a4e08380ff0ecd 0x25fa4d4c18f1419 0x5244f34a0d877e))))))) (q (q (q (q (q (q (w 0xae26a83d70056 0x1eda0a4c3110669 0x280c3da4a61865e 0xac02e8a610292) (w 0x299c4d587c694cf 0x143c11581b70cb6 0x29a6032812a94cf 0x299c0de4a6b8186)) (q (w 0x2892536c05d031e 0xc4419a8399132a 0x29b413f83f90652 0x70c287805d035e) (w 0xacc3a24a258af2 0x90c49c881712d2 0x10bc3e6832f11f6 0x63c26a83111022))) (q (q (w 0x15dc533850f035e 0x23ee2bc827f0056 0x265441389f50e11 0x10740a48399075a) (w 0x143c02e81af11f6 0x52247dc577144a 0x23ec3da841d14c2 0x15dc015805d144a)) (q (w 0x1c24258876491f7 0xac0d78817075a 0xfc249cc8fb0bba 0x49426f80b1089a) (w 0xd6a4fac6170d62 0x11fc512c25303de 0x25dc1f883730152 0x28942b9497787e6)))) (q (q (q (w 0xfbc2d3849108fe 0x25dc050801b006e 0xcbc20e83c90826 0x143402e818f0622) (w 0x285624f8a1512ef 0x1d72512c3c90825 0x243c4104a6190ee 0x29b62ab84dc94cf)) (q (w 0x24e40d78a150ee1 0x23ac26e477191f6 0x2fc1598243075a 0x10744c4875711d7) (w 0xca450c8827065e 0x209a50ac857035e 0x285424f89771446 0x1dc42ee87df1272))) (q (q (w 0x28a23b8c1c311f6 0x63c0db827f134e 0x177442b87c712ef 0xc440c7805d121a) (w 0xdcc23f835a942b 0x10741e483f307e2 0x6f2511c311066a 0x12a43844a6f831e)) (q (w 0x288c1d6832f0f6e 0x17448681af0f82 0x299a384c311031e 0x9fc4bb857d083a) (w 0x1dc44868a150e12 0xca418888fb1272 0x1c2602e81af031e 0x93c1fa802f0035))))) (q (q (q (q (w 0x80c13681d70ae2 0x1dc64868a290332 0x15cc0ce83cd0035 0x1dc44da890d04da) (w 0xd541ab81ff093a 0xa7420e83350696 0x6dc13f8a290afa 0x63c02e890d0a1a)) (q (w 0x17453741ff8622 0x198c532875c8ee3 0x1a8e08386a30c0e 0x10743db832914c2) (w 0x7fc0e181af0afa 0x100a47dc70909aa 0x1a8c32e86e98dd2 0x15a41d689f50c16))) (q (q (w 0x243c1cc87c70bb6 0xc443db8335020e 0x25a43e346a38652 0x10f42b985db0482) (w 0x1cf41b982bb06b6 0x245c4a483f107e6 0x63c188832f0792 0x1434287805d035e)) (q (w 0x6f411586a30f82 0x1f1405788fb0aea 0x24340e1850f035e 0x7fc188818f00ba) (w 0x1412351c4d50e12 0x15ac4c348fb8646 0x245e2b18402921b 0x1a6e32e869b0dd1)))) (q (q (q (w 0x9aa374c24f0239 0x4a249cc579121a 0x261e18189498dae 0x27ba4bec97d0ce9) (w 0x27e24dac58305c6 0x19cc303c6070d72 0x136c1c0886093df 0x1a6c30586b109be)) (q (w 0x16044d94381820e 0x102c2ed8861875a 0x17ec3448381100e 0xb5c16c81e10c9e) (w 0xc0c17e8239046e 0x15f44da881713de 0x119415d87b504fe 0x1e2428781af0652))) (q (q (w 0x1a8c40a880f0fc2 0xe060e187090056 0x63c0db82c30bdd 0x17ee07f87648bdf) (w 0xe043a285ef0f69 0x1a8c408805d0622 0x6544ae43818056 0x1b742cf82570a56)) (q (w 0x1a6c30582b50ca6 0x90c52c81070abe 0x1a8e2df85e68c9f 0x20524aec2b50b3d) (w 0x6bc28687090c9e 0xac1c087cd0652 0x30c095464f8386 0x272c52689cc9367)))))) (q (q (q (q (q (w 0x1740c784d50622 0x1ed40db880b1022 0x2bc3278807065e 0x1c24015850d102a) (w 0x3d424f84128057 0x20924e5c4db0c9f 0x1740a449cd9436 0x1c242df8a3e93df)) (q (w 0x286e2b085a0942b 0x19bc17e4a3f84b2 0x19542ed860105ae 0xad44aa82590b02) (w 0x25ac32a4a4d817e 0x2fc15a8259149a 0x10744c4496b88ca 0xc9c1f9498993de))) (q (q (w 0x94c281800b01b6 0xf242be85730382 0x63c1888335083a 0x148c29481bd00ba) (w 0x26240f681ef06a2 0x27be286805d031e 0x1eea526c9fd0b41 0x8d429581d70a06)) (q (w 0xc0c2cf8061032a 0x19b436e812904ae 0x1a6c30586170ca6 0x298615a8243020e) (w 0x6dc344893f06bd 0x1e3440f87b70692 0x227c2ba8a610fca 0x2934226846108a2)))) (q (q (q (w 0xb642ed85690b02 0xc444fb82d705be 0x1740d7818f0652 0x70c015850d0a1e) (w 0xe64197837d056a 0x1c2426a89ef0bce 0x27d244fc02b0702 0x1a6c530860b0aea)) (q (w 0x41c1d683bd0abe 0xca4197874714b2 0x70c015850d035e 0xc441fc8334927f) (w 0x27d432784dc93df 0x1cda327c3c90d62 0xb8439b49f581fe 0x182c32e89f504f2))) (q (q (w 0x1d1c20e83ad0c9e 0x1740d7893f13de 0x193e44f81c30056 0x10741e489cb04ed) (w 0x1804413865d0d66 0x194c32a8a590c16 0x25ac4aa82590abe 0xad432780bf08ca)) (q (w 0xac28781af0652 0x18060e18243142a 0x49430f891f04b1 0x127c20980f50c17) (w 0x1d5415980bf11d6 0xcbc20e83c91312 0x214c0e182430056 0x12ac3ba464f8e12))))) (q (q (q (q (w 0x193c4128a19113f 0x70c0d783290c02 0x237426e46018e12 0xfda475c4050c9f) (w 0x296c475491f8646 0x18043e78107075a 0xcbc1c081c30652 0x19c503870e927f)) (q (w 0x71c45a81290eaa 0x7c40de86170ca6 0x1a6c2ca822b0dd6 0x41c52c85d30bb2) (w 0x6bc4e689a910ba 0x15e43ee8825031e 0xe74197893f015e 0xca41ab83990722))) (q (q (w 0x1c240e1850f00ba 0x280c19a40af8702 0x217c3af41c38622 0x137c35c86bb0ce6) (w 0x1f7423282bb075a 0x18043ec89890e7e 0x2bc0e183810e12 0x28fa015c05d0056)) (q (w 0x4b2057c6e50cb2 0x1f7c48787cf065e 0x1f640de85dd03d6 0x15dc14082830fba) (w 0x63c0d7842b0afa 0x143402e83110652 0x1fc1dc41c38056 0xe060bd808d012a)))) (q (q (q (w 0xaa300c8e109bd 0x177452a470991da 0xca40d787dd0f9e 0xac384857d084a) (w 0x1edc48787c6916b 0x6bc4bb85dd084a 0x109419a83570652 0x1740c788a70afa)) (q (w 0x20fa470c3110056 0x143418887c5133e 0xcd41ab88b511c2 0xc44384857d084a) (w 0x70e0e1802b00ba 0x1f3c1cc899514a9 0x109414083350fba 0x6bc0e185770af2))) (q (q (w 0x143c02e83110652 0x117c46141c38056 0x117c15148b58196 0x2386212857c9187) (w 0x15f2487c06d011d 0x28cc280493f8856 0x14124b5c531137a 0x94c00581a9064a)) (q (w 0x25ac1ad858f0ae6 0x25dc1e7835a92ef 0x7b409687bb12d6 0xa0c0de81e303d6) (w 0x1094197857d0aee 0x143402e8311031e 0x4b60e182550056 0x8ec38280730129))))))))) (q (q (q (q (q (q (q (q (w 0x1c124b5c301046a 0xacc11d874702f6 0x19b44b589690602 0xb8c4ef865d0dd6) (w 0xe741c889ab0486 0x6bc02e8311066a 0x276c09681c30056 0x19760968329035e)) (q (w 0x1dda4b5c2ef1161 0x272e4e3897785c2 0x1ddc13dc11304f5 0x17744138243075a) (w 0x1f1a4e6c1c3035e 0x15e44ca89db8506 0xcd41cc865d139a 0x143c02e8311025a))) (q (q (w 0xa0c3e2412d8056 0xac212865d8afa 0x44c3ba49cd825a 0x20541df8a5713df) (w 0x4b432e802a93eb 0x197421589f48cbb 0xac1218329035e 0x4b44e688250386)) (q (w 0x117c49389e4825b 0x32c11641c3877e 0xb844e3465d857e 0x238e4718256924f) (w 0xafc50049cd856a 0x281e141893e93eb 0x2586188832f12c1 0x285615382a50ae5)))) (q (q (q (w 0x259a50cca410259 0x259e15a824305c2 0x6bc52b81130eed 0x205c41383bf0652) (w 0x1aec0574a338486 0x1a5e4f280cb0d2e 0xca41df84ab13b9 0x17ca51fc12d08ba)) (q (w 0x28fc2f9c2b513f6 0x27ee096845d0a1a 0x1a0e1a486830d59 0x17ca356c079121d) (w 0xa6c16945f388ba 0x5c40b58203121f 0x63c5224a3f8126 0x14ec280876a9483))) (q (q (w 0x1ab41928a3f00fa 0x9542cd818f12ca 0x1c400d407d87ae 0x1cdc1d681c28d5b) (w 0x117434b496582f6 0x1f234bc2b5077e 0xd2c1ab805d0622 0x1a5c39b839d0722)) (q (w 0xd2c1aa849912ca 0x135402e8311066a 0x27ec2f983d70b36 0x1f6096850d0056) (w 0x1ae435d86730605 0xecc37a449989be 0x1a5e22e86b909be 0xb5c17f823b0de9))))) (q (q (q (q (w 0x16044ee849f0bb6 0x1aec33986e50b42 0xca415a807d0d2e 0x17cc1df845d0a1e) (w 0x14340968a1913f6 0xbfe4e7840280fb 0x24fc01582830eb9 0x259c03e802b0eca)) (q (w 0xcd203ec12d035e 0xa0c3da45f38732 0x15f234bc4250afa 0x2040b446b98506) (w 0x197c13c82e10e6e 0x253436f81550dc2 0xd6c07a812f0232 0x16042c984130b42))) (q (q (w 0x8ac16985db0ad2 0x29040de81e303da 0x166c0c781af0506 0x1974058857d084a) (w 0x109412a8243045a 0x1d720b4c45d056a 0xa0c26d88c9124e 0x127c22e81af0afa)) (q (w 0x109402e831102d2 0x256418f85da82d3 0x6f40f6822b12c2 0x63c49f83c90506) (w 0x1354287805d0622 0xac212812d0b36 0x5a434b422d865e 0x286403e832f045a)))) (q (q (q (w 0x1f6096802b0a1e 0x15f20b4c2810af9 0xac212822d91da 0x296c4ea431f80fa) (w 0x1b7e03e87088d2f 0x1f3409683290d2d 0x1f3c01586df127e 0x1ab203ec07d063e)) (q (w 0x1a5e13681d7049e 0x202a356c1b70f69 0x1ab428681bd133e 0xcd41ab812d0b36) (w 0x1f402e831f0622 0xac36f893f031e 0x6f411589388d5b 0x2432384c18f1452))) (q (q (w 0x21842b948c98b36 0x218622e893f07aa 0x2c19289a10355 0x6dc464826d10c2) (w 0x24fc28681e30456 0x1c2435682a906aa 0xcd41ab834b0732 0xac0c788a7063e)) (q (w 0x13542cd86df00fa 0x4b4188805d0a1e 0x81c10186968357 0x179c2ed829703e2) (w 0x1c240d581bd053a 0x229c19a83570732 0x63c18f86df00fa 0x1354287805d0622)))))) (q (q (q (q (q (w 0x1f6096859b0056 0x6f40d5c2830af1 0xac02e818f053b 0x160c478431f80fa) (w 0x15da34bc4a906af 0x10942bb46ad8856 0x1b7e35689ab100e 0x1c2650285f30bb1)) (q (w 0x1b7c40b48618622 0x10343db46df8d5a 0x1b7c2bb8329084a 0x6dc02e822b10c2) (w 0x143c015807d063e 0x28cc3ef412d825a 0x15dc21285790502 0x8ac3568861025a))) (q (q (w 0x174015807d063e 0x10b42bb402b8a1e 0xa72096c83500fb 0x63c09688610456) (w 0x8ac384412d80ba 0x174188818f037a 0x14ac2818828837b 0x1a6c37586dd0b3e)) (q (w 0x20643e88107056a 0xefc52c422b8e4e 0x206c40587d3053b 0x25ec4e3431f8e52) (w 0x1b7e504871d056a 0x14ac36f89f70f9d 0x176416b831f0a06 0xcd41cc8391073a)))) (q (q (q (w 0xc44194822b084e 0xefc40a431f8aee 0x1f74412842714b2 0x15dc18f87331066) (w 0x6bc2c0858d06be 0xc7e02e8329031e 0x9e219ac8d704b1 0x174a1cec30111ee)) (q (w 0x71c0e0831f0be6 0x26a40de8931036e 0xc44287850d0056 0x2204092431f80ba) (w 0x3fc06385d984f2 0x13243b487d11012 0x1b7e21088288be7 0x174c2948a4b0aee))) (q (q (w 0xb5c50181af0be6 0x10842bb45f3940a 0xcbc2f987270e13 0x14340de8931063e) (w 0x6f62bc802b0a1e 0x1954370865f1395 0x209c14e8816863f 0x15dc14ec421084e)) (q (w 0x24c43e345f38652 0x1cd441a85f30fbe 0xac09681bd035e 0x2964413412d8a1e) (w 0x26241f8832f077a 0x2fc40b87570912 0x6bc12c88790162 0x217415a88570652))))) (q (q (q (q (w 0x4b401588350bc6 0xa740d7831f0486 0xac41a8329035e 0xa761ba8502837b) (w 0x1cd421689db0af9 0x6f60158835037a 0x1d5a18fc42d02d1 0xe4427845f38912)) (q (w 0x15f413f87c690c3 0x229e0de87df1103 0x1d5c464c0c114a5 0x209c40b87c70bde) (w 0x1cd44538421084e 0xca40de87df063e 0x20d442b805d0622 0x262440441bd8056))) (q (q (w 0x20bc05f80c70e92 0x23fc18145ef8056 0x23de1708768914f 0x197247fc3c907e5) (w 0x44c3b4465d88d6 0xefc0d7824314ae 0x249e4cf8828921b 0x24fc404890d0fa2)) (q (w 0x20bc28683291286 0x178440c87b90bba 0xc44015812d037a 0x157c0ca822a921b) (w 0xad41218a5904ae 0x1a6c37586530fa2 0x8ae40c8727020e 0x243411581ff14bd)))) (q (q (q (w 0x20cc2868329035e 0x6f42f087b90bba 0x249a115c02b025a 0x20bc286831103fe) (w 0x6f42f087b90bba 0x1da20ffc02b025a 0x19bc2f0850d90be 0x17bc12c86550dc2)) (q (w 0x7fc3e882b50486 0x8ac19785dd1066 0xac09681bd0bc2 0x1c9c4a188e083ff) (w 0x1784015822b03fe 0x15f2096c12d037a 0xcbc21741bd883a 0x15ac100826883ff))) (q (q (w 0xf6a115c2050b6e 0x13ec28a45ef88d6 0x1a6e2a481f08cab 0x216a486c4c70821) (w 0x17d42d049278b06 0x17d6060858308d6 0x15f249cc39b0aa1 0x12f443649438842)) (q (w 0x130c23e84f2929b 0x16e42b5826a92b3 0xf641ee844d0162 0x25964c6886e92c3) (w 0x14424b3c41b1449 0xefc40e497b8a7a 0x25944a64989901a 0x14524b2c113097a))))))) (q (q (q (q (q (q (w 0x3a41f9499f80a6 0x272e2b782689357 0x26aa4eac56f04d9 0xdbc27a49db8792) (w 0x17f62fe800693bb 0x22aa4fbc4c9082d 0x7ac16a48ab85d2 0x281647985c693f7)) (q (w 0x104a504ca4704d9 0x11ac4554a198992 0x19dc33a48ab8576 0x28964c684008ceb) (w 0x17d2514c5830b41 0x121c1f845f5877e 0x17be06585ee9467 0x140a51fc4fb0a21))) (q (q (w 0x19dc31a4a41840a 0x15602a89be8c6b 0x1662129c19104a5 0x14942a745998a52) (w 0xcde18883368a9f 0xf5227ec31509f9 0xc3c19243d58626 0xc9e1878326864b)) (q (w 0x15420dfc18f037d 0x148c29c45518a4a 0x14ee291853a8a73 0x6b20d4c18d0351) (w 0x63c45b41ad831a 0x19fe152867e916f 0x24e24dfc41f13b5 0x61c0d949398a4a)))) (q (q (q (w 0x151628e85448367 0x65a27cc51f09f1 0x44c5324197830a 0x8ae165822a93b7) (w 0xe224d1c5231345 0x11944fa43898972 0x20e00a808293eb 0x1a2fcc5f9000d)) (q (w 0x17dc00345f18be2 0x17de32381e0800f 0x782323c64903c1 0x199c14a41e18c9a) (w 0x19263408348852b 0xd22326c6870691 0x1a2c1a446678d12 0xda634683688693))) (q (q (w 0x13e21c7c68f071d 0x1b0427c46818d7e 0x1a1e367856489f3 0x1592344c6d30ac9) (w 0x1bac31845658da2 0xe3e375838e8c63 0x1a1a14ac6e10529 0x1b241b446878dc2)) (q (w 0x187e35d861e86d3 0x18ba319c6bb0c65 0x1b642fb462f8cee 0x192636c86488bef) (w 0x191a2f8c6db0be1 0x1b5431c46478db6 0x190636a86408c73 0x1a33bc6d50d01))))) (q (q (q (q (w 0x1b0c0f040078d86 0x1936361864c83c3 0x189a306c6af0c19 0x1abc35546278d5e) (w 0x17e635785f88d03 0x183a333c6af0ccd 0x19ac31e460f8cd6 0x18a633586288c7b)) (q (w 0x6a322c66b0c89 0xc4c00d435386a6 0xc3e187801a8627 0x6a335c7830035) (w 0xc1400d468b8ff2 0xc46188801a860b 0x6a18ac3150035 0xd6400d434d869a))) (q (q (w 0x1a363d9801a86b3 0x6a347c7ef0035 0x200400d46ab8fc6 0x1aee402801a8d5f) (w 0x6a35fc7e70035 0x1c8400d46c18fe6 0x1b263f5801a8d87 0x6a367c7cb0035)) (q (w 0x1d0c00d46d18e02 0x6600c835a8037 0xd6a369c78706b5 0x541ad400f801e) (w 0xd6e3d086d2802b 0x19fa27ec19309f9 0x60c335467f8322 0x19ae3cf868a8307)))) (q (q (q (w 0xc52182c7850609 0x62c27c43158326 0x62e0c5867689f3 0x1a3a33bc77b0d19) (w 0x1e2c355468b8f2e 0x1a3e3d486ae8d1b 0x1afa355c7ad0d75 0x1e6c36046af8f1e)) (q (w 0x1afe38c86c28d77 0x1b3a360c7930d91 0x1be436846c38efe 0x6e39d801a8d93) (w 0x1d52041c0090105 0x1ff2367c2b3056a 0x213c00780150032 0xb8408982748da3))) (q (q (w 0x1b5633282748da7 0x132c00a46d98de6 0x8342dc46db898a 0x9b2375c5390dc3) (w 0xbc237cc19f049e 0x16344ca85d70462 0xf1c1968a2e8e03 0x1b4a390c401080a)) (q (w 0xaec39f473b8486 0x1bac2da4743856a 0x1e0e1e6830e8dd7 0xb8412183351141) (w 0x1e1e2958862866b 0x26723cfc03504d1 0x27e23d0c3c30782 0x27f42d147b388ba)))))) (q (q (q (q (q (w 0x1f8e52183e08f97 0x1f9e22f80c10256 0x247446c893b04b1 0x195e32b86948fd7) (w 0x28ba34ac58d0bad 0x128c49a47ef81f2 0xe9c1d583488fe7 0x129625284da8ff3)) (q (w 0x136a400c4ad0691 0x113c25187f31196 0x218e1258274900b 0x128c26d48cb81f2) (w 0x12924cec44f126b 0x3dc09244a5889e 0x21cc1ed49fd816e 0x1acc35888d91152))) (q (q (w 0x1334368487389b6 0x29162b182749487 0x185c46c887f07b6 0x291e07f81250c32) (w 0x1dca525c5910b71 0x12c43b94a4d85d2 0xb040f0866894ab 0x19a600386128583)) (q (w 0x171a49ac4531269 0xc1252dc2ef0962 0x1d8252fc0dd01e2 0xde42dc4a6185c2) (w 0x29c607883f094cf 0x9ca539c0b30bf1 0xeac26f4a758ac2 0x1fbe08187ee8757)))) (q (q (q (w 0x5d253bc0ff04e9 0x22a444c4a798c6a 0x1af435886651133 0x29f622e84de94f7) (w 0x146c290859f10a1 0x2a0605883f094ff 0x1682541c5210b39 0x86c2e145878b0e)) (q (w 0xc1c1ec421b842e 0x14742e14a858616 0x29d410d4a878a42 0x269a10dc217042a) (w 0x29d60c78525045e 0x85610b821504f1 0x168a541c51b1505 0xabc2c34a8983ee))) (q (q (w 0x19a633480d08b0f 0x1aa405b80b308e9 0x2a2e342864d145e 0x2a36137856b0b71) (w 0x86610b821902f1 0xc3a547c3c907e9 0xb6c17e4a918072 0x543454a93855e)) (q (w 0x2a2254ac00f0032 0x187c09241f983f2 0x2a460c68a909513 0x127254bc58b0b85) (w 0x1aba24ec3f306e6 0x208400c800f002a 0x19b445485c49533 0x2a7633a82fc9537))))) (q (q (q (q (w 0xbf254fca9b05f9 0x4aa550c61b0ce2 0x22a42e346d78dae 0x281650283009547) (w 0x2262552c5910b75 0xc04336889990fe 0x2aa646f84de954f 0xfc41f98373064d)) (q (w 0x2ab600580dd1557 0x472557c96f1451 0xc9a558c41100b6 0x284417e4ab3801e) (w 0x12b425186669423 0x12b42518684956b 0x2ae655186b0956f 0x2aee1e4841d07e1))) (q (q (w 0x136a477c5dd11dd 0x6341344abd88ba 0x219426e4abf8322 0x15b428a4ac18256) (w 0x21fc13a4ac38832 0x3741884ac58cda 0x14bc4628302958f 0x93413748c58572)) (q (w 0x226617188989593 0x1454288822f14dd 0x19f630d867c9597 0x2a9a27ec52709f9) (w 0x236c1ed4aa785c6 0x1e7c1354acd89b6 0x2b3e118854e8f3f 0x136a533ca6711dd)))) (q (q (q (w 0x2ac42094ad191be 0x2b4e21e85989563 0x57256ac3d10625 0xba45024ad78c5e) (w 0xe542a84ad98962 0x2b7654287e095b7 0x9d256fc4af0ee5 0xc9a570c0ff05c2)) (q (w 0xb840bc4ae386ea 0x22dc0e84ae581fe 0x6bc11a81d4916f 0x2ba625784dc95cf) (w 0x2992575c4cd0821 0x4b42894a6581fe 0x2bbe2df851115db 0x11e4050800f0621))) (q (q (w 0x16c1f783f3090a 0x2bce212857a95e3 0x15ea57ac0e104d5 0x7ac17a4af78bc6) (w 0x10b457b42f385e6 0x2be649683de85eb 0x267a57dc06d0775 0x157c200499f80a2)) (q (w 0x237646e840095fb 0x26bc3764aff89b6 0x12ac57f49af8b06 0x104c1cc83369603) (w 0x2c161e884151607 0x2c1e09d804f0281 0x144a445c88b0b45 0x1372584c5110056)))))))) (q (q (q (q (q (q (q (w 0x13ec2814b0b8956 0x2c3e43e8400961b 0x1052588c4fb0a01 0x157c5874b138792) (w 0x272626e89c90d62 0x1702587c4fb1611 0xe241c745c18a7e 0x22a443e853f0656)) (q (w 0xe3e20d88e88713 0x128458ac3c515fd 0x14b43e54b1788a2 0x7e418147cb88c2) (w 0x62413941f98572 0x41c2014b19830e 0x4a403386fe9637 0x13ec2b94b1d82fe))) (q (q (w 0x2c8614187b0963f 0x90c12c4b238ff6 0x2c9e1718802964b 0x104a544ca890cb1) (w 0x2c8c2238445023a 0xad42dc87fe9647 0x1a6430488790552 0x1c7c3f080c707ba)) (q (w 0xc2c212841d0aea 0x29c5914b29860e 0x111c2248b290826 0xfc2591c43f088a) (w 0x1ec2594c3ef006e 0x2cb63e48b2b84fe 0x1f8c0924b239646 0x2cbe060845f0fc7)))) (q (q (q (w 0x104c053811f0239 0x200a598c447088a 0x2cd62f08b33955e 0xaec59a85d71665) (w 0x11ac0a782a105c2 0x1d84222844902ae 0x50457d84f09667 0x1d0406f817d15f7)) (q (w 0xd5457b87ff1666 0x2ca43f08445069e 0x2442599c447087e 0xbbc0ba49119472) (w 0x221c25886f30c6a 0x2cd659188e0910f 0x28da59bc0a70239 0x18434c81d50cea))) (q (q (w 0x30422f87e707c2 0x1ffc1668868946f 0x3fc4e188870f92 0x1d040a58761060a) (w 0x106419b802b146e 0x2cc420e87e1166e 0x50c1838b350e3e 0x2c8c222844706aa)) (q (w 0x2cc251bc2e30f62 0x2ce651b87e90842 0xc1459c8b330e3d 0x1fa42108413014e) (w 0x2c8c2228447146e 0x2cd4598871e946f 0x19fc58f87ec9647 0x2a12598c4470892))))) (q (q (q (q (w 0x2cce22e89f911b6 0x2cc449885dd0ffe 0x200c3d88355066e 0x1f8421087e9146e) (w 0x106251bcb23083a 0x111c59a8a37166e 0x11745424a37888a 0xb3413f88669647)) (q (w 0x52c3e487b1060a 0x223c3a080b1018e 0xc1c59187ff165e 0x23643528621020e) (w 0xc241858b1b0d3a 0x93c5484b2f8fca 0xc9a598c27104d6 0x1d82193c00b0df2))) (q (q (w 0x2cde1218b358da6 0xc2c58d86a50cca 0x2cc41fa4b398612 0x295c0d781d29677) (w 0xc9c548826d0482 0x297c09480610f62 0x2c6c35286211656 0xfd408383090616)) (q (w 0x1f8459c87c914be 0x10fc223834f165e 0x297c1f843278fca 0x9045704b2f884e) (w 0x1d84182819d04da 0x49406087410296 0x10fc59787e10f62 0x2c45294b39888e)))) (q (q (q (w 0x2cbc3f08b2b1672 0x1994083843f088e 0xc2c58d86a50c42 0xfc2597c7e90612) (w 0x2c406387e1084e 0x1fa459787c9024a 0x2c6c3528621064e 0x10fc223830b0612)) (q (w 0xc02193c7e5020e 0x226c2034b2f85c2 0x117c1f04b39897a 0x28c1824b3d8182) (w 0x12a4171889a967f 0xa0459b87c89683 0x2cde35286650af2 0x2d0e20181130ec1))) (q (q (w 0x1c7c1858309166e 0x2cde51b87e5064e 0x2c8c348887d1685 0x2cfa5a1c30b0612) (w 0x111c21583f11652 0x17743ff4b45887e 0xc2445a8b431006 0x2ba45acb450fc2)) (q (w 0x1ffc3a1846b15f2 0xc2c45a87e90bc6 0x1f843e48741060e 0x39406f8b37168a) (w 0xc9c38f87e50162 0x28842e148b5946e 0x19bc37686dd05f6 0x90c15a86870d9a)))))) (q (q (q (q (q (w 0xb8c2c1830d0616 0x1d8445587409443 0xa0457d817d1157 0x200c3ff8a210f92) (w 0x5d257cc5e10bc6 0x1a9431a87610226 0x200c4bf84a905c6 0x1fa45a187ff0bba)) (q (w 0xc2445a8b3715f2 0xd3c1aa81430616 0x1f843f2843f088a 0x28dc193871f168a) (w 0x1fb429e8b0e916b 0x1bc43f88af98b8e 0x25fc25482e31326 0x2d0c3ff85dd1006))) (q (q (w 0xc2421687e9166e 0x2d143f087e50616 0x2bee51b83270e3e 0xc141e988c30e81) (w 0x1ffc2ee88b51006 0xc2c1848b371686 0x1f9421f84450892 0xc9c38f8b450fc2)) (q (w 0x1ffa461cafb146e 0x178c1e988031156 0x22d459b83050bc2 0x2d143f087e50892) (w 0xc9c38f88c30fd2 0x111421f8afb146e 0xc2c1848b1a864f 0x10fe53c86a487a7)))) (q (q (q (w 0x11ac5424445880e 0x22d649082589157 0x2c02461c0e7167d 0x10a44604a378226) (w 0x29e658d87e49183 0xbf2542c0ff0ec1 0xc9c3fd4afb964e 0xc2c18488ac864f)) (q (w 0x9f40cf8270915b 0x2cde15a82fc964f 0x22b42558113087d 0x2cfe3b082e1087f) (w 0x131c4304b438286 0x206040889490c3 0x44c18583091671 0xc2c18484449673))) (q (q (w 0x2d160658258888b 0xfd2105c20b0351 0x3b41824b4789fe 0x1b543524b498146) (w 0x2d2e44985b88dab 0x17742c68151092a 0x25fc254889a969b 0x2d3e1858309020e)) (q (w 0xf24594849502a1 0xc145a787e5083a 0x2d365a6880305c6 0x121c59485691695) (w 0x2d2e18285e3084e 0x125455d8b3f0fc9 0x2d3438f815101ce 0xc140a18b4b0fd2))))) (q (q (q (q (w 0xb34595879e967f 0x191c31f81b29697 0x271c2c582b10436 0x22a436682fd0602) (w 0x1a6434886750cca 0x1fd43c0830b07b2 0xb8c1868307000a 0x2d2c3e480058486)) (q (w 0x199459a421b82a2 0xf643f286990f03 0xc2c1218577084a 0x1e7a3fac5dd060e) (w 0x1fd43e482cd0502 0x69c0d185388f3f 0x3ac13788ef14ce 0x68e2c685dd059a))) (q (q (w 0x14e60638a850fc5 0x1e7c38f81a30f92 0x544183821b1006 0xc2c2c086cc8347) (w 0x7443d8421b861a 0x277c18081af046a 0x16e42ee880305c6 0x21e403082a90436)) (q (w 0x199431086090256 0x1a6434881950cea 0xc2c06383dd124a 0x4e210dc243060e) (w 0xa606f81710052 0xecc11d84b11235 0xa40bd86ff0ec2 0x86c38f8305084a)))) (q (q (q (w 0x1fec2ee880305c6 0x13742ab85c68053 0x19d435886f10602 0x12a4352887d1326) (w 0x18cc0ba46ff941a 0x9d43b086630962 0x1bfc3f2802901ea 0xb8c12181430612)) (q (w 0xa63fd85dd1006 0x1bfe2dc859102a9 0x1f2444983270052 0x5440d1844d1696) (w 0x1fec59f87e1060a 0x123c37f4029864e 0x1f8a0d1c8930bc6 0x1f9438f81070182))) (q (q (w 0x1bfe1838421085a 0xa43f481a302a1 0x552014c7fb064e 0xa61938029054a) (w 0x68e20983990829 0x104a152c26b0f91 0x29ec26d479f883a 0x1d8440182e101fe)) (q (w 0x127c26384cf0fd2 0x265400288028fc7 0x1e7c1cd87e10aea 0x1fd63f184130832) (w 0x224e55d821b0fc1 0x1fd659687f5089a 0x1f8c3cf85390fc1 0x29c0568307089a))))))) (q (q (q (q (q (w 0x1f2444987f70032 0x2b405187f504d6 0x1fdc00c80ab014e 0x1c7c21281a28a73) (w 0x2b43fb80190a72 0x17742694539814e 0xd2c2dc87e38bc6 0x1fd605380ad0826)) (q (w 0x122c1bc88ef09a5 0x2b421284130fea 0x2cf2449c34b014e 0x1f843a084db11b6) (w 0x122c24884970fd2 0xa9246dc307089a 0x1fd43f085750436 0x2ac05185b91576))) (q (q (w 0xa923fac8930e3e 0x200c20980050aea 0x1f8447785b7093e 0x1134248837911b6) (w 0x14e4449871f0fea 0x2ac05380ad0146 0x14e6140826a854b 0xc2415188d31005)) (q (w 0x572151c44d0616 0x32c315c2590c56 0x14e43e482430566 0x1d043f088c90e3e) (w 0xa8c3f4848f090e 0x2ac0a18309089a 0x2ce43b042a38146 0x16e42ee88030feb)))) (q (q (q (w 0x1d82151ca610546 0x29840a187e9087e 0x123c37f87409127 0x109c2dc87e1089a) (w 0x1f9415188930bc6 0xb8c3fa42a3854a 0xa9438487e4854b 0xe6426942a58bc6)) (q (w 0x1c7c2128413082a 0x1bcc31a817501fe 0x12c459c85c50fca 0xa943f488030ec2) (w 0x29c056814305c6 0x124455d42a59006 0x1fd61218a768dff 0xa8c2c0858d0549))) (q (q (w 0xa962ee86948547 0x1b4c33189931159 0x54c16687c90486 0x15da449c29b0ec2) (w 0x104c20a83990fc6 0x1f9405380ad084a 0x19623f1c2a31126 0x3fc43c81750c66)) (q (w 0xb343b087c905c2 0x6437f87e102a6 0x104c20a849f0732 0x2b405181430fee) (w 0x1bfe14d82a9014e 0xb340b2821b0f91 0x117c56b86989127 0x224c3a080c1167a))))) (q (q (q (w 0x108420e87e90fc2 0xaa40a183070dfe 0xb3446487408dff 0x1a9430488790f92) (w 0x224e154830907a6 0x1fa20a9c29b02a5 0xfc41708427087e 0x1f840a981650ec2)) (q (w 0x50c37f87e51126 0x1f8c38f80ad0146 0x1fec19380290546 0xafc05f862a8053) (w 0xdcc1f940a38486 0x2aec20e849c82a7 0x54c1f842a38792 0x1ec44ad81d482a7))) (q (q (w 0x18ae09480611656 0x18aa24ec49d07e1 0x41c3108675035e 0xc241858b1b0d4a) (w 0x1f2452f82a30fca 0x1ffc23281430146 0x295a315c7410fd2 0x2224083862b1436)) (q (w 0xc241858b1b0d3a 0x1f2452f82a30fca 0x1d043f484650146 0x1ffc15d81430ffe) (w 0xa38e82 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,572007735915733045),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,139098623885379),(21,1121523314164293729),(42,13825794191),(58,16912449599),(61,66497856775238581375606917),(62,140754200305817),(64,544759511306622050728527675525),(65,38884340957047103400135936313234882695),(81,41875732741879191178440467872513286169),(87,15790975927630359339028),(150,1121523314164293758),(164,117661570228358),(169,972894631594926228),(176,102265387180181),(180,136903694655641),(193,80273342496803),(197,26643030082),(203,160531650748420),(209,972895731106570390),(212,810742502202318980),(213,140754199847065),(214,1026919682631049348),(217,161631296610310),(222,136903627808952),(223,126455515504774),(225,3579060210201847570461),(240,14794766160564486242338),(252,1711543788650594349),(255,69823731201487537983512728),(261,1067452079008948356),(264,227057674731558),(266,170427591024662),(268,10551960975468025602070),(269,76473745560012654419288089),(277,9445872477612233072813),(278,136903694426164),(297,102266662445202),(317,3579060207451055112223),(329,1270082716897075218),(330,126035017979635242799349786),(334,1031448573240713380),(338,1148557009912316094),(352,2515281252579394438835855339831324),(353,8633927506343123763357),(359,9335106447525364908189),(377,2080959),(378,1139547610023395481),(380,169878707732528),(383,1400667318371532822),(386,80273342496835),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(399,136904298635417),(402,116561924366468),(403,120406926213187),(410,391846156487090196),(411,126457663250566),(416,871612556682188538033276657684),(420,15053020595190753755202),(422,923326993851793540),(425,932334193106534532),(427,210015244755038),(428,986377388634980484),(429,119860593524899),(431,1148555905367113890),(434,14020088513049064480837),(436,128452353245149422426816524),(448,554659403773521579766935830664),(452,15237582613719651319887),(454,1153060609606778941),(455,1013430876867567764),(462,34088081997846),(469,193520556802125),(489,188022327369753),(490,981902380739747986),(518,4686035998007800537158),(539,1878030185027371028),(543,3579060200305034780698),(546,28412966796187873042448406),(588,436899746759016496),(590,623989487689483388551901184148),(594,1585320401255964703),(620,1535780805556273232),(636,27112792130),(638,15436906723),(646,175936893616188),(668,9187325324955051303060),(669,138554371571884),(674,1648386740299874350),(679,131407076245678),(680,139654017433774),(690,1927607717301207090),(707,208915598639163),(716,1144052860663316666),(724,3481929),(736,1720444884831944783),(741,1157563659545469103),(748,279244069295800340),(758,14351864145614343290884),(759,12544348966810663952413),(760,14499438098204019703812),(761,9371959420870940672028),(762,38388006850642804537008153),(763,14352044302795457003554),(764,14942159955973048942596),(765,116553869893655),(766,15089733908562725355524),(767,623997044066210344282984095880),(768,176478126571600),(769,3579082725447514095624),(770,810733700538114069),(771,28790497372),(772,3547445),(773,2213848007114865426452),(774,3318029),(775,3350799),(781,3449113),(783,3514649),(784,3547417),(787,3318043),(788,3350811),(790,3514653),(791,3547421),(792,3383583),(793,3514655),(794,3547423),(796,3252517),(798,3350821),(800,3252519),(802,3350823),(803,14499618255385133416482),(804,14352044320389790793794),(805,14610298719827390726178),(806,14794766178158820032578),(807,188572754493520),(808,15089914065743839068194),(810,127008962560166),(811,4612100396326377136148),(813,1153061709319880894),(814,562996686222671901),(816,3449143),(818,3547447),(819,14942340130748496445506),(820,1703885830509216145507382959587332),(821,80273342496875),(826,3547457),(827,92368775725188),(830,18858098736),(831,12081062043),(832,3318109),(833,12950091770787864870978),(834,14610298737421724516418),(835,1878068121400131634),(836,1945622115810689074),(837,125354124558468),(838,954843394345042004),(839,1134987379439861884),(841,14361501719),(842,1153061709319749822),(843,1720444885033295959),(845,77077839598069161934553250),(847,3449175),(849,141304157438079),(853,1143994578694602878),(854,140754200207513),(855,963850593599782998),(860,136903694557337),(861,126453636186244),(863,684627416702812184),(864,1008886589873487968),(865,810728206269186100),(867,3481969),(868,657604719426961424),(870,1860053722890649650),(871,138548934582325),(872,136354073264332),(873,170430141186079),(874,188570405322774),(875,176473294143496),(876,210560637878294),(877,9408893443614701092999),(879,1121521666105204832),(880,9445872513899875238061),(884,815249949046530182),(885,9445872513899271258316),(892,8449437547607555735699),(896,1153061709319749818),(900,140754200305879),(912,983027757818548724375484547076),(925,170430141210655),(929,98966516506685),(945,80273342496798),(952,109413085282471),(960,238050106433586),(961,7859263343234412232836),(963,76473782579671962967580725),(975,9187478466036428849302),(976,2150145892881844370974053398265860),(985,193522435891285),(997,68725986926652),(1011,3579051193653321211912),(1013,15384967400829514850324),(1015,14647012050794166018052),(1017,1720444883154198590),(1018,1396149972902338585),(1020,15053020599039849799746),(1022,136349240836228),(1024,1010197459362789713817104908354),(1026,572010485097603134),(1071,21475328031),(1072,68010194893611054185111712),(1073,170428463235091),(1074,2892057),(1075,6936804533563372503173),(1076,6936804533563372576901),(1077,1720444885033271358),(1078,1720444885033271327),(1079,1540282755446382614),(1080,114860497212369227316109380),(1081,38386973864503724162400276),(1082,3468379737509561810952),(1083,12618009843414641926169),(1084,1387155418501259289),(1085,9408812373322977894598),(1086,3383639),(1087,3383607),(1088,1144051209046761598),(1089,279252315633008660),(1090,382840056743927830),(1091,4686035998004041957398),(1092,3416445),(1093,4612172460519632535612),(1094,130857387319462),(1095,153937466564628),(1096,1153061708313116883),(1098,66498963579883003948712076),(1099,2810137),(1100,227057674731542),(1101,1544804497485185046),(1102,1540282755446104086),(1103,1134975282328625239),(1104,1396163717401845791),(1105,1153061709319864540),(1106,1531274456680013844),(1107,270242367599198228),(1108,3383679),(1109,1531292598487506973),(1111,1540278907021344799),(1112,572004987136622623),(1113,11363464594523139842073),(1114,1535760461839351828),(1115,69520282076803788751044742),(1116,1148557009912430812),(1117,8707854093673433104436),(1118,136903694655657),(1119,8449437547607555883144),(1120,8302025742199402438809),(1121,7859011117465151258691),(1122,68725651144749),(1123,1153061709319733436),(1125,170428463259667),(1126,210562987049040),(1127,1544781406935744532),(1128,12416622745),(1129,140204713124056),(1130,3121461),(1131,2548021),(1132,3416405),(1134,1589822351347433494),(1135,3514721),(1136,136903627571353),(1137,279256165802983460),(1138,3449173),(1139,1720444884026638419),(1140,990910679707459732),(1141,3579091736498750930966),(1142,12416393268),(1143,1148557009912430780),(1144,210015244730462),(1145,3137857),(1146,1148557008301686972),(1147,15033172031),(1148,69822344200230),(1149,1031448573777313925),(1150,689132662241525788),(1151,972895731307806868),(1152,1387155418031357977),(1153,20871364656),(1154,226505905651792),(1155,2150158270771006118241827568320546),(1156,1927609365695995929),(1157,846777897163399315),(1158,8302007728900404797638),(1159,1135011022027194523),(1160,37782510945685361694113852),(1161,9445872513898734067869),(1162,9335025395928627650708),(1163,1540278906014556182),(1164,23689936944),(1166,3416373),(1167,8449599696438547349637),(1168,2793781),(1169,25692699239112873404039188),(1170,3136315825087020564500),(1171,139654620749947),(1172,20737130544),(1173,3579082728199984545812),(1174,3514709),(1175,140204713124024),(1176,140754199945385),(1177,101166412488840),(1178,1585336894333083677),(1179,9335052421375286984858),(1180,139654017376430),(1181,1531270607113969684),(1182,14905446625006743552034),(1183,136903493353625),(1184,1148557008301629628),(1185,136904298913976),(1186,8523224521153614774407),(1187,9445872513899069612189),(1188,176473294159880),(1189,115465033918152339079282710),(1190,1720444885033213983),(1191,689133764974657566),(1192,85838345315539249942134796),(1193,20871364668),(1194,37783433305389451108917273),(1195,1391681012522254396),(1196,77379554476576516559077533),(1197,21476286524),(1198,1711436586065690677),(1199,4686035995257209241638),(1200,6896653167013176954001666823831620),(1201,170432825540646),(1202,572025877991956511),(1203,1013431976379195542),(1204,69823015305254),(1205,69824827531295),(1206,10201063448),(1207,25568985148),(1208,21475328017),(1209,14227767359),(1210,810717758425391156),(1211,17046683711),(1212,1017933926738911410),(1213,127008761233519),(1214,1445724208050700348),(1215,12618144956902162448454),(1216,1387154318989631508),(1217,12819218605),(1218,684600476050317336),(1219,270242367599198216),(1220,126458200227923),(1221,175930383663135),(1222,3137879),(1223,3449161),(1224,563000536660877337),(1225,3514711),(1226,1153061709319880926),(1227,3137847),(1228,4686022485557972975654),(1229,83568722378775),(1230,1585336894333083733),(1231,127008760733831),(1232,9298212981371668365508),(1233,9298226478423836270728),(1234,5213205735017699780030608983892137),(1235,9335106447525834768546),(1236,101716705206406),(1237,7969952822025031950489),(1238,684616968859017240),(1239,1724948484660625468),(1240,1589839396126556220),(1241,1261037034399662085),(1242,69827377725500),(1243,76170960743396707854286981),(1244,169328817643556),(1245,21475876912),(1246,1139536614974398628),(1247,968391031027835033),(1248,11363577184513824161817),(1249,572003885477257241),(1250,1139536614974136484),(1251,170428463489062),(1252,38386973864500975047532566),(1253,1022420481855627428),(1254,562984041838952484),(1255,2810167),(1256,226505905651804),(1257,5497566633712541106244),(1258,1022418282630906004),(1259,1531332180906229780),(1260,9187487472685860454552),(1261,170430141087775),(1262,77379997225458082443272352),(1263,170432825565222),(1264,1387177408264028180),(1265,1139534965237235890),(1266,12544222866021097578525),(1267,9445854485206171025560),(1268,1540282755446382662),(1269,23689936956),(1270,23623114846),(1271,138546787311639),(1272,279256165802983444),(1273,562996686826676249),(1274,4612235510914549719069),(1275,9408852906269715513494),(1276,23623114844),(1277,1135011021691650204),(1278,1261054626988498963),(1279,279249566853939220),(1280,4612235510914550038588),(1281,140754200223957),(1282,572017632124321840),(1283,136903493230745),(1284,828761849185280148),(1285,1400671166997774358),(1287,3394583760612538630164),(1288,563017030878871612),(1289,69827377405990),(1290,124258908332187),(1291,188569599918102),(1292,9408852906269715611798),(1294,1711436586065297453),(1295,193520556818449),(1296,69827377520693),(1297,626472924144709036244835926150),(1298,1724930340168548374),(1299,2810165),(1300,1711437685778513980),(1301,114860497212360430753120276),(1302,563003285439946777),(1303,14647012050793696116740),(1304,1711436584052219964),(1305,9335065929974743187604),(1306,1720444882952634419),(1307,436899747228958751),(1308,15385147558010427047996),(1309,138546786803735),(1310,70730683680981960566825122),(1311,130857387729094),(1312,1031448571361468580),(1313,9408956492909435797708),(1314,170429872848918),(1315,3394583749617825030164),(1316,1031448573240516772),(1317,1153060607593251003),(1318,16644038719),(1319,12544222866021097775172),(1320,2531609),(1321,391859901523238932),(1322,136347965464671),(1323,3210102802481169088534),(1324,3210102802481370415129),(1325,1720444884026662943),(1326,1387155418031349785),(1329,153941627314198),(1330,170426852696089),(1331,77380661434362020442513596),(1332,153933305774085),(1333,153935184863237),(1334,1585328098240086065),(1335,95668787273862),(1336,8117540287063797440645),(1337,1002751380351690879196421210116),(1338,1139542110049312935),(1339,1396149972701011993),(1340,12618536761822265499673),(1341,1589840493758890006),(1342,1585335794821406800),(1343,208924121587772),(1344,990910679573217301),(1345,208915598762076),(1346,4496498711),(1347,210015244607550),(1348,169876224393236),(1349,1382790497486574173689316830798016512346079236),(1350,77380587498732848476881044),(1351,990910129817288852),(1352,108312969494662),(1353,175930249535519),(1354,1053967671761682636),(1355,1720444884026376251),(1356,981902380337037398),(1357,1445725307562344510),(1358,29058646076),(1359,572024229194088508),(1360,18858098748),(1361,1860056472475123774),(1362,1139540462862303419),(1363,69825296990230),(1364,235851754471504),(1365,8412688192243149996164),(1366,8412688192243150266515),(1367,572025878327312444),(1368,8191327264458147037330),(1369,8634103167071704154309),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,1589840494832894014),(1373,1121517267924459668),(1374,1585335794821480533),(1375,103366442524835),(1376,3579091732646768836616),(1377,8523395679381877997718),(1378,176475777417238),(1379,64382642513860942950875268),(1380,846779546430898324),(1381,1040455772025454726),(1382,3579091739247865643028),(1383,131407076245695),(1384,235851754487900),(1385,1144052860663341242),(1386,968389929234120836),(1388,572017632325533727),(1389,139654017458350),(1390,186931204554819),(1391,136345952182351),(1392,170427658002457),(1393,130307430326404),(1394,1288081172555046926),(1395,828755249295925287),(1396,1585320400517718047),(1397,9408825884671951388870),(1398,9187550532427432124542),(1399,1148554810150936802),(1400,38884482953724090928020864300525830295),(1401,1153058408234418329),(1402,6936804533563976556697),(1403,1139547610023657656),(1404,945861454169269313228167995454),(1405,175938906644540),(1406,1540298698834763798),(1407,3579091739247999860758),(1408,3579082729299630088214),(1409,69521204589670402033369222),(1410,8486475169633473290374),(1411,7969822190145161560199),(1412,1121527164602957921),(1413,1585320400987488287),(1414,129757876101284),(1415,1121527164602982497),(1416,129757876101316),(1417,972895731307823254),(1418,3579091739248268337174),(1419,563003285842878486),(1420,20804255779),(1421,1540278906820018201),(1422,84633109133023067693588502),(1423,1126026915805282482),(1424,136901614051395),(1425,1531292599292960835),(1426,169328817643540),(1427,8449455562006065258644),(1428,990910679573217413),(1429,136901614280771),(1430,136901613346868),(1431,21475229727),(1432,7268863942938726662278),(1433,68725986992195),(1435,175930249560117),(1437,544758000333941088814342766726),(1438,12544222866020157857817),(1440,1544804497686716438),(1441,85218661425219),(1442,11363577188362316300317),(1443,71637304411861567680061588),(1444,7859020125763917627459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715733,get4 s2715733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac24e80ad02a1 0x28e051871f1186 0x5461e48b430fc9 0xa8e1f983230fd9) (w 0x2d243fd842b02a2 0x181c32c4151860a 0x28c5a482a28c0f 0xc143fd83270052)) (q (w 0x65411a81d08547 0x95c18181af0c57 0x1bfe12182b514b2 0x15f43d88b2b0f92) (w 0x4a403086090cea 0xc2c58d86a50c42 0x1f943f1c1070612 0x1c7c3ff82a30792))) (q (q (w 0x1fec01480a302a2 0x21ea151c7e9064e 0x19d437f4893865e 0x188409480610c12) (w 0xc241858b1b0d4a 0x88c16146ff820e 0x67443481d303ae 0x1e163fb87851656)) (q (w 0x1ec43c286ff0f91 0x1a94310812900c2 0x10743f281071636 0xc140a8871f0546) (w 0x1fa43ff830b0612 0xc9c3fd80290146 0x12ac170844482a3 0x10ac3f2871f020e)))) (q (q (q (w 0x1e7a151c7e9083a 0x10fc40187e5099e 0xb8415a8aaf087f 0xfc422680a70286) (w 0x221c21f4445815a 0x14e438f80ff05c2 0x59400c84450f92 0x1d8415183f102a6)) (q (w 0x54405680a70156 0x50c3fb80a31692 0xa43ff87fb064e 0x2ccc3f440a38fd2) (w 0x28c3f080290ffe 0x2ae56282fc8147 0x90c17080ad856a 0xa9c15085d682a3))) (q (q (w 0x264c378835682cb 0xa9e51087c88547 0x17842bb43278502 0xc9c222c803087f) (w 0x10b42be4327885a 0x1fec05183270a73 0x170a193c0290ffe 0x108453c478585c6)) (q (w 0x1fd2434c30b0612 0x90c2b247f585de 0x2cb42c1830d0616 0x12f43b045659326) (w 0x15942be84210fca 0x2cac3fd42a38546 0xa8c43485658afa 0xc9c38f80290ffe))))) (q (q (q (q (w 0x1ffc15387fb0146 0x28c22280298052 0x31c46742a38ff6 0x109c3f287e107a6) (w 0xa9e183830b0842 0xc9c38f87c90546 0x1ec2151c7fb0146 0xa8c2f083279262)) (q (w 0x1fec05180291006 0x104402d84128053 0x86c226800480b7 0x28e21280058e3e) (w 0x28c2be82830009 0xf2420e805a800b 0xa8e17089528147 0x5d4222c6330cc5))) (q (q (w 0x21a607f8ae105c2 0x6ec443c39f0aa1 0x1952456c5150a22 0x1ec43f688c38372) (w 0x22b420b48c98666 0x145402c842113ee 0x23243f848cf8666 0x16420a48c98052)) (q (w 0x175c2a482f091b7 0x5940aa84490ba6 0x5562f080290022 0x1a9431a82e102e9) (w 0x127c3b08113080e 0x5540a1830b0612 0x6a20aac8c90fca 0x140428281658a6a)))) (q (q (q (w 0x111c1ea8015063a 0xa0c0b4867f0ae6 0x151c2e487e30e3e 0x15f43f684fb161e) (w 0xa400480110fee 0x5543f488c90fca 0x5562bb85dd0ffe 0x264c37882e315f1)) (q (w 0xc24203c97f0952 0x15943e444498616 0x1fa42f187ff1442 0x5542bb88030892) (w 0x1c7a0aac8c90fca 0x10343f4842d054e 0x2cac4b0440d8612 0xf740608741059a))) (q (q (w 0xc1c18582a70f92 0xf4c34e88d90ffe 0xa9e3f4842d0e3e 0x112612182e304e9) (w 0xc1c18580c707b9 0x1f8e59085788acb 0xc2c58d87810d49 0x90c3f1871f0612)) (q (w 0x1f94193c3270f92 0x14d437f81a88f03 0xf9438f85010a0a 0x111c1ea80150856) (w 0x2c3c2a385c9163e 0x17743ff87ed09f6 0x1f9400480110fee 0x200a223c2550f02)))))) (q (q (q (q (q (w 0x95433f8447080e 0x5543f2830b0612 0x22fa203c0291192 0x1843f687b10372) (w 0x16a41d68447868a 0xc2c184897f0d42 0x10ac38f46ff860e 0xc2432783fe8fc7)) (q (w 0xc24223464f8616 0x1f8c3f04447860e 0x236443e8b231636 0xeb4223867b0cf2) (w 0x1bfc40185dd0ffe 0xc2c18484070f92 0x23243c085750fca 0xc02203c1550052))) (q (q (w 0x1bc422385c30aae 0x264c3e486750b52 0x103417186a50d42 0x200c3ff83d30b06) (w 0x17842f187e10e3e 0x101c3f48427085a 0xa40aa87810aea 0x4a2014c8c90fca)) (q (w 0x2b3c2eb415580ce 0x19944b143d38ba6 0xa601487f0880f 0x2452206c2e30b8d) (w 0x111e1e4841f01c6 0x2b82014c0290ff5 0x15a402d45d38cca 0x19ee4ee85bc8cf3)))) (q (q (q (w 0x2b72350c3331185 0x2c7237fc44d0912 0xf341f84781950a 0x22fe107853a8fc7) (w 0x24da461c4fb0a09 0x22d41ee48c98986 0x112a45ac3070616 0x16d248dc4c50b26)) (q (w 0xdac1b783ef0ad2 0x200c51087fe92c3 0x28724eec5e10bc6 0x41c22449f78572) (w 0x286e106853a941b 0x15da50ec3cf00b5 0x15dc3fd4a218bc6 0x277445e87c894b3))) (q (q (w 0x27763d887fb14b2 0x1a9433a85e115f5 0x1f94184830b1636 0x15e4216871f0842) (w 0x23642b287c91656 0xc241858b1b0d3a 0x10b438f84210fca 0x5b415484270fc2)) (q (w 0xf7437f80b10f02 0xc1c3ff88ab0e82 0x236435286210052 0xc241858b1b0d3a) (w 0x10b438f84210fca 0x1fec4ee84270fc2 0x166c2f182a68053 0x109c3f287e10052))))) (q (q (q (q (w 0x13543fd89dd0842 0x113410d87fe8053 0x31c45a892b056a 0x1ec449887c90486) (w 0x1f84212871f075a 0xc9c3f28a030aee 0x5b601487e9060e 0x157210dc2b50b45)) (q (w 0xeb432742a78d8e 0x159615a8256864f 0xc9e01483270fd1 0x1fa419384ab0ec1) (w 0x2ccc3f043278052 0x284182464f883a 0x104c02d8abb1652 0x13744fc849f089a))) (q (q (w 0xac31546ff8792 0xad4208830304ae 0x2c3c3e485cd0486 0x1ec43f887ed04fe) (w 0x18244c7834500c2 0x1bfc35e86b50cea 0x2ccc3f083c9037a 0x166c2f383070612)) (q (w 0xc9c3f2864f02da 0x1fa41d680290fd2 0xdc138462b8052 0x140c4de83250b62) (w 0x9fc0cf81bd0a0a 0x2c41978a228c9f 0x127c092841100b6 0x199430f86f30b8e)))) (q (q (q (w 0x107417182750cc6 0x23342e346ff8792 0x3d4209849f0e83 0x6f4141871f0dfe) (w 0x143f0841d0792 0x14f432787c90486 0x1ec43f684fb161e 0x200c17183ad0fe2)) (q (w 0x1fdc31587ff0bba 0x1f940b680290fd2 0x38c55d4005864e 0x1600287fa8053) (w 0x10420b6c4ab09b5 0x6e40e94327866e 0x3a420f88e88c57 0x1c7e1e784128dff))) (q (q (w 0x82e282820b0a01 0x15ea3b0c2b305f9 0x121c1f7457b8bba 0x1f962ef88a28f03) (w 0x9b20adc15b05f9 0x6a23f6c19f01aa 0xfb428242098412 0x1ffe063888e8fef)) (q (w 0x1a32455c89d04ed 0x204400a800f0032 0x104c1998ad4916b 0x8a42a848cd882e) (w 0x67c1268268931f 0xd9c21a834893bb 0x297e213857694b3 0x2a92530c0390351))))))) (q (q (q (q (q (q (w 0x17f253cc1f1059e 0x28e2542c0bb019a 0x6435f4a3988ba 0x2a96397800f002a) (w 0x232623d83cf1191 0x21fc083889d04e9 0xa5c0f84aaf90fa 0x2b562dc85b5041a)) (q (w 0x2baa56bc6650d31 0x18e40cb4add879e 0x7ac1694aeb8c96 0x12a44a54af983c6) (w 0x29943ac4afb85c6 0x14f45878794963b 0x199437982e30b8e 0x1e9a590c4a90f32))) (q (q (w 0x2c843d585dd0f66 0x15923d9c66311be 0x21ba2b2c1850312 0x44c590c6631326) (w 0x101c35e4b239142 0x1d62595c189030e 0x2cae1d68b2b1616 0x1de2596c4250f1a)) (q (w 0x246450f4b338506 0x287e17489198476 0x8ec37b80730ef1 0x2ce6599857c966b) (w 0x24a42b24b2d965a 0x5a4494c77d056a 0x196259acb350f4e 0x1be40c14aa99552)))) (q (q (q (w 0x1de437cc06b00e2 0x1e5455485650efa 0x10ac3c483ad08ba 0x1e9c0588b33166a) (w 0x2aa659687ab0bba 0xaa43be8b270ef1 0x19d430483030aca 0x117426f86bd0f2a)) (q (w 0x2c9e2158789075a 0x2c9c09e82811251 0x1df40cf87949253 0x75c3c487390196) (w 0x4f409b842b02f6 0x8ec37b87790506 0x1e9c5548929046a 0x2c459687ab0bba))) (q (q (w 0x1e442168b389253 0x4c42be49299252 0xb8448141318266 0x1ecc3c4413393b6) (w 0x2b4432c47b38856 0x2722554c56508ba 0x17743d58ad1875a 0x1e242558aa90f4e)) (q (w 0x10b4215878d0f22 0x1d6407a8b39084a 0x1094568878c9553 0x219c3bc4ad18962) (w 0x2b442be48678552 0x17742f187ab0f22 0x1df4140875901ea 0x219c17e4ad19552))))) (q (q (q (q (w 0xb8413c887f0cda 0x61c08d81190306 0x1df4140875901ea 0xaec39c48679552) (w 0x19b437b82fd02f6 0x276c099887f0476 0x219c3c6818705c2 0x4ce56887a70eb2)) (q (w 0x12ac1df845d15fd 0x10ac3c687910f12 0x4cc0a08425085a 0x1df41408ad10f4e) (w 0x3d409887591552 0x492098c0b11252 0x239c20041339542 0x219e2b8826c8def))) (q (q (w 0x1de2473c5e30f45 0x2a862bc892984fe 0x9da473c7a311ce 0x6944e24aa9820e) (w 0x2c64170875895a3 0x2a8655087a28eb3 0x2bfe2b985090831 0x2a843ca84fb0c9d)) (q (w 0x2bec08387169633 0x15f458c878d0f66 0x2a84473879104fe 0x1bcc3cc86631326) (w 0x61c0c489630cca 0x1ece3d587a30ef2 0x2a843d985dd0f45 0x239e1408af28f67)))) (q (q (q (w 0xc92550c52b1619 0x14140178af386ea 0x67c27d85ff0a06 0x6f43ca87790f32) (w 0x24a649487b30f3a 0x2aa258cc5e10af1 0x17fa554c189030e 0x4a4058806113aa)) (q (w 0x2aa4331861f024a 0x67c13f87b30f3a 0x24a6494878d020e 0x17fc38b81350df1) (w 0x9fc49484fb0afa 0x1e743bc87990f2a 0x117445246f98f66 0x1be637c87a28f67))) (q (q (w 0x5221d7c3af09bd 0x24a628988a58736 0x1be43be891d0ac9 0x1d663ac865f0acb) (w 0x2aa22bfc42d0afd 0x1df40c2890111ae 0xe3412b48d78df2 0xeae22d83aa871b)) (q (w 0x235c38b8b330f45 0x1c5a46bc7a30af2 0x62452e825b0262 0x4c637c877d030a) (w 0x4c4329887f13bd 0x1eac37c877d030e 0x1e9c3d188d70bba 0x123c2dc48d78eb2)))))) (q (q (q (q (q (w 0x2cb62f18a5e964f 0x1d643d388d70f12 0x1eac2c6838c966b 0x2fc39c849515f6) (w 0x187c4c986f3024a 0x197c3318665123a 0x6140c48aa9020e 0x235c3c486f90efa)) (q (w 0x1ab438b87590f4e 0x2cd43c888d70f12 0x177459587aa871b 0x1e443ac87a7071a) (w 0x10dc32f438d966a 0x6140c4818712c6 0x16e20c2c6f90efa 0xe343d14437892a))) (q (q (w 0xe4e1c984f4871b 0x11d239cc2e905f9 0x1734443447586c2 0x19542088511036e) (w 0x13ec501841d0792 0x160c51187a68eb3 0xb8c0c289990162 0x6163ce8189030e)) (q (w 0x6143d585cd15dd 0xcbc1998a03093e 0x2ca20c2c38d0f1a 0x2a44fc8183089a) (w 0x1e442b285730d66 0x2bbc2f087a70b92 0x104c1998a030bba 0x1e5427d8759030a)))) (q (q (q (w 0xf2420e87790f32 0x288a0c1c38d0f1a 0x159430f87a714c6 0x1eac4ef865f0cc6) (w 0x61420980f50306 0x13ec3ac8333065e 0x1e740c387950f32 0x10741e486f90efa)) (q (w 0x60e3bc838d0f1a 0x60c38b8b33127d 0xad422e86568307 0x17742f087a70f22) (w 0x1c5c4ef80c70f56 0x61c2bb857d0506 0x60c3c486f90efa 0x6163bc865310fe))) (q (q (w 0x109438b81871639 0x21fc1c6878d030a 0x4c43c441858ca6 0x1df2098c1850306) (w 0x60c3c486f914ba 0x4c42bb4183830a 0x1e340c18717084a 0xc92098c7a3071a)) (q (w 0x122c33d41838072 0xf2420d8a32830b 0x626073849c830f 0x62a1c6c30d09f1) (w 0xdec45f418b861a 0x13e61e4879e861b 0x29621b6c36d12c1 0x9f43f645658a36))))) (q (q (q (q (w 0x1be6140893e8cf7 0x299a38bc0111609 0x8e446247598b1a 0xe2625c83888ef3) (w 0x19ea3bec4a91391 0xf34556467b849e 0x1d662ee87588f13 0xd221c4c3a50711)) (q (w 0x29ca1d2c44f08b6 0x2d1a05ec131017a 0x16e42de8a8d0ad2 0x1e3607782cd092a) (w 0x15a41fa803915c5 0xb344898a8d0b7a 0x26523c8c49501de 0x248412e47958bbe))) (q (q (w 0x163c24189128f33 0x1e7e1ba85bc8f3b 0x1e8e43f887d1155 0x1e9e1e380fb0805) (w 0x1eae092889710dd 0x1fb6145828d04e5 0x2bd2443c83b1529 0x3ec200427d84fa)) (q (w 0x225e0788ac681f7 0x22ae086824b04ed 0x2364233836507b1 0x12ac41343659112) (w 0x12a43bb48bf8962 0x145a45fc8bf0ece 0x17242b948c58a92 0x12f4177894a8b93)))) (q (q (q (w 0x20a2489c11311af 0x149434d4961833e 0xe4c279469b8a32 0x27262ee89948727) (w 0x1e022e0c55f0b81 0x2b1417d47818836 0x45a511c2e30486 0x45e13a82730092)) (q (w 0x296608084b50801 0x297626e836109b5 0x1a2f6c1310bd9 0x4c42f840078262) (w 0x1e8609887a08be3 0x28ba2fec1310bf9 0x4c42fc4a2f8262 0x24f6098893c8bf3))) (q (q (w 0x192a328c1310ca1 0x4c42fb464b8262 0x191e09886468bef 0x1c820f0c13103c1) (w 0x4c448347218262 0xb0609882c0920f 0x19a2531c1311515 0x4c43f746698262)) (q (w 0x299e0988a848fdf 0x208a098c13115d5 0x1c92539c731083e 0x29ce539841d0856) (w 0x2a1639580730e15 0x2a2e40384250e45 0x2a3606980df0ff9 0xba42588a3513e1)))))))) (q (q (q (q (q (q (q (w 0x17e432181b2952b 0x11d432686a89553 0x5dc02285fc955b 0x3240ac80b902ea) (w 0x5d4022817682b3 0x11d405d8a67028a 0x192431486a702b2 0x137452e83830692)) (q (w 0x19b4318851d09b6 0x134a022c67311be 0x17e449e41598872 0x11d65398a8a8707) (w 0x2a5417e80050089 0x21ac3f985c50b16 0x11625882e90b8e 0xd222e2c0c713e1))) (q (q (w 0x2a74379462994ce 0x11617480450fe7 0x18ee0cb85f90c75 0x2b32545c42115ed) (w 0x1eaa54ac4a1089e 0x543604ac5820e 0x2b1e4178019001e 0x1e7a566c5fd0691)) (q (w 0xb40e7479f86e6 0x2fc3a2402d83aa 0x83c106817095d7 0x28f60c78a3c95eb) (w 0x1a9c2374afb8a2e 0xcdc20b446f8c92 0x9c31d4b05919a 0x1eaa31dc25704b2)))) (q (q (q (w 0x7ac16847ab8202 0xccc28a4b1d83c6 0x12843424b2b8372 0xa8c13a4b33894e) (w 0xacc5a242a385c2 0x2ce618c8acc966b 0x2cfe121810704e9 0x14040c1c1830a05)) (q (w 0xd46293852306a2 0x14425a1c0530291 0x16da5a2c51300ba 0x241a2dbc5230a52) (w 0x175442b4b478a5e 0x101608384049693 0x2c6a5a5c1950a05 0x14025a6c2770ac6))) (q (q (w 0x79c530c50314c2 0x10020f3c5270a46 0x41c5534b4f821a 0x10840a44aa78952) (w 0x1e061e4878096a3 0x2d4e24383c91651 0x19425aac0c70f55 0x236a5abc2ab0562)) (q (w 0x148c28148db80ba 0xbc42ea4b598a4e 0x14a429281ef03da 0x7be14187c083db) (w 0x30444787091041 0x121c24788110ea2 0x7bc39789f9105e 0x19c4339861b11be))))) (q (q (q (q (w 0x11342db82a905fa 0xb8c29485230b6a 0x7b642981ed10ae 0x2d220f7c953167d) (w 0x149429482d705c6 0x204450188208a47 0x1cbc29185c503de 0x1f6415a82430506)) (q (w 0x15e43e081ed04fe 0x227436c85c683db 0x12a408382e31682 0x149458488448a47) (w 0x7b42f1882f0a4e 0x16de11c89068a53 0x2112397c1af13bd 0x1d46293852515de))) (q (q (w 0x14a40f684270bcd 0x20ec1a887510afa 0x7b413f87c083db 0x704289884486a3) (w 0x20ec5ac835103ce 0x79e293852503da 0x1faa0f6c19504b9 0x9041394351818e)) (q (w 0x149636b830284e7 0x226c293c89d0db1 0x14a6171810706ae 0x492202c4a90809) (w 0x12e434246d781f2 0x11443fc46d98966 0xbea3a8c4db09ba 0x1f6615c87c18472)))) (q (q (q (w 0x41c02180411699 0x2086323863e9023 0x6ca417c1b30492 0xb7449e48219042) (w 0x79c42742dd85ce 0x44c44e86d283cf 0x1c30a42e78956 0xbc1924117822e)) (q (w 0x20ee1d684d68c2b 0x11ca422c0cd145d 0x49a326c64d0d52 0xefc1ee84030676) (w 0x213e063875e8d53 0x214e18d832b1599 0x215e290851f0d99 0x11cc353832b0c91))) (q (q (w 0x1154342447386c6 0x123c3a5464988ce 0xb9432546a79052 0xcb4429495385b6) (w 0x44453348538632 0xc6442983490806 0x822533c0bb077e 0x15243ca40318062)) (q (w 0x218e08688628413 0x7c2566c5330351 0x79c04141f183ce 0x26de0f389b68107) (w 0xb3a2ffc1e70bfd 0x79c16142cf83ce 0x26860f389a08587 0x3a4d3c1e7134d)))))) (q (q (q (q (q (w 0x79c00a400f83ce 0x660f38018802b 0x2aca36dc1e70db5 0x79c5784ab383ce) (w 0x2b560f38ad495e3 0x2bea53cc1e714f1 0x79c51e4afb83ce 0x28f600786c283cf)) (q (w 0x1a3a5a4c2df1279 0x5435d4b4d8032 0x28f25acc00f0032 0x9b25adc019002a) (w 0x19da5aec191031a 0x1c025afc00f0032 0x213c38a4b61849a 0x2d8e2b08256909f))) (q (q (w 0x2d3600780151699 0x95c31d81f505f5 0xaac158893c96cb 0x1c9c06387d096cf) (w 0x2d8e5b185a096d3 0x151c56a848b1549 0x1c643ca86950a92 0x100a5b5c5df0b1a)) (q (w 0x2d841364b6d865a 0x1c4c065871c96c3 0x31c3944b6f8c0a 0x2db25b9c7d316e3) (w 0x5ec37a4b75822a 0x67c4614b778e6e 0x177c16788c696f3 0x2df6080812496f7)))) (q (q (q (w 0x65a5bfc2e5120d 0x4445b64b818c6e 0x2e0e46f8abc96db 0x3c00c80150035) (w 0x2e1e10385bc970b 0x2dea5c4c9a70b71 0x7d41814b8b8412 0x14540db82ce971b)) (q (w 0x2e3e24784fb11ea 0x2d7a5c5c48f1715 0x117c3ab4b5f802a 0x2e4e10e81b29723) (w 0x1b0a455c8ab10c6 0x8840d94b958142 0x2ce618d8b388443 0x2e5e05b80c50bf9))) (q (q (w 0x19225ccc5410b85 0x2ec0668b9b945e 0x65a5cec3dd07b2 0x7ee12d825903f6) (w 0x8864e382210b8d 0x14525cfc8a90f09 0x24e428949299252 0x1d4c06087309743)) (q (w 0x2e9625587729747 0x231a5d3cb3907b9 0x178c59348c78bba 0x2ea65a181d4964f) (w 0x1b425d5c19b1389 0xedc368447d88fa 0x2d044374bad876a 0x264c3544baf8952))))) (q (q (q (q (w 0x198c46c861f1763 0x14cc0f84bb38cbe 0x272c4e281f0976b 0x75c11189a713ba) (w 0x152457749dd83a6 0x7c4126827c976f 0xdd429d4bb98586 0x2ef657985029777)) (q (w 0x20da5dfc6750d95 0x1ac0ea462b8c56 0x15bc28989290452 0xb345dc827d036e) (w 0x144a0c6c199031a 0x20da13ec5c30a7a 0x1daa0c6c3f9031a 0x2ee61df845f146e))) (q (q (w 0x20a45dc818d0e95 0x16c4281418d85ea 0x27725dcc27113aa 0x2aa499c19f1266) (w 0x8345dd49dd85c6 0x140c01b8af29777 0x8a40e740378a0a 0x9c458489a714ea)) (q (w 0x17744984af393aa 0x9340cc81f09783 0xb0c0ccc26b04e2 0x2f1640881289787) (w 0x2d1a5e3c107175d 0x267c4944b478a5a 0x2f2e4b5875e9793 0x22c617188b10ee5)))) (q (q (q (w 0x19c11d867d0251 0x2f3e11b8300979b 0x26825e8c2e10ebd 0x4043b94bd3864a) (w 0x2f5e2a3879497ab 0x1b4223ec48d08f9 0x7c25ecc4c50996 0x122c5ad4bdb849a)) (q (w 0x26344f44bdd88f6 0x12e625c832b06ae 0x145a093c063024d 0x154c4ae498d8a7a) (w 0x2f862a3814897bf 0x29060cd8a4103a1 0x2d9244ec89d04b1 0x1aa25b2c6750c12))) (q (q (w 0x196443e861f125a 0x2f8e43c86a98ca6 0x2f8a5f2c2830a71 0x2cd25f1c0c7020e) (w 0x88c0df49219242 0x2f9e1ea8b1e8447 0x2c8a5f4c1af04ed 0x2fb62558beb85c2)) (q (w 0x235410d4bef8eea 0x241a5f8c46b166a 0x11544834bf38a7e 0x2db45ce4bf588ce) (w 0x12d446c899314ce 0x2c8c32f86630976 0xefc19a82e11142 0x17ba450c773056a))))))) (q (q (q (q (q (q (w 0x248612185ef9242 0x254a450c7fb1141 0x8ec2924a67945e 0x13641ed4b2380ce) (w 0x2db619a871489b3 0x22be45789cf0da5 0x2cca4e7c2e11109 0xca44c64b9d8c82)) (q (w 0x22c6458885a931b 0x21fc454863f0441 0x96c18d86530be2 0x8861718243124a) (w 0x2c862558b210da5 0x2c825fbc23b0601 0x113c4294b218226 0xf6c239840297f3))) (q (q (w 0x23644c98b3507ba 0x9d432f8663123a 0x21ba239c243077e 0x8e418146d58daa) (w 0x2fee2a08a0490df 0x2d225fec2a30ee5 0xb8c2394b4985b2 0xb842394bff8966)) (q (w 0x123c5bd4473896a 0x1eae25e87aa96f7 0x1ffa600c0c71589 0x300e1218b3514a2) (w 0x247432882b110f1 0x18641d282d905be 0x4942538885141e 0x150411b8ad8980b)))) (q (q (q (w 0xac415585f9127a 0x74a56cc0450222 0x1a640ca86650e5e 0x1dda397c3dd124a) (w 0x145d34c079642 0x1acc35888d90712 0xefc54a83ad09ba 0x2e9e14182f4952b)) (q (w 0x16e2604c4ab0ed9 0x2e9c39a4c0b859e 0x1c645bd4c0d906a 0x2faa607cb6916de) (w 0x303c1048715093e 0x2b52607c25516d2 0x1a545b5820908f6 0xcd25b5c7190b1a))) (q (q (w 0x13842dc87150552 0x15dc607872716d6 0x30342c681ab0e56 0x2dae0d5873489c3) (w 0x1dda603c243180d 0x3012607c107139e 0x30040638005077e 0x289452d4c05820e)) (q (w 0xc92512c4a90226 0x230c4de89290012 0x240413b8195035e 0x285e50b84009823) (w 0x25fc1ed8bf907b9 0x194c32c887d125a 0xe7c34a4bf9877e 0x2b2a2eac58d0baa))))) (q (q (q (q (w 0x6bc32a48a5914a 0x11ec5af4c138652 0xc1e1838b38982b 0x2ce625e82ef0da9) (w 0x298a60bc43916b5 0x1aa46084c19874e 0x13ec1fc83d71766 0x2ce2354c243018e)) (q (w 0x141259cc2430226 0x1452566c501159a 0x15242894c1180b2 0x307659c87729837) (w 0x1f4a5d0cba10a29 0x294412e4c1f97c6 0x7c40f38c1a9843 0x308e24185b89837))) (q (q (w 0x1d32612c0450ee5 0x28d2613c82b164e 0x240d44c2991e6 0x298410085029857) (w 0x26360d7898c8403 0x1d72616c7ab0eb9 0x145a590c2431642 0xca44b1853d035e)) (q (w 0x22a44bf8a350b8e 0x1a64348866510fa 0x23d2348c2e30952 0x2ce43b5497f891e) (w 0x153e2a7865a946b 0x25c0478227047d 0x30c62fc8b66985f 0x2ed22a0c54117e5)))) (q (q (q (w 0x125c2da4bb58b22 0x11438a4bf38a62 0x14f4587872a9867 0x1d6460b85b8986b) (w 0xb5c15482a50baa 0x305e2c683010606 0x229261bca370ebd 0xb3c6114c398012)) (q (w 0x2fcc2a3854916be 0x16343bd87bb161e 0x1ef41d681c30e7a 0x5f427a41c38f8e) (w 0x2ed42de4c23885a 0x10fa5dac2cf0b72 0x17542a74c3b885a 0x30f62268ad48a9f))) (q (q (w 0x30f2168c29705a1 0x127c50782a50412 0xefc3ae8b550202 0x2d563dc858d0ef6) (w 0x1ee45aa807d0e35 0x2d563e381c30f7a 0x2d540638c3b0e35 0x70e0e187c70f72)) (q (w 0x245aac3251599 0x14cc5c389c4987b 0x70c616871a970f 0x1f459087b88387) (w 0x1c6a0e1c1c300fb 0x1f60e180c700fa 0x2a520e1c23716cd 0x1d743be810b0222)))))) (q (q (q (q (q (w 0x17743e384a90f7e 0x1f42f187b9075a 0x1d7456c877c8217 0xeb408580cd0176) (w 0x1efc3d887c70f72 0x1f603e85e30bba 0x185a085c6db0291 0x1f43d74111955e)) (q (w 0x1ec62478bb480fb 0x4e203dc0df00f5 0x30a44f84a95951a 0x962590c2fb15b3) (w 0xbe612182e305f2 0x1e825a9c41b16a5 0xf1452c430b8616 0x1e865ae8bc2878b))) (q (q (w 0x214a0cccabf0331 0x146c5a343098612 0x273e07f89ce90a7 0x2bca455c0031155) (w 0xb344854a5984fe 0x2cec0048ae29217 0x16ec2b883f509fe 0x9c424a826b0ad6)) (q (w 0x1e421fac2cd01de 0x41c507478d8f1a 0x23d43ac8c148f23 0x151c2a4842f134e) (w 0x15dc4978aef0502 0x1dec2ee87bb09f6 0x1f41fc83d70f8e 0x1dee24f8ac480fb)))) (q (q (q (w 0x1ef2507ca370eed 0x25ac3ae407d80fa 0x215c602407d80fa 0x273c3b4496b8486) (w 0x1f7a59dc7d115e7 0xefc4b54b47981e 0x49430b87d512d7 0x1a2259dcb3b020e)) (q (w 0x2ffc33285210a3e 0xefc1218c01167e 0x41c5d7800505c6 0x15e228fc7ab0ebe) (w 0x17743ef47ab8bc6 0x10bc30b857712d6 0xfe41eb84d5024a 0x2c6a4b5c107023e))) (q (q (w 0x1a9c47a4b5d867e 0x1f4c60f8c030552 0x2cea353c8291082 0x25ac08387d10d52) (w 0x1aa41548c269677 0x1aa60838be31806 0x2f7456a877b0549 0x13ec5778bb70a8e)) (q (w 0x1634354877f0faa 0x1a9c59d85e3168e 0x135427046a792d6 0x1cd438e85dd13ce) (w 0x13861fc83d70506 0x24bc3ef8c071819 0x1a9e03e86a709c2 0x147a354c5e3085d))))) (q (q (q (q (w 0x2ce438a451f8b36 0xa0c4b5c71d0ef7 0x279e03e86a70a3e 0x1f4a315c62b0d15) (w 0x275c4614a35946a 0x7ea348c3bf0d22 0x1cbc18d85ed0c6e 0x1a444218a8517f2)) (q (w 0x4540868221032a 0xefc12186d51232 0x43625482e3000a 0x2c3c29e8a250ebd) (w 0x28d408687d503f7 0xbc397410d877e 0x230c4de8317064a 0xc1a110c4fb07ae))) (q (q (w 0x218c5ba89e90966 0x194c43f887d0712 0x654492825b0672 0x1f4441582430442) (w 0x279c0868829105a 0x1a9c171851f077e 0x6ac4b5410d80fa 0xa0c2bf42218bc6)) (q (w 0x147c110810c8713 0x1aa2086c07d0d4e 0x24c45dc857d026a 0x88613f8933033e) (w 0x39406a81350c55 0x20dc2be818d14b2 0x20a44ec879704fe 0x9fc1eb83f90442)))) (q (q (q (w 0x43409ac27f0f56 0xdcc2da410d80fa 0x1de03b8368831b 0x1dcc3ed8bed1061) (w 0x2faa1b4c10d0443 0xda426a811308e6 0x21342cd87db0ee6 0x22c21b4c10d0ff6)) (q (w 0x26f430a4473821a 0x13ec0cf8b791266 0x15fe08687c28a3f 0xdc60d82c51591) (w 0x211c0cf84fb138a 0x1e941eb857f107a 0x4362398369021a 0x211a1b4c24d1835))) (q (q (w 0xbf2239c83d0a3e 0x18045fb451f95b2 0x1b409c43b38766 0x13ec2a38aee80db) (w 0x1f603e87c28aff 0x21fc43e861b1789 0x185633686710c03 0x18ae0638bc70fbd)) (q (w 0x213c2558beb0e39 0x18aa348c10d16d2 0x2da4348842f11a6 0x18ae08683d707f2) (w 0x28f2348cb730219 0x132c26286db0032 0x1f7c45d87010a62 0x2f2c0f585e30b36))))))))) (q (q (q (q (q (q (q (q (w 0x31c3bf86910f62 0x2dbc315848f0bc6 0x2ce4427462b821a 0x1cd4270892e8d23) (w 0x1c743bd862b00fa 0x47c5b544e18c56 0x20d2315c283125e 0x138431585dd180e)) (q (w 0x1cc37a462b80fa 0x246407a8b77026e 0xb8c14184a9175e 0x1f459c80cb0ed2) (w 0x1384315810d0162 0x1f540fd87d2826f 0x4dc3e8892f0fbe 0x1f42708283077e))) (q (q (w 0x4d403e84e1174e 0x8dc328413580fa 0x4d411041378472 0x216c1b4826e83f7) (w 0x1cc45d18bc7059a 0x7ec239819f11a2 0x20f442384fb1756 0x43405883d71062)) (q (w 0x7ee09a807d0f4a 0x88609a8c1d0fb5 0x2e3c5f984cb0215 0x216c2c685df1716) (w 0x1d4c41e88470442 0x4341fc87db0196 0x7ec09a807d0f4a 0xb344bf88b08217)))) (q (q (q (w 0x4d408688d11746 0x42c239810b03f6 0x1f609a807d07ae 0x144a085c0cd1861) (w 0x7c2086c18f0326 0x309209ac9a71496 0x2fec49e41fb8566 0x70c15582b105ba)) (q (w 0x202c59688288443 0xf3448a4369907a 0x2194092447381b6 0x23ec01a83f689c3) (w 0x1b84451462b8646 0x10dc38946a78b1a 0xbf40e18300886f 0x27b2354c2dd0387))) (q (q (w 0xba428f46d5893e 0xb7611c82dc8db7 0x23ea370c20503a1 0x24f237ac4fb0342) (w 0xc0a156c2ad056e 0x2d9a15bc2fd05ba 0x76635482b703b2 0x1bda15bc3c71551)) (q (w 0xb7620287a3131a 0x223c30b887f0891 0xbb415b46a9820e 0x21f455787a30802) (w 0x1d9215bc107000a 0x2df4176c773165a 0x1b4c176440180fa 0x1f4200861710fe))))) (q (q (q (q (w 0x7b40e742ed8486 0x15720f6c23505ee 0x14f40f683030f0e 0xeb426e849f0bb6) (w 0xa1c418885b0b1a 0x18743638619123a 0x188435e861f0ce6 0x9dc0d78b3f05ae)) (q (w 0xbb4447861710fe 0x7b612181070d52 0x137c19683630689 0x241c32083a90366) (w 0xa1e25084a70c96 0xd161588b8d04b9 0x440882870e41 0x1432586410366))) (q (q (w 0x1b541524287820e 0x9dc1a2828710aa 0xb6416b8243020e 0x1b4c3b48b3f05be) (w 0x7b440943638486 0x16a433986bd06c6 0x188448e887f10fa 0x186430b861d0c3e)) (q (w 0x1aa4176807d111e 0x21f445482dc83db 0x7ba16ec4a9020e 0x7dc14342ed85c2) (w 0x9d413c81330492 0x1af430e85a910fa 0x185c43f82150c42 0x1a5210ac107024a)))) (q (q (q (w 0x305c10a82d70daa 0x19cc35e87df0bba 0x185c30f862105ba 0x1f5c59687d1024a) (w 0x41c0f687db0f9a 0x24741b141ed80fa 0x18742d4887d0c32 0x188435e861f0ce6)) (q (w 0x49430b887f0892 0xa143e187ab020e 0x7b60f687af03da 0x199410ac6d30e29) (w 0xac411c82f8850f 0x10060f6873086c7 0x192c2fc86411155 0x1f459687228b53))) (q (q (w 0xaa415984368d53 0x171c61a8728886f 0x1bca363c2e30952 0x1c9c12186c7050e) (w 0x7b420086a90e3a 0x1aa624a8c0a850f 0x964329887f0429 0x163438e8243086e)) (q (w 0x1cd403e87230bba 0x7b60f68401050e 0x8562b3858104f9 0xd6c00a8019061d) (w 0x21d213ec323063a 0x4160828063065a 0x198c4c988d70ee5 0x41c22486650de6)))))) (q (q (q (q (q (w 0x12c20242878fb6 0x41c43e87a3056e 0x12a44e842b78952 0x1bcc489876886b7) (w 0x112433186651326 0x10061438b2d020e 0x12a42918a6d154d 0x148e4cb894a880b)) (q (w 0x12a417184491682 0x100608384010d8f 0x264c37989130ec9 0x41c22486630cca) (w 0x1012200c40100fa 0x1f44202c2dd0d62 0xa1c03e87cd165a 0x15245bd42878802))) (q (q (w 0xb5c170865b0eb6 0x25fc2ef82a903de 0xa1c3a9883110b6 0x1d4a200c1ed017e) (w 0x2374585465b817e 0xeb43b981010956 0xfe42188915077a 0x100432d80b109aa)) (q (w 0x10c60c440183da 0x5b409484dd14ba 0x204a218c877078a 0x10c2200c07d0802) (w 0x200c45f87770202 0x264c46f83f910aa 0x198c36944318c3e 0x20d412187770862)))) (q (q (q (w 0x2cb406182870b36 0x1af2218c1ed0802 0x12ac1d684dd0ba6 0x174e3a482430e6e) (w 0x134232dc2ed0ed1 0x24a2268c34b069e 0x1aa40f386d58026 0x2c3c2bc8549050a)) (q (w 0x16e416386a709f6 0x1a9e2c685dd092a 0x1c0432d84d10dd6 0x12542dc82a9058e) (w 0x10c42c685dd0ba6 0x7b405f83f9165a 0xaa417642c78802 0x1b4c3b2440192fe))) (q (q (w 0x1372218c24300fa 0x237c0948877067a 0x10c4331861f1326 0x40420088090956) (w 0xb1c40b87450eca 0x7b405f828700fa 0x217a19ec7db058f 0x17742c685b90552)) (q (w 0x15fc3e944018cea 0x100423f849116b6 0x1f7c1d684dd0d7a 0x1f44143875f0956) (w 0x1f43e6833d165a 0x18440674287858e 0x1cc2067c0050bda 0xf1c5a7433d850e))))) (q (q (q (q (w 0x1cd44cd86c68803 0x1f43918b2d0e4e 0x10c619e82870e3a 0x7ac37584d10e01) (w 0x163424a86a90d4e 0x45439044d18bba 0xb7c11c864b145e 0x21f417e830305b2)) (q (w 0x137435e86b10cea 0x134438980c90172 0x1c6400283f9086e 0x1c744c2858d0e5a) (w 0x7b45968727075a 0x1c8c19e84310bba 0x1bea08ac28700fa 0xe8402f41ed8476))) (q (q (w 0x13c2143c3310a32 0x10b4510433d8776 0x4945288b248863 0x134605f860a886f) (w 0x185c48e887d1139 0x1b4a2e9c1250c32 0x184612181131416 0xb9e43f887d05cd)) (q (w 0x21a232dc3cb0ae5 0x260a125c24b013a 0x2b8c1f746a783c6 0x4aa354c5b51652) (w 0xacc26846c79842 0x2fa428a44d18486 0x1bae08085d28da7 0x146237bc2490705)))) (q (q (q (w 0x1bee2a581bb0662 0x1442380c0a101e5 0x4445be4721872a 0x132c5eb411185c2) (w 0xea423184de8e5f 0x226c293894a88c7 0x5b2293c2ef0226 0x1ac20b6c2e70d62)) (q (w 0x2afc3bf478785ce 0x1e8e170875c8f2f 0xc0c17e82391691 0x1ec616f8bce8f57) (w 0x199c401c7ab055a 0x219615687aa90c7 0xff619483fd0da5 0x1b4e3338b670f55))) (q (q (w 0x17f2434c46310c5 0x140243bc0c3016a 0x226e1dc836f06d6 0x219207dc3c701f5) (w 0x29a21e3c125017a 0x18fc32185f1017a 0x2f453485f88c87 0x74413281d490cb)) (q (w 0x13fe27f826e913b 0x229a451c22903a1 0x1e1c58548bf846a 0x234635681148f0f) (w 0x284225ec4bd0a4d 0x108421f4527856a 0xf2420d841091af 0x244e212857a91bb))))))) (q (q (q (q (q (q (w 0x149a48cc4211441 0x117c407452785d2 0xa0414187ae924b 0x192422c80ce9297) (w 0x11660028a2f0d0a 0x22a43738bdf0b85 0x96417c86530c12 0x2d2a17cc5830486)) (q (w 0x14ac3dd88e309f6 0x2aa2324c58312ba 0x11244ef8b990092 0x1b9c36e86651152) (w 0xbe405c80c90c92 0x17843e385830f7a 0x143e2873d0f72 0x252c12186cf0506))) (q (q (w 0xb8421f87688193 0xb843bb85750192 0x1442064c0c905c6 0x2ec2324c5130ee2) (w 0x53a3b8c61f125a 0x16e4053829b02c6 0x58e5df855c829f 0x13cc2c7814f0e3d)) (q (w 0x208a0a7c8c908f6 0x53e03e814f0aee 0x28cc225829b02c1 0x58623d858f0796) (w 0x16e40b085771025 0x53c23d84f30b1e 0x6440c98572829f 0xa6e42f877682c3)))) (q (q (q (w 0x252e3e6807d0f9d 0x25ae54c807d1169 0x25fe1c88015066d 0x134a0a7c4c3029d) (w 0x110620b84150882 0x260e256853f0b8d 0x314095802507c1 0x1acc46c86bd0c42)) (q (w 0x1b86370853a930b 0x26362a3832f0a21 0x4924cdc52f0c75 0x17f44e8c1290042) (w 0x19c443f861b1196 0x11144ed49d78cda 0x19a401e804115ca 0x92c4e88129157a))) (q (q (w 0xb9c08886170d62 0x192a01ec1070956 0x17a2088c1f90b0e 0x7e62de85bb0b1a) (w 0x684282802f03a1 0x9f424283ee8497 0x225e44b83f0888b 0xf6c01f80250615)) (q (w 0xc2e092812b07c2 0x10421c7c0ef071d 0x6aa4ecc3110626 0xacc02241ab8bba) (w 0x279e022876493b7 0x268a17dc2b505f5 0x64c28a49a3805e 0x13345ad4a0b831e))))) (q (q (q (q (w 0xb843ad4a25899e 0x23841418676946b 0x238600b800d0026 0x12404d80271551) (w 0x64c0c786d4947b 0x1e94470879b0dab 0x1a0c26047198e32 0x1a0e26487948983)) (q (w 0x90c05d80cd022d 0x1e5605d8844822f 0x1e5e15482b50f2d 0x1aea3adc4ab0eb5) (w 0x2116009800d002e 0x1634469840902c1 0x434505893902c3 0x5c3ad86af108a))) (q (q (w 0x1e940f48013001a 0x282c0b087ac8eb7 0x43429e85c70daa 0x137435888a9108a) (w 0x5863d283ad0eb6 0x3400b827f0ced 0x1e5c17e475b8026 0x19d459b877f0eb6)) (q (w 0x5843d487a50d7a 0xf242e489388eb7 0x43436a8a0b1406 0x27e422e868d0f36) (w 0x1e940b087a90eb6 0x4c0068191002e 0x43651a81e90326 0x21c20b0c2eb152d)))) (q (q (q (w 0x10620c8c3190a5a 0x289c58d475b823a 0x1e9624483f68f2f 0x24e2422c4c912cd) (w 0x195428988e1887e 0x144c47085149417 0x10840f48193031e 0x13d2086c10d0f26)) (q (w 0x1b520c7c79f02ce 0x3400b86bb021a 0x5c00687fd0026 0x12241c7400d8026) (w 0x4362108410802f 0x64e0d785190d75 0x7a63d582b91691 0xc44264810d0ff9))) (q (q (w 0x244a1c7c00d0626 0x177450145198506 0x1d8a470c7fd0f3f 0x1b0c22680c7148e) (w 0x146449885b90d7e 0x238434686d10bba 0xd4c17e82a90cee 0x16340068359069a)) (q (w 0x244e24f875a91c3 0xc4421283ad09ba 0xd341a9838f158e 0x237c006831306b2) (w 0x3d413a438f8ce6 0x15cc120838f082a 0x341898311062a 0x2384336887f0b1a)))))) (q (q (q (q (q (w 0x2684443438f8ffa 0x2b612180ac91c3 0x2382513c45d019d 0xd341a988e1862a) (w 0xe3c006830f06b2 0xe3c1708762871f 0x1d8e4bd86ba871f 0x2814108853d0325)) (q (w 0x19b40068311062a 0x1bda0c9c2e30602 0x2744465827500c6 0x84630d86610252) (w 0x3418983111225 0x1d8c2e346f7823e 0x1d8e0068311062a 0x2b1a489c0f50421))) (q (q (w 0x244c20a842113da 0x1d8c37786f111be 0x1bdc0c98239046e 0xd64182866b05c6) (w 0xc4c1a683530622 0x1ff41c786ab001a 0x64623381908327 0x64c55284250ff9)) (q (w 0x341ac8353069a 0x1b0c0708b84860b 0x50434782b50576 0x1cc0c0828315ee) (w 0xc0411d86c90cee 0xd6444c866d05fa 0x1b44006834d06a6 0xc4420a80f509a6)))) (q (q (q (w 0x2a941c786ab0626 0xd641a9834d0326 0x38624f8305001a 0xc4c18883050821) (w 0x1052070c0e1001a 0x384174894f060a 0xe3c3558193154a 0xd341a9831106b2)) (q (w 0x3861fc800d0626 0x60605b80c50bf1 0x1454288822f0aa1 0xc1620e83f28327) (w 0x118422884a7120d 0x221c5bc86768627 0xd4c18783590d76 0x23821c7c00d069a))) (q (q (w 0x38454c807d061e 0x341ac834d06a6 0x166c4d0868a89a7 0xc54006830f069a) (w 0x1a2e50381148cd7 0xe3c269868d0d76 0xd341a980e11532 0x19ac347800d06b2)) (q (w 0x10a43d2434d8cee 0xd361a687fc86b3 0x16a1c7c4c700b5 0x157c20144d38986) (w 0x196e2c9865a8807 0xf1e33a8621078d 0x95c12c80cd032d 0x1aba335c2ab048a))))) (q (q (q (q (w 0x24ea33bc06b00e2 0x236448e8b350196 0x17c605a85f08d1f 0x1aee1df879710f1) (w 0x2d8a364c0c70dd5 0x1acc30486eb9112 0x247437546f78d7a 0x85c16c83128dd7)) (q (w 0xc0c17e84df09ba 0x22ac5ce84008627 0x1f422e885c8803 0x1e5e21281688ec7) (w 0x21023d2c0691289 0x137a44cc7df033e 0x22643e348e188c2 0x25c1cb808c9133))) (q (q (w 0x1bde37b89f8872f 0x41c4dc8a510251 0x24ee0ca89b89227 0x251612182e11399) (w 0x253e3e38a0710b5 0x25ee25383a311d5 0xc124f6c4270af9 0xd41824a358792)) (q (w 0x212a01ac3c90072 0x154201cc255022a 0x145c0d6839f03c6 0x236c42583330caa) (w 0xd423986ab0146 0xe4413841d0792 0xe64a7885b04aa 0x65401c894510b9)))) (q (q (q (w 0x19bc14d40398eee 0xacc12e81ad923a 0xe43ab80bf032a 0x205c44c894f0e6a) (w 0x10e41cc827c8073 0xa6e1e488cd082a 0xc16288839f0821 0xe661cd839f082d)) (q (w 0x1d5e03180490251 0x3a44ccc111595 0x24324a2c4930902 0x243c0b8490d865e) (w 0x15844be490f82d6 0x1c7a4a7c2a310be 0x12041f8497d8986 0xd6607183589497))) (q (q (w 0x29461e680dd07e1 0x296627d8aed147d 0x297612180bf13e1 0x11641ab838b0b85) (w 0x9c05c80491152 0x27c4055846d0cda 0x25a44da82fd139a 0xb8c52e85830486)) (q (w 0x90c4f840b98576 0x1e0a236c2e308b3 0x2c1c0a083f1005e 0x1e0e0be848906b2) (w 0x1d02534c1190829 0x1e7c3ef82e312ea 0x2c3c08a853d0f9e 0xeb43e987db0faa)))))))) (q (q (q (q (q (q (q (w 0x1f5427d88fa94db 0xfc201ac0350fa6 0xf5c226846511fa 0x1d0c4d78356950b) (w 0xedc1da8b5a935f 0x4bc1c88416952f 0x4be263839309de 0x2061a7848d0101)) (q (w 0x22a116c42d0459 0x464361448d8466 0x23443ea4aa78236 0x1f72468c7dd0bba) (w 0x23443e74abf8f3e 0xdcc28348d1957e 0x15e42128284957f 0x2445b4ac78aee))) (q (q (w 0xdcc3f3832500c2 0x141c38e84fb062e 0x80c3d785191756 0x22ec0ab87cd05a2) (w 0x23444a588ef0b7e 0x2afc5ad45198fba 0x146415285d5099a 0x22ec468894b0bba)) (q (w 0x272228cc7dd0b7e 0x120c5ad84cf0a9a 0x146439f8bf3059e 0x16fc3bf88bb11de) (w 0x23444a585dd0b1a 0x15fc3ea45198fba 0x1dfc5da848316b6 0x2c7c567454d8bba)))) (q (q (q (w 0x2b5424d83550876 0x8c40f8829f0a9a 0x14cc51282a51392 0x17742c6877f0a62) (w 0x1f74468894b09aa 0xa5c11881f08937 0x153a14bc2a51392 0x2c4424b85dd05a2)) (q (w 0x81c14b8a2506e6 0x252c3bf88ef0a32 0x16fc45d87dd11a2 0x289424b8b1d0936) (w 0x23bc28c8207052e 0x16fc3bf849b1176 0xa5e3ee88d11296 0x252c14b88d70fa1))) (q (q (w 0xa5e3e987dd11a2 0x252c3d7868b0fa9 0x2cf224dc7dd07f2 0x188446c812b0686) (w 0x117c4fc86bd0d66 0x47c39f8b6f0a33 0x153453687cc8a9b 0x1ae22a6c7dd023e)) (q (w 0x153438e45d5884a 0x153624d87cf0baa 0xb041248a770ebd 0xc0417e8239046e) (w 0x1c743eb86750cca 0x1f3c2a681570baa 0xa5c3ef82e30936 0x1af44ba84dc8937))))) (q (q (q (q (w 0xeb414b87df0936 0x2407942978f5e 0x15362268a468937 0x454345c7090f9d) (w 0x1f4411685e30faa 0x268a14bc7dd052e 0x684281850506ea 0x1cfe4d884d68e13)) (q (w 0x15ca222c44516b5 0x28405284130886 0xa6c0548572814b 0x2941f883f3087a) (w 0x137a052c4fb0792 0x2ca45ca429b89c2 0x11e44be84d307e2 0xfce1e4890d088a))) (q (q (w 0x3cc1998aa70829 0xcbc18240f38d86 0xfce20d83f2860b 0xcda209ca250825) (w 0x123221ecadd143a 0x18c51744438742 0x224443d444580ca 0x1042246c3950722)) (q (w 0x1e12270c41d0792 0x12c426e487b8abe 0x22de18c8a4e9123 0x105245dc161120d) (w 0x124c3a148d18666 0x28d419187d291df 0x252e55380e70fb6 0x38c06b80f30fa9)))) (q (q (q (w 0x1f7c209815301ce 0x3ce1e4841f1296 0xf5c47e815907e1 0x5640ab89ae82b3) (w 0x1f4454280f30b7e 0x13e411681a3093e 0x107c4a587db052e 0xfcc3e940f38792)) (q (w 0x16fc2cd8a030bce 0xc420acc7d5052e 0x138405184f90142 0x5660ac87da8623) (w 0xf4a1f9c0110935 0xe14483449b8b26 0x299426e821f070b 0x18c443f86bd15ca))) (q (q (w 0xae415786170c42 0x11440588133024a 0x1f243ed82971576 0xd7424f844d0fae) (w 0x3fc26487d1144a 0x1d7c17080f30e3a 0x2652270c1590fbe 0x16342eb8ad50462)) (q (w 0x2ca41888aba91fb 0x1f6c188c3c9083a 0x13863bf844d09c2 0x17224a5c3a315d1) (w 0x1b0c58784fb0152 0x15dc01a87d30faa 0x10740ac87df0792 0x28c27c88d70fa2)))))) (q (q (q (q (q (w 0xd60ac87df0fb6 0x1824065898113c9 0x1b0e35988d90d7a 0xfc23e9c40b0bb5) (w 0x37c040498194e6 0x2eaa040c17d0016 0xddc19249a389f6 0xa0c39940338066)) (q (w 0x30c2f849b18f8a 0x3dc07e8a668be3 0x3dc07e8a2e9393 0xb9416d85f693cb) (w 0x11dc1a3847085b7 0x140c106826e868f 0x23ec187420d834a 0x69c1a644718a0a))) (q (q (w 0xf3c4f1447188e2 0x151c32d801488ef 0x364075834c8cb7 0x25264a4898a93c7) (w 0x2896391807d0e49 0x28d63da807d0f6d 0x1d1a280c27d0a01 0x201c3e788250cba)) (q (w 0x14040b288c2948f 0x2c420b2c4fb04fa 0x16621bdc37b06ee 0x4aa527c93903d6) (w 0x2e4c13b4a67817e 0x177c47e4a6d84ea 0x1e641ee4a77891e 0x11e424286d08f33)))) (q (q (q (w 0x41c17f8278950b 0x5ec03d42ff877e 0x134e1e784d280f7 0x1232534c3d114d1) (w 0x108c097448d899e 0x282e27d8a0a825f 0x2ab2195c32b12f5 0x2a0c088436186c2)) (q (w 0x45e00281168223 0x25c04782270115 0x1ccc06387dc844f 0x243c103817092f7) (w 0x2bd448740318062 0x245e94171861a 0x2ab6007834c954f 0x13ec5bc819f1779))) (q (q (w 0x27ee0f189fa957f 0x2b2625882ef0e81 0x10d62c284350b41 0x23ce4a688f30e71) (w 0x4ac0948103172d 0x1fbc5318124929b 0xd244a6806500c6 0x116c227845d0d0a)) (q (w 0x17f45cb86d694c7 0x1b5e4a6806500c6 0x9d2459c2bf1165 0x13ca145c28d0516) (w 0x16a146c4c90bbe 0x1fcc3c24acf8992 0x36c3f147f385c6 0x2b561db8b588fc7))))) (q (q (q (q (w 0x256456cc5e3108d 0x25660bf807d103a 0x13d256ac3b515a9 0x123c4ac8ad515b2) (w 0x1084423495982fe 0x256603e881d12b2 0x13c256ac4450c95 0x211a56cc3b5098e)) (q (w 0x256456ec80d165a 0x207403e8adc92b3 0x2d641b6818e95bb 0x1e041888abb098e) (w 0x178c0a7848f0f36 0x262a0c7cadd0842 0x13bc11d849f1536 0xdb617485e306de))) (q (q (w 0x131c277897f0219 0x1604425836d16b2 0x2c9c2de88f50ad2 0x123c0b3836d8eda) (w 0x10840a789590e16 0x2c820b3c5e315ba 0xb343ea823b05d2 0x212c0c2876d0552)) (q (w 0x13cc1468b59093e 0x123c05881670726 0x178c0a789590e16 0x1c5a0b3cadd0842) (w 0x138c44a816b014e 0xcdc08640a78842 0x16d42b480a70cf2 0x53c247836f06e2)))) (q (q (q (w 0x29e1a584210bc6 0x31c3b686db1095 0x13bc395849f0992 0x178c210848f1846) (w 0xb343ea82a915ba 0x2522086c18f101a 0x1db4033823b01ea 0xe44425872b082e)) (q (w 0x2d64246812f098e 0x1c2c247810d014e 0x10842f1814f12b2 0xdb40b38add1516) (w 0x123c2f18421029e 0x29e56e89590e16 0x15a41a58679064d 0x29e0538846821b))) (q (q (w 0x148a097c7f50ee9 0xb8c3318993093e 0x1ccc3ee812f020e 0x1b3c0bf808e82cf) (w 0x18403382590e1e 0xddc1b580b10246 0xf2424283ef07e2 0x273c40a40678842)) (q (w 0x18cc572808500ce 0x198c07f891d0c3e 0x4bc3ba8b4d0cbe 0x90c24f84c3098e) (w 0x48e4e7877480cf 0x27bc412412f902a 0x6165f287c482d7 0x1f744bd8bb30891))))))) (q (q (q (q (q (q (w 0x20fc27d8709157e 0x1f144248b1910ba 0x5ac40a81850e66 0x5ae4a189ed104a) (w 0x3d424486cf0155 0x90c3d484f90622 0x26c413f87dd00ce 0x5ac46b885d05c6)) (q (w 0x9fc3ee812f0f8a 0x19e3e2816b1362 0x492097c23b1375 0xed45a683cb1502) (w 0x5fc21384f1076e 0x1ffc36788150912 0x9fc3ee82430156 0x19c41289b1020e))) (q (q (w 0x4bc38787c502d6 0x198c30f887f0cda 0x9fc0b387dd141a 0xb8c03388250506) (w 0x19e3e2816b1362 0x26c413f81230fb9 0x2052097c7c502d6 0x21742f0812f14be)) (q (w 0x14f43c2406780ce 0x15241af412f8a26 0x5ae033885882cf 0x64c565834b154d) (w 0x524565418589f6 0xcc0cd890e831f 0x13ec0b88b110a06 0x5ac5f7883282e3)))) (q (q (q (w 0x294c1fe8ac482d7 0x1c2455f43279766 0x212441f833789f6 0x5ac14b827f07ae) (w 0x10ba0b5c8590f8a 0x15f442c435f823e 0xdb4140885886db 0xdb4215885886db)) (q (w 0x20943cb885886db 0xdb61b6881502d6 0xf6c1e083c3060d 0xf4450c430787c2) (w 0x23821b8c4230232 0x129c25083490ff2 0x13843e643778ea2 0x924055439188ba))) (q (q (w 0x275c1bb4393855e 0x19cc0d883fd91be 0x41c11b8301073a 0x41c1fe86728363) (w 0x138610886b487fb 0xe4c3ec865106ee 0x1f2414b81b1020e 0x18041fe44e38fae)) (q (w 0x1f5c271866d0ce2 0x138e08382970f92 0x342291c1070c29 0x494020804305fe) (w 0x400181070252 0x9d402589168003 0x185c43f887d04f2 0xaec0f086130002))))) (q (q (q (q (w 0x1f6418082fd046e 0x608383930a46 0xe18082371041 0x21fc33982790fb2) (w 0xe4c3eb86170c3e 0xcfc0944043852e 0x41c3eb80010086 0x245c13a40d1852e)) (q (w 0xa0f0c87f10fa 0xe4c06881e10cda 0xae408387d70002 0xf2c54b4003852e) (w 0x109c24483f109e2 0x60407d87cd093e 0x24f44c9817f145e 0x8dc33186fd0c96))) (q (q (w 0xc1ce82790476 0xe4c3e487430572 0x10c09280b113a2 0x138c3e887d70002) (w 0xd22001c107052e 0x22242968387086a 0x275c5088aaf03c2 0xbf42b0866d0cde)) (q (w 0x1f5c00080030156 0x608382970f92 0x22a413c8b991041 0x1c72001c58310fe) (w 0x1f7a000c22d0002 0x2021c43f05c6 0x346345800197a2 0x222403189f70005)))) (q (q (q (w 0x19b433789490726 0x1d7c2c1898b01fe 0x1c7402182970fae 0x43e78421045a) (w 0xe06885e10fbe 0x12fc2a98bf50b39 0x1b8c377886d0f0a 0x160c07f83930422)) (q (w 0xc3af8239046e 0x1c743e487d70086 0x5643e68421045a 0x1f3c06885e10fbe) (w 0x15da000c2970002 0x2e0c37840038bce 0x5644ba88f10f9a 0xa5c00087d10b06))) (q (q (w 0x4440f48bce8087 0x2dc03184450bf2 0x188444481250252 0x27e435e86b30cea) (w 0xa0c38e80ff01a3 0xa5c3e487d70afa 0x217a088c0010fa2 0x2ca408e841311de)) (q (w 0x4443e680f30792 0xeb426f86bd0cea 0xa5c00087d10ebe 0x1f7c00e80090016) (w 0xe4414b40438086 0x10c079c0010fa2 0x3d446687d48087 0x1dfc4fc898501a2)))))) (w 0x10c07987c90fae 0x43e882830e3a 0x15f414b80350f9a 0x6b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904298627124),(1,1144052860529148120),(2,67),(3,1805979735667294212),(6,163),(7,119860593524869),(10,119860593524871),(11,1013428127954018461),(12,119860593524883),(13,702641815212294172),(20,9187469458837173674137),(21,1121523314164293729),(22,828759099802173573),(24,623988277361495025147052269716),(25,14228693133),(26,75263823598275122259370036),(27,1031448573710205077),(28,139649050722388),(30,309514329482501458472519041049),(34,572010483016966175),(42,13825794191),(45,999917878962176135),(51,138555177050236),(54,65287897906426778783719557),(58,16912449599),(59,578524555094182224912445523076310490021892),(61,8117414155484079988869),(62,16979255381),(64,1013422626637553797),(65,4422080338314117699579800034803847),(81,1121518367436087431),(82,4685803661178187157829537433280644),(83,139103657795741),(85,34088887402518),(86,68723637919766),(87,15790975927630359339028),(92,572025879266762781),(94,14942159953224739758086),(100,77682782190751096599945312),(103,25388475337673277540712452),(104,2535563673064633013018258957320196),(112,118207298977924),(121,1121514516795596852),(125,1540282755445891091),(130,51682885181447),(133,2150145887743282344719585862893574),(134,9261301474976778084557),(138,1139537711398584407),(139,6287759928510736218614215030775814),(145,1134975281522974745),(147,1261021641035644935),(150,1121523314164293758),(151,14094352928083975069818),(152,3910970977696532963332),(153,279256163923705876),(154,77380587498728999716487330),(155,224857241894961),(164,117661570228358),(167,9445872500154771898583),(168,68723033759766),(169,972894631594926228),(170,153933305790481),(173,1441203012210237461),(176,210015244632123),(177,1445715960773869616),(178,4685803660875844981924644397580420),(179,9408970012505484394658),(180,136903694655641),(181,138546787311701),(182,53332488675359),(184,41875367670886330267351052827533484180),(193,8707894651364618895557),(194,76776087744999524440522920),(195,1139534415213011092),(196,5111721883152247919017174500581509),(197,3252323),(198,9445872513899808006341),(199,8523413693231168553094),(200,1711554783766814797),(201,1144041314113405126),(203,160531650748420),(204,6936804533563708219540),(209,972895731106570390),(212,810742502202318980),(213,1148557009911881881),(214,169891593175100),(216,309517049934625056153189867545),(217,161631296610310),(222,136903627808952),(223,126455515504774),(225,1819630178432172085),(236,1819630179841818677),(243,1040433780048076967),(244,1819630179707600959),(246,11275468849),(247,391847256468660249),(248,102266259734690),(252,9335169523762027266236),(253,1116962533086240797),(255,69823731201487537983512728),(256,8707894651362471190696),(260,9408979015306290380975),(261,8449626707038980866180),(262,8449626698792509481108),(264,1042377552047759445336470528022),(266,14094443002825301549118),(268,10551960975468025602070),(269,1711436585126035509),(272,14905541226990418763829),(273,126455716831366),(275,62871743399174749788635270),(277,9445872477612233072813),(293,8449626696043126374533),(297,102266662445202),(313,170436315299878),(317,3579060207451055112223),(318,1031444175731146949),(323,69823804943402543954854023),(325,170428396429334),(326,77078356066364783855329440),(329,1270082716897075218),(330,126035017979635242799349786),(331,136901278269492),(333,3579082725447514112020),(334,1031448573240713380),(337,32988704530454),(338,1148557009912316094),(339,1914090322020401200),(342,1819512527667970077),(347,15237582615368918310916),(352,307041168527758110209454997532),(353,851279847053607069),(355,76473081297118850762317849),(359,1139514621251829917),(360,860291444757594268),(365,1751958533391613983),(366,15238051006223510855705),(371,227055661408287),(374,391846156487090201),(377,2080959),(378,1139547610023395481),(380,4686035978764534849556),(381,1441220604396478512),(386,8523413694331284504783),(387,102762605791365006471888902),(388,32039855025580842439712786),(389,6896712543703496560642099014475796),(390,16913375373),(391,887298196832829572),(392,9187478468785342161058),(393,58492522495126516876928237622786490412),(394,124804368744580),(399,136904298635417),(402,116561924366468),(403,571996605668770215835023360020),(405,53332153065494),(410,391846156487090196),(411,76170850062924567069237417),(414,557140121178950018838906011792),(416,871612556682188538033276657684),(418,1441321209106374676),(419,12839492374438441811996),(420,15053020595190753755202),(422,9798992004),(424,15384967400829514850329),(425,932334193106534532),(427,210015244755038),(428,1013427027301343385),(429,1855552871975321687),(431,1008925627905638425),(432,2515281262251981731508037960089628),(433,69822545502228),(434,15385147574503101579341),(436,139103522521172),(438,138550613057660),(440,1148541614467260563),(443,123323420671528301392224322),(445,127008962617485),(448,554659403773521579766935830664),(449,262463237744553761983627837444),(450,2150158271677700482952799449350159),(452,1153058408905384089),(454,3309667),(455,8302007728900404797575),(457,68723637968918),(459,7637744768020833730696),(460,1076479072627450006),(462,34088081997846),(466,123314344747336099095494722),(469,193520556744781),(471,193520556802065),(473,53332488470545),(482,1540281106178498585),(483,1072088112990536504992887652358),(489,9445881521098660233422),(490,981902380739747986),(505,810733705035423879),(506,1139527816062607517),(510,6510962999822120831143220852498438),(512,846844682533366882416177201171),(513,1540298698364862486),(514,1040401339421220889),(515,238052790648870),(518,210015244632158),(536,139104932864153),(539,270245116378267668),(542,77077507502626044578029774),(543,140204444491992),(544,76775054659769705311027350),(545,16040190086),(546,1787965337627672585),(547,1139528917520195737),(548,170432825565206),(556,34088887427092),(561,193520556679197),(566,69823015329812),(567,2150173130585465956269840052797468),(568,69219342060625074274320518),(569,1139529467276009619),(570,1121515609998917656),(571,1139534965237276850),(574,1117016417478754461),(582,9445881502405955821775),(588,436899746759016496),(589,9445881510103007060174),(590,623989487689483388551901184148),(594,1585320401255964703),(604,572025877991956559),(606,8523538463),(608,2150173131189928875084353894891550),(616,29139004497942),(617,1013430327178879111),(620,29319919527918515348176916),(624,874017706704947727950189633558),(625,75262273535774198335963161),(636,1121518367436087446),(638,15436906723),(639,71637304308265030409142420),(640,8707894651365021622478),(646,175936893616188),(652,436895895045480468),(655,4685896367176086364180),(657,176477454934023),(658,270242367599181832),(659,4686036011753104908319),(660,572025878461734937),(668,136904298659993),(669,138554371571884),(672,314470321581096005162735452204),(674,1648386740299874350),(678,8153843720634889347092),(679,9445881522747927412910),(680,139654017433774),(690,15053034108739421585474),(701,1148557009912266936),(703,1148554809681158351),(707,208915598639163),(716,1144052860663316666),(724,67298455096058082983895344337523884036),(731,262470492037476332793191866414),(736,1720444882952806479),(738,3136225748696426758169),(740,9482775003198496850098),(741,1157563659545469103),(745,28412966764657727445843988),(746,136903627448473),(748,279244069295800340),(758,1751936540138848260),(759,4612068869479248314397),(760,14499438108649850052614),(761,9371959420870940672028),(762,38388006850642804537008153),(763,1751958533056086060),(764,1823994134176776196),(765,116553869893655),(766,1842008532686258180),(767,76171514145718916993065096),(769,3579082725447514095624),(770,810733700538114069),(771,20737433692),(772,3547445),(773,2213848007114865426452),(774,3318029),(775,3350799),(776,423386198426689567),(781,3449113),(783,3514649),(784,3547417),(787,3318043),(788,2150158272886700134584118252052486),(789,8449626720235536687237),(790,3514653),(791,3547421),(792,3383583),(794,3547423),(796,3252517),(797,762591013689665897835383635974),(798,3350821),(800,3252519),(801,89168609670513698986409990),(802,3350823),(803,1769972931565568044),(804,1071983720075215016),(805,1783483730447679532),(806,2515281263158786803703400460992540),(807,636377653938286083874718392489),(808,1842030525603495980),(810,127008962560166),(811,4612100396326377136148),(813,631421661876679606973020651655),(814,562996686222671901),(816,3449143),(818,3547447),(819,14942340130748496445506),(820,207993875794555023565875363844),(821,11364509447229480017964),(826,3547457),(827,7895967656007152246870),(829,1031423831812808851),(830,18858098736),(831,12081062043),(832,3318109),(833,1148557009174143191),(834,14610298737421724516418),(835,1878068121400131634),(836,1945622115810689074),(838,954843394345042004),(839,1878047778421514269),(840,54407270264861707702018069),(841,14361501719),(842,1153061709319749822),(843,1720444885033295959),(845,631419243840446821342454792354),(847,3449175),(848,1040457422433755271),(849,141304157438079),(851,1564845),(852,633901773896604304574244364498),(853,1143994578694602878),(854,140754200207513),(855,963850593599782998),(860,136903694557337),(861,3210116313280722411545),(863,684627416702812184),(864,1008886589873487968),(865,13023838211936069525533),(867,2213847999418284015624),(868,28412966877251568299925529),(870,1860053722890649650),(872,136354073264332),(873,792313664997628419433094881326),(874,15503900835),(875,1842126184927215641),(876,119688342092276803664707650),(877,4685896366076104794132),(879,1121521666105204832),(880,76171071311239820191498376),(884,815249949046530182),(885,15385147558008749203492),(890,1040457422299537541),(891,4612122918172804685860),(892,136903493329049),(893,1040455772629491847),(895,990910129817165977),(896,6641530511650326749316),(900,9298190461721445212293),(907,1035946675980648595),(908,1335320),(911,999919528296767638),(912,1040455772763971782),(919,1148557008704381135),(924,175930383761439),(925,170430141210655),(927,37783433305411993916276796),(928,4685968444013859700798),(939,153934245339143),(940,1148557009912176828),(941,67103316034428397904085126),(944,175926021627933),(945,9371513496330056687701),(952,15827698275141298602004),(956,8389361709),(957,5608382203394840240152),(958,4685909891720205819926),(960,1139534415213011140),(961,557138307531822040482724389012),(962,210015244730478),(963,53332153073695),(964,1026939476591943827),(966,1153060607123431581),(968,3394592769464886042644),(970,14647097636781151133702),(971,136903627546777),(972,25692699239116721896062996),(974,1153060607526084765),(975,1148557009912258773),(976,6789217066326523355284),(977,1376319),(978,8523224521153614848135),(979,1540278906014343187),(981,222122824515644),(984,2621487),(985,12544348973408069525524),(992,175926021685293),(997,68725986926652),(1001,77078245444445487419154622),(1004,175930249560109),(1009,990910679572783251),(1010,1148557009039925468),(1011,3579051193653321211912),(1013,15384967400829514850324),(1014,170428396429350),(1015,1787965337627713540),(1017,69827176546364),(1018,1396185707030241305),(1019,8449626718586067517589),(1020,15053020599039849799746),(1022,136349240836228),(1024,1010197459362789713817104908354),(1025,222122824515613),(1026,572010485097603134),(1032,12618969110132251762695),(1040,3910970977696532979718),(1047,3910939452499141386246),(1053,193520556818524),(1058,1148541614467752086),(1063,810731501514899477),(1065,37782953658532082238308398),(1067,227056332455986),(1071,21475328031),(1072,68010194893611054185111712),(1073,96717976684280812919078941),(1074,122414069709916001290829830),(1075,950360688592978068),(1076,871606505633623526136498110493),(1077,1720444885033271358),(1078,1720444885033271327),(1079,21475328045),(1080,114860497212369227316109380),(1081,38386973864503724162400276),(1082,3468379737509561810952),(1083,15089733919008555704326),(1084,1387155418501259289),(1085,210015244632147),(1086,3383639),(1087,3383607),(1088,1144051209046761598),(1089,279252315633008660),(1090,382840056743927830),(1091,125358956986572),(1092,3416445),(1093,4612172460519632535612),(1094,130857387319462),(1095,153937466564628),(1096,1585336894332993567),(1097,9408879927867479834831),(1098,66498963579883003948712076),(1099,544758907139085351666620579974),(1100,1040455772025454743),(1101,1031448574515880142),(1102,6973684508163130572936),(1103,1134975282328625239),(1104,9150148068793314353205),(1105,8818331890087829471368),(1106,8818584123006264868998),(1107,270242367599198228),(1108,3383679),(1109,170444033024019),(1110,9371986445218155643015),(1111,391859901523443743),(1112,139654620438613),(1113,11363757328498918924313),(1114,981901280825409620),(1115,1531277205324841037),(1116,1148557009912430812),(1117,63473212937128245191069332404762427436),(1118,136903694655657),(1119,797170121071312916),(1120,8302025742199402438809),(1121,127008962543780),(1122,1148544911861473446),(1123,1148557009912299708),(1124,1139534415481462938),(1125,170428463259667),(1126,69823657410009289765077124),(1127,9187519004481194483847),(1128,8523368657784918950023),(1129,140204713124056),(1130,3121461),(1131,140204444491991),(1132,3416405),(1133,972895731106242695),(1134,1013431976379195590),(1135,3514721),(1137,279256165802983460),(1138,3449173),(1139,1153058408234393753),(1140,990910679707459732),(1141,3579091736498750930966),(1142,12416393268),(1144,210015244730462),(1145,572025877991751711),(1147,15033172031),(1148,69822344200230),(1149,1031448573777313925),(1150,9445881522747390787746),(1151,972895731307806868),(1152,1387155418031357977),(1153,20871364656),(1154,226505905651792),(1155,262470492037476332793191841836),(1156,1927609365695995929),(1157,1139511872942481555),(1158,8523409190731657134287),(1160,37782510945685361694113852),(1161,3210003713942578470920),(1162,9335025395928627650708),(1164,139104932864215),(1165,9408852908469007302810),(1166,3416373),(1167,8449599696438547349637),(1168,562996688168853533),(1169,25692699239112873404039188),(1170,954821951384952861),(1171,139654620749947),(1172,1040455773099180166),(1173,3579082728199984545812),(1174,3514709),(1175,140204713124024),(1176,140754199945385),(1177,9335083926778918805640),(1178,1585336894333083677),(1179,9335052421375286984858),(1180,139654017376430),(1181,169335864131637),(1182,1819512527466643500),(1183,136903493353625),(1184,1148557008301629628),(1186,995412629462950021),(1187,9445872513899069612189),(1189,193520556695583),(1190,15090697706923750531080),(1191,563000534982975510),(1192,85838345315539249942134796),(1193,1783483730783207455),(1194,37783433305389451108917273),(1195,1391681012522254396),(1197,21476286524),(1198,1711436586065690677),(1199,4686035995257209241638),(1200,1008905833676054624),(1201,170432825540646),(1202,572025877991956511),(1203,1013431976379195542),(1204,69823015305254),(1205,9335034403677772824780),(1206,10201063448),(1207,25568985148),(1208,21475328017),(1209,14227767359),(1211,17046683711),(1212,1017933926738911410),(1214,1013430327178879126),(1215,1035947775090065607),(1216,8117526774611486359576),(1217,1720444883154100286),(1218,1589821251701121029),(1219,270242367599198216),(1220,126458200227923),(1222,1148544913740849359),(1223,139654017433777),(1224,563000536660877337),(1225,3514711),(1226,1153061709319880926),(1227,3137847),(1228,4686022485557972975654),(1229,6247291675880199660605970904662022),(1230,1585336894333083733),(1231,127008760733831),(1232,1135033015347019972),(1233,1139537714687090857),(1234,5213205735017699780030608983892137),(1235,1139514621721690274),(1236,101716705206406),(1237,7969952822025031950489),(1238,684616968859017240),(1239,6641530497904686121052),(1240,1135044007711178776),(1241,1261037034399662085),(1242,69827377725500),(1243,9298190461723391656069),(1244,169328817643556),(1245,21475876912),(1246,1139536614974398628),(1247,968391031027835033),(1248,11363577184513824161817),(1249,572003885477257241),(1250,1139536614974136484),(1251,170428463489062),(1252,262463237929012188375112933380),(1253,1022420481855627428),(1254,562984041838952484),(1255,46732801204249),(1256,153933305790469),(1257,5497566633712541106244),(1258,1022418282630906004),(1260,67103352950414751847989380),(1261,572010482547023901),(1262,69823015305238),(1263,170432825565222),(1264,1387177408264028180),(1265,99516339626118),(1266,14647012049144898576388),(1267,7821991497737477521461),(1268,1540282755446382662),(1269,23689936956),(1272,279256165802983444),(1273,562996686826676249),(1274,4612235510914549719069),(1275,208915598884909),(1276,23623114844),(1277,138551150108828),(1278,1261054626988498963),(1279,279249566853939220),(1280,4612235510914550038588),(1281,140754200223957),(1282,572017632124321840),(1283,136903493230745),(1284,828761849185280148),(1285,75264155698220744161214630),(1287,9371513496329989578834),(1289,69827377405990),(1290,124258908332187),(1291,3468379744108309430294),(1293,138554371571901),(1294,999919528296767623),(1295,572010485298487313),(1296,139104932864216),(1297,571990141582049302),(1298,1139528367697231896),(1299,2535541388932638598572930024652804),(1300,1711437685778513980),(1301,114860497212360430753120276),(1302,563003285439946777),(1303,1787965337157812228),(1304,1711436584052219964),(1305,9335065929974743187604),(1306,139102583947432),(1307,436899747228958751),(1308,15385147560759206117436),(1309,138546786803735),(1310,2435177404755479814165),(1311,130857387729094),(1312,8449626694393858932872),(1313,9408956492909435797708),(1314,170429872848918),(1315,76170222797047273213313074),(1316,1031448573240516772),(1317,8080646798916378140820),(1318,16644038719),(1319,9372081034555299676359),(1320,990910679572979859),(1322,136347965464671),(1323,3210102802481169088534),(1324,1121527164602982526),(1325,1720444884026662943),(1326,279256165802811417),(1327,140754200305877),(1328,8707894651362471149736),(1329,693278462113119973416116961305),(1330,170426852696089),(1331,1261037034668236808),(1332,972895730300821651),(1333,153935184863237),(1334,1396277516049760262),(1335,95668787273862),(1336,8117540287063797440645),(1337,119311306506264),(1338,1139542110049312935),(1339,9408979012007553679517),(1340,76473265944715673285705885),(1341,1589840493758890006),(1342,1585335794821406800),(1343,208924121587772),(1345,208915598762076),(1346,1117016417478811854),(1347,210015244607550),(1348,169876224393236),(1349,1139547610023649464),(1350,1116979029519540358),(1351,990910129817288852),(1352,108312969494662),(1353,175930249535519),(1354,614083547383473059176660402310),(1356,981902380337037398),(1358,29058646076),(1359,572024229194088508),(1360,127008962281581),(1361,1860056472475123774),(1362,981897982155882520),(1364,2435177404754204606468),(1365,8412688192243149996164),(1366,981897982155833478),(1368,8191327264458147037330),(1369,1026940575633998021),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,1589840494832894014),(1373,1121517267924459668),(1374,1585335794821480533),(1375,8523427202928861323396),(1376,3579091732646768836616),(1377,8523395679381877997718),(1379,1153058408234385576),(1380,572017632325795871),(1381,1040455772025454726),(1382,76473007717332334281031812),(1383,9408852906269715611783),(1384,1139536614974202029),(1385,1144052860663341242),(1386,262463237744553761984097697801),(1387,2793783),(1388,68010194893611054184792209),(1389,139654017458350),(1391,136345952182351),(1392,170427658002457),(1394,1288081172555046926),(1395,828755249295925287),(1396,1585320400517718047),(1397,7822122094977765023765),(1399,1148554810150936802),(1400,4564077015301645584507787325751447),(1401,1008859098793811993),(1404,138551150149807),(1405,8781690619463803961513),(1406,1540298698834763798),(1407,619042261483807790925434208406),(1408,3579082729299630088214),(1409,69521204589670402033369222),(1410,549710667369995814319500083332),(1412,1121527164602957921),(1413,1585320400987488287),(1414,129757876101284),(1415,1121527164602982497),(1416,129757876101316),(1417,972895731307823254),(1418,3579091739248268337174),(1419,563003285842878486),(1420,140204444491960),(1421,1540278906820018201),(1422,103915929854108),(1423,1126026915805282482),(1425,32987026718737),(1426,169328817643540),(1427,9335178538108174434461),(1428,990910679573217413),(1429,1040455773166313607),(1430,139104932864213),(1431,21475229727),(1432,7268863942938726662278),(1433,119687567288493311217205314),(1434,1387155418031472669),(1435,175930249560117),(1439,1396163717401845785),(1441,117661570228361),(1442,130857387704455),(1444,222108462866476),(1448,9187491977934352736390),(1449,1139534415213011077),(1450,626466879220458553219195666564),(1451,1842030525804879918),(1454,1540278906819649545),(1455,119860593524904),(1456,633902378470167534939766292628),(1458,1072076023584829469702064586758),(1459,1819512527668027438),(1462,5608202044564190724116),(1463,810733705034899477),(1464,1026904283628871701),(1466,188022327492615),(1468,1040457421158785193),(1471,2150158270771006118244577152696351),(1472,213308208881668),(1474,981897982155915292),(1475,9445872502354264948909),(1476,77380587633858429484122274),(1480,9371648620262064889941),(1483,15089819494548301324294),(1484,1720444884831682607),(1485,2535563671855448907461399987404804),(1487,227057674961006),(1488,1144041314113142950),(1489,1116978479696093205),(1490,136345952182359),(1492,64685132304258521911074982),(1494,1117016417277452433),(1497,11474266673745844420628),(1498,77380587539282836839481501),(1499,1148554809681133743),(1501,138554371514557),(1504,1148557009911980201),(1508,1040455773099180169),(1510,34086538362897),(1511,21475344431),(1513,9298190461723324547204),(1514,136345280520215),(1516,1148554259522642124),(1517,815249950523097250),(1520,9408915964910768808070),(1522,136904298537113),(1523,619039843558363570424115511442),(1525,423386199433322527),(1528,4612172453919945277469),(1529,9445872513899338244253),(1531,21475344401),(1534,136343468785686),(1540,126450347532375),(1545,127008961519655),(1549,77077544414110445611589794),(1557,810742502202318983),(1559,62870489056614781230874760),(1561,5608382208890720657432),(1563,6641264766282667540532),(1564,8818584123006264868997),(1565,140204444491929),(1566,626466879220458553219195666567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715733 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5c10f809d0705 0x5d43ec812513a2 0x3fc5328a9315ca 0x188431a875f05c2) (w 0x136c35e86750cca 0xa0c38e8035093e 0xa5c3e487d70afa 0xd600087d101e6)) (q (w 0x1eba021c10f0bf1 0xc6c0684035806a 0xd0c094409d88ba 0x4464fc86bd0c42) (w 0x56611c82b9114d 0x11841fb89070162 0x2743e68111089a 0x2c5c27182d905be))) (q (q (w 0x1f243eb81070656 0x1f3c00087d1052e 0x1da04ec317006a 0x168c30686670572) (w 0x19d41e3888903d2 0x27e435e86b30d6e 0xb7c16c8853075a 0x4a403189d102aa)) (q (w 0x1174200866880ef 0x18c03b846108ca 0x1984092812913a2 0x1f243eb869f0c36) (w 0xa5c0838b170656 0x199a03bc0010fa2 0x1ad40f489f908c2 0x2c5c03b81558ce2)))) (q (q (q (w 0x1f5c27181070656 0x43e882970f92 0xd604e80350f9e 0x27615d84650931) (w 0x15f401a88ed0e39 0xf6419c89e8806b 0x1acc35888d910fa 0x30da0bac3bf09ae)) (q (w 0x1f3c3e6845d077e 0x43e884250856 0x19a20c0c035052e 0xcec03184650f4e) (w 0x4944e881290222 0x55434f861b00ee 0x41c271832b162e 0x1f4414b87c90fae))) (q (q (w 0xf5c3e7871d0002 0x1de01a8001085e 0x192a088c6d70691 0x261406887ef0f62) (w 0x161c35e86750ef2 0x3464fc86b31112 0x1dc20e80f30f9a 0xd414b87c90fae)) (q (w 0x60400087d10e3a 0x143c2ed40018fb6 0x3f45cb40358832 0x1a14222812b0252) (w 0xeac4a589fd0692 0x37c0364077894a 0x3ce16f85f680db 0x2fda0c0c4010bf9))))) (q (q (q (q (w 0x1440df41e185c2 0x49e081812680a3 0x192a0dfc3550935 0x232c22281210516) (w 0x11ec2458a9883d3 0x13142658a98843f 0x134c1c78014845b 0xbfe2c985d6852f)) (q (w 0x162c12482eb0529 0x272c3fb8270852b 0x42408780ce85d7 0x27344f880ab004e) (w 0x1162067c2e10486 0x2e64483410985c2 0xcee43585c30716 0x290a19fc9eb13f1))) (q (q (w 0x35c1a64383899e 0xe3e1e48a3316a6 0x2c021c8c11b11a1 0x11944fa81130abe) (w 0xf1e3b287450956 0x1006412816b1029 0xd32209c45d07b5 0x21b206dc0ed01b6)) (q (w 0x1c7a20cc7f5132e 0x11ac4ab4435899a 0x19945224459857e 0x126e59888fe8933) (w 0x2baa265c4350939 0x1cca271c0010c0a 0x11943a2450f86da 0xc7429d455388ba)))) (q (q (q (w 0x162e27d88c30a06 0x2264468459d8352 0x78c53045d78666 0x69c53045db8aa2) (w 0x268429d83250a06 0x78c0dd81490696 0x13ec32485130a22 0x117418b89108bef)) (q (w 0x58e0b183028bfb 0xc8c300c3791621 0x181627d862b136e 0x53a306c3950771) (w 0x3a0a7c5e30842 0x4542f3400f8642 0x15862b0895c8643 0x1b9428182590a56))) (q (q (w 0x1a6449681950c12 0x31c1df83dd0f32 0x178c40c4613856a 0x7942cc4615822a) (w 0x19c419462b963e 0x19a61cd8b508c67 0x2c7a293c5830a4d 0x73a21dc5970876)) (q (w 0x2312103c203040e 0x2ad40ec4597836e 0x105c2b688988cf3 0x1a2e19784c7121a) (w 0x96235bc2b90ca1 0xcac34245618ac2 0x48605a8121088a 0x1052367c4951575)))))) (q (q (q (q (q (w 0x125c45a46e58056 0x251459446fd8906 0x1aae4cf86aa8e17 0x283a387c3371081) (w 0x1c3a38ec3bf0ec6 0x209c03e83d704fe 0x31c3b889088e1f 0x5ac2168735020e)) (q (w 0x1c7441a471f80fa 0x209c38780010e3e 0x184c19c86ba8e1f 0x210427d86b90e6a) (w 0x403e816b056a 0x1c3c45e870f104e 0x184e12189e08673 0x1aee03e87b302d5))) (q (q (w 0x1f1a105c3250415 0xd2c61e43398672 0x13ec49c85511596 0x1c4659187108e1f) (w 0x175439a89cf0eed 0x17fa38ec7c70672 0x2afc5bc864f005e 0x1f1c2ffc4fb1262)) (q (w 0x1c74000833907ae 0x25dc0f743399082 0x374137471d8e6a 0xa142be471f849e) (w 0x209c37281d08e87 0x18407a8107046a 0x19bc09581250606 0x2c9432c891d0c3e)))) (q (q (q (w 0x22f40008039056a 0xce440b8a070e6a 0x2d9c5a48bce8dcb 0x3e43a8c5f90f56) (w 0x18843048125068a 0x1af403280630cea 0xc4424f84dd1582 0x217416383ad104e)) (q (w 0x281c00087350dca 0xfb41f487c7117a 0x21543d680050162 0xfb641a8339102e) (w 0x209c45e83210aed 0x205c50383ed1576 0x95419046e58672 0x1aae01786aa8643))) (q (q (w 0x74c0eb820303cd 0x9c4126824f0d56 0xc8400089d504da 0x205c50380390aea) (w 0x1f2c09043218672 0x1411a8987114e 0x41c58b82b510aa 0x1433081548d57)) (q (w 0xad40558b170656 0xc4a0aac243020e 0x19cc35e89070752 0x244c30f862103ea) (w 0x7440308129130e 0x1aac0aa8277035e 0x2c5c05582df05b2 0x454121885d056a))))) (q (q (q (q (w 0x1b9419089310002 0x281c39a81070656 0xe442a80050f8e 0x205c1f68abb104e) (w 0x22020aac8350672 0xce440b8155084e 0xad40d682588627 0x205c0588b2d10ba)) (q (w 0x412181550672 0x281c38e41ad8626 0x415a8abb104e 0x6b4596885d0626) (w 0x1f1c19c881702aa 0x179c15d85f282ab 0x24438841ad90ba 0x281c0e38735035a))) (q (q (w 0x154432a83a10f8e 0x78c1028adb1272 0x140c2d7830d0a76 0x210427d8a590afa) (w 0xce440b83eb0072 0xfac2bb815506e6 0x6b619c881702aa 0x42f380bf0be5)) (q (w 0x1f1c50388bd0e6a 0x210427d85030b5e 0xce440b83eb0072 0xfac2bb81ad02aa) (w 0x55619c881702aa 0x6b61e4841d07dd 0xe40aa88c31081 0x27545db40398672)))) (q (q (q (w 0xbaa0aac0ef0f42 0x140c461831d1436 0x19441bb41c789f6 0x29fc18181f50627) (w 0x222446f866d04ae 0x197c331887f123a 0x15942d04321856a 0x29fc201865112ba)) (q (w 0x7d4253888910fa 0x261c43a86190c2e 0x10402581291226 0xb6419082771552) (w 0x1415a81ef05be 0x30c05a8243020e 0x261c0fa81308097 0x1455480411226))) (q (q (w 0x214406180b5020e 0x7bc16c82df0096 0x1eac03185f88083 0x21fc30f866d0252) (w 0x1402082770cc6 0x30c05a8243020e 0x954163804b10a2 0x240c59f4041823e)) (q (w 0x47c12a82c700ea 0xf141bf836080eb 0x5b425586111616 0x198c4c988df0eea) (w 0x10403a82f7167e 0x12c42880c7000a 0x47c12a82c7017e 0x95416387748083))))))) (q (q (q (q (q (q (w 0x49430b82e7023e 0x186448e8613020e 0x1060838041024a 0x188435e80050625) (w 0x19cc17e82d905be 0x67c0e3404b8c3e 0x9fc45e804b1072 0x12c40783128097)) (q (w 0x1417e82df05b2 0x188435e861f0ce6 0x49430c88d90d76 0xb7c0d8404b820e) (w 0x1d600283770ca2 0x1e84135856f176d 0x1d20f7c27f01de 0xabc3b281ef0e9e))) (q (q (w 0x2f0402582a90576 0x188435e861705ce 0x49430c88d90d76 0x12e0838159020e) (w 0x168c1bb84610301 0x21fc43e888911be 0x19bc33985230042 0x14bc18189870cda)) (q (w 0x140ed82b90472 0xb6403a4021820e 0x19cc29183fd11be 0xb641c94159800a) (w 0x6c40f482fc83b7 0x18840948159000a 0x76c03a86bd0cca 0x16a45a44159820e)))) (q (q (q (w 0x2744408815905be 0x1994310887d0252 0x1403a86bd0d62 0x1dba03ac10703b6) (w 0x566010807505c2 0x6c623282bb067d 0x140d8803d0edd 0x86010807502b2)) (q (w 0x2edc4fd856f04d5 0x12a03ac27f1782 0x23aa010c0010042 0x1e842cb8329113e) (w 0x10041d6810701de 0x12e5e0827f07f2 0x2f40cc82a90f55 0x4a4058806300ea))) (q (q (w 0x1433a8621024a 0x27440c040bd84fe 0x19c4291887f0c36 0x114c43183490cda) (w 0x1a9435e89f908c6 0xcac0258755017a 0x45e0802110a2 0xe408380050082)) (q (w 0x11740b687148043 0x2f63c387148097 0x56622885850e7d 0x1c9405ec3ad0179) (w 0x109c39381bd0303 0xd320edc7230afa 0x3b6367847301da 0x9d429e899714b5))))) (q (q (q (q (w 0xccc07a85170e2a 0x1c4c07688d111b6 0xe41718c330566 0x1c9423a83c90f3e) (w 0x41218723022a 0x1c5415a80ce83d3 0x127407a8434819f 0xb844f880b10546)) (q (w 0xf2415a84d50486 0x179c067871502ae 0x1c8c39284751406 0xa0c0f489b109aa) (w 0xa0c05e827f0002 0x6bc454812e817b 0x160c514895f0dba 0x62c29686d8819f))) (q (q (w 0x1bcc344859f06ae 0x141de8a9d0dce 0xad417185830486 0x1b341fd8448825f) (w 0x1b9c36e84f70cca 0x122451480cf135e 0x90c09783f1089a 0xb8c17c80b10b06)) (q (w 0x2a92097c001056a 0x243455d815308f2 0x2c409787250792 0xe415a82e305f2) (w 0x297c2f185e10c66 0x405e8727084e 0xa0c13f872d0e46 0x179c216857d017b)))) (q (q (q (w 0x16fc05e81db0b36 0x62e0d78a12825f 0x4be05e812f0af1 0x1d920f4c0bd0af1) (w 0x202423a83ad0f0e 0x4bc01c81e90bc2 0x15f405e81db140e 0x281c0ed412f817a)) (q (w 0x2c3c40541db817a 0xb8c1d687410a7a 0xe440484750952 0x20540d582f50d72) (w 0x2f409781db0e46 0x4be08982a2817b 0x12d425d832d0c51 0x145f588af066a))) (q (q (w 0xd7415a87690486 0x1c2419b8bd30002 0x2f41eb882909f6 0x20643938283105a) (w 0x1ae43bd41db8b36 0x7a605e80010072 0xe40f4842d0d21 0x1c920f4c0bd0002)) (q (w 0xb8c17c41f597ca 0xad401c81e90573 0x2db20f4c1f50002 0x17841c48001056a) (w 0xb9c097884e85cf 0x7d40f485e10712 0x2f40008243056a 0xcdc394412f83b6)))))) (q (q (q (q (q (w 0xf5c097827f063e 0x4be0ed859b017a 0x1f45128be51031 0x2f41eb812f0c66) (w 0x18e45998174825f 0x33400286eb032e 0x76e22e82b50cae 0x135c16f84a710a5)) (q (w 0x76c33786b305f6 0x14bc296855b0ab2 0x16842c385a30b0a 0xad422e80051506) (w 0x5d43ca8b3283b7 0x23941d688b716ea 0x1b74371887d10ae 0x90c15a865703b6))) (q (q (w 0x2f41df845d000a 0xf5c19b876a82eb 0xefc51b859b0506 0x5d400080bd08ba) (w 0x19d44b84175825e 0x76e15a83af0d7a 0x166c40d84fb0e11 0x5c42fe860083d3)) (q (w 0x7a440d84fb17a6 0x166c1eb8243148e 0x415a86570162 0x1c140bd83ad08ba) (w 0x41218a4703b6 0x11742cd828307ae 0xf5c19b881a83b7 0x5d40ed859b0506)))) (q (q (q (w 0x19da0bac12f017a 0x1f440d89330cf6 0xc0457389de83b7 0x137c35e86750cca) (w 0x12408b41e985c6 0x182422489df04b6 0x12612182e30cca 0xecc382807303d1)) (q (w 0xb8c0ed8001075a 0x1f414181ab0072 0xf5c0ba8401025e 0x1f43b34117817a) (w 0x2f41eb81750802 0x7d6158854083d3 0x7a40228ac90556 0x408b845b089e))) (q (q (w 0x207c01c83ad03b6 0x5d4200807d0356 0x2f41eb80050506 0x12c3994117825e) (w 0x4bc05e83d7144a 0x1ca2025c1170e4a 0x12c3cb83d70bfe 0x165c1674117817a)) (q (w 0x234c47e85b90816 0x1c52097c5dd0b1a 0x2c3c29e83ad1592 0x1c4c09780390e52) (w 0x2f422e845f0e66 0x5d622687190096 0x2aa0c5c18b0001 0x92c2728b0501ea))))) (q (q (q (q (w 0x144c114854b02e2 0x90c27d86a11416 0x15dc1718a210002 0x2c40c587290842) (w 0x1c6405e83d705f2 0x415a804b089a 0x18cc32e871305c6 0x1c9c02584211442)) (q (w 0x412180bd02ea 0x235c01c4171822e 0x12c0ba872702e2 0x415a896e82e3) (w 0x2c443944175822e 0x2a7434c83d9062e 0x86c2d0852b0abe 0x40b882b502ea))) (q (q (w 0x5d64b680bd022e 0x133423b829f0549 0x22e41b98b108317 0x306c0c58aa50a62) (w 0x268c27d804b0afe 0x16441288b1e8357 0x96c087810a83b7 0x1824024844904ae)) (q (w 0x12612180050cca 0x42e379887b07b1 0x84c29e80490d32 0x76c0f381f10a26) (w 0xc5c548809907a2 0x14c44de8b11032a 0x2f408b800107f2 0x1a8427d81710e5a)))) (q (q (q (w 0x6ac01c89a30096 0x7a638c81750e66 0x53c2e389ad0e4d 0x14f40248aa50de6) (w 0x7c428982130a96 0x2641e881db03ce 0x2f40ca81a10d7e 0x13ec396800107f2)) (q (w 0xb8c4d1804b0d42 0x12638c81ab0072 0x144a04cc00b0649 0x53e0f381f11146) (w 0x2c9c29e8b0f0e4d 0x1c4c2af82cf0f0a 0x236434786f307b2 0x6bc4ef865f0cca))) (q (q (w 0x53c0f585911742 0xc5c04c86bf005e 0xe40f480491186 0x13ec35089a30356) (w 0x2f438c804b07ae 0x1ccc0b881170002 0x2364085404982ea 0x2f64ef865f0cca)) (q (w 0x12c2ea80490e51 0x12e08d834c8093 0x1922085c0490e35 0xe208bc1e30aa2) (w 0x30ec47b417185c6 0x1ee20b8c10b02e2 0x10fc01c41758092 0x12e02588cc8357)))))))) (q (q (q (q (q (q (q (w 0x7a6085853902e9 0x140c064817d0061 0x11343dd84fb0aee 0x10b44ae85a10a56) (w 0xa0400082b50b06 0x2e6451e40318c66 0x22a422489df04ae 0x1b9c36e86650c12)) (q (w 0xad417c80b10062 0x7a414080010486 0x10c431980050b06 0x124085817102ea) (w 0xc461d80388063 0x2018c10b02ea 0x79412940c98936 0x5a429a8c2a8217))) (q (q (w 0x2c4446189a1031e 0x23320b8c4fb0afe 0x802025c04b0232 0x5d661780970a6a) (w 0x5920f4c1a51491 0x1c3a100c65b069e 0xc212dc57f0a96 0xf2c52541818302)) (q (w 0x42e085865a853f 0x1be435685e70b3a 0x135402488c3064a 0x440188b0f09f6) (w 0x194c454869685cf 0x90c15a82570072 0x94c000820b0cb6 0x13ec02481e5034a)))) (q (q (q (w 0x6540088031161e 0xa0449f8bd28417 0x124173820b0352 0x1722105c4fb0b36) (w 0x230a12bc54917b6 0x2294577429d853a 0x199439d875c85cf 0x140c48e893a85eb)) (q (w 0x1574181852b0cde 0xbd436581ed075a 0x24840b6873685eb 0x5ec2a983c7077e) (w 0x59415a82f502ea 0x2c3c29e80490002 0xd2c44d837b069e 0x59627d803109aa))) (q (q (w 0x179c1ea81e904ad 0x5941408579127e 0x244cf820b069e 0x135402488a50022) (w 0x13ec0c0859b0e32 0x1e1a0b2c031161e 0x6063b58175875a 0x1243db803102ca)) (q (w 0x7a6024875c82cb 0x90c002899b0435 0xbf43378889123a 0x1194513420b856a) (w 0x9c04d810f0416 0xad417089f1139a 0xb8400080ad0486 0x592013c03103d2))))) (q (q (q (q (w 0x9c024871b0f2e 0x15f446989b0804f 0x42a0b2c027084a 0xb9c2ce831d0022) (w 0x234c200860502e2 0x13ec013804902d2 0x632085c031161e 0xa045aa8acd0a62)) (q (w 0x242c685dd125e 0x42c21582e70802 0x1eec013804909f6 0x2a92085c04902ca) (w 0x7c43ac824d0876 0xa1456889a71712 0x16342ee892f0a92 0x1ccc27d8b0f0afe))) (q (q (w 0xc4024810b0e52 0x1d72013c0270e32 0x1241d6810b9592 0x14f401880270072) (w 0x59658787ba804f 0x9e0188049004e 0x23f2018c4971129 0x4740d140498bba)) (q (w 0x5c615d85f482d3 0x24a0c6c9650eb9 0x7a64c785510466 0x7b617181ed0739) (w 0x2e7c30b420b8d26 0x8ce15d87f28437 0x1daa140c2dd06b5 0x2c243dc416d82da)))) (q (q (q (w 0x15b41e481490736 0x294445e834d14e2 0x29c42b68aca85eb 0x2b2a17bc2f5117a) (w 0x22f417a82f7062a 0x22f43dd42f594a2 0x140c2d285e685ef 0x98413385c9163e)) (q (w 0x13ec2be857707e2 0x15c41f484fe85f3 0xfdc13388c28627 0xb1418985ba863f) (w 0x83432d81f10bce 0x15c418f83e9063a 0x19540dd82f90ad2 0x15dc17b84fb147e))) (q (q (w 0x4e17a80130afa 0x6ee2be827d063d 0xbda162c5490bcd 0xbd419883cb0376) (w 0xbe428941bb8026 0x1740dd82f709f6 0x162a009c2f50026 0xf2c0f183f104ce)) (q (w 0xcc402e827d1416 0x3452884fb08e2 0x176510857d063e 0x99c130862b0b15) (w 0x1d1a0ddc57d07e2 0x7b2119c5830466 0x20e0418233020e 0x8fc041817f0415)))))) (q (q (q (q (q (w 0x6ec2b883e9041a 0xe5429e81af09e2 0x195445683550df6 0xe402e8193147e) (w 0x267c510843f0c66 0x15f418f831d119e 0x294401384fb08e2 0x4c00688bd09aa)) (q (w 0x17619985168027 0x445e80130f75 0x2c7c0f58ad28027 0xd34452824f0c92) (w 0x8fc04141bb89f6 0x2d1429e899f004e 0x23c105408389f6 0x20c0d28503041e))) (q (q (w 0x267c50583a1035e 0x24340dd86fb168a 0x18144d083e704fa 0x13ac01c82f709f6) (w 0x22f401385e109d2 0x18cc244848508f2 0x20e2bb84d5090e 0x2c7a00ac0151559)) (q (w 0x2c4428183e704be 0x6ee27d85a70b5e 0x1f1439e87a30361 0xbdc2bb81bb0f72) (w 0x4c2be88bd0106 0x15fc13e41b18002 0x13ec2bb89a10bce 0x1edc0b687b88377)))) (q (q (q (w 0x151c577856d1126 0x5445e85770bce 0x120424981bb0f12 0x113404181b1092a) (w 0x52009c0010026 0x30e45e940158032 0xe2041c4fb0bee 0x1edc3e2843f031a)) (q (w 0x3420b6ca350f6a 0x5b43dc80d188ba 0x1efc3da8a350f8a 0x22f40098027000a) (w 0x226420b416d8002 0x103c37485c8831b 0x69c00788c28363 0x15fc21a88cd001f))) (q (q (w 0x6ec19981b08377 0x47c57785cd031a 0x15dc45e8027001a 0x293c324418d89f6) (w 0x93c1e88b1f0b96 0x25f4007834d160a 0x22f43458577001a 0x19220d8c4fb119e)) (q (w 0x2c7c527859903d6 0xd345e9824f069e 0x14ea0ddc18509f6 0x3c281834f022e) (w 0x6c420781bb034e 0x179c0c2868b119e 0x15dc45e84fb031a 0x445e80130f76))))) (q (q (q (q (w 0xbdc000400f82da 0x2c3c29e810a8027 0xe400987b9075a 0x15dc00785e311a6) (w 0x4a2007c001117a 0x304c58d401381fe 0x1bbc332869f04f2 0x41c17187850de6)) (q (w 0x1264379410b804e 0x41c17187850216 0xa72085c233004e 0x293c0c2411789f6) (w 0x69412f8b1f02ce 0x20c1a783d5022e 0x9fc45280110daa 0x9942de416789f6))) (q (q (w 0x5b64de85310916 0x16e42a5858f12d5 0x16ac5f34135826a 0x97c132813508f6) (w 0x5b419288c31622 0x44004816715a2 0x9fc36a84fb114a 0x4d451a85f6826b)) (q (w 0x10bc000827f0aea 0x4d60078027023e 0x2c7c13188950215 0x45c0088a4f07aa) (w 0x19a429e834f06f6 0x160c0c285f70106 0x139c01c8633066e 0x15e458c85e309da)))) (q (q (q (w 0x9c08f842f026a 0x1ee2041c00f0002 0x3c21080010bfe 0x1b7c00740838106) (w 0xd7c013410b8106 0x2e6a09ac10b001e 0x2e6441740b7816e 0x1f6413c827516ea)) (q (w 0x19bc32f869d0dda 0x1dc20b3c2e30b06 0x2e643d086f10162 0x1a1c12486510426) (w 0x27dc3338349071a 0x1d2c0b3888906ca 0x14a40b884b90966 0x2c6401c858305c6))) (q (q (w 0x20e4000800504fe 0x1f40b58027020e 0x4d440d87bb077e 0x20c405810b0106) (w 0x151c26789948107 0x4d613f87b88217 0x3c04184270002 0x20c21387b882cf)) (q (w 0x13ec4d2416d801e 0x5b4498836902e3 0x20c1eb800102ce 0x19544144167801e) (w 0x9044b0826c82db 0x61630b887f04ee 0x4a4030896103ad 0x40b681af030a))))))) (q (q (q (q (q (q (w 0x9c20e8819020e 0x5b60078083084e 0xaa415d81ef0e91 0x179c4b08154830b) (w 0x3c21381671262 0x5b20aac0010106 0x95c1038203025a 0x25844ea886715de)) (q (w 0x1e4c0aa80750332 0x59c49885e70b7e 0x4041800f084e 0x1c1c45f87a480eb) (w 0x3c406e8b23069a 0x179c0c280750162 0x206408380011262 0x3c0418427083a))) (q (q (w 0x1ee40b38633004e 0x4d40078083084e 0x3c0008083084e 0x12b4251834880eb) (w 0x22a436b819106ae 0x1ac431088d91112 0x1453e86bd0d66 0xf43ae4083875a)) (q (w 0x55c002803d8f8a 0xfe421780010f1a 0x13540078027023e 0xfd401e40f180ea) (w 0x400280f10aea 0x47c1fc842f02ae 0x1d426a800f004e 0xfd42ba878c807b)))) (q (q (q (w 0x24c4351802081e3 0x47c1fc842f01e2 0x3c03a84d5004e 0xb0201ec03d0002) (w 0x8dc11c855502c2 0xcfc35e86751376 0x260c0028a6313f2 0x40c0d9412d85c6)) (q (w 0x241c322828b0fda 0xeac11b82390692 0x19cc35e89bb05fa 0x260c096861f0c42) (w 0x2014002887f1152 0x200426e412d85c6 0x185c35886d70756 0x1ed440283ad025a))) (q (q (w 0x9c17180050f7e 0x166c078812d80ea 0x3c60ab800f0002 0x1f1420e80830f69) (w 0x3c07887b70f7e 0x20e013803d00ea 0x2d7a068c00501a1 0x42c166879d0eb2)) (q (w 0x1ed406887c50bba 0x43db87bf083a 0x3c60138075001e 0x20e0418039007a) (w 0x2c2418a81b900b9 0x185c24f8aa280bb 0x184027812b1586 0x4d60dc833303aa))))) (q (q (q (q (w 0x3bc4f18b2b085d 0x59e16685e682ab 0x179c199890b0699 0xb428a81d51686) (w 0x6dc114854b0a92 0x59a016c1550f42 0x5563d0826b0a92 0x1d943ba876f01a1)) (q (w 0x75411a89ff05c2 0x173457f80f5009e 0x17a027c4d50bce 0x263c4ff83a101ea) (w 0xb8c09a82350392 0x1774166803904d2 0x3bc4f1842f009e 0x142c28481550162))) (q (q (w 0xb42b3856f0ada 0x1354007811f0a7a 0x20c000893104fe 0x10ba027c02700ea) (w 0x3bc07580d900ba 0x3c0008027023e 0x206a02ec07509aa 0x2bec16685e70fa6)) (q (w 0x1e84504826b03d6 0x2c242b3856f00ba 0x1d426a800f009e 0x4498827f007a) (w 0xb4587403d8106 0x3c013811f09f6 0x24c413f807509aa 0xb601e80830002)))) (q (q (q (w 0x1daa01ec5cf05e5 0x184338861b0026 0x894154889d05fa 0x15bc3d0826b036e) (w 0xf45878b0900ba 0x4013827f1262 0x4e01682d700ea 0x3c4068812d0071)) (q (w 0x10bc1fc87bf0f6a 0x1d426a800f023e 0xf6013801302ae 0x13e009816500e9) (w 0xf420e81810f6d 0xf60098075001e 0x196c1f1837b02dd 0xbc412682a1163e))) (q (q (w 0x3c20e80ef05ce 0x411882c30026 0x174401e84fb001a 0x3c201ec04f005a) (w 0xf421783f90026 0x13540078027023e 0x4e01682f300ea 0x19cc3df800510d1)) (q (w 0x4a431086bd0c3e 0x1443f88ab088a 0x1cf4013810700ea 0x1112016c6410026) (w 0x185c44781290166 0x41c0028685005a 0x4c39e87bf004e 0x12842298b14805b)))))) (q (q (q (q (q (w 0x29b42b18b5c807b 0x4a405980630c86 0x1994310887d111e 0xb423186bd0d62) (w 0x41c39e832b007a 0x1d40138013000a 0xd0c1f0402d8f6e 0x1acc31088d90256)) (q (w 0x1d201ec9f90d7a 0x4c39e80c10a32 0xb420e87b5004e 0x56c092402d801e) (w 0xb74140866d0c2e 0x218a027c2e3020e 0x118c26e8935095a 0x176002866d0d62))) (q (q (w 0x1d1a027c04f1035 0x27e2027c04f080a 0xeb4358805d124a 0x27e422f880a80bb) (w 0xab4081886480bf 0x8dc54380050422 0x18844dd82fd0472 0x17c35e86b50cea)) (q (w 0x17443f88a91196 0x13c20e874b05c6 0x9c03a80130072 0x193c2174013801e) (w 0x179c00984fb02e2 0x13540078027023e 0x4498827f00ea 0x71c19b4013805a)))) (q (q (q (w 0x413f800f033e 0x20fc068880a809f 0x13c40d841d1072 0x2f0401385bf0042) (w 0x1d4000802d0026 0x152401c400f801e 0x14f4144816103e2 0x8dc2ab88ba8027)) (q (w 0x137c4dd89830472 0x14171899d0756 0xb637686b30cde 0x52027cab909b5) (w 0x17743ac85b90872 0x1fd43b3405d8b1a 0x1d6329887f00bf 0x2972041c1951202))) (q (q (w 0xb1c40d40b38566 0x9c08f800f04aa 0x23f4298822c81b3 0x3ae2f1878f1172) (w 0x16e4154807510f1 0x201c4b5858f00eb 0x10bc07580390bc6 0x3c12a82c701b2)) (q (w 0x201a078c027023e 0x3c12a82c700ea 0xa1203ac027023e 0x7c42a58513036e) (w 0x1e3c07880750b22 0x13ec2f18b870af2 0x36421780eb0072 0x47c0078255058e))))) (q (q (q (q (w 0x1bb410a4075804e 0xc5c15487eb05c6 0x2c442de85b50382 0x1d4298811714c2) (w 0x13ec5c380eb0072 0x9541638807018e 0x10bc2f18579001e 0x1d606c8027023e)) (q (w 0x3ae27d81831621 0x9541638083100d 0x20e013811f001e 0xf8434c866500bd) (w 0xe404188c3062e 0x1d4226821f0e5e 0xb1c403842f018e 0x9c08f800f04aa))) (q (q (w 0x30ac537405f81b2 0x15e403ac6550382 0x14cc2d7839b0a96 0x124458888c31532) (w 0x206458783eb08fe 0x954163805f084e 0x364013811f001e 0xe6c2a580748107)) (q (w 0x63a03ac00f04aa 0x3c627d80090dea 0x17429882990cb5 0x7c42a888b911fa) (w 0x2c7a096c4fb170e 0x2a6209ac3cb0b1e 0x94c09a85010a62 0x4409681eb02ab)))) (q (q (q (w 0x3c40d481c11252 0x1e3c2bc8b8700ea 0x47c0078255058e 0x2ea2078c4fb004e) (w 0x15444c78193045e 0x56e1e681da825b 0x19540f881b906a6 0x684096839b0a96)) (q (w 0x15d42ee87b71346 0x2c3c27d878f01e2 0x17c06c84271032 0x47c0078255058e) (w 0x1eda078c083004e 0x7c40ed830f0372 0x1e3c1cd854b0caa 0xb1c2138819161e))) (q (q (w 0x9c08f800f04aa 0xf9427d89c511f6 0x17c06c80f11186 0x95416387b6825b) (w 0x586013811f001e 0x7ac14c805d0aa1 0x79c5e4814e80bb 0x19fc49b816100ba)) (q (w 0xf940968a99026a 0x3c408b88c3138a 0x109c40c8b0f0106 0x1e3c06c84fb00be) (w 0x47c0078255058e 0x79c32a405d804e 0x3ac5aa840b0a66 0x17420e834f126e))))))))) (q (q (q (q (q (q (q (q (w 0x2c33f857109f6 0x17e007825504a6 0x18436380c713cd 0x268c0f382a903aa) (w 0x65401c898f0aea 0x22e42da85db0b76 0x17c00a8531022e 0x9c00782550ad6)) (q (w 0x2c3c27d805d083a 0x1d5c407882080bf 0x258c4e081f70556 0x199430489bb05fa) (w 0xb8c3c286f30cea 0x2c7c2c0821b0486 0x15440c982130812 0x45c45c81950072))) (q (q (w 0x17c23b80150a62 0x14f420e800f004e 0x17e02e84fb161e 0x1d3c01688d9060d) (w 0x120c24b8014805b 0x2cc081802c8107 0xcfa016c2e3110a 0x12b401687450566)) (q (w 0x306c01c82e3009e 0x14f400684fb1346 0x20c271844d161e 0x3c12a802700be) (w 0x176a016c05d083a 0xa14563892f0b5e 0x3c12a8027023e 0x17402f802d09f6)))) (q (q (q (w 0x2bcc013402d961e 0x108420e802d1012 0x52016c00f00ba 0x192429885510316) (w 0x13ec007825514c2 0x1d22027c1eb03ca 0x112c04182e30166 0x64c2a8840b161e)) (q (w 0xf3c0c58a150072 0x13ec210800f004e 0x174016859103d6 0xc3c1e881da80bf) (w 0x14c408b8b110342 0x13c350805f002a 0xb6006805d005a 0x75a027cad707b9))) (q (q (w 0xaa411a85b90aea 0x1644121896911f2 0x14cc006822f03e2 0x230c017834b01d6) (w 0x1a841e8834d0342 0x96c01c8655035e 0x47c21081ff0a22 0x17420e84fb004e)) (q (w 0xb42bf800f04aa 0x23e411d870280bf 0x15e44d48091017a 0xbc02f844d0b5e) (w 0x68446183170066 0x3ac12183d1069a 0x6bc2bf80390696 0xe841ca853d0caa))))) (q (q (q (q (w 0x7fc288825b0d42 0x13ec013811f0842 0xb40078255083a 0x76c3ad405f80ba) (w 0xe7c0f886a100be 0x1444299822f04b6 0xd2c0ff80eb0caa 0x47c27d800d005a)) (q (w 0x1084013800f04aa 0x202c016c05d083a 0x1d0202fc05d083a 0x1a1432583a30a86) (w 0x19cc33c4083956e 0x11144d98ac10c3e 0xb8c00280830fde 0x24aa041c3ad01f2))) (q (q (w 0xeb4041845b0632 0x201415582b11072 0x90c17189f1110a 0x9c00780d9818e) (w 0x1084414805f005a 0x2bca02fc02d00ba 0x3c013805d0842 0x21e407f8a8881d7)) (q (w 0x16342dc82a90ed6 0x181c43c40f1818e 0x2ca096c44d0552 0x13343a582a505ae) (w 0x4b43ac88870906 0x9c00780eb01e2 0xe42ee810b005a 0x1342016c05d00be)))) (q (q (q (w 0x9c37e87450bf6 0x17c01c85dd0216 0x3c02e841d005a 0x1d1409787b481d7) (w 0x3ac3b280ff09a2 0x17c01c800d005a 0x9c007805d083a 0x27c202ec577005b)) (q (w 0x124400a405f8556 0x29ec44840eb88fe 0x3fc25882ef01e3 0x4be052827c825b) (w 0x1a8437a81ad0d82 0x15f4182828501d6 0x185441483c909f6 0x9c08f805d0bc6))) (q (q (w 0xb4006800f04aa 0xb8c059800e826b 0x3d4441414f804e 0x1b3c07680b111a2) (w 0xf24016814f0e96 0x3c12a82c71036 0xe41718027023e 0x5520a7c05d0bba)) (q (w 0x15440a481eb0022 0x1aba0a4c4fb0326 0x2e840f881b902b6 0x95416381490a96) (w 0x34013811f001e 0x52637a89a309f6 0x3ac1a6812f0359 0x5241e483050d42)))))) (q (q (q (q (q (w 0x15f458782850dea 0x1742ee814f09f6 0x954013811f026a 0x4be016800d001e) (w 0xe41d68ac90ec9 0x2024587853d11a6 0x4bc405802d1442 0x9dc18b804e825f)) (q (w 0xef407a88c3035e 0xc141cc80750caa 0x4bc0638243065e 0x95414289a309f6) (w 0x47c016857d001e 0x2e7c329404f804e 0x65449189010abe 0x90c18b8099022e))) (q (q (w 0xe429e80c707ae 0xac4c7824b069a 0x4bc587804f0326 0xa1435084fb11a6) (w 0x47c2be800f04aa 0x103204cc02d004e 0x194c22588a9093e 0x5458f89010cfe)) (q (w 0x14c42d785a5032a 0xf4404c8b111186 0x263c015824b069a 0x4bc350804f0326) (w 0xe4587853d09f6 0x9542bb828511a6 0x47c016857d001e 0x20844ef402b804e)))) (q (q (q (w 0x1544329821310fe 0x4bc0ca80751202 0xa144d188d30072 0xb42be800f04aa) (w 0x2e82027c027023e 0x1d60d788210426 0x1d405e845b0105 0x40c02788c3062e)) (q (w 0x20142e288850556 0xac40f82e306c6 0x2c3c469853d0072 0x954163824309f6) (w 0x3c063802d023e 0xe2015c027025e 0x3c02e85dd01b2 0xae0158027025e))) (q (q (w 0x9c02e85e315e5 0xae015800f025e 0x2552016c5c90071 0x7c00386250526) (w 0x57407f80f90206 0x18b4095812512a2 0xafc23286590c3e 0x2fc12180051166)) (q (w 0xd02003c027001e 0x9c30f892d11be 0x13c32c8b34809f 0x90c003881508be) (w 0x3c01380bf0056 0x196430f8a66809f 0xac02786331166 0x176013800f0486))))) (q (q (q (q (w 0x7741488aa9138d 0x1fbc0ae8623028e 0x2fc00280ff0206 0x18b4329887f057e) (w 0x49412188b30cb2 0xf841e083c3004a 0x187c05f846b0bde 0x90c4598659125a)) (q (w 0x49203ac027001e 0x2fc02e80750bf6 0x18cc45986590c3e 0x3c121802b009e) (w 0x9f4559404f804e 0xc445788479090a 0x243400688dd12ce 0xc743b5405d8792))) (q (q (w 0xe424287f507de 0x17426184c9002a 0x3c01383c9121a 0x1d440f80b880eb) (w 0x90c459865310fe 0x6ac027800f004e 0x19bc15f850c80eb 0xac31988b3123a)) (q (w 0x1d4013800f0486 0x206203ac02b0c66 0x13c03a8427083a 0x13e405480e0809f) (w 0x15dc2e485cd0146 0xac27d8605161e 0x134203ac3c9083a 0xac003800f1476)))) (q (q (q (w 0x1c2a003c04f004e 0x47c005800902d2 0x13e1e4841d004e 0x179a041c02b107d) (w 0x1074041857700ea 0x9a03ac4d50056 0x3c01588150246 0x28b4013407580ea)) (q (w 0x62041c075001e 0xd3405287e30926 0x14041bc81ac8033 0x6c052827d170a) (w 0x1bd4182800d0032 0x1a8427d841d0792 0x17241288c1a8037 0x13ec5e985e70a6a))) (q (q (w 0xb8c128802c8133 0x6540cd88e303e2 0x1a341e880990a06 0x1e2c350800f0486) (w 0xb601584fb058a 0x24638184430121 0xeb40b182050476 0x14f426a860d0a76)) (q (w 0x140c019802f0a56 0xac0d088c3022e 0x2c3c27d800f056a 0x8ec0e580908067) (w 0x58c08b836f046a 0x14ac5e9830d075a 0x2c3c29e84fb0056 0x25cc47140918d42))))))) (q (q (q (q (q (q (w 0x15e40488503032a 0x1a8400d8033005a 0xad404184d50486 0x2c3c27d8075001e) (w 0xa140de87b4805b 0x3c12a811f005a 0xb60038083004e 0xce09480b50889)) (q (w 0x90c0138ae10ec9 0x2cdc336887f001e 0x1daa048c973001e 0x13c3a5409985c2) (w 0x2644f880b11556 0xb4048841d0792 0x1d41218083056a 0xe2016c00f000e))) (q (q (w 0x127c26487370832 0x1084007802700ba 0x20e17189f280eb 0xac31980271016) (w 0x24621081ab001e 0x2c401c82b50571 0x122402e8abb0992 0x3c210874b0122)) (q (w 0x176414802b0c66 0x13c00d85d70031 0x6627d841d0792 0x21e448e866f0a19) (w 0x9c2bf80191012 0xad43a4879300ba 0x660158633001e 0x1f8c14286a1061d)))) (q (q (q (w 0x107402781bd035a 0x33c22680831012 0x1d2415a80190072 0x90c12a811f0f26) (w 0x3c0158633004e 0xd3200cc05d09f6 0x233c03a86f50fc6 0x13ec15a80cf089a)) (q (w 0x3c12188d70072 0x6544e6401b8842 0x3c1218bd3022e 0xe417184fb0056) (w 0x101c373404f91ae 0x14ac370859f035e 0x230c08b8503005e 0xad400d804f0342))) (q (q (w 0x13ec007802b0486 0xa1446b80390b06 0x17400c84210afa 0x9c08f802d0c66) (w 0x1c015800f04aa 0x1a4c0a88766800f 0xac4128027001e 0x23545924007800e)) (q (w 0xad400740198b3e 0x9dc3ab8aa88037 0x1b9c05a86650c42 0x77c00d8a7f0032) (w 0xac12180050a42 0x9c003800f020e 0x47c2138742805b 0x13e0078255004e))))) (q (q (q (q (w 0x19545d0839b0401 0x16740f2825303c6 0x3c12a802b0012 0x1c1fc88a50022) (w 0x12a4482401189f6 0x1c013802105ba 0x27e423081208043 0x187c46f8129024a)) (q (w 0x440d782770cc6 0x1eec3df87b5161e 0xeb458b8a2d0042 0x41c0078243000a) (w 0xc9a008c027000e 0x13ec02787b5018e 0x3c12187bb0f72 0x860138007020e))) (q (q (w 0x2c9400982bd0c8d 0x186430b891d1152 0x290431f85f1024a 0x144c01d899f14da) (w 0x9dc0d7821d1252 0x3c1218005167e 0x9c003810707f2 0x14ec281401389f6)) (q (w 0x26e40f98195022e 0x18c05a801b0c76 0x247430f8129024a 0x14009865f0cc6) (w 0x34083802b0486 0x440108027000e 0x62009c4fb001e 0x1484016801b0186)))) (q (q (q (w 0x66013800f0a36 0x109c21f89dd0071 0x90c21b80c71016 0x9c0038107001e) (w 0x640098829056a 0x3a008c00f0022 0x18cc01380070082 0x2003c02b0022)) (q (w 0x12243f1400f84fe 0x4e16c80f28023 0xfba00cc0070f79 0x13140df401b84fa) (w 0x643e14021800e 0x5e00b80008033 0x26ca013c0ef0001 0xad432b402b888a))) (q (q (w 0xd54266843c805b 0x10612780008073 0x13e2c284511401 0x17e202ec0bf0689) (w 0x57c08180f9003e 0x18bc3d581250256 0x28aa00fc6750c42 0x7a03ac6990dce)) (q (w 0xb24000401f8576 0x24612a82528107 0x204cc2690001 0x9ac00040a384da) (w 0x2a60748000814b 0x205ec26f0001 0x35400040cf84e2 0x36606e800081ab)))))) (q (q (q (q (q (w 0x206ec0e50001 0x93400040e1833a 0x3a60cf800081cb 0xb4a077c1a50001) (w 0xb3400040f384aa 0x45e16580008207 0x2090c2550cfd 0x26fc00041239356)) (q (w 0x4d61158000825f 0x20a3c9a70001 0x275400041499396 0x5463c48000829f) (w 0x20aaca750001 0x2304000415b928e 0x586473800082bf 0x20b2c25515f1))) (q (q (w 0x95458e41678dfe 0x5b612a8b6e82d3 0xb420b7cb610001 0x225c000417184aa) (w 0x45612a81148303 0x20c1c2550e01 0x834000418588e2 0x63612a83f28317)) (q (w 0x20c7c36d0001 0x143c000419190ce 0x67617580008333 0x2702000c71f0001) (w 0x9401183dd0ac6 0x96003880c8047 0xe2c260419f9026 0x6962c185c310d6)))) (q (q (q (w 0x69e0cf807d1039 0x6a62ca80e50ae5 0x6e20d83c90035 0x1e0a0d5c14f0a09) (w 0x16c4ec41b18852 0xf245a98a330142 0x28620d88450992 0x247a0d9c2af0d6d)) (q (w 0xb8405940e781ce 0x247444485608167 0x5ae03e816a8377 0x6f612182b30155) (w 0x208c0dfc0071039 0x4e0098b808383 0x71e25b84bf08dd 0x1d02077c0ef0179))) (q (q (w 0x44c0de41c9875a 0x132447e41bd85c2 0x53449b41d58bbe 0x4344bf41db879e) (w 0x4362b4841109de 0x77625b84bf0691 0x77200fc01f00e9 0x3043c840758366)) (q (w 0x3060b5846b077e 0x158c2af84591669 0x2be057892d07be 0x6ce464812108ed) (w 0x1dca0eec4c30da1 0xbb43b941df897a 0x79e4a082a903cb 0x16342a781690b71))))) (q (q (q (q (w 0x144c5f0851482d3 0x2364444887083d7 0x7be063860a83db 0x62057c0cb015d) (w 0x15b414341d783ae 0x3a6074801883e7 0x28a052c5710149 0x1ff206ac0d50082)) (q (w 0x10520fbc1190236 0x46c09e8053014a 0x1ae0358018814b 0x109400381190e2d) (w 0x6c607181b083ff 0x216a0e9c1d30031 0x133c00a41c98392 0x1fe45744201899a))) (q (q (w 0x81e1588b57120e 0xe94483863d0cd5 0xc2105c44f08b6 0x13241164031869e) (w 0x862f08020841b 0xf4a036c17b00d9 0x10a41c7420f800e 0x12e006804a8423)) (q (w 0x6ea0c2c00d0309 0x31401141bb856a 0x2be15f80ae8047 0x62062c2830031) (w 0x71400c4215847a 0x1ce0398018838b 0x62038c0710031 0x1a400c406f80de)))) (q (q (q (w 0x386070801880d3 0x620dac1b50031 0x6e400c41b7836e 0x66e0cd80188373) (w 0x620d0c1a10031 0x3c00c41cb8396 0x73e0e78018801f 0x620e6c1cd0031)) (q (w 0x146c19d401983a2 0x86e074850483a3 0x15f210ec0f70889 0x896212821f818a) (w 0x7a115c2b51369 0x19f44a6401f8576 0x1c421422d85be 0x131c0ee422f909a))) (q (q (w 0x137410c838483bb 0x8660bc84a513fe 0x137410c83a716fd 0x1af425286170c62) (w 0x21a10cc1250c42 0x1340494047808e 0x22c4409404d812e 0xac43e040879046)) (q (w 0x26f40cd8a788127 0x1c8427842318a62 0x8f6003882a8467 0x2c0c589423f9062) (w 0x13ec0d088fa8493 0x936007857c8497 0x1102097c323025d 0x7ce1c8833303e6)))))))) (q (q (q (q (q (w 0x38606e80e1019d 0x28a124c3c90491 0x23b40a8804101d2 0x75c11181d282a3) (w 0x119c17285b68447 0x12d41228133114e 0x7bc063802d0976 0x7be15a81010d92)) (q (w 0x23f4245847b0029 0x1324006810b049f 0x14cc0cd85028217 0x1ac038834c8337) (w 0x94e2fc81c284a3 0x4dc1a442559392 0x144658252826f 0x29dc5f9820c84a7))) (q (q (w 0x52106c58d0bbe 0x13404a807f0112 0xedc1da8014809b 0x1944e4404d809a) (w 0x16340ad40898472 0x22245188412812b 0x110a0adc45d11b2 0x15428985150666)) (q (w 0x42e2ef810a80ab 0x2d1212bc5b1019d 0x286c067425b8a92 0x140c282803706ea) (w 0x26212fc4fb01d2 0xc5c0f6409981ca 0x177c12741ed8a56 0x1541c0424f8992)))) (q (q (q (w 0x98629887e480ab 0xda041c08301dd 0x3944bc40ef8292 0x2562ef80948293) (w 0x93e3418399049d 0x2a42d980a50191 0xd32052c41f02ce 0x952034c06900de)) (q (w 0x14c4280406f81ee 0x2c7c0908937002a 0x32627d858d01d6 0x282046c2150119) (w 0x9f454740a1801a 0x107c05481528243 0x27c0a241538792 0x216042817902ee))) (q (q (w 0x1e120a2cb91102d 0x1d920bbc5210a3a 0x141a0bcc74513b6 0x91402f41a18342) (w 0x2b0410e821880bf 0x8dc09b864b095e 0x8561d6845b089e 0x19cc30d88df00ed)) (q (w 0x24c10a40778ce2 0x31c02f80770602 0x856003876c8127 0x1d0450283a7026d) (w 0x7d602f851f03ea 0x212049c0930ee5 0x1af431383810c6a 0x24f41be84af00e6))))) (q (q (q (q (w 0x8dc09b870d040e 0x55c26a82350476 0x21615582b1109a 0x1fbc48e88d90045) (w 0x70c4ff822d0cde 0x199c3428137120e 0x17c22d844f074a 0x90c2e282b1018e)) (q (w 0x8c25681f48047 0xb8c063845b089e 0x19d430483448047 0x8e40fe816283eb) (w 0x238c2a2891d0416 0x1b4c5ab86c50cde 0x116c22783a50cce 0x2143b941638486))) (q (q (w 0x1af433a82fd0602 0x2b7c1d687fb09ba 0x2140498730810b 0x213422d844f02c6) (w 0x1dcc17083ad0ff6 0x16fc52a81c8810b 0x6dc289853d149a 0x2142df85e9176a)) (q (w 0x20f427d84d5089a 0x52042c00d108e 0x17a41c1898d03b6 0x66c5da823103e2) (w 0x212049c00d09f6 0x20f442380930426 0x27c2042c4d5089a 0xb843b6416396e2)))) (q (q (q (w 0xaa42128bf302c6 0x231c2ee88d30402 0x90c003858d0092 0x58e003884b001a) (w 0x210c01182250e55 0x142268163000e 0x3fc0784023810a 0x21617187730962)) (q (w 0x4840a5840b126d 0xccc06d834d07e2 0x24c0db8515065e 0x20f4423824b09f6) (w 0x135422688130792 0x199412940938046 0x1af403282e30cea 0xeb426e8ac11086))) (q (q (w 0x212c24f84470e56 0x1e7c07680b10076 0x67c188841d1576 0x11340118093000e) (w 0x7ec42d4023801a 0x1d844e481248077 0x19433a862103ea 0x137456087730d7a)) (w 0x2fc3fd884d093e 0x127 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,959370085729984564),(1,1144052860529148120),(2,67),(3,2040039),(6,163),(7,16711622708),(8,1013428677709635731),(9,477416198070640644),(10,14631420108),(11,1013428127953821748),(12,96768164659336),(13,69219305198682468769243342),(15,309517049750148608214624837652),(16,140204444491995),(17,9335020861535090876469),(18,16711843924),(19,117108525670452),(20,9187469458837173674137),(21,119996218070699937080950789),(22,563000536660877332),(24,76472121976357778191696012),(25,119996218070699937080983573),(26,5172633488774476053746941877870742),(27,1031448573710205077),(28,1148544363515281623),(29,1144050651303944221),(30,436899747094274068),(32,12013690932),(33,14942159954324117143556),(34,572010483016966175),(35,9961593105865477586959),(36,9408979025201693687970),(37,8523395679932774555780),(38,557138910629564697202163515527),(39,563003286044237884),(40,126455515504777),(42,38386042757521996071119168642017796232),(45,999917878962176135),(46,11807303344999421419545),(47,34088820318228),(51,138555177050236),(52,9799082121),(53,10268778631),(54,7969700589106730508421),(55,53171269930238727069450414763427282948),(56,10268778629),(57,10268844169),(58,2576175536713622932381563296792607),(59,97020208170713515223670809),(61,8117414155484079988869),(62,16979255381),(64,1013422626637553797),(65,8449410521610939695156),(66,1116962533086461977),(67,139654621479124),(68,262463237929034706373249785865),(70,6383294105168007757960),(72,102266595065909),(73,74961628500857031168860185),(74,1148557008301170740),(76,846779546632224820),(78,563003285104361501),(80,1148557008301646037),(81,828760198978109492),(82,77682818931132251730288692),(83,139103657795741),(84,117108257234996),(85,34088887402518),(86,68723637919766),(87,4612100396326914007069),(89,29139138748441),(91,20771337599839837449923792546117500932),(92,572025879266762781),(94,846774597487591476),(96,47834460299289),(98,16711622809),(100,5172640916414970051972471207870517),(103,846777896022474804),(104,563008234047840281),(106,828752501658509364),(108,117107988783156),(109,117108525670534),(110,84122639835188),(112,846777895284154420),(114,12550823988),(115,8449599696438547390597),(116,15369281588),(117,139103053717710),(119,69218825439202669124296756),(121,1135011022429847605),(125,1540282755445891091),(129,139100905775156),(130,51682885181447),(132,32988905857044),(133,1148557008704381143),(134,5192918373956085552022920720220375),(136,693278461854829523738739359769),(138,1139537709519003701),(139,139100905906228),(145,7969952822025031721012),(147,153933305774087),(150,572010484358963225),(151,8449577176787116400692),(152,3910970977696532963332),(153,279256163923705876),(154,9445872477611964604468),(155,32039854985043497655418929),(162,9371900838335818244189),(163,1139514621251829812),(164,1017933926738911284),(167,1022418281489924148),(168,7969952790685729054772),(169,968391031631585332),(170,1139542110049198132),(172,4612122919274396909628),(173,15385147560759206051860),(175,8302025742199402209332),(176,1153058408234164276),(178,138551150108725),(179,990910129816936500),(180,633902378470203583528598470709),(181,8322211925),(182,702645110458195989),(183,633902378470167534938625310772),(184,860291444220592181),(186,6510272543),(187,25636626539),(188,7822122118620218294325),(192,544758907139085351665345282100),(193,5756068781163868618805),(194,8449626716382547722292),(195,1139534415213011092),(196,5111721883152247919017174500581509),(197,8449626697142906290228),(198,702645114753835061),(199,138548733771828),(200,950360687451996212),(201,1144041314113405126),(203,160531650748420),(204,138546787024920),(205,139103590695085),(206,69219010019235597269631028),(207,1736788),(208,129757741613189),(209,972895731106570390),(210,519972560685190730473846523740230540312606),(211,139103657705684),(212,1148542163887808564),(213,8449491592452016078900),(214,1121517267924459716),(216,8301994201055870820505),(217,9335070438522575577141),(218,11745419399),(219,15503581351),(220,15503515783),(221,1878069771338424340),(222,47832312832029),(223,16711860310),(224,1753174),(225,1819630178432172085),(226,12416589991),(227,21103644606216729521894477578664927260),(229,12416491657),(230,828759099600830600),(231,101166882275492),(232,519972560685230348484112524615078029770796),(233,101166211170440),(234,9408979012007419895970),(235,101166882259080),(236,1819630179841818677),(238,1117016417613045964),(239,16644038743),(240,21475090449),(242,1116940540370657305),(243,631425893744233053073776746521),(244,76775608026058168688844940),(245,9408879933364970504326),(246,15385652018895737552981),(247,309517049565681167479139983385),(248,102266259734690),(249,42207674657451950027520992465147461767),(250,238047824551956),(251,1117010915356762244),(252,9335169523762027266236),(253,1116962533086240797),(255,136903627317395),(256,140202699579596),(260,9408979015306290380975),(262,77078356084381927519526998),(263,9445881521099935301838),(264,9335065929424986906758),(266,2039838),(269,125909249589300),(271,16711876761),(272,14905541226990418763829),(273,1035929080371937414),(274,16711868569),(275,62871743399174749788635270),(277,69827377725493),(279,107),(281,4685796235351561558418366739824800),(286,16711942240),(287,1835104),(292,8486475169637701173382),(293,127008962683013),(294,16711876660),(295,77078356066362584764530838),(296,10268852361),(299,77682819030195499271618612),(301,1148544913740521607),(303,9298199470571846565940),(304,9408979014206778736845),(313,170436315299878),(317,3579060207451055112223),(318,1031444175731146949),(326,77078356066364783855329440),(330,1878070867628875802),(331,8302007728900404772999),(333,3579082725447514112020),(335,986407079945412756),(337,32988704530454),(339,1914090322020401200),(347,15237582615368918310916),(352,307041168527758110209454997532),(359,1139514621251829917),(365,1751958533391613983),(374,391846156487090201),(381,1441220604396478512),(383,1153061707239350462),(388,32039855025580842439712786),(389,6896712543703496560642099014475796),(392,9187478468785342161058),(402,116561924366468),(405,53332153065494),(414,557140121178950018838906011792),(415,53332488470588),(419,12839492374438441811996),(420,15053020595190753755202),(422,9798992004),(424,15384967400829514850329),(425,932334193106534532),(428,1013427027301343385),(440,1148541614467260563),(456,8523368657784918974599),(459,7637744768020833730696),(466,123314344747336099095494722),(469,193520556744781),(473,53332488470545),(538,1148538315999994006),(543,140204444491992),(546,1787965337627672585),(548,170432825565206),(566,69823015329812),(569,1139529467276009619),(574,1117016417478754461),(582,9445881502405955821775),(606,8523538463),(613,42374254087526741196924571758930083988),(617,1013430327178879111),(620,29319919527918515348176916),(624,874017706704947727950189633558),(638,15436906723),(658,270242367599181832),(659,572025879400980511),(669,138554371571884),(678,8153843720634889347092),(701,1148557009912266936),(736,1720444882952806479),(745,28412966764657727445843988),(748,279244069295800340),(758,1751936540138848260),(764,1823994134176776196),(769,3579082725447514095624),(772,3547445),(775,3350799),(781,3449113),(783,3514649),(784,3547417),(791,3547421),(792,3383583),(793,138555176222816),(806,2515281263158786803703400460992540),(818,3547447),(826,3547457),(828,792320012448562785433919438901),(832,3318109),(834,14610298737421724516418),(842,1153061709319749822),(845,631419243840446821342454792354),(851,1564845),(852,633901773896604304574244364498),(865,13023838211936069525533),(872,136354073264332),(877,4685896366076104794132),(891,4612122918172804685860),(924,175930383761439),(925,170430141210655),(928,4685968444013859700798),(936,792313664112072096308944486404),(956,8389361709),(958,4685909891720205819926),(960,1139534415213011140),(997,68725986926652),(1011,3579051193653321211912),(1017,69827176546364),(1022,136349240836228),(1025,222122824515613),(1053,193520556818524),(1058,1148541614467752086),(1071,21475328031),(1072,68010194893611054185111712),(1078,1720444885033271327),(1079,21475328045),(1081,38386973864503724162400276),(1083,15089733919008555704326),(1086,3383639),(1087,3383607),(1092,3416445),(1093,4612172460519632535612),(1094,130857387319462),(1097,9408879927867479834831),(1104,9150148068793314353205),(1108,3383679),(1116,1148557009912430812),(1123,1148557009912299708),(1124,1139534415481462938),(1126,69823657410009289765077124),(1128,8523368657784918950023),(1129,140204713124056),(1132,3416405),(1134,1013431976379195590),(1135,3514721),(1140,990910679707459732),(1141,3579091736498750930966),(1142,12416393268),(1144,210015244730462),(1145,572025877991751711),(1150,9445881522747390787746),(1158,8523409190731657134287),(1162,9335025395928627650708),(1164,139104932864215),(1165,9408852908469007302810),(1166,3416373),(1171,139654620749947),(1173,3579082728199984545812),(1175,140204713124024),(1183,136903493353625),(1184,1148557008301629628),(1189,193520556695583),(1191,563000534982975510),(1193,1783483730783207455),(1195,1391681012522254396),(1197,21476286524),(1201,170432825540646),(1216,8117526774611486359576),(1217,1720444883154100286),(1220,126458200227923),(1222,1148544913740849359),(1224,563000536660877337),(1228,4686022485557972975654),(1230,1585336894333083733),(1244,169328817643556),(1246,1139536614974398628),(1249,572003885477257241),(1250,1139536614974136484),(1255,46732801204249),(1256,153933305790469),(1257,5497566633712541106244),(1266,14647012049144898576388),(1272,279256165802983444),(1276,23623114844),(1277,138551150108828),(1282,572017632124321840),(1291,3468379744108309430294),(1293,138554371571901),(1294,999919528296767623),(1295,572010485298487313),(1296,139104932864216),(1297,571990141582049302),(1300,1711437685778513980),(1303,1787965337157812228),(1308,15385147560759206117436),(1323,3210102802481169088534),(1332,972895730300821651),(1333,153935184863237),(1337,119311306506264),(1341,1589840493758890006),(1346,1117016417478811854),(1349,1139547610023649464),(1350,1116979029519540358),(1354,614083547383473059176660402310),(1359,572024229194088508),(1360,127008962281581),(1368,8191327264458147037330),(1373,1121517267924459668),(1374,1585335794821480533),(1383,9408852906269715611783),(1386,262463237744553761984097697801),(1388,68010194893611054184792209),(1401,1008859098793811993),(1406,1540298698834763798),(1414,129757876101284),(1420,140204444491960),(1423,1126026915805282482),(1426,169328817643540),(1428,990910679573217413),(1430,139104932864213),(1431,21475229727),(1435,175930249560117),(1442,130857387704455),(1449,1139534415213011077),(1458,1072076023584829469702064586758),(1459,1819512527668027438),(1484,1720444884831682607),(1488,1144041314113142950),(1489,1116978479696093205),(1490,136345952182359),(1494,1117016417277452433),(1497,11474266673745844420628),(1501,138554371514557),(1510,34086538362897),(1513,9298190461723324547204),(1514,136345280520215),(1516,1148554259522642124),(1528,4612172453919945277469),(1529,9445872513899338244253),(1534,136343468785686),(1540,126450347532375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715733 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x91422281370a49 0x242076c685048e 0x13f40fc85730532 0x1b4413e839106ea) (w 0x35c21a81a3069a 0xfc4594858d03ee 0x322048c3c907de 0xeb41e48093131a)) (q (w 0x211c41e803b09f6 0xee3a983f914e6 0xf2406b83910699 0x23341d680928193) (w 0x211c06487310306 0xf2401d8b2907e2 0x11343a9845f1026 0x5c201dc00d0046))) (q (q (w 0x177410081690a6e 0x1c45c8049118e 0x117c3a64093801a 0x5e40a240d7800e) (w 0xec06b844d0126 0x63412440d78046 0x2ca411280f18306 0x35c1e4841d1576)) (q (w 0x1134011803b000e 0x1cc407189808047 0x3fc151403b87f2 0xce019813281af) (w 0xcc07b802b13c9 0x186c46f894b0d0a 0xad459b86710ce6 0xce1e4803a8057)))) (q (q (q (w 0x1fec42682e10055 0x1d4c3b988130066 0x1174232846108a2 0xae011844d10b2) (w 0xad400381090ed9 0x21242268abb0162 0x11740cf4033800e 0xce011802b0066)) (q (w 0x212201dc24301ad 0x8c01580070066 0x1d34071872a8047 0x17745f982008057) (w 0x1aa4006858d0092 0x10741e4858d0bba 0x2aec59480f08067 0x12600383c9083a))) (q (q (w 0xea06bc0a71055 0x20d441687270442 0x127c20e8a210ed2 0xce00683110066) (w 0xce01989191011 0x3140148a8b1011 0x166c1a386810066 0xa60ab8023089a)) (q (w 0x127c15a86db0ed5 0x130c264827d1096 0x2aec058823f098e 0x18cc0038311035a) (w 0x4341074033801a 0x8426484ef091a 0xcc0cf40218bc2 0xa6011844d0052))))) (q (q (q (q (w 0xce011800701ad 0x8c0148af30e4d 0x22a40e840d7844a 0x1ce402f866d0a5e) (w 0x1db406382e90a4e 0x1c2c187f10e56 0x1c010405f856a 0x31c08440218842)) (q (w 0x17c01087350eee 0x37c1a64021856a 0x94409f81410236 0x840be80c503fe) (w 0x115423380d70842 0x113401480330c66 0x1240cf40218046 0x12fc07689f08053))) (q (q (w 0x20d43b482e90db6 0x11ac15986330126 0x1d24393845708d2 0x5b4226882d0fd2) (w 0x108451086328067 0x1c3a640338066 0xa4019846b0093 0x860108023089a)) (q (w 0x82014c0c5127d 0xd9c0e34021844a 0x1dcc1748527153e 0x160c15a87fb109a) (w 0xb8c11080aa8067 0x16c07a849f0486 0xd1c1a6868111a2 0x21342cd8b5308e6)))) (q (q (q (w 0x204c20d83c902ae 0x17e01180211062 0x216c56780db07e1 0x216c02f88468127) (w 0x8c41888130142 0x55c019405f8042 0x8402f88590046 0x204c1e4841b0126)) (q (w 0x840118831089a 0x13403c834c8067 0x136034817f072e 0x13404b807f0029) (w 0x136034817f175a 0x1cc401989c30ee5 0x83441e405f8042 0x20c402f885b07f2))) (q (q (w 0x17e00680210046 0xc0c09280890255 0x226337861905fa 0x17b416d80fd0265) (w 0xc6c12381970c6e 0xd4412c825d0a5e 0x2134044891d0376 0xad439880c70ff6)) (q (w 0xcc3b9805f10b2 0x145c42340338042 0x23c11381c500ae 0x7a4039813f012e) (w 0x5f42118bad00fe 0x7dc26484c3098e 0x8c41881dd0102 0x193202bc0210066)))))) (q (q (q (q (q (w 0x22a4478858910da 0xc04502866d0a7e 0xba402b870d0476 0x13240ee885b06ba) (w 0x55c3fd884d093e 0x8401188310ee6 0x17e025884680af 0x247414a81311371)) (q (w 0x288c109865f0472 0x3d415482cf0892 0x17c00e806d00f6 0x21345d688c90286) (w 0x13cc2df85e509e2 0x17e006842302fa 0x211c02580810775 0x112407a841710c2))) (q (q (w 0x8ec180866d10fe 0x1dcc174805f0e1a 0x5f4226805709e2 0xcc01188310846) (w 0x22c04640578042 0x1ec03c816501e6 0xe4269814d0096 0x2b645d683cf1236)) (q (w 0x108c0be828d09e2 0x2b202fc37104a2 0x424058813901ea 0xa341288859056a) (w 0x15c170885b06e2 0xcc211817d0ee6 0x8c0108831089a 0x1cc405987728067)))) (q (q (q (w 0x8401980578ea6 0x32c0c3881280db 0xacc236407b8162 0x20c4019875300f6) (w 0x2e203dc0230042 0x1d4c03d8859109a 0x75203dc0210066 0x39c41e407f801a)) (q (w 0x11ac409884503ee 0x1ec42d807f10b2 0xcc3a9806d0846 0x113401180211062) (w 0x212422e880c8043 0x130c263801a8047 0x1ac0dc81f28037 0xce06f8a8d03ee))) (q (q (w 0x1b618d80650fcd 0x1d4203dc9571649 0x4ac09380f900ca 0x19d41d6829b03ea) (w 0x1fe4fc86bd0c42 0x85c148809f15a9 0x574181829b0256 0xacc05f82fd00ba)) (q (w 0x194037877280bb 0xa6c0fa812b007e 0x27e435e86750c42 0x21343fd8831075a) (w 0x3f43b9403f8042 0x21ba044c0630252 0x1dcc172895316ce 0x2242fc8a2f0386))))) (q (q (q (q (w 0x188401f80c3016a 0x20c44fc86bd0cea 0x1cc4010884d0ff6 0x22600681f0807f) (w 0xd4a045c00d028d 0x3434d408d801a 0x24e0068180811f 0x6c204fc00d11f9)) (q (w 0x3412740a1801a 0x6c02d80da801b 0x204c1e4841b030e 0x1dca00dc03f091e) (w 0x15c00d8731139e 0x2644409401b907a 0x2b3c493807a80b7 0x841f880b101b6))) (q (q (w 0x122420d83c9056a 0x6c42c805b007e 0x6e398802100ae 0x92401c818903ed) (w 0xfe408f8a730792 0x7dc06484ca8073 0x29cc1e480390496 0x204a01cc3f9023e)) (q (w 0xfe453984df0d86 0xfe00d811f0042 0x3aa02bc6c309bd 0x204c1e480911126) (w 0xe441e405b8036 0x204c02d83c90722 0x7ec42d803f00ae 0x1d4c159801b0042)))) (q (q (q (w 0xe64238831075a 0xfe42280f517f9 0xe44108822b10b1 0x6c21180210792) (w 0x204c065846c80af 0x20f202bc2b300ae 0x2fc418b852b0342 0x216401f8813015e)) (q (w 0x216c264810b0096 0x6c211802100ae 0xe442382430566 0x34c12840398ea6) (w 0x287a01fc13f0276 0x5ec3b9870d0962 0x1c3417183b280af 0x16e00d802100e6))) (q (q (w 0x88406680bb0085 0x11426f887314f6 0x1fec3b982e10962 0x107c40983ad109a) (w 0x20c442d80210036 0x16c01981388087 0x6c42d804300ae 0xce41888470072)) (q (w 0x20f427d898d00a9 0x2cbc1d982350e1a 0x137c35e867505c2 0x6c01c88470ee6) (w 0x8441883ad0066 0x1cc0f0870c8067 0x137c35e86750066 0x6c1d680210ee6))))))) (q (q (q (q (q (q (w 0xc41dc40339062 0x8d442c8097072e 0x5ec03c8b2f166e 0xecc35e870d0cea) (w 0x94454682e109be 0x46408d81f70ee6 0x6c01083ad0066 0x23a2018c8310072)) (q (w 0x108c409848901c6 0xce00d80310072 0x10e19784c70465 0x7dc01f81cb1529) (w 0x1b441998081137a 0x13ec0d980430326 0x123c0be8423107a 0x211c00d810b0072))) (q (q (w 0x43c13a403f8062 0x28a4373866516ca 0x10e15a82e10486 0x11f4040805f0679) (w 0x216c264898d0096 0x8441e84fb0086 0x211c21187730ff6 0xc400d803902fa)) (q (w 0xfc42c802d0176 0x170200dc0330042 0x1cac1ed830b0cf2 0x188446c88a902ee) (w 0x1af435986b10cea 0x1fc449584df0632 0x1d92016c0c7075a 0x19433a81f500de)))) (q (q (q (w 0xa6c30186bd00c6 0xeb440787e113f2 0x6c20e8021007a 0xc406380248063) (w 0x1caa012c01b083a 0xce00d8031800e 0x2bcc4044025804a 0x94210841d0e4e)) (q (w 0x2c403f40258036 0x1743a683c9122a 0xeb431087f10cea 0x27e435e86090c5e) (w 0x203400180071086 0x1354003884b005a 0xcc010801b004a 0x94469801a8007))) (q (q (w 0x4c37b40038006 0xad43bc80c3067e 0x14421884900fe 0xc00d8021000e) (w 0x4e00388368007 0x6c00380030e55 0x1c510882a8007 0xb600d80250006)) (q (w 0x18cc003822b1095 0x10fc11e801a8067 0xc01680330036 0xe00d8021004a) (w 0xe00182250035 0x6e046811b0345 0x860e7805103ad 0x208c42c8115108d))))) (q (q (q (q (w 0x23cc3b940258006 0xc411885b056a 0x21dc2e94025804a 0xb6082832b0692) (w 0x1fec2288ba517aa 0x1f2c0018823109a 0x6545504033856a 0xcc37b888b107a)) (q (w 0x45442c82b5075a 0x211c39880031046 0x216415a81e48067 0xc0f388228073) (w 0xc41187310072 0x960198831004a 0x8d411d804d0e19 0x5ac0f787728067))) (q (q (w 0x21343fd80251026 0x9639880031046 0x222443e8afd0b41 0xe641d86b30d62) (w 0x208a01ec1750ee5 0xc42d803f83be 0x11601e88228087 0x6f43b9404b8006)) (q (w 0x13600188230ea6 0x13cc27a836b17b1 0x4414f803280a3 0x1442ef885905f6) (w 0x1cec170887f0cda 0xd6407180430ee6 0xc41184290912 0x12c418804d02fa)))) (q (q (q (w 0x22840b54011804a 0x208c42680111026 0xc0e040118006 0x1c0de876c804b) (w 0xce00181c10022 0xce01980490021 0x76407d8a6b0bf1 0x1ac433a862110fa)) (q (w 0x12a408284dd0d7a 0xbb43b64043875a 0x10c42588c70552 0x10e00388430fe2) (w 0x3d41d6877d0ed9 0x15ec128884b027a 0xac062842b08e6 0x212424a80430e56))) (q (q (w 0x6fc0ab80071056 0xae00180110066 0x5ac40a8007034d 0xac0018011037e) (w 0xcc00380a68057 0xae008802b00ce 0x9425582150021 0xb4080876c8087)) (q (w 0x4400387f11086 0x10c02787cb004a 0x1c415802b056a 0x10ac01840258022) (w 0x1caa016c0250022 0x940088007043e 0x1c6044025805a 0xc01d8766805b)))))) (q (q (q (q (q (w 0x85201dc02b056a 0x4401d82b505da 0x314050403b8056 0x44003803b0e56) (w 0xffa012c0250066 0x26c51c887d0612 0x56426c86b30d62 0xeb40168abd0072)) (q (w 0x210c011880d1312 0x942cd8011000e 0x70411f802b056a 0x10b410f40038006) (w 0xc01d80070e56 0x54400d40038022 0x4bc1e4841f0152 0x29a41a640118006))) (q (q (w 0x29200dc391065e 0x8e001816111da 0x3ac097801b108d 0x8c20f83c902ce) (w 0x6e001818f0006 0x211c29e81b71119 0xeb425482e30e82 0xca404788468047)) (q (w 0x12ac13d88eb035e 0x8c42d87730226 0x45c0728241075a 0x57a011c0030116) (w 0xa40118831090e 0x64405180cf029e 0xc05480e911da 0xc0c7801b0382)))) (q (q (q (w 0x22400181488037 0x42d68b1e8047 0x932012c0030082 0xb620e802b8006) (w 0x29cc015403390b2 0xe61fc801b0e62 0xe401dc3ad0109 0xb44234039805a)) (q (w 0x22412d87fc8087 0x92c0d489c5004a 0x216c02184fb161a 0x3a401983c90072) (w 0xa5a012c003005a 0x1e0406c87fd063a 0x20c40c38b530836 0xcc1e4802d004a))) (q (q (w 0xce01f80258006 0x211a01cc0250089 0x9840458bd90412 0xe441884871282) (w 0xc42c803310b6 0xcc00388488067 0xcc00d80308073 0x18844e882b68037)) (q (w 0xeb426e86bd0d62 0x1c41584a9020e 0x2cb401281bf0036 0x15e200dc0390066) (w 0x1774012c003001e 0x1c01c801b1096 0x10e450e401b8066 0x4bc06a8015069a))))) (q (q (q (q (w 0x23b4008841f02ce 0xc0a9800301d2 0x73402c813c8023 0xc8c101834d00d6) (w 0x35409180e505aa 0x33c0c880a30142 0x166c05488ed0852 0xc600180e90036)) (q (w 0x166c5868bbb0a09 0xce00180e90036 0xc40e0803d047d 0x20c2008c7310022) (w 0xbfa018c0110076 0x9f4100853b0d4e 0x2c344c6821b06ea 0x3a400d859b09f6))) (q (q (w 0xc442d88470006 0xc600d859b0bd6 0x2d142888a850125 0x14f442384fb121a) (w 0x106c1e485830fe6 0x5c3a9801b0576 0x11344a740398006 0x237407a80930ee6)) (q (w 0x216c2648845159e 0xf2400d82bb0072 0xc400b87530836 0xa9a00bc0031046) (w 0x18741d8823b0a7a 0x14c094870d0a2e 0x6e400c806100d2 0x14ec0008205030a)))) (q (q (q (w 0xcc10d852b06ea 0x166c42384fb161a 0x4408380e90036 0xb4000c003002e) (w 0xc7450d40118382 0xac00040178a06 0x6ac0a78016805b 0x5e001801b0b36)) (q (w 0x27ec04e82350041 0x5c1d680270e26 0x1c00d859b047e 0x3c074819d0052) (w 0xc000802d084e 0x84339895a8053 0x9c09289fb0c3e 0x166c08380170162))) (q (q (w 0xaa400880070036 0xb4074819d0052 0x60018001001e 0x461a680710445) (w 0x5e00188ed0e61 0x6d404580990111 0x1ac0eb81d3026a 0x6dc045401b8006)) (q (w 0x4403880e103a6 0xc06a801b069a 0x412f88468023 0x95c008401b8006) (w 0x211c27d8b0d006e 0x5c07480010036 0x442008c7310006 0x7b42814017933a)))))))) (q (q (q (q (q (w 0x183c1d2401b8a0a 0x1af40b9894b008e 0x176430b86210c62 0x8617080ff024a) (w 0x2f42b880411561 0x14c410080210162 0x47c219844d03f2 0x3fc5e6885909aa)) (q (w 0x1dc597823705c2 0x4b442d884d000a 0x208c00883ad0ee6 0xc000881302d6) (w 0x8427089f88043 0x8e411b82c1051e 0x1dc170885f165e 0x204c002877301fe))) (q (q (w 0x44074884d0002 0xc42c810302ae 0x17e433a88028043 0x27e403180f90d7a) (w 0x117c03686030536 0x1401087531746 0x44098011023e 0x213406883ad109a)) (q (w 0x4600080111026 0x6c05e865f04e5 0x8600080370006 0x5a013c0ef019d) (w 0x19cc30d88df0756 0x40cf40178ce2 0xc00080268053 0xc5c22f89d2804f)))) (q (q (q (w 0x140c2838713029e 0xeb401385b10206 0x3a40078225004a 0xc0b581c10332) (w 0x53a012c0110052 0x1acc00d815b0162 0x9c15483ad09be 0x117400880e9001e)) (q (w 0x9601480250006 0xc074800f004d 0x5dc4c18016804f 0xb8c17e866d1152) (w 0x9c497884b0552 0x8bc0688849001e 0xc0038001101a 0x460128011000a))) (q (q (w 0x37200bc0030179 0xc07240258006 0xa60018154804f 0x62a016c00302dd) (w 0xc10d40318006 0x3e001800e8067 0x23b201cc00301d1 0xc12f403b8006)) (q (w 0xfe0018082807b 0xf2001c0030129 0x21a01ec0010076 0x108401540418b7e) (w 0x10e008823e8057 0x116021802b108d 0x5e0448027002d 0xcbc0db80230029))))) (q (q (q (q (w 0x5a011c5110a26 0x6200bc029036e 0x8c00b8ba10452 0xdc01588590336) (w 0x140c1ba8325005e 0x10c2df80010072 0x5e02284fb0066 0x6942cf8b9900e9)) (q (w 0x119c22a88890de6 0x844cc865f0cca 0x204c42682e312c6 0xc45d08241035e) (w 0x160c29d8a1b03c6 0x14ac1ba80170b36 0x13ec01b85030066 0x401c802b008a))) (q (q (w 0x10c2df8011000a 0x18cc42c401787f2 0x5c00080408043 0x6fc25e876c8047) (w 0x5e00b8023000e 0x34016802503ed 0x3621184c90bbe 0x34011c03d108d)) (q (w 0x20c401c87310076 0x5c42d88230022 0x47401a8018801b 0xf3c2c982050d4e) (w 0x14ec0058009005e 0x26341ba8bd3002a 0x211c27d85030a0a 0x47c41184c90072)))) (q (q (q (w 0x216c0018001001a 0xe00880171062 0x27c16b854d0ee5 0x7a005c5df0d2a) (w 0x14005802108d6 0x1d4c42d884d0022 0x400b88131746 0x13240068003023e)) (q (w 0x44418882310b6 0x1f40114003802e 0x2e00088130006 0xe1c19680b70035) (w 0x285c52b865f1766 0x7ac12081af04ee 0x14ec004801d007e 0xdc2828375064a))) (q (q (w 0x1d4c42384fb0a06 0xefc01c80050182 0x216c426807d02d6 0x2c398810707f2) (w 0xc00080171026 0x10c58c884a8003 0x5c0008007001e 0x4009883d0003)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨Z291,Z1436,Z2362,Z3661⟩,⟨Z519,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2588 u116 116) u122 122),Z3905⟩,⟨Z821,(R u37 Z1960 37),Z3105,Z3989⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),Z2255,Z3439⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),Z2383,Z3721⟩,⟨Z567,Z1757,(R u37 (R u21 Z2720 21) 37),Z3927⟩,⟨Z925,(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4147 u50 50),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R u101 Z2313 101),Z3501⟩,⟨Z472,Z1525,Z2404,Z3773⟩,⟨Z617,(R u36 Z1831 36),(R u56 Z2815 56),Z3947⟩,⟨Z1017,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨Z141,Z1317,Z2343,Z3575⟩,⟨Z497,(R u32 (R u27 Z1559 27) 32),Z2462,Z3875⟩,⟨Z698,(R u37 Z1907 37),(R u57 Z2925 57),(R Z3967 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),Z3296,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2198,Z3339⟩,⟨Z333,Z1447,Z2368,Z3668⟩,⟨(R u27 Z524 27),(R u37 (R u1 Z1672 1) 37),Z2632,(R Z3910 u50 50)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1971 37),(R u57 Z3117 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4133 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),Z2262,Z3449⟩,⟨(R u65 Z446 65),Z1500,Z2388,Z3746⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1765,(R u101 (R u85 Z2746 85) 101),(R Z3932 u50 50)⟩,⟨Z930,(R u36 Z2022 36),Z3188,Z4014⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4152 u51 51),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2322 101),Z3519⟩,⟨Z476,Z1543,Z2414,Z3830⟩,⟨Z650,(R u37 (R Z1888 u5 5) 37),Z2850,Z3952⟩,⟨Z1027,(R u121 Z2093 121),Z3239,Z4036⟩⟩,⟨⟨Z173,(R Z1336 u122 122),Z2347,Z3602⟩,⟨Z501,(R u32 Z1563 32),Z2475,Z3880⟩,⟨Z718,Z1931,(R u121 Z2940 121),(R Z3972 u79 79)⟩,⟨(R u85 Z1065 85),Z2152,(R (R Z3315 u96 96) u120 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R Z2217 u123 123),Z3412⟩,⟨Z402,(R u21 Z1461 21),Z2372,Z3707⟩,⟨Z530,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u116 116) u123 123),Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),(R u121 Z3138 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R Z2274 u100 100),Z3460⟩,⟨Z459,(R u32 Z1511 32),Z2392,Z3758⟩,⟨Z599,Z1810,Z2796,(R Z3937 u60 60)⟩,⟨(R u27 Z953 27),(R u56 (R u36 Z2030 36) 56),Z3199,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1280 121),Z2332,Z3525⟩,⟨Z484,(R Z1547 u96 96),(R Z2430 u79 79),Z3840⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1892 101),(R Z2856 u120 120),Z3956⟩,⟨(R Z1038 u116 116),(R u121 Z2106 121),Z3252,Z4041⟩⟩,⟨⟨Z181,(R Z1340 u122 122),Z2352,Z3616⟩,⟨Z505,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2483,Z3885⟩,⟨Z723,(R u101 Z1935 101),(R u121 Z2944 121),(R Z3976 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2166 u122 122),Z3319,(R Z4089 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1132 21),(R Z2222 u123 123),Z3433⟩,⟨Z406,(R u85 Z1478 85),Z2376,Z3715⟩,⟨Z542,(R u36 Z1723 36),(R Z2646 u123 123),Z3921⟩,⟨Z920,(R u101 Z1995 101),Z3155,(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2304 101),Z3491⟩,⟨Z465,(R u32 Z1515 32),Z2399,Z3762⟩,⟨Z613,(R u52 (R u36 Z1821 36) 52),(R Z2802 u120 120),Z3941⟩,⟨Z972,(R (R Z2058 u100 100) u120 120),(R Z3207 u122 122),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4165 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1311 u28 28) u58 58),Z2339,Z3569⟩,⟨Z491,(R u32 (R u27 Z1554 27) 32),(R (R Z2457 u16 16) u44 44),Z3866⟩,⟨Z678,(R u101 Z1898 101),(R u56 (R u52 Z2871 52) 56),(R Z3961 u79 79)⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),(R Z3262 u123 123),Z4045⟩⟩,⟨⟨Z284,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2356,Z3652⟩,⟨(R u27 Z515 27),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2511 u50 50) u51 51),Z3899⟩,⟨(R Z749 u16 16),(R u101 Z1939 101),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z3981 u20 20)⟩,⟨(R u21 Z1080 21),Z2170,Z3325,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨(R Z298 u69 69),Z1440,Z2365,Z3663⟩,⟨(R u27 Z520 27),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2589 u116 116) u122 122),Z3907⟩,⟨Z830,(R u37 Z1961 37),(R u57 Z3106 57),Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4130 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2256,Z3445⟩,⟨(R u65 Z437 65),(R u85 Z1488 85),Z2385,Z3722⟩,⟨(R (R Z586 u16 16) u28 28),Z1758,(R u101 (R u85 Z2736 85) 101),Z3929⟩,⟨Z926,(R u36 Z2016 36),(R (R Z3184 u58 58) u64 64),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u51 51),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2316 101),Z3505⟩,⟨Z473,Z1532,Z2409,Z3823⟩,⟨Z618,(R u52 (R u36 Z1834 36) 52),Z2826,Z3948⟩,⟨Z1018,(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u36 Z150 36),Z1322,Z2344,Z3578⟩,⟨Z498,(R u32 (R u27 Z1560 27) 32),Z2470,Z3876⟩,⟨Z700,(R u37 Z1910 37),(R u57 Z2928 57),(R Z3968 u79 79)⟩,⟨(R u85 Z1060 85),Z2144,Z3302,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2201,Z3341⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1449 21),Z2369,Z3670⟩,⟨Z525,(R u37 (R u1 Z1677 1) 37),Z2633,(R Z3911 u51 51)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),(R u57 Z3118 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4134 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),Z2265,Z3454⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),Z2389,Z3747⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u36 Z1770 36),Z2753,(R Z3933 u51 51)⟩,⟨Z932,(R u56 Z2025 56),Z3192,Z4015⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4153 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2325,Z3521⟩,⟨Z478,Z1544,Z2416,Z3832⟩,⟨Z651,(R u101 Z1889 101),Z2851,(R Z3953 u50 50)⟩,⟨Z1029,(R u121 Z2096 121),Z3240,Z4037⟩⟩,⟨⟨Z175,(R Z1337 u122 122),Z2348,Z3613⟩,⟨Z502,(R u27 Z1566 27),Z2477,Z3881⟩,⟨Z719,(R u101 Z1932 101),(R u121 Z2941 121),(R (R Z3973 u50 50) u79 79)⟩,⟨(R u85 Z1066 85),Z2154,(R (R Z3316 u96 96) u120 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R Z2219 u123 123),Z3417⟩,⟨Z403,(R u21 Z1467 21),Z2373,Z3708⟩,⟨(R u27 Z531 27),(R u101 (R u65 Z1703 65) 101),(R (R Z2642 u116 116) u123 123),Z3918⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),(R u121 Z3143 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R Z2275 u100 100),Z3465⟩,⟨Z460,(R u32 Z1512 32),Z2394,Z3759⟩,⟨Z600,Z1811,Z2797,Z3938⟩,⟨(R (R Z959 u20 20) u51 51),(R u56 Z2031 56),Z3200,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1282 u91 91),Z2333,Z3563⟩,⟨Z486,(R Z1548 u96 96),(R Z2432 u79 79),Z3841⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1894 101),(R u56 Z2863 56),(R Z3958 u60 60)⟩,⟨(R Z1039 u116 116),(R u121 Z2109 121),(R Z3258 u123 123),(R Z4042 u50 50)⟩⟩,⟨⟨Z184,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2353,Z3618⟩,⟨Z506,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2484,Z3886⟩,⟨(R Z745 u16 16),(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z3978 u60 60) u79 79)⟩,⟨Z1076,(R Z2167 u122 122),Z3321,(R Z4090 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4125 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),Z2250,Z3434⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2377,Z3716⟩,⟨Z547,(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),(R Z3922 u20 20)⟩,⟨Z922,(R u101 Z1996 101),Z3158,(R Z4004 u51 51)⟩⟩,⟨⟨⟨Z88,(R Z4143 u50 50),Z88,Z88⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2307 101),Z3495⟩,⟨Z469,(R u32 Z1516 32),Z2400,Z3763⟩,⟨Z614,(R u36 Z1822 36),(R Z2803 u120 120),Z3942⟩,⟨Z981,(R (R Z2060 u100 100) u120 120),(R Z3209 u122 122),(R (R Z4026 u20 20) u50 50)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4166 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3570⟩,⟨Z492,(R u32 Z1556 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3868⟩,⟨Z690,(R u101 (R Z1904 u69 69) 101),(R u56 (R u52 Z2872 52) 56),(R Z3962 u79 79)⟩,⟨(R u21 Z1048 21),(R (R Z2140 u44 44) u58 58),(R Z3263 u123 123),(R Z4047 u60 60)⟩⟩,⟨⟨Z286,(R (R u27 Z1367 27) u59 59),Z2358,Z3653⟩,⟨Z516,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2516 121),(R Z3900 u20 20)⟩,⟨Z814,(R u101 Z1941 101),(R (R Z3101 u122 122) u123 123),(R Z3982 u20 20)⟩,⟨(R u21 Z1081 21),Z2183,Z3326,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨Z300,(R (R Z1441 u91 91) u96 96),Z2366,Z3665⟩,⟨Z521,Z1659,(R (R Z2591 u116 116) u122 122),Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1962 37),(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2259,Z3446⟩,⟨(R u65 Z440 65),(R u85 Z1490 85),Z2386,Z3724⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1760 u100 100),(R u101 (R u85 Z2742 85) 101),Z3930⟩,⟨Z927,(R u56 (R u36 Z2017 36) 56),Z3186,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4149 u51 51),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3506⟩,⟨Z474,Z1533,Z2411,Z3824⟩,⟨(R Z643 u5 5),(R (R u36 Z1840 36) u44 44),(R Z2832 u51 51),Z3950⟩,⟨Z1020,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),(R Z4032 u20 20)⟩⟩,⟨⟨(R u36 Z156 36),Z1325,Z2345,Z3579⟩,⟨Z499,(R u32 Z1561 32),Z2471,Z3878⟩,⟨Z707,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3970 u79 79)⟩,⟨(R u85 Z1062 85),Z2145,(R (R Z3312 u96 96) u120 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4117 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),Z2205,Z3378⟩,⟨Z400,(R u21 Z1452 21),Z2370,Z3675⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1678 1) 37),Z2636,(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1974 37),(R u121 Z3132 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2268,Z3456⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),Z2390,Z3752⟩,⟨Z594,(R u36 Z1774 36),(R u56 Z2767 56),Z3934⟩,⟨Z934,(R u56 (R u36 Z2028 36) 56),Z3193,Z4016⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4156 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1268 121),Z2329,Z3522⟩,⟨Z479,Z1545,Z2420,Z3833⟩,⟨Z654,(R u101 Z1890 101),Z2852,(R Z3954 u51 51)⟩,⟨Z1036,(R u121 Z2100 121),Z3245,Z4039⟩⟩,⟨⟨Z178,(R Z1338 u122 122),Z2349,Z3614⟩,⟨Z503,(R u27 Z1571 27),Z2480,Z3882⟩,⟨Z720,(R u101 Z1933 101),(R u121 Z2942 121),(R (R Z3974 u51 51) u79 79)⟩,⟨(R u85 Z1068 85),Z2158,Z3317,(R Z4087 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R Z2220 u123 123),Z3427⟩,⟨Z404,Z1470,Z2374,Z3710⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1704 65) 101),(R (R Z2644 u116 116) u123 123),(R Z3919 u79 79)⟩,⟨Z883,(R u101 Z1987 101),(R u121 Z3144 121),(R Z4001 u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R u37 Z2278 37),Z3467⟩,⟨Z462,(R u32 Z1513 32),Z2395,Z3760⟩,⟨Z606,(R Z1813 u100 100),Z2798,Z3939⟩,⟨Z968,Z2046,(R Z3205 u122 122),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2335,Z3564⟩,⟨Z488,(R Z1550 u96 96),Z2435,Z3854⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1895 101),(R u56 (R u52 Z2866 52) 56),Z3959⟩,⟨(R Z1040 u116 116),Z2112,(R Z3259 u123 123),(R Z4043 u51 51)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2354,Z3619⟩,⟨Z512,(R (R (R Z1604 u79 79) u91 91) u96 96),Z2487,(R Z3897 u79 79)⟩,⟨(R Z747 u16 16),(R u101 Z1937 101),Z3097,(R Z3979 u79 79)⟩,⟨(R u21 Z1077 21),(R Z2168 u122 122),Z3322,Z4091⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4126 u51 51),Z35,Z35⟩,(R u21 Z1140 21),Z2252,Z3436⟩,⟨(R u1 Z411 1),(R u85 Z1482 85),Z2379,Z3718⟩,⟨(R (R Z559 u79 79) u91 91),Z1755,(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z923,(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4145 u50 50) u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1220,(R u101 Z2310 101),Z3496⟩,⟨Z470,Z1518,Z2401,Z3764⟩,⟨Z615,(R u36 Z1825 36),Z2806,(R Z3943 u20 20)⟩,⟨(R Z983 u91 91),Z2064,(R Z3210 u122 122),(R (R Z4027 u20 20) u51 51)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1314 u28 28) u58 58),Z2341,Z3572⟩,⟨Z495,(R u32 Z1557 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3873⟩,⟨(R Z694 u16 16),Z1905,(R (R u56 Z2883 56) u64 64),(R (R Z3963 u20 20) u79 79)⟩,⟨(R u21 Z1050 21),(R (R Z2141 u44 44) u58 58),Z3291,Z4048⟩⟩,⟨⟨Z287,Z1434,Z2359,Z3654⟩,⟨Z517,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2537,Z3901⟩,⟨Z816,Z1958,(R (R (R Z3102 u116 116) u122 122) u123 123),Z3983⟩,⟨(R u21 Z1083 21),Z2188,Z3327,(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R Z2196 u59 59),Z3337⟩,⟨(R Z323 u5 5),(R (R Z1443 u91 91) u96 96),Z2367,Z3666⟩,⟨(R u27 Z522 27),(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u116 116) u122 122),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),Z2261,Z3447⟩,⟨(R u65 Z443 65),(R u85 Z1493 85),Z2387,Z3742⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1761 u100 100),(R u101 (R u85 Z2745 85) 101),Z3931⟩,⟨Z929,(R u56 Z2019 56),Z3187,Z4013⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4151 u51 51) u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3517⟩,⟨Z475,Z1536,Z2413,Z3829⟩,⟨(R Z644 u5 5),(R u37 Z1875 37),Z2849,Z3951⟩,⟨Z1023,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64),(R Z4033 u20 20)⟩⟩,⟨⟨(R u36 Z159 36),Z1328,Z2346,Z3591⟩,⟨Z500,(R u32 Z1562 32),Z2473,Z3879⟩,⟨Z709,(R u37 Z1913 37),(R u121 Z2939 121),(R Z3971 u79 79)⟩,⟨(R u85 Z1064 85),Z2148,(R (R Z3314 u96 96) u120 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),Z2211,Z3390⟩,⟨Z401,(R u21 Z1455 21),Z2371,Z3680⟩,⟨(R u27 Z529 27),(R u101 (R u65 Z1692 65) 101),Z2639,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),Z1983,(R u121 Z3137 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),(R Z2271 u100 100),Z3458⟩,⟨Z455,(R u32 Z1504 32),Z2391,Z3756⟩,⟨Z597,Z1808,(R u56 Z2768 56),Z3935⟩,⟨Z936,(R u36 Z2029 36),Z3198,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4157 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),Z2330,Z3524⟩,⟨Z481,Z1546,Z2425,Z3835⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1891 101),(R Z2855 u120 120),Z3955⟩,⟨(R Z1037 u116 116),(R u121 Z2102 121),Z3246,Z4040⟩⟩,⟨⟨Z179,(R Z1339 u122 122),Z2351,Z3615⟩,⟨Z504,(R u27 Z1572 27),Z2482,Z3883⟩,⟨Z722,(R u101 Z1934 101),(R u121 Z2943 121),(R Z3975 u79 79)⟩,⟨(R u85 Z1073 85),(R Z2164 u122 122),Z3318,(R Z4088 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R Z2221 u123 123),Z3432⟩,⟨Z405,(R u85 Z1475 85),Z2375,Z3713⟩,⟨Z534,Z1712,(R (R Z2645 u116 116) u123 123),Z3920⟩,⟨(R (R Z906 u20 20) u50 50),(R u101 Z1988 101),(R u121 Z3150 121),(R Z4002 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4141 u50 50) u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2296 37),Z3488⟩,⟨Z463,(R u32 Z1514 32),Z2398,Z3761⟩,⟨Z612,(R Z1814 u100 100),Z2799,(R Z3940 u79 79)⟩,⟨Z969,Z2052,(R Z3206 u122 122),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1310 u28 28) u58 58),Z2336,Z3566⟩,⟨Z489,Z1553,(R (R Z2456 u44 44) u64 64),Z3861⟩,⟨Z671,(R u101 Z1896 101),(R u56 Z2869 56),Z3960⟩,⟨(R Z1041 u116 116),Z2117,(R Z3260 u123 123),Z4044⟩⟩,⟨⟨(R Z268 u5 5),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2355,Z3620⟩,⟨Z513,(R u32 Z1608 32),Z2488,Z3898⟩,⟨(R Z748 u16 16),(R u101 Z1938 101),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z3980 u79 79)⟩,⟨(R u21 Z1078 21),(R Z2169 u122 122),Z3323,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4127,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1141 21),Z2253,Z3437⟩,⟨(R u1 Z417 1),(R u85 Z1484 85),Z2382,Z3719⟩,⟨Z565,Z1756,(R u37 (R u21 Z2719 21) 37),Z3926⟩,⟨Z924,(R u101 Z1998 101),(R (R Z3180 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4146 u50 50),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2311 101),Z3500⟩,⟨Z471,Z1519,Z2402,Z3769⟩,⟨Z616,(R u52 (R u36 Z1828 36) 52),(R u56 Z2814 56),Z3944⟩,⟨(R Z988 u91 91),(R u57 Z2067 57),Z3211,(R Z4028 u20 20)⟩⟩,⟨⟨Z139,Z1316,Z2342,Z3574⟩,⟨Z496,(R u32 (R u27 Z1558 27) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3874⟩,⟨(R Z697 u16 16),(R u37 Z1906 37),(R u57 Z2924 57),(R Z3964 u79 79)⟩,⟨(R u21 Z1052 21),(R Z2142 u58 58),Z3293,Z4049⟩⟩,⟨⟨Z288,Z1435,Z2361,Z3656⟩,⟨(R u27 Z518 27),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2586,Z3904⟩,⟨Z818,(R u37 Z1959 37),(R (R Z3104 u116 116) u122 122),Z3984⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3328,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
