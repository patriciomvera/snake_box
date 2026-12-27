import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703057) (lf 14430134419) (lf 17114816731)) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 4094074909) (lf 123709890863261) (lf 3178773)) (node (node (lf 12349259912) (lf 138554572243056) (lf 12349259912) (lf 12349259912)) (lf 8412670170696942895236) (lf 1062977070778040484) (lf 3391829)) (node (lf 26940786663461) (lf 14832738445) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 120960574849172) (lf 1153060609606779068)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 1135011022429913260) (lf 69825498701903) (lf 3424553)) (node (lf 6509813789) (lf 118211393151111) (lf 136905372803241) (lf 3318163)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 132507057856721) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 846776247694688404) (lf 104576584825608357357961242) (lf 141304359002361)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 175926021685296) (lf 140202699579599) (lf 3211583)) (node (lf 1859747) (lf 128106595147913) (lf 68727060930661) (lf 3539303)) (node (lf 15906250925) (lf 62127843385361) (lf 2023635) (lf 131951865233436))) (node (node (node (lf 9740205138888510980100) (lf 13423263816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12416622761) (lf 68725987057693) (lf 3195139)) (node (node (lf 47830836371463) (lf 139653010145376) (lf 47830836371463) (lf 47830836371463)) (lf 55530236715013) (lf 1153045214564942032) (lf 3424585)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 139104127590605) (lf 3449251)) (node (lf 12819226791) (lf 132506252353737) (lf 141303956185273) (lf 876574)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 51132995510293) (lf 68727732019293)) (node (node (lf 918828892453707908) (lf 15302418532) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661785629) (lf 139103053717661) (lf 3195163)) (node (node (lf 119859250946194) (lf 139654889193596) (lf 119859250946194) (lf 119859250946194)) (lf 5302198343) (lf 196819964149830) (lf 3539285)) (node (lf 1333091880732508168) (lf 5436465223) (lf 1080995317913600174) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 33538661720085) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 14161207443) (lf 13422649416) (lf 14161207443) (lf 14161207443)) (lf 8523341871) (lf 69825364418639) (lf 3162411)) (node (lf 237585) (lf 963883583311200390) (lf 1080992018976014504) (lf 3514795)) (node (lf 1433763) (lf 14966972559) (lf 9445818464107209818288) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (lf 7010591510958326464662) (lf 14967070875) (lf 141304358969569)) (node (node (lf 12147990677) (lf 14362173526) (lf 12147990677) (lf 12147990677)) (lf 680003) (lf 1144037465621446862) (lf 3408193)) (node (lf 29139809902597) (lf 1044949476249747592) (lf 68727060930605) (lf 3211631)) (node (lf 15906349229) (lf 101553901350691461298487312) (lf 2056371) (lf 286750))) (node (node (node (lf 110512261111943) (lf 15302312036) (lf 110512261111943) (lf 110512261111943)) (lf 1116994424628740264) (lf 68725718491165) (lf 3293443)) (node (node (lf 12282159239) (lf 16644866148) (lf 12282159239) (lf 12282159239)) (lf 97926681079912863791333380) (lf 827491) (lf 3162443)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 8855504637150434525356) (lf 3391869)) (node (lf 16040452239) (lf 8855446076609906966728) (lf 136905708339384) (lf 16912449566)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 12544200348022960848916) (lf 1711436586065559612)) (node (node (lf 113261375774854) (lf 16107044931) (lf 113261375774854) (lf 113261375774854)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3326241)) (node (lf 846763051944411276) (lf 5839118407) (lf 196819963920422) (lf 3473751)) (node (lf 128104447402121) (lf 7449731143) (lf 62129856946225) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 11363464594523139899412) (lf 1108007568553951430) (lf 14093884496544365527102)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3326251)) (node (lf 1297089471254331408) (lf 44535120437257) (lf 909419) (lf 3457381)) (node (lf 1417261) (lf 53331750412361) (lf 1007699) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 9076653869361651826838) (lf 68725987057755) (lf 141304224686305)) (node (node (lf 14295670933) (lf 138552827412566) (lf 14295670933) (lf 14295670933)) (lf 1728707) (lf 6510338129) (lf 3547567)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 110016824881924623630434348) (lf 3441009)) (node (lf 4228259887) (lf 132506252353743) (lf 1126035161941164210) (lf 1490974))) (node (node (node (lf 13490004101) (lf 2031798) (lf 13490004101) (lf 13490004101)) (lf 12819325107) (lf 123709890977949) (lf 3416479)) (node (node (lf 118209782145159) (lf 16108052592) (lf 118209782145159) (lf 118209782145159)) (lf 125908377215173) (lf 1603340847750594628) (lf 3293515)) (node (lf 10846892702916925472774) (lf 14027432133) (lf 8523751535) (lf 3506557)) (node (lf 62125695688745) (lf 6107603027) (lf 8523849851) (lf 12080021539)))) (node (node (node (node (lf 4630585349) (lf 2031651) (lf 4630585349) (lf 4630585349)) (lf 12282405043) (lf 120960574963908) (lf 141304224522429)) (node (node (lf 936845489248256136) (lf 16912449603) (lf 936845489248256136) (lf 936845489248256136)) (lf 139100905971885) (lf 69825498701915) (lf 3227943)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 136904835899593) (lf 3277149)) (node (lf 8560118009301034123400) (lf 100949364644900102929432590) (lf 13577312605488510795824) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 103915996881045) (lf 1108007568553853078) (lf 9445881521099733975230)) (node (node (lf 10182981046450943836164) (lf 125358553464916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228358193) (lf 123710025162959) (lf 3424565)) (node (lf 811043) (lf 1477224663142154248) (lf 1958123) (lf 3408231)) (node (lf 7315365933) (lf 62127843418185) (lf 679987) (lf 117658213859356))) (node (node (node (lf 40134925950983) (lf 138550545711156) (lf 40134925950983) (lf 40134925950983)) (lf 136901614297269) (lf 53332555767885) (lf 1157564758855909600)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 55530505183301) (lf 141302345490641) (lf 3227975)) (node (lf 125905692598437) (lf 1695939) (lf 132507057823917) (lf 3539313)) (node (lf 11879702695) (lf 114912724066449) (lf 17114783959) (lf 14227767326))) (node (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (lf 4094124085) (lf 123709890928845) (lf 3383707)) (node (node (lf 101165137297544) (lf 16913358972) (lf 101165137297544) (lf 101165137297544)) (lf 125908377182341) (lf 130307766132963) (lf 3211601)) (node (lf 100617059360903) (lf 14832738501) (lf 69826572574767) (lf 3408255)) (node (lf 7583703085) (lf 14430150867) (lf 8523833403) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 97318524493969) (lf 14698569875) (lf 17114816699)) (node (node (lf 112710479093893) (lf 15033172035) (lf 112710479093893) (lf 112710479093893)) (lf 8389107765) (lf 139103322218653) (lf 3211543)) (node (node (lf 12349243528) (lf 139654083887216) (lf 12349243528) (lf 12349243528)) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 3424597)) (node (lf 22542605918217) (lf 15906480269) (lf 140203907735727) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 6863008549520194945170) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 1135011022429847708) (lf 69825498701855) (lf 3457321)) (node (lf 253969) (lf 963883583378350274) (lf 132506789159081) (lf 3375457)) (node (lf 1433773) (lf 16040714439) (lf 141303419347121) (lf 139647641436176))) (node (node (node (lf 9597689991) (lf 12215287860) (lf 9597689991) (lf 9597689991)) (lf 846777897163456660) (lf 14967087323) (lf 141304359002353)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 1597507) (lf 1008928926708973774) (lf 3309887)) (node (lf 1351717) (lf 1044949476249747652) (lf 62129722662989) (lf 3178861)) (node (lf 12684992677) (lf 62128917192721) (lf 2023603) (lf 16644276252))) (node (node (node (lf 9731907719) (lf 14228570196) (lf 9731907719) (lf 9731907719)) (lf 136901614280873) (lf 68725718556749) (lf 3227907)) (node (node (lf 1252017190627065862) (lf 15301697636) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 55531042086981) (lf 140752589668560) (lf 3457353)) (node (lf 125906229436549) (lf 1679437) (lf 139104127590573) (lf 3187075)) (node (lf 11745419407) (lf 123709085524113) (lf 140754200477928) (lf 1925150)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 1531274456545771588) (lf 68726792364093)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 68723570810925) (lf 139103053652125) (lf 3293467)) (node (lf 1286173) (lf 5839069255) (lf 196819964149798) (lf 3359063)) (node (lf 1333091880732491784) (lf 6376005711) (lf 1144045712696787118) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 7748434236364146507923) (lf 15772221512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523341855) (lf 52232641437727) (lf 3195179)) (node (lf 6509797393) (lf 1646665) (lf 1117020815994978472) (lf 3375461)) (node (lf 1532079) (lf 16040714383) (lf 9445818464106941382832) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 141304358904033)) (node (node (lf 14295474325) (lf 15772336214) (lf 14295474325) (lf 14295474325)) (lf 811075) (lf 1144036915530088654) (lf 3440961)) (node (lf 55528894308389) (lf 1044949476249731208) (lf 68726792429645) (lf 3285391)) (node (lf 15906218125) (lf 123709085573321) (lf 1859795) (lf 1335326))) (node (node (node (lf 9731907717) (lf 1491051) (lf 9731907717) (lf 9731907717)) (lf 12819341499) (lf 105181121531399715726917660) (lf 3318163)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 97926681115943859833552900) (lf 1053967672365564066) (lf 3195211)) (node (lf 1368103) (lf 6241755205) (lf 9298240007368015970476) (lf 3416479)) (node (lf 1450033) (lf 8855378520966094717072) (lf 1153058410315186360) (lf 17046683678)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 1531274456545656852) (lf 14020088513050138345532)) (node (node (lf 792713258540826760) (lf 16107724912) (lf 792713258540826760) (lf 792713258540826760)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3195173)) (node (lf 990878240020267148) (lf 47834057990151) (lf 136905372803301) (lf 3490135)) (node (lf 128104447385737) (lf 5302181903) (lf 1657386792662171728) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1387141674136010772) (lf 999917328870719638) (lf 141304358756543)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 140200551833775) (lf 105785658228184424664121374) (lf 3522863)) (node (lf 303139) (lf 1477224663142154308) (lf 876643) (lf 3506533)) (node (lf 3288703013) (lf 62127843434569) (lf 1007667) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 9076653868811560468630) (lf 68725718605909) (lf 141303956250849)) (node (node (lf 99516339626117) (lf 139652339056726) (lf 99516339626117) (lf 99516339626117)) (lf 1859779) (lf 6510321745) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 110016824868412175078228012) (lf 3457393)) (node (lf 7449485359) (lf 123709085573265) (lf 17114800375) (lf 548894))) (node (node (node (lf 110512261111941) (lf 16912924796) (lf 110512261111941) (lf 110512261111941)) (lf 12819325083) (lf 139103053766869) (lf 3449251)) (node (node (lf 963870385950048390) (lf 2031723) (lf 963870385950048390) (lf 963870385950048390)) (lf 117111478853765) (lf 1603340847750594596) (lf 3342667)) (node (lf 100617059377319) (lf 14832771277) (lf 7584211023) (lf 3539325)) (node (lf 7583703087) (lf 5704933395) (lf 8389615707) (lf 12080930868)))) (node (node (node (node (lf 2483200005) (lf 2031779) (lf 2483200005) (lf 2483200005)) (lf 12550840499) (lf 120960574963860) (lf 139104127525053)) (node (node (lf 936845489248239752) (lf 16913031292) (lf 936845489248239752) (lf 936845489248239752)) (lf 139100905971869) (lf 53332690001999) (lf 3309863)) (node (lf 6375596055) (lf 118211393167559) (lf 136904835899561) (lf 3293533)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 1657386792661942320) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 846777897163571364) (lf 1794139) (lf 9445881521099197104318)) (node (node (lf 10537312403) (lf 15772319828) (lf 10537312403) (lf 10537312403)) (lf 516157) (lf 140202833862871) (lf 3473717)) (node (lf 1351843) (lf 1477224663142137864) (lf 1925347) (lf 3424615)) (node (lf 11879686309) (lf 62128917192781) (lf 1666398938913718322) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 12416639145) (lf 68725987057749) (lf 1157563659344281824)) (node (node (lf 7822230220957683957892) (lf 131956428636256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 42336097181701) (lf 1153045214564942032) (lf 3293511)) (node (lf 99517145063557) (lf 1794255) (lf 139104396091597) (lf 3359091)) (node (lf 12819243183) (lf 132506252353741) (lf 17114783927) (lf 14362001438))) (node (node (node (lf 86321394720901) (lf 14227767363) (lf 86321394720901) (lf 86321394720901)) (lf 8389107771) (lf 139103322218709) (lf 3178761)) (node (node (lf 10067542152) (lf 17046683755) (lf 10067542152) (lf 10067542152)) (lf 8412670172896167502018) (lf 130307766132933) (lf 3244369)) (node (lf 783718705347707014) (lf 15906480325) (lf 8523735119) (lf 3441023)) (node (lf 3288670225) (lf 14698586323) (lf 17114833147) (lf 1597603))))) (node (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 132503030849681) (lf 8043744303020015894674) (lf 9372081034554964132026)) (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 8389107757) (lf 139103053717709) (lf 3277079)) (node (node (lf 10404224882845128286226) (lf 16913465468) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1630279) (lf 1062975421309026468) (lf 3473749)) (node (lf 1333091880732508196) (lf 8707854109071898083468) (lf 132507191861423) (lf 9663922192))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 1540282755446358086) (lf 1153060608667254972)) (node (node (lf 14161191059) (lf 123158724870216) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 69825364451415) (lf 3506473)) (node (lf 6509813777) (lf 927851487757353094) (lf 136904835670185) (lf 3408225)) (node (lf 1417379) (lf 13893165199) (lf 141303419314353) (lf 10469228572))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 105015642841255) (lf 14832853147) (lf 141304359002337)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 565315) (lf 1144037465621479638) (lf 3350935)) (node (lf 29140078370853) (lf 936859236700815496) (lf 62129722662957) (lf 3309933)) (node (lf 11611185293) (lf 101553310987325458780586000) (lf 2056419) (lf 138548935098396))) (node (node (node (lf 11342520455) (lf 14362787926) (lf 11342520455) (lf 11342520455)) (lf 16711622837) (lf 51132995575837) (lf 3252619)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 55531042021381) (lf 140752589652176) (lf 3490121)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 130307497500845) (lf 3219847)) (node (lf 16040452263) (lf 132505178546321) (lf 1153058410315186360) (lf 16107044894)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 1531274456545771540) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 1597547) (lf 113809185431687) (lf 113809185431687)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3211553)) (node (lf 6241361941) (lf 47833655336967) (lf 1612349146315407398) (lf 3408215)) (node (lf 92919941079177) (lf 7449747535) (lf 1974385) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (lf 1387141674136125460) (lf 12617996332616565440534) (lf 1720444884831944766)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 69825364418591) (lf 3244331)) (node (lf 794653) (lf 44535120453701) (lf 1117024664621220008) (lf 3391845)) (node (lf 1532067) (lf 8781650092566125265038) (lf 9445818463007429755056) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 9076653869361651925142) (lf 1810525) (lf 141304224751857)) (node (node (lf 12147925125) (lf 131955757547606) (lf 12147925125) (lf 12147925125)) (lf 1614019) (lf 1843297) (lf 3473729)) (node (lf 55528088969221) (lf 647245) (lf 68726792429613) (lf 3375473)) (node (lf 1433647) (lf 132505178595529) (lf 1859763) (lf 11274616862))) (node (node (node (lf 110510650499205) (lf 1925302) (lf 110510650499205) (lf 110510650499205)) (lf 12685107355) (lf 123709890978005) (lf 3326211)) (node (node (lf 14429905047) (lf 139653278580836) (lf 14429905047) (lf 14429905047)) (lf 117111747322053) (lf 1876069) (lf 3244363)) (node (lf 3154452519) (lf 7315497029) (lf 9298226494919463764140) (lf 3441021)) (node (lf 3288719401) (lf 1728595) (lf 140754200363192) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 16107044899) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959857203) (lf 121510330785941) (lf 1711436585126035516)) (node (node (lf 936828446616682632) (lf 2031683) (lf 936828446616682632) (lf 936828446616682632)) (lf 139100906021021) (lf 1826911) (lf 3227941)) (node (lf 990895282651873420) (lf 5302181895) (lf 132506789388489) (lf 3539287)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 1657386792662171696) (lf 109960827043856))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 103915996995749) (lf 1108007568553951382) (lf 9445881521099734106334)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 105015844192430) (lf 123710025195735) (lf 3375413)) (node (lf 319523) (lf 12101424440460528091144) (lf 1007723) (lf 3539301)) (node (lf 7315267629) (lf 62128917192783) (lf 811091) (lf 109961632350236))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101717107974313) (lf 51133398294557) (lf 1157564759124410608)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 1613893) (lf 1585320401457348688) (lf 3227973)) (node (lf 99517413531813) (lf 1679555) (lf 139104396091621) (lf 3482023)) (node (lf 7449468967) (lf 123709085556937) (lf 16712130775) (lf 1597470))) (node (node (node (lf 11342585993) (lf 17047142526) (lf 11342585993) (lf 11342585993)) (lf 16845889723) (lf 121510733455517) (lf 3514795)) (node (node (lf 10134659209) (lf 2031851) (lf 10134659209) (lf 10134659209)) (lf 125907571875973) (lf 1603336999258325028) (lf 3359055)) (node (lf 96218610196615) (lf 15906513101) (lf 7584210991) (lf 3359103)) (node (lf 3288703017) (lf 6107619411) (lf 8389615675) (lf 1490979)))) (node (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 117112082825364) (lf 1153060609606910172)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 139100905906333) (lf 69825498701911) (lf 3375401)) (node (lf 2080612369) (lf 113812943986823) (lf 128108474212521) (lf 3342685)) (node (lf 385069) (lf 14966989007) (lf 1657386792527724592) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 16644374568) (lf 2617434119) (lf 2617434119)) (lf 846777897163571348) (lf 6376104027) (lf 9445881518900173848766)) (node (node (lf 12147925139) (lf 131955623329876) (lf 12147925139) (lf 12147925139)) (lf 516145) (lf 140202833862863) (lf 3506485)) (node (lf 1368227) (lf 128106595147973) (lf 2056427) (lf 3457383)) (node (lf 12685025453) (lf 62128917192777) (lf 2056439) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 1491011) (lf 40134926016521) (lf 40134926016521)) (lf 136901614297257) (lf 53332555767837) (lf 3162371)) (node (node (lf 1237015) (lf 16644833376) (lf 1237015) (lf 1237015)) (lf 55531042054213) (lf 123709958095056) (lf 3375433)) (node (lf 125906229469349) (lf 1925327) (lf 139104396091565) (lf 3391859)) (node (lf 11879702671) (lf 123709085556881) (lf 16577650871) (lf 15033171998))) (node (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 68723570860085) (lf 123709890928797) (lf 3211529)) (node (node (lf 12349259924) (lf 17047576702) (lf 12349259924) (lf 12349259924)) (lf 7822338331541218279556) (lf 128108474179749) (lf 3342673)) (node (lf 819750800901554310) (lf 13758931085) (lf 8523735087) (lf 3473791)) (node (lf 7583703081) (lf 14295916691) (lf 16980599003) (lf 13422362659))))) (node (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 1744981) (lf 2072701)) (node (node (lf 918828891648401540) (lf 15301640259) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389107741) (lf 121510330736797) (lf 3293463)) (node (node (lf 120407060603027) (lf 17047683198) (lf 120407060603027) (lf 120407060603027)) (lf 47834058006599) (lf 1062977070777794724) (lf 3490133)) (node (lf 1333088032240467976) (lf 1695823) (lf 140203773255855) (lf 9663963152))) (node (node (node (lf 10000375941) (lf 12215189544) (lf 10000375941) (lf 10000375941)) (lf 29140480991253) (lf 1540282755446358038) (lf 2089087)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 8523341883) (lf 69825364451359) (lf 3522857)) (node (lf 794655) (lf 963880284776317062) (lf 1117024664621449384) (lf 3490145)) (node (lf 1532077) (lf 16040845519) (lf 9445818464107210014928) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 105015642742935) (lf 14967070931) (lf 141304358969585)) (node (node (lf 10537312389) (lf 125358687682646) (lf 10537312389) (lf 10537312389)) (lf 581699) (lf 1144037465621479630) (lf 3375425)) (node (lf 55528357437477) (lf 1044945627757707400) (lf 68727060930637) (lf 3342701)) (node (lf 15906218149) (lf 101553901283135817486237712) (lf 2056403) (lf 139648446742556))) (node (node (node (lf 13490004103) (lf 15033876576) (lf 13490004103) (lf 13490004103)) (lf 16711622825) (lf 68725718556701) (lf 3260675)) (node (node (lf 14429642899) (lf 131956697071716) (lf 14429642899) (lf 14429642899)) (lf 97926090784102505085681668) (lf 1859683) (lf 3539273)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 139104127393965) (lf 3375485)) (node (lf 16040583343) (lf 132506252353681) (lf 140754200477880) (lf 2031646)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 797232803100295312) (lf 1531270608053633044) (lf 1711436586065690684)) (node (node (lf 113811198713999) (lf 1925315) (lf 113811198713999) (lf 113811198713999)) (lf 68723570745373) (lf 8265136760400524181660) (lf 3293473)) (node (lf 121506572181645) (lf 4899528711) (lf 196819158614054) (lf 3424599)) (node (lf 128104447402149) (lf 6375989319) (lf 62129856946257) (lf 12214992912))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 1387137825643986964) (lf 118211661586583) (lf 1720444884026638398)) (node (node (lf 29139004465171) (lf 16644636744) (lf 29139004465171) (lf 29139004465171)) (lf 11732696719070832476190) (lf 69825364353055) (lf 3309867)) (node (lf 794641) (lf 40136939708425) (lf 893035) (lf 3424613)) (node (lf 1053944579064430754) (lf 1712209) (lf 1007715) (lf 12215091228))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 9076626847213796245654) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 14295408773) (lf 16644751446) (lf 14295408773) (lf 14295408773)) (lf 1630403) (lf 6510338141) (lf 3522881)) (node (lf 55528894341157) (lf 745551) (lf 110016382146554406048989228) (lf 3408241)) (node (lf 3288719399) (lf 114912858284177) (lf 1728691) (lf 12080021534))) (node (node (node (lf 11342520453) (lf 16107618416) (lf 11342520453) (lf 11342520453)) (lf 16845873339) (lf 139103322218715) (lf 3350935)) (node (node (lf 118209782145171) (lf 16107044971) (lf 118209782145171) (lf 118209782145171)) (lf 125907840344261) (lf 59930162274341) (lf 3260747)) (node (lf 2751782919) (lf 7315628109) (lf 1957999) (lf 3473789)) (node (lf 26941189333009) (lf 5839167571) (lf 2056315) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (lf 3557187603) (lf 121510330671253) (lf 139105067049149)) (node (node (lf 936845489248256140) (lf 2031811) (lf 936845489248256140) (lf 936845489248256140)) (lf 103915996946589) (lf 53332690034775) (lf 3211559)) (node (lf 990895282651824268) (lf 5839052807) (lf 132506789388457) (lf 3391835)) (node (lf 8560118005452542083208) (lf 7449731087) (lf 13577312605488510795824) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 103916265447589) (lf 1108003719927611542) (lf 9445881521099734106302)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 139650796044462) (lf 140202833862875) (lf 3391797)) (node (lf 417827) (lf 1477220814650114056) (lf 1941739) (lf 3359079)) (node (lf 7315234853) (lf 53331750395977) (lf 811059) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 68725718605853) (lf 1157564759124345056)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 46734412161093) (lf 141302345490653) (lf 3162439)) (node (lf 95119098552453) (lf 1794253) (lf 132507057823949) (lf 3506545)) (node (lf 91277957943850287122137102) (lf 132505178579145) (lf 16712130743) (lf 13422362654))) (node (node (node (lf 13490069641) (lf 13422362691) (lf 13490069641) (lf 13490069641)) (lf 1548349) (lf 139103053766813) (lf 3547567)) (node (node (lf 12416360585) (lf 16912449643) (lf 12416360585) (lf 12416360585)) (lf 125908377247941) (lf 1603340847750348836) (lf 3178833)) (node (lf 100616656707719) (lf 14027432077) (lf 69826572574799) (lf 3383707)) (node (lf 26941055115281) (lf 5839151123) (lf 8523833435) (lf 1491107)))) (node (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 12550856883) (lf 990909030104334484) (lf 1153060609606910140)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 851282596235411612) (lf 53332690001951) (lf 3408169)) (node (lf 253981) (lf 118210990497927) (lf 136905372803273) (lf 3211615)) (node (lf 483373) (lf 16040730831) (lf 132507192107241) (lf 16644177936))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 828761849185206420) (lf 6376087635) (lf 9408965512754617893054)) (node (node (lf 14295408787) (lf 16644735060) (lf 14295408787) (lf 14295408787)) (lf 499761) (lf 140202699612375) (lf 3522869)) (node (lf 1466531) (lf 128107132035271) (lf 1941613) (lf 3506535)) (node (lf 11879686285) (lf 53331750363153) (lf 2023651) (lf 10469859356))) (node (node (node (lf 9740061023700435124228) (lf 1597622) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16711622839) (lf 68725987057741) (lf 3187075)) (node (node (lf 47830836371475) (lf 138553498501216) (lf 47830836371475) (lf 47830836371475)) (lf 46734143692805) (lf 140752589668572) (lf 3408201)) (node (lf 125905424130181) (lf 1794243) (lf 132507057627309) (lf 3252619)) (node (lf 16040468655) (lf 132505178579089) (lf 136905775456441) (lf 15301640222))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 4094074925) (lf 139103322218701) (lf 3326217)) (node (node (lf 101165137297544) (lf 16644964464) (lf 101165137297544) (lf 101165137297544)) (lf 8412634141899923931268) (lf 1062977070778040516) (lf 3375445)) (node (lf 1384489) (lf 15906611405) (lf 110621361578709332567638062) (lf 3506559)) (node (lf 62125695639569) (lf 14698602707) (lf 16980598971) (lf 13423108168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092485c30b0849 0x942486c3110936 0x932124c2490b86 0x56c12142518432) (w 0x17c431640d381a6 0x24461f78426921f 0x244e0e181c50221 0x245630685b10815)) (q (w 0x1cb248bc5b10c59 0x246e3a789198ed6 0x10c2043c37d010d 0x1c2a48ec5d90982) (w 0x248636e891f8eee 0x248e18583370856 0x1c94492c76b0ed1 0x24a62b8862a924f))) (q (q (w 0x24ae2e085c70c69 0x106c2aa802f05fd 0xfec2fe861d0832 0x45c1368108925b) (w 0x16e4213492f8226 0x24ce2e3841a9263 0x17ec30e49358c3a 0x24e61f7840c926f)) (q (w 0x1dd249dc5d90869 0x24fe3b3893d8eee 0x17c425686110c5a 0x10cc2e084389283) (w 0x10e625c831b0867 0x1d3a4a1c2f30839 0x164c3068945924a 0x25263208936928f)))) (q (q (q (w 0x252e42b885910b6 0x14224a6c5bd0c39 0x34420d494f89d2 0x254e29285ec92a3) (w 0x1ddc37f495584ce 0x1dac36449578e16 0x22cc28f890292b3 0x256e2f385ed0ba6)) (q (w 0x1baa4aec555126d 0xf8426d495f8eca 0x258e2fd862092c3 0x103a4b2c7770e45) (w 0x1d6c2dd496792ae 0x99441e475b8cf2 0x1d8435c496984c2 0x25b618f805492d7))) (q (q (w 0x25be39e87550e21 0x1c024b8c5b509e9 0x25d639289738ed6 0x1c2a4bbc51d09fd) (w 0x1ca4393496592ca 0x25e64ac86b68e4f 0x18a24bdc7610e05 0x10624bec4250b62)) (q (w 0x99c42b497f85da 0x187a4b4c969104a 0x98c4a949818bf6 0x26163bb86c69307) (w 0x1a224c3c64512c5 0x1ddc3b346898eca 0x1a0e34180e29313 0x1eda4c5c51f0bd9))))) (q (q (q (q (w 0x8f24c6c7ad01a2 0x32407c498f8b86 0xbb617684209323 0xaba4c9c3e109c9) (w 0xabe2d982150c52 0x1cdc4cac7770e99 0x210c0688862932f 0x266e2aa86249333)) (q (w 0x2162335c66b0d0d 0x230a343c8c101a2 0x16724cec85b01a2 0x1c84378499f9236) (w 0x26860d083510d5e 0x179a4d1c5d50bcd 0x87411e49a58bae 0xe4c1cb897c934f))) (q (q (w 0xe5e29285e88727 0x90a4bec31f0029 0x9dc31049a982aa 0x68433786b09357) (w 0x26b62ea85e88d63 0x9324d7c3f90835 0x5dc12449b18bb6 0x26d62db84f49367)) (q (w 0x212a4dbc29b0c41 0x26364c680c90196 0x8f24dcc4890835 0xdc41a449bb8432) (w 0x6ec0d749bd868e 0x27063b586b6937f 0x225e40d88970029 0x270e12d826710e1)))) (q (q (q (w 0x1af24e2c55b0c49 0x8bc4e3c7070e52 0x1c124e5c40f1393 0x103c4e6c7310eaa) (w 0xa6c11e49cf89ea 0x274e15881ae93a3 0x1c1a4c2c9850ee9 0x98c2f249d58e52)) (q (w 0x25f6167897c93af 0x276609d813d032d 0x1cda4edc53f0c49 0x277e39589dd8eee) (w 0x93a4f0c5f70c59 0x93a4f1c5c10b9e 0x16e420749e58bb6 0x1abe35781a093cf))) (q (q (w 0x13924f4c5d30bcd 0x26543ba49eb889a 0x27b622284de932b 0x162a4f7c9950c55) (w 0x41c22549f18746 0x1f5400a49f38806 0x3ac07387cb8f96 0x1fdc2ee824e8fab)) (q (w 0x27424fac13d027e 0x39400a49d18432 0x27de44f887501d2 0x1db24b5c96b0ed9) (w 0x25ac30849f98ec2 0xbb24fdc23312d7 0x47c3ed49fd890e 0x1dc07d49ff8f72)))))) (q (q (q (q (q (w 0x280e09387da9403 0x281612f82651085 0x1da2503c25f10c5 0x1dac34f495992b2) (w 0x2b407f4a098d6e 0x283606381029417 0x1a8635087610d95 0x140a507c37b0ad5)) (q (w 0x25ac1154a1185e2 0x284e3b0870e92d7 0x285e2128a158ef6 0x18d250cc7610dc1) (w 0x1d7c3314a1b8bf6 0x287e00086ad143b 0x13fc28181c70ad5 0x7040e3819a9443))) (q (q (w 0xa640d74a238ad6 0x287437642938526 0x184214cc3510002 0x184250ec6710ed2) (w 0x1d7c3764927924e 0x289e2d784f2944b 0x1092514c219047d 0x1dac36f4a2b893a)) (q (w 0x28be1998a2d8e02 0x1402518c56109fd 0xa740d74a338ac2 0x78c0484a35852a) (w 0x28e60a584f4946f 0x283a336c66f0cd9 0x66c28181c10b46 0x168e131815d0a02)))) (q (q (q (w 0x102c337c5b509e1 0x1cb633887010e5a 0x1c4a507c91f0ecd 0x3044d347138e52) (w 0x269e0a581848183 0x243a51dc21f035d 0x1d9c3bd86110576 0x1c2c38786790ce6)) (q (w 0x116c2f883ef084a 0x21a42a0886e8cf3 0x16ac0e085a68e1f 0x6ba51ec5a70ada) (w 0x7f40c44a3f8c06 0xce437286750d4a 0x152430746a5877a 0x1b92521c2831483))) (q (q (w 0xb7420546e58e52 0x291e4bd876c948b 0x14fc16a860d0826 0x1032524c5010a06) (w 0x1db438386110b62 0x1ae435e86730cea 0x199433180008ceb 0x19cc381840c8cc7)) (q (w 0x8b43b685b90ccb 0x28aa339c6750c22 0x1ae61f7840d12ae 0x19e2381c3af0b4d) (w 0x15044564679893a 0xb744284a4b914e 0xb744304a4d9092 0xdb43064a4f90d2))))) (q (q (q (q (w 0x294e056841294a3 0x1a9a52ac2190475 0xa9431546a78cee 0x296616e88ac94af) (w 0x1afa52dc3bd0671 0x287c0d04a5d8cee 0x297e12c8a28943f 0x16cc530c6750459)) (q (w 0x29961de833294c7 0x1032356c6ad0341 0x29a63068a67948e 0xd42535c5af09e1) (w 0xa440d746ed8dda 0x16c43084a6d852e 0x19c438087690816 0x1d4e3aa875294df))) (q (q (w 0x2402538c2dd0665 0x240a539c6410c8e 0x29ce53989090c9a 0x1b7a53ac1a70569) (w 0x7f44d34a779232 0x167433b875894f3 0xb411e46778d9e 0x29f625187cc94f7)) (q (w 0x1b8a53fc1c30479 0x28b420746e38eaa 0x2a0e03d81169503 0x942542c25914a9) (w 0x158c2804a8784b2 0x2a2e2d9862c9513 0x2546c4590815 0x174232ec65f0cba)))) (q (q (q (w 0x1d54351465f8152 0x2a3e24f87ce8d47 0x1f6a51fc53d147d 0xaac3e74a918556) (w 0x2a562fd86369527 0x1eba54bc3ef1455 0xaac3eb4a9988ba 0x2a7609387ea9537)) (q (w 0x140a54fc2ab0fa1 0xa0c3074aa185f2 0x2a9624a84349547 0x1842553c07d012d) (w 0x2aae1168aa98b66 0x19c633886b70ed2 0x1f3a35bc2f90841 0x1af45554769823e))) (q (q (w 0x2b407e4aab8ee2 0x1ca439984f6955b 0x2abe09387e88e53 0x1f32558c06b0129) (w 0x49c3eb4ab3824e 0x2ade09387e4956b 0x1a7255cc25f0bd1 0x49c3e84abb8eee)) (q (w 0xa3405a8a60957b 0x2afe155862c94c3 0x10d2560c5410c19 0x259426a4ac387f2) (w 0x2b1e02b80f8958b 0x1c7a564ca130849 0x24a4afc35112be 0x1ec5584acb83c6))))))) (q (q (q (q (q (q (w 0x9b613682a09563 0x99c566c0790205 0x2b4606e8428959f 0x17a2569c1270fb1) (w 0x49c3e74ad584ca 0x2b663b88ac095af 0x1f1a56dc1c30545 0x26542ca4add825a)) (q (w 0x17aa570c62915bf 0xaec30745eb84be 0xb542104ae38a82 0x2b9e29f859495cb) (w 0xb7430a8a470815 0x2bae1fc841c95d3 0x1f72530c46714c1 0x1caa576c7bb023e))) (q (q (w 0x12b455f4aef8eee 0x2bc62db84f2957f 0x1afc3978af3845e 0x1dcc3b686d10ec2) (w 0x24e452386108d7f 0x2bd614680b508ce 0x18c24f7c9ef0b29 0x1422318c5090b5e)) (q (w 0x24e257bc4290b6a 0x12b43e84af988ce 0x2bf62b8862895f7 0x1dd257fc4670819) (w 0x26542cd477595de 0x1dea581c6291603 0x194c2f24b058ec2 0x68c0d382b6960f)))) (q (q (q (w 0x2c2e516833a9613 0x183c4fcc9f90e5d 0x86453d8a84961b 0xffc25a843094f7) (w 0x3bc2008436961f 0x255c2064b118bba 0x262439b4b139222 0x13a42a0850b0c1e)) (q (w 0x299e53386109313 0x25bc2144b1588ce 0x59c11d4b178a22 0x1ce258cc1a70436) (w 0x14c1274b1b8ed6 0x29dc19b4b1d80a2 0x2c860e28116963f 0x2c8e2bd857d1341))) (q (q (w 0x1422592c5b50a1d 0xcda593c595132e 0x1d843a84b299242 0x2cb639d85951657) (w 0x934597c1e102f5 0x166a598c5cf13c6 0x2cb42854b338e9a 0x2cd60238100965b)) (q (w 0x93c1268b1d165d 0x2622597c0ed086e 0x10a259bc5f10ae2 0xfbc185893912ae) (w 0x15c42a08b2c9673 0x8c11f4b2d89d2 0x165259dc0cd0206 0x16bc2844b3d9236))))) (q (q (q (q (w 0x11fc1ea84e4967f 0x104452386129683 0x1cba5a1c2e30a96 0x27e4279472f8ec2) (w 0x184e2a681470c26 0x1cea5a2c9cd09e1 0x12542714b05960a 0x17c45814b47875e)) (q (w 0x1cf63aa873c9607 0x103a380cb1b0e01 0x2c6e19583ef149a 0x27d25a4c3d109c5) (w 0x138a597cb2f01da 0x13925a5c3d10972 0x137a5a6c3db0902 0x2d4625a8b4f88e2))) (q (q (w 0x5ea39bcabb0e6d 0x93409e81d901d2 0x1c45064abb8496 0x2d562a0860e96a7) (w 0x234448484ad0fd1 0x1c1e394870696af 0x3f2394c7550e61 0x2b6a398c1010042)) (q (w 0x1d5611f823d04d6 0x1b8256dc0c90485 0xcec2ce86e19656 0x143a595c05d0782) (w 0x28544884b59860a 0x2d7639b851096b7 0x22f25afc5550c3d 0xc2c4564b618ae2)))) (q (q (q (w 0x2bbc3854b63919a 0xc2c16e842909ea 0x76c4df470b89d2 0x2bbe068841c937f) (w 0x2d9630689450b39 0x8fa5b3c5cd0475 0xfe45774b698b9a 0x2db61ba84e496d7)) (q (w 0x10ca336c66d0001 0x17c45b24b6f896a 0x2dce25d843296e3 0xcea0e0c1c10a09) (w 0xc2c2884b7580ba 0x2de613582b696ef 0x274a4a0c2ab1281 0x6ac15149d38566))) (q (q (w 0x2df60b1823e96f7 0x92a5bfc3af09c5 0xacc31b8b8183ca 0x93a5c1c5db0bf6) (w 0x2e1610c825103c2 0x15c42cd86e10671 0x13a428546e18782 0x9445c28b78970f)) (q (w 0x29fe53f823e96f3 0x3ca49dc4bb1275 0xcda5c4c0050006 0xa941244a819502) (w 0x16525c6c16b1717 0x7ec3ce4b8f8ae2 0x119c4a0479d83fa 0x1b443674b91850e)))))) (q (q (q (q (q (w 0x2e4e1e0859c8d9f 0x143a5cac9d304a1 0x188a5cbc30b09d2 0x28542134b998bde) (w 0x2e6e2f884ad157e 0x2e7610c8b790479 0x18425cac5db1729 0xc2c58b4b9f8be2)) (q (w 0x2e0c1494ba18ae2 0x2942e84b838432 0x2e8e027824a814b 0x14445d2cb050c5d) (w 0x1cea5d3c30b0ae2 0x11ec20d473b8ec2 0x2ea605a8afe8ec3 0x1072589c3ef1625))) (q (q (w 0x12b45644bab804a 0x1c1c2054ac98ef6 0x2eb62f8862a8e0f 0x1eba5d7c5f1157d) (w 0x28fa5d8c873050e 0x2ece31e86390b06 0x2ed645882870f69 0xba41a88a250da9)) (q (w 0x2ede2a08547144b 0x18745dcc5c50a09 0x18ec2de863c9777 0x22c416e88ea8c77) (w 0x86410e80f28c7b 0x21e015808681e7 0x88a025c04b146d 0x14f43024223827e)))) (q (q (q (w 0x162e29c858a8c0b 0x1622194c2cf0651 0xb3c19145898a72 0xc9616783248647) (w 0xbea275c2d309d5 0xb4420242fb859a 0xc0e1668302880b 0xbfa17ec2cd05f9)) (q (w 0xb3418042ff859a 0x5f609e817c8603 0xc9a0bdc13d02f5 0x14dc2b44327859e) (w 0x15ae29b856a8ad3 0x59a2b6c5370ad9 0x4ec0b241678276 0x5a609d816882cb))) (q (q (w 0x2a1a29cc53913e1 0x17542f149f18bae 0x26fe09d89be946f 0x154a543c6531315) (w 0x14bc2a845538a5e 0x153e297854e8aa3 0xbaa0b8c13502e1 0xb1417442eb858a)) (q (w 0xc66163831885d3 0xb9a2bfc5310afd 0x4cc0a942e7858a 0x27de41189f682a7) (w 0x288a53dc25914f5 0x6b458c4a238a6e 0x2cc62e08b309633 0x24b25a1c4631685))))) (q (q (q (q (w 0x12a41c9492d86be 0x7fe0ff8b2a8727 0x2c8a595c52f176d 0x19a40004b238a62) (w 0x198633080008cd3 0x682000c6670001 0x1aac0d046678d52 0x75e35981d68343)) (q (w 0xd42354c6e906a1 0x1bbc1a846ab8dd6 0x1ba637883508d67 0xe621a8c6f306a1) (w 0x1c5c22043998dea 0x16ee3ae85ba8883 0x11021ccc7770731 0x1dac2dd44418ed6))) (q (q (w 0x75e36881d68b77 0x199a368c7630dad 0x1d8c35446678ec6 0x1a4e3b286928d53) (w 0x682330c7650cc1 0x1d9435541a18eca 0x1a563af86948d57 0x1b5234cc75f0d31)) (q (w 0x1d7c36c46d58ebe 0x63a580008daf 0x1a2a359c74b0d65 0x1c84347468b8e42) (w 0x1b6639086da8d1f 0x19a236dc7210e35 0x1c8437446698e42 0x19fe362867e8dd3)))) (q (q (q (w 0x52348c6c50d21 0xd6400a46c5911e 0xb46168801486b3 0x52166c2cd0029) (w 0xb0c00a46eb911a 0xb3e16780148587 0x52169c2d30029 0xd7c00a435586aa)) (q (w 0x1bbe415801486bf 0x52378c8890029 0x21f400a46f390f2 0x1c5e44d80148deb) (w 0x5238dc89f0029 0x220400a47219126 0x1d7642f80148e97 0x523afc8850029))) (q (q (w 0x1e4c00a4763908e 0x563d980148ecb 0xd82009c01306c1 0x241b0476b8ff6) (w 0x3e00783608013 0x1b121b0c8130ed5 0x50427546c59026 0x1bae40886ea89d7)) (q (w 0xb4a161c7f90585 0x1fbc37742d38282 0x1bc640786f08ddf 0x1bd2379c7ff0de5) (w 0x207c38b46f59006 0x1c6e411871a8e2f 0x1d2a390c8170e41 0x1fdc3ae474b900e)))))))) (q (q (q (q (q (q (q (w 0x1d7e405875e8ebb 0x1d923b1c7f30ec5 0x1ea400a47658f12 0x1dae1ab892c802b) (w 0x168a3bbc2c51655 0x177459745a38a36 0x1e4e0a58af28f13 0x1ea6007800905a1)) (q (w 0x1ece1fe892b0b02 0x8aa3fdc53f0a09 0x1ea2403c14b136a 0x14dc2ad87b3097a) (w 0x106c49a83fd07f6 0xbcc16847a988f6 0x11ec20d842107fa 0xa0414187c48f67))) (q (q (w 0x85c10a8a1e9023 0x8cc11681491027 0x29fc01181669057 0x24644034847847e) (w 0x4c44b48079382 0x217e47a8009001e 0x21e607480e50599 0x21f607480e5112d)) (q (w 0x29743978af10455 0x150430787730eda 0x1d5412548818296 0x22260e48620910b) (w 0xdec2e3888d8ad2 0x11ec49a841b0842 0x29fc151823c911f 0x26c2301c5c90c06)))) (q (q (q (w 0xb5420e489393a6 0x8042a08b929137 0xf842918348913f 0x26d61858848925b) (w 0x286c31c81e70569 0x15c442a4af18bf6 0x23b416e88b295e7 0x2cbe15588749657)) (q (w 0x8645c9c15b047d 0xa0c14387ac976f 0x278c0bb82d0977b 0x2236446861c977f) (w 0x2f0625e83d109b5 0x1bba5e1c3fd0599 0x1d8a5e2c0e901ca 0x13ca5e3c0e901ca))) (q (q (w 0x2f2e35d8bc98e52 0x52c440822b0b5e 0x220644085b30a82 0x86c5e6c02d0475) (w 0x1b4c1734b199632 0xfcc1f8829885cf 0x2f3e1de833a8533 0x16d4121814309e9)) (q (w 0x2f46209840b015a 0x2f425e9c1c70ad1 0x2f4a5e8c9731232 0x187c310823b06fe) (w 0x8b25e9c5bd0b86 0x279e4e0897313ce 0x287a339ca630ce5 0x18e250fc16d02de))))) (q (q (q (q (w 0x2c6411e4a638bf6 0x12644f04b198436 0xed41dd835093c3 0x14bc29885948777) (w 0x4d4099818497ab 0x2f66227835097af 0x2f6e37487450aa5 0x102a5eec4cf0819)) (q (w 0x17645314bdf889e 0x2f8e22689da97c3 0x1f9a1bfc37f0ad1 0x15c45c34be58556) (w 0x2fa618e834497cf 0x25fa5f5c31b1239 0x36420d4bed890a 0x2fc62b8850897df))) (q (q (w 0x3c38d4bf389d2 0x26a5fac8fd0012 0x18b2036c07b00da 0x13cc40642ad855a) (w 0x13c25fbc1330272 0xb2c44388990a82 0x17c45aa4bf9858a 0x2ff646088b917f7)) (q (w 0x18aa5ffc5f50c21 0x102a0e8c1d103a6 0x15420e9c2c9058a 0x300629786a90e86) (w 0xf1c601c6a90ded 0x301e3218a1a980b 0x143a604c53309e5 0x13c2605c03d007e)))) (q (q (q (w 0x14c43144c0d89d2 0x17e43164c0f8a6a 0xdbc2784c11854e 0x30562748c0a9827) (w 0x302260bc53f0c39 0x29ac3074c098a5e 0x306e01882cc9833 0x59a60ec4e90eb5)) (q (w 0x3c3784c1f8aba 0x306a610c0090026 0x12542194c1b8276 0x309637d83c69847) (w 0x13c2611c3051845 0x18aa613c52f0a66 0x160450d4c298bf2 0x30b600982ce9857))) (q (q (w 0x1d1637487450a9d 0x4c004800f0e95 0x24f43164c2f9196 0x1a840c44c318d8e) (w 0xc7c07884368d43 0x30444d04c338bba 0x30d64fc84f09823 0x10ca047c08f0131)) (q (w 0xf5c42f4c37860a 0x9bc58c43d7879a 0x10741bc82fe9633 0x140628c398836) (w 0x295453d8166818b 0x27c45bc8b0904b2 0x128424c86e896f3 0x128424c86ec9877)))))) (q (q (q (q (q (w 0x2f7e1f88bde8933 0x2fd647e801317e9 0x309a61ec647146d 0x19044c04c3f9232) (w 0x4fc09d823a9883 0x2f4413b8a6e9887 0x116c2a0872c988b 0x311e48c84f08e5b)) (q (w 0x30b618d831f1859 0x23c4009800f0e41 0x26f418183469893 0x13ae29d84ea937b) (w 0x14ee1a480250685 0x1852625c3030685 0x27d45984c4d84ee 0x2f3411e442f885e))) (q (q (w 0x2f360f3858893eb 0x16525f0cbe11436 0x1d4c2798b870302 0xc7c0788432989f) (w 0x314e2f8862898a3 0x24da62ac5811479 0x179a62bc55b090a 0x178a62cc51f0cae)) (q (w 0x8ea62dc5d30c8e 0x170c30f89f5183e 0x152c27849f58b7a 0xdec17f4c1f85b2) (w 0x317e020831898bb 0x318639989d50815 0x1422631c11f0fcd 0x15fa1c6c38d0712)))) (q (q (q (w 0x50c11f457f8e92 0xb1419988768e93 0x12fc2184c65858e 0x31a61d1832498cf) (w 0x8f2635c0dd0491 0xf2c2714c6d8192 0x15c42f8894698df 0x31ce2dd877898e3)) (q (w 0x2b862b885f115c1 0x40a63ac64f0bcd 0x19244f44c7780ee 0xe04087808898f3) (w 0x25404c81bf004e 0x15042f889ee8113 0x2ec03386ee821f 0x2d4c5e280fd0202))) (q (q (w 0x1c40668102837f 0x2f162ed8a9493df 0x174263dc6510c39 0x175c63a4c7d880a) (w 0x320623d842098ff 0x2232641c5550c39 0x1dfc3174c8589f6 0x32264238102990f)) (q (w 0x1042645c7530b35 0x1db44bd872f0cde 0x2e3431544118c2a 0xc2c2f885710a22) (w 0x1b8618586e08cdf 0x3fa646c0490649 0x1852647c24f008e 0x30d61418541186a))))) (q (q (q (q (w 0x10d2648c4890f55 0x1ac0814c9381da 0x179a64bc0c7192b 0x278c21b4c998c9a) (w 0x1243774c9b81da 0x327e32385ec993b 0xb421e1c3c30b39 0x14642f44ca180ce)) (q (w 0x32961d083249947 0x17542008437086a 0x15cc1848508994f 0x32ae2b8862e9953) (w 0x2f4a656c2ab0946 0x13f40b349f593ea 0x27e430a4caf8062 0x3f402281029963))) (q (q (w 0x197436982e89967 0x15e42fc89a085d3 0x1094317862d0722 0x2442369c91f127a) (w 0xb743834cb5923e 0x2ec06386ee8e0f 0x321e3898c86996f 0x32ee4858cb98ae2)) (q (w 0x32f648589571489 0x191c65fc5130bc9 0x18442d7850e9983 0x1c3438889250e7a) (w 0xc2c22d83ef1216 0x2e060f38b809987 0x27c2662c3f9086d 0x2e8e10c85d71746)))) (q (q (q (w 0x5ea65fc64d197d 0xe4c1cc4cc7809e 0x24f448f8577060e 0xe664b785088727) (w 0x253465f4cc98856 0x25bc287494d8aaa 0x3740b5842b1997 0x164a666c24d0496)) (q (w 0x15c457e8ccf932a 0x334e1fc841899a3 0x28fa66ac5d314c5 0x274c31d86391702) (w 0x336653f8cae99af 0x336e27482dd139d 0x2bda66ec2f10831 0x16b257bc91f13ba))) (q (q (w 0x2c143154cdf87c2 0x338e5a2840e99c3 0x2e9a5d0c3ef1741 0x33125d3c2ab095a) (w 0x13a427940f181e2 0x339e1f084e299cb 0x10fe21e843f0819 0x106a674c2831101)) (q (w 0xa8a675c419005e 0x1bc5064ced8392 0x33c6292832499df 0x306a679c45b03a5) (w 0x306e121823d043a 0x137a67ac12d0f61 0x119c0e94cf78c9e 0x33e64e3822c83a7))))))) (q (q (q (q (q (q (w 0x108267dc0cd0585 0x299267ec0d505e6 0x90a67fc2c5058e 0x1372680c26102ba) (w 0x20c4974d03875e 0x12e41e584dc8107 0xb2416384289a0b 0x160425e863a9a0f)) (q (w 0x4c00482c29a13 0x343617a83449a17 0x28e2687c0b50459 0x592688c2cb058a) (w 0x1e407f4d13838e 0x345e178841c9a2b 0xe5a29dc53b1895 0xef44484c4b84ce))) (q (q (w 0x1464289887718ca 0x1b8c3948d11110e 0xb14164840b0e0a 0x45c00f80fa9a33) (w 0xf4c271401f818e 0x347652e87349a37 0x347e21a83a1086d 0x316a690c5d50869)) (q (w 0x1ad41164d238a3e 0x1d407c4d258eb6 0x33563208cd49a4f 0x34a620d83790839) (w 0x1422695c4c11a41 0x2c142844d2d8ade 0xb1c2b889291a5f 0x34c644c85f10596)))) (q (q (q (w 0xb1c2b88d2f15f9 0x10d2699c5f10596 0x42269ac43100a2 0xc842194d378892) (w 0x17541fc8d348643 0x34ee03281009a73 0x178a69ecba50a11 0x140a69fc5d50ca6)) (q (w 0x10da519ca3305fa 0x246c2c94d41809e 0x33a44224d4389e2 0x8dc2804d459052) (w 0x16862d084e4846f 0x32042e084fb0bc5 0x12b46994c81926a 0x18d45e686389a8f))) (q (q (w 0x8f26a4c5d3179b 0x2bbc21085cf0c32 0x32c4dc4d4b81a2 0x34d26a7c3f91a9b) (w 0x137a6a8c5bd0b8e 0x2db43124d538906 0x112622489ec9aab 0x10824f6c3d509b9)) (q (w 0x35660688d5785e2 0x2f410e84010155 0xff420d4d5b81ce 0x222c0078d0a9abb) (w 0xc8607583209117 0x3ea685c1cb0ad5 0xff468b4d5f81ba 0x33e667c840e9ac3))))) (q (q (q (q (w 0x358e25a84b91115 0x112e25b86010895 0x18726b2c0790691 0xdc41ba84190b8e) (w 0x35a639e8bf29acf 0x166a520c2851481 0x179a6b5c2010782 0x7242b54d6d84ca)) (q (w 0x35c61ff8d349adf 0x22426b9c0bf0585 0x1b946324d758a42 0x268a6bbc5090e7e) (w 0x7f42cd4d7984ce 0x35f614186149af7 0x31926bfc2830455 0x21dc1de890b1242))) (q (q (w 0x1dc46be4d818592 0xb1c2b88d769b07 0x33c6b94d778596 0x361606589ae9ae7) (w 0xf7e1ef807f0135 0x16aa623cc470e19 0x50c2834d87879a 0x362e0bf852a9b13)) (q (w 0x10c26c6c06701f5 0x3444d74d8f864a 0x364e1ff84349b23 0x93a6b1c88b1ac6) (w 0x344c27f4d958442 0x2252689c5cb0a06 0x366642e8d9784be 0x35826cdc3e10695)))) (q (q (q (w 0x19c0804d9d817e 0x17a26d0c0e91b3f 0x21746cc88950bae 0x227424e8d809b47) (w 0x217463f86411106 0x323e0748c8e9b4b 0x31e4441849f1b01 0x22643e98d47113a)) (q (w 0x10741fc887f1b4a 0x369e42e85d70bce 0x21740748b3513c5 0xcd43728aaa9b53) (w 0x15c03187910782 0x21dc16282c70202 0xcd6226885d01d2 0x3c43c8c0490201))) (q (q (w 0xcd2078c0e90bae 0x21fc6d28899051a 0x1ec46d4841901e2 0x34406582c3108a) (w 0x369c05680bf019e 0x3c642e85d70bce 0x227419acc791105 0x24f4371866f19fe)) (q (w 0x217437f870513ba 0x2aae556840e8cdf 0x19be16282c90cde 0x25cc44e8cf30669) (w 0x10a43e9870d1a8e 0x369444c866f01ba 0x175c2f382c9058e 0xc9219ac87710ba)))))) (q (q (q (q (q (w 0x10dc21a83a10f22 0x34f2337c85d01da 0x18cc24a889d0ae2 0x2c741268433054a) (w 0x3b43378b310b9e 0x3c443d833510fe 0x146c2f385191122 0x1fe416385d70a26)) (q (w 0x3c66d1885d0596 0x2252556c0dd01f9 0xa9416040f181e2 0x21746cb80f09a7b) (w 0x12541d784e081e3 0x368e328899a9a8f 0x33ca6d2c6410bcd 0x273644c8bf9139a))) (q (q (w 0x28ac679cd690e21 0xb1c4e68da5113a 0x21742eb88870592 0x1f4c24f842c939b) (w 0xb24163824f01ba 0x113461a4d6990ba 0x173c10c8419108a 0x2774287816b1ad2)) (q (w 0x22645fc872b123e 0xb2c16282c71b4a 0x35a642e85d7110e 0x20a46a58d111089) (w 0x1ce462588991232 0xb1c5f98d811a66 0x227424e85e7110e 0x21ec42e85d71ad2)))) (q (q (q (w 0x34ce44a80f1139a 0x305e278844d182d 0x21742eb86470bcd 0x35a611385ba9a97) (w 0x33326c0c9a510b9 0x17c415285bb0426 0x36043268899121e 0x28ac38687130efe)) (q (w 0xb1c6a5889d093a 0x21742eb82cb0592 0x352e32685e4999b 0x34cc4488ccd1129) (w 0x3f2699c85d1b2e 0x21fc42e80ed1b32 0x1e446b94d819a66 0x17741fc84371b02))) (q (q (w 0x21fc6cc885d01da 0x11743d847919a66 0x20a407f8d19018e 0xc9467882c30682) (w 0x10d421b83a100a6 0x173c11088450bd2 0x1774124824d13e2 0x131a678c85d01da)) (q (w 0xc7c1a28633073a 0x5ec1ff806718a2 0x7841228c4b0f12 0x2262122c5dd0bce) (w 0x14a468c8c9908b6 0x6440804d199052 0x13342f482451a32 0x33c442e80ed0bba))))) (q (q (q (q (w 0x21fc0788d99112a 0x33ec52f4d819a66 0x3b40bb818f194e 0x191c5bc4cfb90ba) (w 0x2de607685dd0a52 0x9146c0884519f6 0x177426685e70bd2 0x225443d8cf110ba)) (q (w 0x34cc43f80f11b32 0x22441de8d76848b 0x33ee43b8d190a42 0x224468889df17e5) (w 0x33ec625851f1052 0x17a44228633113a 0x278c10c84350bce 0x21ec6788245049e))) (q (q (w 0x217407685dd058e 0x225407888871b32 0x9163c88d3310fe 0x21143d880c91739) (w 0x1dbc5aa8283050e 0x22442f88bf90e52 0x179c63c8653113a 0x175c078888701da)) (q (w 0x9144418c7f1132 0x1f4a3c8c85d04be 0x2fe4395893d175e 0x31e4329889d1122) (w 0x22642eb80f10bce 0x97c122888318fe 0x3c63c8887f10ba 0x34445fc8d751051)))) (q (q (q (w 0xcdc43b4245910e 0xb1c0818b5300ae 0x1e41a54791858a 0x34660fd818a99f7) (w 0x1062699c0531ae5 0x3c444a4d7588f6 0x35de068823e81e3 0x3606012802f01fd)) (q (w 0x177402380491935 0x21742ee8d629b4f 0x36a61ab84c69ac7 0x97c588833d1359) (w 0x36b66b980fc9b57 0x11c12482a51a61 0x34c6303810110ba 0x36b26d7cda70201))) (q (q (w 0x34c642e8d971a62 0x9226d6c5d71571 0x32c0238bbd1a7a 0x3f408080d11ae6) (w 0x319437386cf10ba 0x220c41483bd03fa 0x176c2f48c790a36 0xbc443b8d31113a)) (q (w 0x365c44a885d01e2 0x5ac2874c6590ba 0x1092698c2cb058e 0x34f616482c7093e) (w 0x34f4319843510fd 0x227463c88830fa6 0x93c109875b0be2 0x277469889e30492))))))))) (q (q (q (q (q (q (q (q (w 0x179c5fc872b123e 0xb2c16488950bae 0x1d6e632860710ba 0x1d6c12b825b1a89) (w 0x1d6e42e8c65110e 0x297402b8a0b0465 0x21dc39a86df066e 0x17a428f8245100e)) (q (w 0xb1c0a588950bae 0x2244303885d058a 0x9166cc84ed0eb6 0x22542eb85210bd1) (w 0x217412288290fa7 0x9166cc875b1122 0x29fc01887d302cd 0x211410c80d11aee))) (q (q (w 0x2244078885d048a 0x9166cc84ed0eb6 0x26ea3e9c5dd1585 0xa0c1438845131a) (w 0x91413b840710ba 0x144c2f442459b32 0x221c42e88950bae 0x36643ad8891048a)) (q (w 0xe84239888a848b 0x10d421b841b1a52 0x226442e85dd07f2 0x332c515475b848a) (w 0x5ac16582c9058e 0x10dc699875a9117 0x220c445887f07f2 0x175c6d2889d18fe)))) (q (q (q (w 0x225412f82451132 0x353467a475b90ba 0x31fc441875b13c6 0x226442e889504be) (w 0x36640814245848a 0x3a443c8d73004a 0x3c442e87f9048a 0x144c19a8890848b)) (q (w 0x3c46c083011572 0x21742eb824510f6 0x1d6e68380dd066b 0x33fc445cccd1121) (w 0x1ec401787909377 0x226419a81d310f2 0x1b8c4dd888318fe 0x1d6c386871112e6))) (q (q (w 0x21ec078885d0ff2 0x2cc20e9c877048a 0x146c33789e3166a 0x3b46c083011572) (w 0x3c43fc81d310fe 0x74e42e85d7048a 0x179c1a98633098d 0x314428c83ff0606)) (q (w 0x33c416189ad1866 0x91443d88831b56 0x21740768d810bae 0x2754555433581e2) (w 0x358c1778bf90e66 0x31fc54384391122 0xb1416480ed066a 0x91443d80f110ba))))) (q (q (q (q (w 0x192426d433583a6 0x10945f98495113a 0xdc4395891f13ba 0x221c1818bf906f2) (w 0x91407882c9058e 0x360448f8ad08cdf 0x328c5fc866f0e56 0xb1c63f8a871122)) (q (w 0x21742eb80f10592 0x3c619a887f03a6 0x91443d89cd1115 0x3c4441833510fe) (w 0x175c28c8ab881e3 0x21740e980f1048b 0x57405e823e81e3 0xcd603c810083a7))) (q (q (w 0x30aa078c0f11129 0xb1c5f8466f897a 0x365c07842cb8596 0x7140b240f190ba) (w 0x100c08380aa8eb7 0x41e12a823c8157 0x100e12a815d1451 0x192c1a983d118a9)) (q (w 0x2400986f48f23 0x1bd23d8c8bb001e 0x2ae23fcc0bd019a 0x8ea43dc5dd0a26) (w 0x2a5a43fc15d0436 0x60c19b488b8622 0xd4244ccb970616 0x59221ec36f087a)))) (q (q (q (w 0x13fc0e189bb8062 0x18742e289cd8a02 0x28a632685551336 0x142428781d502e1) (w 0x2aae12e8952952f 0x2ae609781270f09 0x2b0e05880b70cd9 0x3a568c45b14dd)) (q (w 0x2f125f8c3cb07aa 0x9ac0d74bc593a6 0x2fe6310861d0392 0x30ae47880091891) (w 0x319a409c8130459 0x29fa619c5d907fe 0x3b42194c49819a 0x25fe23c897e98a3))) (q (q (w 0x7a60f483ab0b11 0xa860d181ab0541 0x315609981371afd 0x1fd2632c1270f91) (w 0x332e07e8c6784be 0x7f43c380750fd9 0x2b466547878402 0x1f245d387fc9997)) (q (w 0x4d40768245100a 0x4d45964ba78fea 0x194c40a86491042 0x20544108ba7101a) (w 0x2022596c6530c92 0x1f245968ba7824e 0x2e9e3278ba6965b 0x2cb63e48b2d103a)))))) (q (q (q (q (q (w 0x33363298c651011 0x40c5968787102a 0x2e9c3e4478798ce 0x2b43c38cca965b) (w 0x1c2e1f7870a8f0f 0x2f5a5d3c44d1625 0x9d40524c6783fa 0x175c59685e6814b)) (q (w 0xc2c2874b2d84b2 0x2022665c139026a 0x319612c8c6518f2 0x1cf43be8baf0f91) (w 0x4e409a85710a16 0x1df452b89f099e3 0x142c402873d01da 0x194c40a857119e2))) (q (q (w 0x175c09c81350bce 0x319441085f104b2 0x1f2252bcb2d103a 0x1cf43be8afd0946) (w 0x4e409a85710a16 0xb7457788008f93 0x16ec27a83ed05aa 0x4e409981371232)) (q (w 0x20145bc89a299e3 0x1ff467887391996 0x1484289851f101a 0x17c412c87c9102a) (w 0x295c4048b2d103a 0x175c2f48c651042 0x15c428547c984b2 0x2cb625d8c5094af)))) (q (q (q (w 0x4e409982dd09e9 0x9540668bb696f3 0x1f263e48818976f 0x31961f684950861) (w 0x268a678c3e70131 0x11ec6c84cf58c9e 0x1ff428f881499ff 0x4d42858ccb0ae2)) (q (w 0x173c11f4d078272 0x332e66587fc9a63 0x1f243fa4d338a3e 0x34f663387ec8f93) (w 0x17925d2cba50a15 0xbf26a2c5210c8e 0x9944d64d6386f6 0x35fe24a8afc9ae7))) (q (q (w 0x365e2e986490bc9 0x36662f485c31aed 0x295e09c813514ad 0x36ae2f8849d0c51) (w 0x31526d8c45b1271 0x36ce3e487f11382 0x20345fb85411029 0x1fc25fbc51b0a42)) (q (w 0x361a6dac7c918aa 0x34cc62d4d878b02 0x319e63388149a67 0x36de3fa825f1031) (w 0x20826dcc37509fd 0x203252bc5d314ae 0x312c28c87ed14f2 0x332c3e487f1026a))))) (q (q (q (q (w 0x1ce434f8a570bd2 0x295e40c8db71b66 0x341c2f485d70fe9 0x295c40a8d331042) (w 0x20646db8db30e72 0x332e10f824a94af 0x34ce2eb825d0bd1 0x20324edc27713b5)) (q (w 0x17aa5bcc7fd16f2 0x97c2f345eb8bae 0x1fd46ddc5d71b6f 0x4dc3c3822e9b7b) (w 0x36fe3e487f10266 0x370635d86a317ad 0x188263fc25f18fd 0x171c20f4dc38906))) (q (q (w 0x37160568ae4883f 0x1d026e3cdad0fe9 0x4dc683822f14ba 0x371c3e487f10266) (w 0x36942f388210f0e 0x175c52b881d04be 0x1e407d47f58fea 0x341e1ce84e494af)) (q (w 0x10323fac7f51031 0x1dcc3084dc7938e 0x2974141845b0be2 0x36fc40e88091042) (w 0x36f432686530c8e 0x143a404c7c90fe2 0x1ca40c384f5065e 0x1ad435d89dd0d46)))) (q (q (q (w 0xcbe09c8133026a 0xa0405689b90f4d 0x3154115822f103a 0x147c40687fd065e) (w 0x4dc6668a370a26 0xfe43e487f10266 0x1fd440288091002 0x1ff613389ac865f)) (q (w 0x201419787ed0a42 0xc141a3432f8fea 0x13d4056889a9013 0x1ce452e89190462) (w 0x15c4140850b0e82 0x146c320880d1042 0x4cc09b81351af2 0x20543e487f10272))) (q (q (w 0xfe46a687a7065e 0x8aa09ac7f5100a 0xa045eb86a30d76 0x1e9c09a87ed03fa) (w 0x1fc409981371a9a 0xfe419788150f92 0x207209ac7f5100a 0x34f209bc1351b6a)) (q (w 0x4dc35d872917ee 0xcbc40a8db30d3e 0x1e9a09ac135103a 0x8cc40e82811a9a) (w 0x1f243f881331b6a 0x37043fa880507f2 0x99c3c387ed03fa 0x175409a8a370bd2))))))) (q (q (q (q (q (q (w 0xcbc40a87f5100a 0x1a8c1978c668267 0x116c33941358d76 0x1ff440241378506) (w 0x4e609a87ed0fea 0x200428d852516f1 0x4d43f681390266 0x36f46df86bb0e52)) (q (w 0x4d625d84de8267 0x355209cc03105f9 0xf9c271432f88fe 0x1e9e1ed84e48f0f) (w 0x106a099c1331031 0xe0c68547c988fa 0x1fc612c8ba28fdb 0x1fe23fac3f91a41))) (q (q (w 0x174c6d247f981a2 0x20063258bc08ffb 0x359a402c3f91a55 0x19344a6480d86e6) (w 0x10f6297843c902b 0x36620e9c26103a5 0x11cc3b5481984ca 0x180e2fd86028ed7)) (q (w 0x329a40ec5dd1935 0xd743c848218016 0x1e4632587a886bb 0x2f823d4c52f17b5) (w 0x12a41c9489b8bb2 0x25362ed8cd68727 0x1316262835b0991 0x74a264c5d31981)))) (q (q (q (w 0xff406241d3843a 0x28a62898a28818b 0xe4a51bc49d1975 0xbc4de43938766) (w 0x2f642054b79868e 0xec402c82991586 0x2dc1998337076e 0x11641a842998266)) (q (w 0x13a451c4ba3889e 0x35c49989b69473 0x35a420749338912 0x2f0648f890a936f) (w 0x5441174bd78dfe 0xb74585840a97b3 0x4cc1744b0b87de 0x2f6e3228a1a85d3))) (q (q (w 0x2f862eb825d0bc9 0x9dc20689c70465 0x271e30e861f089a 0x2e5a5fbc5211a95) (w 0x226427a4c558e02 0x2774371872918cf 0xfbc52286ff0e0a 0x9644d24c9b89d2)) (q (w 0x2bbc66c8d76994f 0x3442f385c10b86 0xde409c4cc184ca 0x155440a84ff0a02) (w 0x103c5618ba28273 0x2f82666c133148a 0x347427a4cd78a42 0x291c57f4cd9845e))))) (q (q (q (q (w 0x342e2d985b90c22 0x13f601884fd05fd 0x13a4690c30b0a11 0x30864728c209a57) (w 0x34f62fd85db0ba1 0x31b26aac03902e1 0x39c38d4c6d84c2 0xc06d4d6781d6)) (q (w 0x1c7c2594d998016 0xc2c21444b38d56 0x369613080fc8e3f 0x3f264ac0cd1929) (w 0x234a6d9c0e7017a 0x1faa6dac4a3093e 0x36d66da87db093a 0x33926deca2716a9))) (q (q (w 0x4ac3d24cb19962 0x4943c1412b8f0a 0x137a090c12b0242 0x190450d41259a0e) (w 0xf2c25e84e08257 0x166c0da87a89a0f 0x8640834dbf8b26 0x13c0298432820f)) (q (w 0x11402484329b83 0x2c06580862e9b93 0x13cc1b685451341 0x18a21b6c13309ea) (w 0x26826e5c5f7094a 0x373609984a50952 0x373e1ee83d30011 0x37462ea864d0bc5)))) (q (q (q (w 0x20aa591c1331645 0x4cc50f482b8266 0x1976099865c943f 0x1982000c1330001) (w 0x4cc33646618266 0x198e09986628cdb 0x1aba334c1330cd1 0x4cc35846af8266)) (q (w 0x1ab609986ac8d63 0x682333c1330ccd 0x4cc60841a18266 0x268609989a09823) (w 0x204a369c1330da5 0x4cc56148138266 0x2b0e22184c28267 0x335a64cc5d51931))) (q (q (w 0x31c44b4dd38c9a 0x110c2634dd58176 0x375e2928d328887 0x302c334869b02e1) (w 0xc3c287469b813a 0x376e07084269bb3 0x377629280790335 0x2f9a6efc13306a1)) (q (w 0x5cc0d74be782d6 0x16f42e485ff049e 0x19ee32e867a9bc3 0x21d26f1c0750201) (w 0x37965f085e50ba6 0x5c6356869902e1 0x2c026f3c5d30255 0xef42cd4de9877a)))))) (q (q (q (q (q (w 0x37b628d8dac9bd7 0x33bc43e8d3b112d 0x24007875e9bdf 0xd426f8c8d90026) (w 0xc1c1994df38cda 0x52c1174df58762 0x37e62a589a09bef 0x37ee57a85b314c1)) (q (w 0x37f60e581c9022d 0x2e1258fcb1f09e1 0x37244b64dff84ae 0x1f4a4b6c0eb1b82) (w 0x198434147d381da 0x68c0d5829e8d07 0x295612a8a549c03 0x380e24d84970dd9))) (q (q (w 0x92444981731475 0x33412b8b7c9477 0x38164e9863e96fb 0x37ca687c2811a1d) (w 0x33c2104e0785ae 0x173c5774e0985e6 0x344659823d1836 0x40405081029c17)) (q (w 0x383e2f889289c1b 0x43a708c2190ba1 0x129c591410f8ae2 0x1742709c62b121e) (w 0x175465142238446 0x34e41fc8d8e9c2b 0x30dc2884d8f8baa 0x385e2a489a0986f)))) (q (q (q (w 0x93270cc5190bd9 0x326a663c24b198e 0x33c0814e1b85ba 0x387e18583329c3b) (w 0x26ee28089bb09fd 0x1f8a027c04f1669 0x3b40804b358556 0x388e09387e29c43)) (q (w 0x2ec1674e2591b2 0x10d2713c0fb018e 0x1441944e2993c6 0xac017892e9c57) (w 0x38be4f387389c5b 0x38c613c827f0d61 0x247c49e89171215 0x25e64bc82c09c67))) (q (q (w 0xd2271ac64f1c49 0x85c50f4e3780ee 0x97c4364e39842a 0x21b42eb85e91c77) (w 0x38fe16e8a389c7b 0x183233dc67b00c1 0x1f8a720c5f308a6 0x269443647e3895a)) (q (w 0x22ec1f78a449c87 0x170c11d48bb88f6 0x10dc64680fa8477 0x391650f8184991b) (w 0x3502635c2a518d5 0x14c1924d4180a6 0x392615382c09c8f 0x2682725c0ad0205))))) (q (q (q (q (w 0x174c31a4e4d8aea 0x393e3298e248c6b 0x1cde4d38737170d 0x2c8a4d3c5d710d9) (w 0x50c1194e5188a2 0x395617f84189ca7 0x1dbc4ee872f189d 0x313e27487670eda)) (q (w 0x395e48585b51a41 0x36ac3bd8a130e76 0x14c5984dab893a 0x10d671484350866) (w 0x2cc61de849d09a9 0x236272cc3ef0815 0x25cc3938b311176 0x113469587390e7e))) (q (q (w 0x268c46548bb8ae2 0x1ff447e88bb1cb7 0x239429b853d0c3a 0x23c429288ab0a36) (w 0x236229bce3d0a42 0xae4494453d98f2 0x1d343be8b550b2a 0x1ce44ee873d124a)) (q (w 0x22ee2f885710a82 0x15c445d8d2b1cb5 0x14dc47c89e911fa 0x148447885251156) (w 0x14de71e851b11ca 0xcca4cbc9971a41 0x124272dc4f114ee 0x397620c841d0196)))) (q (q (q (w 0x20e429b86491c49 0x20e471a85369c4b 0x13c419685928a6f 0x1de43be89190ea6) (w 0x22ec5f98b351c1e 0x15c429b88f90a82 0x23c42748e2511fa 0x149429088e51156)) (q (w 0x14de71e88390a36 0x3f241cc5b91215 0x393c7214b358196 0x130c6a448f191e2) (w 0x15142a189a09c4b 0x390e5238a449c6b 0x14f2727ca1715f9 0x313c571453d9c46))) (q (q (w 0x14dc0fe8571021e 0x17c447888e50a82 0x388c46c8c7511f2 0x43e4d3853d11fa) (w 0x16d429bc73b1a41 0x15c457e8e4f0ef6 0x17c43f188e58616 0x1cc46d386c48fc7)) (q (w 0x21b407688210202 0x1b160878e3d0a32 0x23e436287e31195 0x388c46c88f118ea) (w 0x1464455853d11fa 0x38ec4d38e3d021e 0x14f60a5822a821f 0x1b1670789850581)))))))) (q (q (q (q (q (q (q (w 0x103a026c04d0649 0x85411547e385ba 0x12842bd862890db 0xfd425284249157) (w 0x199c3a143f58616 0x236650f850e9197 0x51e0a381f50315 0x30a20facc030791)) (q (w 0xf8c26e48f1854e 0x23f60fe859c91f3 0x183a4d3c1fd0581 0x2bf2571c5f504fa) (w 0xa9c3574c038be2 0x2cfc4944e238552 0x8cc0a2882a9c77 0x43e08788f49c7b))) (q (q (w 0x142a06ac0d50d6d 0x23d62b88afd0b5e 0x198a4b8c2dd12e1 0xe2c2cd4e5f816e) (w 0x19145314395872a 0xb8c609840a9cc3 0x1acc38c846a9827 0xd3e1a7846a8d67)) (q (w 0x1c664b983ef17b9 0x183a5eec041030d 0x164c4774e638bea 0x399e100859c9ccb) (w 0x2a8a734ca1f14f1 0x8ca735c52f0a6a 0x8ca736c14b0502 0x2a2a737c27f029e)))) (q (q (q (w 0x6045c34e718576 0x155428a85ac8303 0x32412b89d09ce7 0x279612b89e49ceb) (w 0x37ca731c27b1cc5 0x268273bc2df060e 0x18273cc31102da 0x39d443a4061825e)) (q (w 0x2e346554e7b8f8e 0x8644f24b8d91ea 0xe241c885929cfb 0x7be0f786ac8723) (w 0x39fe0a2827f0465 0x62a156c5f90559 0x6e42a845f9836a 0x15460a587930466))) (q (q (w 0x1bb2740c5db04a5 0x7ba741c46308a6 0x120c3da41ef83ee 0x9e472241f7914a) (w 0x120c3d74e4584fe 0x61a743c8671d0b 0x1ab40f781cf0cf6 0x21b20e7c0f10cc6)) (q (w 0xd341a741ef84fa 0x287c0e78184869b 0xdac17441cf81e2 0x18321a7c40d081e) (w 0x394c5dd46ad8b66 0x15546d1865104ee 0x235c24187be90db 0xb5c1868e769b47))))) (q (q (q (q (w 0x2fd62fe8bf49ca7 0x264a744cdb511c1 0xec5ee4e8b8906 0xf401b818697bb) (w 0x1e8a5eecbdd0852 0xa43ad4e8d80ba 0x4f4125475b8a0a 0xa241194e8f827e)) (q (w 0x8540e74289828a 0x12ac07184289d23 0x41a88685071e 0x2dc07883ef0266) (w 0x16419b40018162 0x3a438b4685861a 0x3a562e284fe9d27 0x6ba74bc56302c9))) (q (q (w 0x43c2d141af821e 0x28d60878a348b47 0x2882536c10f14d9 0x43c51e4a21821e) (w 0x26fe08789be947b 0xa4a4e9c10f13a5 0x43c5c14293821e 0x2e560878b949707)) (q (w 0x22449c10f1125 0x43c0074009821e 0x4e0878012801f 0x2532616c10f1859) (w 0x43c5fc494d821e 0x2f160878bc497f3 0x373a5f8c10f17e1 0x43c7024dcf821e)))) (q (q (q (w 0x28ee0878a3a9c0b 0x1a0a087c10f1bc1 0x1d8a04ec0f1013a 0x2e047024de18012) (w 0x24009875c9d33 0x3a762b88d7a9d37 0x39d474fc11f0f75 0x191426f4ea18fba)) (q (w 0x3a9600987169d47 0x366a4abc9570e3d 0x3782753c0790a46 0x3aa60098de1801e) (w 0x3aae09f813b047d 0x1bba756c7530b29 0x41a757c0090026 0x302c54b4b839706))) (q (q (w 0x3ac603d8032952f 0x1e52759c5b30455 0x3c7524eb580ea 0x9fc3574ea58012) (w 0xa1c3d54eb784f2 0x3ace75986109d73 0x10a2496c0791259 0x4b43d7430d861a)) (q (w 0x3af656687d69d77 0x1f3275fc4e909e9 0x1f7a760c7ab023e 0x3a62761c7bd023e) (w 0x10a274cc5fb0bb6 0x19146a948099012 0x3b1e03a81029d8b 0x3aac53f8e990525)))))) (q (q (q (q (q (w 0x13da74cc219020e 0x47c3d54ec98a82 0x274c53689a89d97 0x5dc4f249a98566) (w 0x3b36091878c93cb 0x26ca547ca8f109d 0x31c3af49b381d2 0x3841864ecf8176)) (q (w 0x1e2c47c882c861b 0x3b4e0ae8a549da3 0x33bc03c89f70201 0x108c6da4ed59166) (w 0x28be517840e9daf 0x49c76cc0b70139 0x2a541d384c29db7 0x274c51d4edd94c6))) (q (q (w 0x3b7e05d80fc9477 0x209c3d58e751049 0x4c00780149dc3 0x4bc3ca4ee38012) (w 0x3b9e2f984409dcb 0x21ca4f2c21913c9 0x741a74e939d26 0x19146fe8936869f)) (q (w 0x48c3d04ee98906 0x3abe0078eae9dd7 0x166a74dc00f1d35 0x1940ca4eed8aea) (w 0xb7c703417582ea 0x3bbe25687cc9c0f 0x24a2778c4ad0fb9 0x652779cd210b5e)))) (q (q (q (w 0x304a77ac29303b6 0x304e48c897309d2 0xc4457e85f70d65 0x18ac2c882c09def) (w 0xa0c3078a431c46 0x74416045918be2 0x3be62bc859483a3 0x2c405b86631d05)) (q (w 0x109277dc40f0816 0x3a52594c30b1652 0x3a5664185170aaa 0x18bc2d982bb0459) (w 0x34ec3ae4efd8c52 0x3ba67748a3a9a77 0x63c442c2191109 0x1fcc52f881a9dff))) (q (q (w 0x1c2c3eb47f38276 0xe5c0a187df01ba 0x175c52f8403173a 0x3c0631387e70f9e) (w 0x2162781c0ad095a 0x41a782c85718fe 0x26a4125817314da 0x41e10c89070bb6)) (q (w 0xacc476870b1165 0x5cc5c2824b01ba 0x8f41cb814314da 0x100c08385d714be) (w 0x33bc5e349a98432 0x311e623871e9e0f 0x2144526854109d2 0x365c66b851b10aa))))) (q (q (q (q (w 0x254c42483ef01ba 0x365a784c8570c92 0x3c2407e4f0b8a36 0x26a63f989a910b6) (w 0x29fc48486491299 0x3c2610c89d1020e 0x17ec24182b317f1 0x216c42c8cd50c8a)) (q (w 0x1fcc4d48f0910ae 0x92c1598e889353 0x175c11e8a6d02e6 0x1622744c219020e) (w 0x174431f840506b6 0x26a47448a8e9e13 0x26a624a87f30846 0x92c0ca81bd13a5))) (q (q (w 0x2e4c43e4e898bb6 0x29bc39c4b938432 0x22bc0b58b9705ba 0xa1c5c98d15049e) (w 0x176c74c890508ce 0x86448387c311d2 0x1c6a5c9c0ad0806 0x13ac6cb85d10152)) (q (w 0x27c43f8818f04de 0x100c3aa88850546 0x86453f823d0bae 0x31fc0c7ca5f02b6) (w 0x1f9a137c0ad1726 0x2e4e46e8885893e 0x3a6605689f71739 0x2e04275865f1e11)))) (q (q (q (w 0x274c4a68e050c8e 0x56c74c8603172a 0x2e4c2eb8a5f14fe 0x101c10c840304de) (w 0x9be24a80ad0846 0x216c5478c7910ad 0x1fcc78189a904de 0x2edc43e426f815a)) (q (w 0x25360568da50cbf 0x16bc27a8c4b0c79 0xa94487862d11d6 0x274453681730496) (w 0x8f42eb84030fe6 0x2b452f81430432 0xfbc5cd8f009353 0x189c5ce89d181ba))) (q (q (w 0x31fc38b4a8f8bae 0x2a3c5c0c0e901ca 0x189c5ce8a5f02b6 0x52547c0ad0bae) (w 0x2ede3af8b93825a 0x26a454780e901ca 0x1c3438989190efe 0x2e740ad80dd1222)) (q (w 0x2b44a685d714be 0x10924a6c62704de 0x274407e49a9936a 0x33cc21249d1815a) (w 0x2f8428d89b510a2 0xe5c6e9864f10aa 0x9bc1f789d110b2 0x9be4a688570bae))))))) (q (q (q (q (q (q (w 0x9bc4e8cad7109d 0x4b4427426f929a 0x92c15989f6929b 0x56c5368173170a) (w 0x41c2eb8a5f047a 0x21f45ca4a8f8432 0x193c5c14cf3920e 0x33cc2eb818f1d32)) (q (w 0x2b453f823f02b6 0x4b446e418f8432 0x2a41684b838f86 0x274c3f884eb0ba2) (w 0x56c74c8603172a 0x2e0c2eb8a5f14fe 0x8642018a8f031e 0x3c1c07e40a9815a))) (q (q (w 0x1fcc13780a9015a 0x150442a418f815a 0x17b4424852115d2 0x2ef4233885112a6) (w 0x215c7828f0b0c92 0x63c3d6894d0f5a 0xfbc13780a910b6 0x2b52054c0ad0fe6)) (q (w 0x297c2eb8c7f1dfe 0x9be32f80fc831f 0x1aca3f8c4ad0fcd 0x2464672494d86d6) (w 0x3241374a8f8286 0x22bc3a48cda84df 0x100c47482191a2a 0x3bd2201c3ef0cbe)))) (q (q (q (w 0xcd445747498472 0x23a40a18cdb19e7 0x24143a48ed314aa 0x26cc0bb87e71722) (w 0x33405e889700ca 0x197e40d83ef0cbe 0x1d262f882871629 0x9bc3e1865f0805)) (q (w 0x324083426f8152 0x1f0a083c26f1036 0x41e083826f98c6 0x3a4c3e58b9b0e35) (w 0x37407280e90566 0x56c0b98b850496 0x31b43f98a5f14da 0x175c10c80c91cea))) (q (q (w 0x2eda201c10707de 0x56c07280e9031e 0x2d6c55f418f94be 0x41c201818e8cbf) (w 0x37c43278ea4831f 0xd642f3812d0e92 0x33400a835f06aa 0x2842eb83ef01d2)) (q (w 0x100c08380a9031e 0xade15b8e8e831f 0x175c0c781a9035a 0x3a920c7c627020e) (w 0x4b43a48df118fe 0x541af835506b2 0x29561f780cd017a 0x2e7258ac65319ad))))) (q (q (q (q (w 0x93c09e817714aa 0x8640548627031e 0x63e20181070bae 0x180c16982d10ba1) (w 0x8644fb80e501d2 0x1fcc2eb8a5f02b6 0x3d4744871a8c07 0x8e40508219019a)) (q (w 0x1c6c0aa89d281eb 0x92c07a8a7b150a 0x3d605085d70432 0x312c2338b390de5) (w 0x3343f9c0150e2e 0x28406e85d70526 0x2a430180f502e6 0x3d60838403031e))) (q (q (w 0xb4c1688d3d0fe5 0x86407a8a7b0e36 0x180c05080dd0bae 0x2a40838403031e) (w 0x310c3fe82a281eb 0x3d40d281ad1046 0x63c201810701d2 0x8f4149875481eb)) (q (w 0x1bfc2f78c1c834b 0x14142e88c211a16 0xb3438b846715fe 0xb4c1af835506b2) (w 0x4f41f78bbf002a 0x2f4066824f02ee 0x9ac14981af0392 0x4f40d282770472)))) (q (q (q (w 0x27c42eb8b85049e 0x29438d42398432 0x5542758a3b035e 0x8e453d8a851da6) (w 0x93c09e8177034a 0x63c07a89f1170a 0x2a408385d70806 0x49c42740a58432)) (q (w 0x41e0528f0681eb 0x23d209ec64112c5 0x1c44389873d0efe 0x6963278dc2831f) (w 0x1dec5098c4b1351 0xfbc3e78baf095a 0x8e605288570bae 0xfbc51b8c4b1091))) (q (q (w 0x100e63f884e8547 0x175c6e988550546 0x2b245d742a3854a 0xa8c11c88588c07) (w 0x41c12480a510ae 0x215c63c80f4820f 0x41c07ac7cf10b6 0x315458d4107814a)) (q (w 0x146c2f4423990a2 0x2a442482390547 0x2940b588570bae 0x29442b85d71896) (w 0x139c5244107820e 0x2fca11cc50f0b5e 0x214458d87f38e02 0x2154424851b136a)))))) (q (q (q (q (q (w 0x193c58a839717c2 0x4b43a4884f10b2 0x215c07a85d707de 0x2a405281070f5a) (w 0x97412a8856814b 0x2d52052c0a50153 0x390c5cf40f5928a 0x9561438467020f)) (q (w 0x217a3a4c47110bd 0x1e7a411c3d307ba 0x311a4d4c89f00ea 0x120442f49f18b5e) (w 0x21c251bc4bd096e 0x49c3f34a49814a 0x1f0a564c8dd14ab 0xf9c2724b1b825a))) (q (q (w 0x2d6e08f87c29673 0x255e1f789571489 0x320a56dc29b15b5 0x15c459f4b858ca2) (w 0x155428b8500967f 0x2efe28e8348976f 0x6ba60ec563035d 0xa4c43f8b671512)) (q (w 0x21fe0cb819b03b2 0x3ca544ce430c21 0x32407e823f1966 0x2d9e12a87ae81e7) (w 0x21d41f7842301e6 0x3743854c4398f2 0x2d9c0a180c901fa 0x21d443988611886)))) (q (q (q (w 0x17b25b3cc7907de 0x311e2908c438ca6 0x318e3e2811f0fd1 0x2d9e52480a516cd) (w 0x17cc2fa854d1bf1 0x29b45448ae9039a 0x31b6064824304ee 0x379212ac3ef04a9)) (q (w 0x2b0269ec5210c8e 0x21bc3878a6b94d6 0x50c75f470f89da 0x37d43fb885d18da) (w 0x1c143948c450dbe 0x29422d83ef148a 0x95469e8874988b 0x1dc43878c450f5e))) (q (q (w 0x291438289d50e52 0x2184527886708b6 0x292405283ef10e6 0x229212acb6709da) (w 0x4b4452470f956a 0x19438b4b678f6a 0x5740794c4580de 0x1f7a079c42310d2)) (q (w 0x127c3ef4c6d824e 0x369663688d49a7b 0x3ce12a80a501e5 0x8fc280821b19d9) (w 0x57428d8d0116d2 0x5ac185823899db 0x1bfc03289dd032e 0x2b40668aff0eba))))) (q (q (q (q (w 0x5740e9846719da 0x218443487af0a36 0x4b446a423987de 0x294079823895ff) (w 0x90a079c2551492 0x168a11cc0c914da 0x146c56a85ed0b7e 0x3cc47581d3188a)) (q (w 0xd2a079ca4904aa 0x14c0be42558606 0x65c11f81d916f2 0x170c03c85251bba) (w 0xe6c12a43039896 0x40212ac9bd06a6 0x26f412a832900a2 0x168c181c30302b6))) (q (q (w 0x312c03c85bf0bda 0x108c20380f30a4a 0x219a079ca49014a 0x1ed22d1c7af025a) (w 0x2b6c2d14ced825a 0x8fc2e18c750b47 0xc2c3f9840e9a03 0xfbc4308a4f10de)) (q (w 0xdd426584da8fe7 0x223430e835306ae 0x13c42c783329b87 0x2cac274830b1a56) (w 0x1ca43f988b31206 0x1bfc38289dd0dc6 0x16f46e1844d081a 0x193c63c8c4718ea)))) (q (q (q (w 0x17b26eec3ef0846 0x168a6f2c5210c9a 0x168e68080ad1bba 0x8fc2e18c7515fd) (w 0x1e6a680cadb0f7a 0xa4c0ba82030252 0x193c6238c7517a6 0x2bfc56d87bd101e)) (q (w 0x3343788adb0f7a 0x5d62d18d01017a 0xc2c27a8a7714e1 0x219c43783bd09d2) (w 0x2fdc63a8861149e 0x29de63084f48b47 0x3cc0ba81430b45 0x2cc22d1c0a51492))) (q (q (w 0x2b6e522897592ea 0x1cac4ee869b172d 0x336c38584f50166 0x21741f787af09d2) (w 0x64c08140b385ba 0x2940bf80b295ff 0xa4c0e6829b0286 0x2ce09d80f3131e)) (q (w 0x1ed409dc11f0fad 0x168c4c7829b0166 0x29452480f302ea 0x2d9c1f78cda8167) (w 0x2cc05680c91bba 0x292407981750286 0x259451540b3814a 0x2cc43441759662)))))))))) (q (q (q (q (q (q (w 0x276443f40b3814a 0xb4c51945a382ba 0x74c2d1806f00ca 0x101c059851b02ba) (w 0xc0a059c0f31492 0x2cc29280790b46 0x294211840701e6 0x148458340b39492)) (q (w 0xef42a08e5a81e7 0xccc2b7870283a7 0x24a2181c30b1a56 0x15aa2d1c71f142a) (w 0x170c0e4837b01e6 0x8fc12185030a02 0x3ce0ae851b16d2 0x140c280802f1ac5))) (q (q (w 0x1c0e2df85c3047e 0x275a43fcc731851 0x35ba4b2c5d30c82 0x140c4ecc50105de) (w 0xe5c54385bf0476 0x385a50ac15d0a4a 0x193c4a94a338a8e 0x5f60ec817c9493)) (q (w 0x210a0ecc1970336 0x2ce05980a5814a 0x2c1e23884810025 0x2b62598cb450815) (w 0x102c59889d50b5e 0x1c042054ad98a82 0x21445268bf3089a 0x216c28d88551b86)))) (q (q (q (w 0x31e42f68de50b7a 0x26d41f7842318ea 0x102a380ca490c9e 0x38343b14b45982e) (w 0x5fc4b44b6796a6 0x1832059c0b316d3 0x2cc44ea85af0ee2 0x2f4e2a582e30816)) (q (w 0x2fde1f78b9b0fcd 0x305e2e986490bc5 0x1c4c39e877f0c61 0x12a42bd84250e22) (w 0x1c0c4eb46318622 0x2cc2381c51b02ba 0xb7427483030a7e 0x1c1437186ff13ba))) (q (q (w 0x1d224ebc3ef148a 0x12f442f47498902 0x98c3814c61896e 0x2cc616e8b308e07) (w 0x31ce2388b071bc1 0x3406237847f1d51 0x1c2c3868973136d 0x13a416e83ef0e3e)) (q (w 0x103c11384f48e17 0x89e4b989190b76 0xd440a1813319b5 0xe340b58195136f) (w 0xccc5cb8c0b00ae 0x89c36f8739066e 0x13a423184530e16 0x22bc16e830b1512))))) (q (q (q (q (w 0x2cc1f785230b4a 0x26dc0cb45a5912a 0x302c02b838d02d6 0x1ce419b8333172e) (w 0x1c2c18582270dbe 0xb7405983ef09d2 0x2a242318453136f 0x169444a83ef115e)) (q (w 0xa0c32589070be2 0x37419a45a58166 0x16944838bf71ac7 0x7422d2c64b11d2) (w 0x270c2d241d18552 0xb744f8870a8b4b 0x21c24f8c54107de 0x1e4677810110fa))) (q (q (w 0x27546c14bf7915e 0x2fda6b7cba908ce 0x15046b787c313e2 0x349a6c1c3ef0166) (w 0x227c207879f015a 0x25ec1f78bf705ba 0x3743b787530eda 0x1d3c4d480f89a4f)) (q (w 0x13c46718919015a 0x15041f78bf705ba 0x3746938aa30b5e 0xfbc6b787c31b06) (w 0x270c47f85410166 0x169648288e90b4a 0x3f44d4c0dd1735 0x349e1f780ad0fca)))) (q (q (q (w 0x25cc19a8a59081d 0x2afc5cd877901ba 0x240c1f78d270fca 0x349e76a87c694b3) (w 0x3f406e89f11d79 0x27c44594d838166 0x2afc07e8acf01ba 0x2d543b3893d1b06)) (q (w 0x3be26c1c0b30506 0xc4c2124ddd83e6 0x37744098dcd1342 0xb74693822d042a) (w 0x103c737845302a2 0x2b43398b430d7e 0x247c4bd87531b06 0x1d9c3b6876f14ba))) (q (q (w 0x15045aa8d6f0ee6 0x2cc14183ef14b2 0x2b4671415181e2 0x3b544fb82dd01fa) (w 0x15046b787c719de 0x5442d785f11206 0x19240a8c0b307de 0x3f2189c2670ca6)) (q (w 0x2d43e28cef1702 0x2d5c32f4a59815a 0x197e48484230fd2 0x12b45bc83051c9d) (w 0x1fa429280791a2a 0x38bc6954b439162 0x3742b88b4305ba 0x101c4398a590cbe)))))) (q (q (q (q (w 0x109232fc90907de 0x1e45ab8347060a 0x103c16a863d0a4a 0x1ad435e891f13aa) (w 0xfbc2118a59045a 0x2cc32f85b310e6 0x3f405d8c448c7b 0x2e04439465f8202)) (q (w 0x18f44088cef0cbe 0xe6c194463d8166 0x240232fc3470696 0x192418986530c7a) (w 0xc2c5f943138b4a 0x12a41888cc88c7b 0x1694133831294b3 0x32cc07286f08627))) (q (q (w 0x2d43de8cef01fa 0x39dc4534b43815a 0x284c19a840f084a 0x374231845312e6) (w 0x37c07087790ef6 0x2afc5cd8941095a 0xfbc2f888870fbe 0x19245bcc8ed1686)) (q (w 0x99c43480b30506 0xc4e2d2831311d6 0x163c77d8039162d 0x102419983370766) (w 0xc2c1418aa30c22 0x1b8c386892512e6 0x16961f7871f0e22 0x1f0a622c1230f3d)))) (w 0x1c344b98ba91bde 0xfbc06e80e50e3e 0xd158166 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56826646990458952148982588201672810502),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,990895282651840645),(37,13825794191),(38,113263121064079),(39,12349399175),(48,9740317759665520820228),(54,7674750854955835465861),(65,66498963782544987180384389),(67,108313439240333),(68,8154397711225463095432),(71,7674777876554807648392),(78,135120634614169604),(82,810740847498403892),(84,101717107875892),(85,8080475631340185878675),(89,761166616981053492),(96,846777897163399315),(98,1026937826452086931),(105,6936804533563372576901),(106,1031445275242373253),(120,67),(121,623997043881724866057634914452),(122,13614260143428863828028),(131,314474552637006227775882338364),(135,626473526762809309505936179350),(144,10470162529),(146,140752589652175),(149,9408979025203304448222),(153,15089819494550180372486),(154,1153061707440685271),(155,563003285439946772),(156,5132066196709777689115737057722552),(157,13422362653),(158,1148557009912299708),(163,1333121018059104264),(168,42208039780429223910878747071232008277),(169,10773348923201055662084),(178,810742502202318980),(179,1026915284316102788),(180,1026919682631049348),(184,32038674249289998237229062),(186,314470925711973432398193434694),(189,95668787273862),(190,100067437764742),(192,13208364208263675584549),(199,1544804498760515622),(208,1769972931565568044),(210,9335178538108174434461),(215,102266259734690),(223,7416419880579265437736),(224,8449626707038779580580),(231,49183585957740771079483117211096236036),(232,14094753694022032130095),(233,309519165702432890982991708228),(235,130870278536229392593764366),(236,70124486759215669168898182),(244,16108085391),(247,1387177408666705956),(250,2271892347914856037619194541916176),(251,9335047906772287815708),(255,4169450589554852831249),(273,619044376919470616649068347538),(275,1032478868728189097843257540661),(283,71335183677961894706487477),(284,6789217066326187851933),(285,1112492474403037348),(290,136904567234743),(292,855785096552431766),(296,9076653869361651949718),(298,70126110207823037634510980),(310,1135011022027194523),(311,2031772),(324,11363433064927097757716),(329,1139514621721690274),(332,3791573151829844753678697739414803464728158229),(336,138551150149807),(337,1121531562514907305),(342,1720444882952609823),(343,7748667831708851914846762539794462),(347,76775866181383915736252579),(353,80273342496835),(357,196821105123395),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(371,14315051745353585434628),(372,247610980104290664207699984388),(373,11953940565911115702276),(374,990909029768831124),(381,1026937276964864197),(382,954875284611965060),(383,1026932878649892996),(384,1026937276696404100),(385,59489606075623129662998996237729472580),(390,12617964804669790478343),(393,636377350932049883379717038165),(396,12027664488512367419398),(400,122060220784775),(401,117661570236615),(402,113263121064070),(403,117661167575174),(404,117661570228358),(407,1153060607928934588),(410,110513268007062),(422,12839492374438441771036),(423,462800636086631481998646253099472864296966),(424,15053020595190753755202),(426,923326993851793540),(428,932334193106534532),(430,77078319244940828349309135),(431,986377388634980484),(432,119860593524899),(438,484580867991042345405566264820243863289892),(447,1080994217999442092),(454,196819158704207),(456,1657386792527716423),(457,15237582624165011775561),(458,1657386791655301168),(459,1121531560635859113),(460,188573626941510),(477,123314603042287727034376258),(481,13577312604388260708369),(491,1117025213370474697),(495,8892253978219175354504),(506,1540300897656692809),(513,9335173998221642694708),(514,981902380739747986),(520,309517654545131344501353709588),(527,1130524467044843668),(535,64987548226602916770021510),(537,122060220711062),(538,609133602644324421812698235030),(540,1013428127551529110),(542,15053034108739421585474),(543,1531276106215890964),(544,126035018123768025208995866),(545,1144037465621504206),(548,140752589643931),(549,9408852908469007302810),(588,119688342092277903713206338),(601,2555846082366163931527589801771038),(610,139653010940118),(612,1148554810352246968),(629,1868003),(638,1049450876786745509),(667,1896075922839887945),(668,139654017376430),(669,70126110207823587592184006),(670,11363649245956354228265),(679,13429734148748914294828),(680,60487095108641117244522027164792856596),(681,13429788191944442740780),(692,1080994217999302828),(693,1135039063399170220),(694,1135037413527748780),(703,14462814868921438027822),(708,131957436039342),(709,139654017433774),(712,8195039380925048233427537897537589),(720,9445818463557252817116),(721,314473646385340854925022183446),(722,170161456479579706496989197207646802984981),(733,1878068121400131634),(757,140754200363191),(764,10920963408737201324040),(769,4686035992509906731039),(770,1144052860663316666),(777,309521885785527021148983107625),(792,572004986935435326),(794,9445881521099935432926),(797,1153061708313116862),(798,13208440776057900687433),(814,1751936540138848260),(815,8560253131035562279046),(816,1769950938648330244),(817,1787965337157812228),(818,1896066026362781716),(819,1751958533056086060),(820,1823994134176776196),(821,3318039),(822,1842008532686258180),(823,77380661434359820882550991),(824,15385147558008749203476),(825,4612100396326377136148),(826,11400650838089163833364),(827,1445717610041311280),(828,4686035998007800537158),(829,21763099804354644795244548),(831,3350793),(833,2435105338364073656324),(834,12101455965657785245703),(835,1134989028035821620),(836,3219739),(837,3318043),(839,3318049),(840,3350817),(841,3219749),(842,3252517),(844,3252519),(845,7261345294303971250568585965379588),(848,1445681871416770568),(849,3481897),(850,34155733401264832295256072),(851,3547433),(852,14352044320389790793794),(853,14499618272979467206722),(854,1711436585126035507),(855,1819512527466643500),(856,1842030525603495980),(857,2515281263158786803703400460992540),(859,1031445275242299525),(860,38386973855493776128655380),(863,14056905428455328612372),(866,4686036006802215632944),(871,3547457),(872,3187015),(873,4605276765716465124106420426129301742576713772),(874,3252549),(875,3252551),(876,3318087),(877,3318109),(880,38387564128778437632598024),(881,3481929),(882,3514697),(884,14942340130748496445506),(885,80273342496875),(886,14610298737421724516418),(887,756685010740740136),(888,1026900988382969956),(889,900800198816596040),(890,954843394345042004),(896,5132066191872303302518418029846580),(897,77380439965325850861543593),(899,32644723786275777512284196),(901,36875964132408980882759702),(903,15034024008),(905,3514711),(907,1134987379439861884),(908,15385021458870262472724),(909,1143994578694602878),(911,1540278906820042774),(912,1080944183911415920),(915,3514721),(916,3481957),(918,126035128889805808591347780),(919,3449189),(920,12349259909),(923,4058738588918745473062),(925,3449191),(926,3481959),(930,2271899778577775274351287710793772),(932,1117016417478754461),(933,963850593599782998),(937,3481969),(938,76169374120719644240347284),(941,71335072983970160288530573),(942,100065357119620),(943,1008886589873487968),(944,1139534415078768788),(945,810728206269186100),(946,657604719426961424),(948,12080021533),(949,9445872508950864896200),(954,3137893),(955,309519165997544756919897989124),(963,1153054010859307153),(964,7933045808784207134888),(968,77078356138425126470566036),(969,107605761626495690282967060),(974,131951059410985),(979,1153054010859290829),(980,307042076661112988414421516332),(984,981901280825409620),(985,76472860084835697019748486),(996,1013427028240867476),(997,80273342496798),(1001,122060220833975),(1002,118207634505758),(1009,12544240880419607224340),(1014,138554573168781),(1016,136347965448279),(1017,4868342865987321202739667173810196),(1018,1121518367436087446),(1020,99515802632276),(1021,1031448572636463213),(1022,140204713124024),(1024,1148550411231920335),(1026,9408960992110882447510),(1027,15385039458423552778281),(1028,846821111985211654453968125974),(1030,1153060607123661005),(1032,138548934582325),(1033,51177427936563469212387987540404125700),(1034,9335174030110769250488),(1036,1121523864859746468),(1038,968382783885336742),(1040,1121514518138241171),(1041,1117016417277452433),(1045,51177427936563469212387987541813526534),(1052,1540282755446284339),(1059,68915560935102388437680265),(1071,136354073264332),(1078,6247608628430823146992894694826004),(1084,887309742778802308),(1085,1121528813736091831),(1086,136351724003460),(1087,314473646274709930077927727154),(1088,4612194980714644938793),(1090,136345952182359),(1092,9445872513899875238061),(1093,12618144956902162473039),(1094,77380587633869427754893516),(1095,77380587588826834210037908),(1097,77075810226508334890238102),(1099,136349240836228),(1100,886464203772174832613747662885),(1101,77380661434356521072517326),(1103,13577366650332836864017),(1109,1720444884831969359),(1117,1616862093603905637),(1125,1643872141999194156),(1132,59485102989450378726519544947023167492),(1138,4686022496005481226313),(1144,210015244632123),(1146,14094924830807268507686),(1148,1013431976714641553),(1150,1657386792527724585),(1157,1540282755446358089),(1158,1540284404713799759),(1159,1720444885033271358),(1160,1540282755446382614),(1161,779213455781740692),(1162,114860497212369227316109380),(1163,1720444882952806462),(1164,3416421),(1165,3023205),(1166,1148536116574019782),(1167,3383639),(1168,2810185),(1169,3468379739161714933768),(1170,3416445),(1171,1589839396126556220),(1172,1720444884832100414),(1173,1153061708313116883),(1174,1085491218744918185),(1175,8117549263472565567628),(1176,1540282755446104086),(1177,1153060607123431581),(1178,9445872506202152935572),(1179,1153061709319864540),(1180,1531274456680013844),(1181,1148541614467727510),(1182,3383679),(1183,3137917),(1184,4686035995259021262879),(1185,959382182840926341),(1186,3121521),(1187,37783433377478385121067088),(1188,1148557009912430812),(1189,8707854093673433104436),(1190,2515281263158786803703399991230492),(1191,196819964174406),(1192,120960574963893),(1193,1153058407294894249),(1194,140754200109225),(1195,3726656681889508171798),(1196,3121473),(1197,9445854463210032070728),(1198,9445881522748665929948),(1199,12950091770787864870978),(1200,9445818456959444811977),(1201,1153061709319733436),(1202,9408979025202364457129),(1203,1544781406935744532),(1204,12415565864),(1205,37783433282875301464260644),(1206,999917328266281095),(1207,2941271),(1208,13134536690778379984932),(1209,3416405),(1210,103065612104101949751353417),(1211,8707894651363880632489),(1212,169878707732528),(1213,3449173),(1214,7933005284632488460420),(1215,1013427028241260745),(1216,1153061709319864508),(1217,1153058407294869673),(1218,3137857),(1219,1148557008301686972),(1220,37783433377478384651042854),(1221,1153058409979388088),(1222,81919253839900),(1223,1112492474403037332),(1224,828761847775805576),(1225,1153054010859290825),(1226,3137905),(1227,1661888742216622153),(1228,100065558036532),(1229,9445872508951536042172),(1230,1143996227424780340),(1231,1607847196626649136),(1232,262470492037476332793191841836),(1233,140754200223928),(1234,140754199969975),(1235,1441214007326769193),(1236,5571488736138276519967),(1237,1153060609606778941),(1238,136904768676024),(1239,120960709206164),(1240,9408695262688423854230),(1241,855785096552456327),(1242,900818887359651892),(1243,2587136918934022222529062708474606264097775682),(1244,1139527817807241364),(1245,71335183677961894102401192),(1246,70126110207819738898301060),(1247,105015844151461),(1248,3416373),(1249,1515689),(1250,9445872508950931939516),(1251,5192923331761277002917761473871892),(1252,1535756613347213332),(1253,25692699239112873404039188),(1254,71335183677961894706446504),(1255,30528992889958886600376340),(1256,15033860148),(1257,1148522920622260386),(1258,3514709),(1259,633898146454490646503098064969),(1260,5111761501465225093724939937620132),(1261,1153060607592603709),(1262,3383655),(1263,2941285),(1264,1720444883154198590),(1265,950360688727212182),(1266,9408663735840825065607),(1267,15384967400829514850324),(1268,140754603155640),(1269,140752589553757),(1270,1013431976714674377),(1271,110513268105349),(1272,309519165702383344790020726806),(1273,9224371956933029240979),(1274,633901773785923822537653264552),(1275,139648111247486),(1276,3121509),(1277,37783433282875301464145940),(1278,959379434061930644),(1279,14362574934),(1280,110510986133649),(1281,14362091606),(1282,16711622708),(1283,136903426252884),(1284,2531625),(1285,101165137199125),(1286,101165606961285),(1287,3121495),(1288,8560320698775009566884),(1289,3449175),(1290,623997043881724875403685175465),(1291,1724930340168548422),(1292,3449161),(1293,9445881522749001547998),(1294,1878069772278267964),(1295,262463237744544753136515039236),(1296,76171182117838041390874820),(1297,623994324093810174514053849224),(1298,2150183033198643116711202311913476),(1299,1603349094557589540),(1300,76473745654667421699965096),(1301,12618144956902162448454),(1302,2793801),(1303,25692699293167065391202324),(1304,9335097462319832735940),(1305,2535581007852476998544656895000622),(1306,1139514621251829917),(1307,9408956494009484419229),(1308,1603336997244936233),(1309,77075810226505036154028182),(1310,633901471333153050184327495884),(1311,1148555905367113890),(1312,1711436586065731629),(1313,14020088513050473570349),(1314,12544240884268099321929),(1315,3121493),(1316,9335174021312796885161),(1317,8855464086055177527368),(1318,8412616116498780954676),(1319,1026930678417760325),(1320,14020088513049064480837),(1321,1531305793096949828),(1322,2031713),(1323,110512261218452),(1324,4685968444563145744406),(1325,12101573072442572193800),(1326,3547445),(1327,1121496924677243028),(1328,562996686222671901),(1329,9445881522749001416894),(1330,12101573072442572193860),(1331,37783433282889047305846804),(1332,37783433354950489835978772),(1333,940942028867029695485570678852),(1334,851279847053607069),(1335,15385147558010427047996),(1336,12101519022650443767878),(1337,1157562001888608368),(1338,105015575691437),(1339,30528992921485734199197732),(1340,10920981453922841731110),(1341,1121499673590669445),(1342,756674562896945192),(1343,828761849185280148),(1344,25692699261640218597556232),(1345,8117414155483744444549),(1346,1121499673590669476),(1347,1121528813467541688),(1348,309521885785499995704404811836),(1349,1720444882952634419),(1350,12544222866021097775172),(1351,229259248238693),(1352,117656267702335),(1353,98964569841716),(1354,9445881522749001547966),(1355,13209192868947253592087),(1356,819740900598718549),(1357,109959686193215),(1358,17046683745),(1359,12214853695),(1360,8560320698775009263749),(1361,1711436586065690677),(1362,1108003719927218271),(1363,7674638263315883761806),(1364,1711436584052031539),(1365,1153058407294886057),(1366,12349243415),(1367,16912449633),(1368,936835043887792261),(1369,11275083816),(1370,13422567496),(1371,16107044961),(1372,1179745),(1373,74355948497810652570984616),(1374,1491041),(1375,1720444884831887391),(1376,14020088513050473963612),(1377,1008928926910300366),(1378,1544788004811014224),(1379,101165137297417),(1380,2031840),(1381,6494042135699504857224),(1382,110513268007060),(1383,136902687924372),(1384,15385147560759206117436),(1385,14227873876),(1386,136905708339381),(1387,12080390196),(1388,37783101282031965672456260),(1389,2576145824641596667782114608562249),(1390,139648446742625),(1391,1724940787072729136),(1392,4686036006805302919216),(1393,1711436585125765173),(1394,120960574455877),(1395,1657454962584436784),(1396,309517654545131344502293340220),(1397,118211795779732),(1398,15033663584),(1399,117112082825397),(1400,77380661434359819607163062),(1401,1080962875139153972),(1402,4612235505416387600413),(1403,1860047125082587158),(1404,12544348967910376710164),(1405,100064081731671),(1406,1720444884832100446),(1407,1049439879589830804),(1408,38387564232372776082063408),(1409,38388006967750141026107440),(1410,3137895),(1411,1013431426018943123),(1412,17047216301),(1413,30528771538038851413549064),(1414,1607853794636169276),(1415,1108009218089869510),(1416,118210789040275),(1417,3468402264857574031380),(1418,1121528813467394217),(1419,4058675554468357259286),(1420,9261292448533922095272),(1421,16644276321),(1422,9076694401758298259591),(1423,32644723813290777401393160),(1424,8117414164280978415764),(1425,38387490355314592152240172),(1426,196818151981094),(1427,4169459615997574561840),(1428,3468379744109853179912),(1429,9371972920119111884869),(1430,1148541614467629239),(1431,139650191056927),(1432,32644723813301223768604745),(1433,1855545176266244144),(1434,117110337675414),(1435,4686036006804832878630),(1436,1153054010859290769),(1437,101167217918085),(1438,1607847196761096240),(1439,1612358493842317382),(1440,1153060607928934601),(1441,564556275254105172592044711957),(1442,59157542465595771808195836590479261764),(1443,140752588628049),(1444,1153054010859307215),(1445,1153054010859249871),(1446,1153054010859167901),(1447,1153045214564933789),(1448,1153045214363574429),(1449,110513267908741),(1450,14020088513050473963580),(1451,1144052858179518559),(1452,196825936838694),(1453,16644276255),(1454,163284859273254),(1455,9445872513900143747260),(1456,1080980467325198420),(1457,1080981571735781447),(1458,37783433377477284535599152),(1459,60755311648188494861353012),(1460,12416524340),(1461,118211795779765),(1462,1153051811836035277),(1463,1013430327111630998),(1464,38388006967749041380261936),(1465,1148541614467629206),(1466,12101424440460393652241),(1467,1612349145577234470),(1468,2832505008307977037325764272225105918537728053),(1469,1135011021691650204),(1470,1031424932129947781),(1471,140752589668433),(1472,9187491959238963527804),(1473,16644833436),(1474,9335178533710396661980),(1475,196819964174374),(1476,117659959222405),(1477,828762947891413055),(1478,945894395664112099662886740062),(1479,1657394489444892720),(1480,4686035992510107738141),(1481,702641815212294241),(1482,77075810226509984157679766),(1483,1612344197774909478),(1484,1139540462862303355),(1485,4686035992509906411542),(1486,76775866172376166591283348),(1487,1711437685778513980),(1488,38387564128785036380258326),(1489,123314344747336099095494722),(1490,4685968444563615367206),(1491,8153884266779054882836),(1492,12544348966810663952413),(1493,959382179284066437),(1494,1720444885033402430),(1495,1720444885033213983),(1496,138550680191037),(1497,633902378211998707192077582498),(1498,1135017067729715261),(1499,9335137994716478775460),(1500,1130533264211607716),(1501,77380587570812985120686244),(1502,98966516506685),(1503,8449545644995675234440),(1504,1860038328989663305),(1505,7859263343234412232836),(1506,77380661434355418943291554),(1507,824257697989820468),(1508,1914089222039158820),(1509,1391671665264181284),(1510,77380661420849021933306062),(1511,12101573072442572177416),(1512,1032498819066746063026261762116),(1513,4612140932572992127053),(1514,202317723689008),(1515,1535779155818987593),(1516,11363649242107861958661),(1517,9408979023553500029150),(1518,103374078441400680801665031),(1519,1531277205727518788),(1520,1153058409375260841),(1521,1153060605445120093),(1522,16644038719),(1523,1612380484343308389),(1524,7674777890300112208007),(1525,1148536116574019785),(1526,1139527817807634633),(1527,990909030104211589),(1528,1013429776953188487),(1529,1612358493171130438),(1530,9372085538152712339582),(1531,1116993874000322632),(1532,77380587633858430155210914),(1533,14020097521898996146236),(1534,940910600596194861120471334972),(1535,1711436584052031547),(1536,307042983687519092713074475052),(1537,1720444885033427038),(1538,2271892346101135253292025345753104),(1539,9408979023553701462238),(1540,195720251220004),(1541,196819158228999),(1542,195720318328900),(1543,210015244607582),(1544,63473212927221098099327446318045315116),(1545,1878056575655624781),(1546,196819359555591),(1547,140204444549345),(1548,114861087508179586625601596),(1549,7268863942938726662278),(1550,9335119980315284979874),(1551,13134644785966536564809),(1552,1026940575633997924),(1553,118207567093831),(1554,119687788577355255106830352),(1555,195720251220036),(1556,1720444884026376251),(1557,1080983771162443888),(1558,65894390187793823386845316),(1559,981902380337037398),(1560,1445725307562344510),(1561,140202431144134),(1562,37783101282035264676986933),(1563,13208868674100882423846),(1564,8412674679794329354372),(1565,122408425186410819356295234),(1566,1148554810352271575),(1567,229255355867204),(1568,1148557009912430780),(1569,1121528813937500344),(1570,16644177951),(1571,1121528813467402409),(1572,828761849185280133),(1573,136905708085417),(1574,1711471770639106140),(1575,14056927951404959309865),(1576,122060220711095),(1577,1720444885033402462),(1578,1535783004109611046),(1579,9445881522748665798861),(1580,628949711471195463610590109880),(1581,140204444623080),(1582,1067478469435760772),(1583,12027664488512367419431),(1584,1148554259522642124),(1585,16912711804),(1586,1108003719121461331),(1587,7261984150550913094631922929795113),(1588,131405062922374),(1589,828762947890700311),(1590,15301640289),(1591,1153045214564835529),(1592,4686036006805302902864),(1593,68010231742057156204273716),(1594,1139547611433017528),(1595,110513267835025),(1596,140204444491960),(1597,9335178533710866424028),(1598,619044376919506660841263349906),(1599,139104932864183),(1600,5192923331458787924176897119510676),(1601,9445872513900143747292),(1602,5192923331761425261500518847054021),(1603,1544804498559189054),(1604,8412544059460740776084),(1605,1914091971422060592),(1606,74356870952120574220091540),(1607,9076626847213796098183),(1608,9335047913923944972316),(1609,1108007568553951415),(1610,101167217647749),(1611,101165607035013),(1612,1139547611097391288),(1613,30528771538038850943746089),(1614,7342560826347343609896),(1615,1148554810352271544),(1616,7785431311700773118084),(1617,1121531562515046584),(1618,122608969900166),(1619,140754199961781),(1620,1612350795582922825),(1621,1720444884227964990),(1622,1720444884227989535),(1623,1049447026616762533),(1624,4612172462718655627300),(1625,12349243527),(1626,1860038328989687830),(1627,756691059061342248),(1628,1544804498760515646),(1629,38387564160311333887746110),(1630,30528845347534244235853897),(1631,9335174032860353700024),(1632,9445854490153905987752),(1633,309514329740850469241388236838),(1634,1108003720128938134),(1635,74355948497810652570960040),(1636,4058725100662469214230),(1637,9076653871010986516646),(1638,3791270980257251462960290220463081835398078470),(1639,1724940787072729168),(1640,4686022496006420807760),(1641,120960709206212),(1642,1148557009912316094),(1643,1153058409979240617),(1644,30528992813381748808515604),(1645,3726625153942531899412),(1646,1031445275242807497),(1647,77380144848956865694474416),(1648,1616862093402554430),(1649,32644723813297375276466196),(1650,195720318328868),(1651,1153054010859307209),(1652,563012082606710825),(1653,120960574963845),(1654,109961632555080),(1655,101166412439685),(1656,8892344050210917433480),(1657,1116993874000265288),(1658,1139547610023649464),(1659,1139547610023706844),(1660,25692699239116721896177684),(1661,1044949476249731241),(1662,990909029500035205),(1663,1139534415213011125),(1664,9335065932723052249140),(1665,123709958094929),(1666,1013430876867518665),(1667,9445881507354093674697),(1668,9445881516150522241214),(1669,37782326446705681365180436),(1670,8449545644995674964101),(1671,1387155418031472669),(1672,1603336997177827369),(1673,70126147096801536703266948),(1674,41209800285836601033183642352299450441),(1675,1031441426750709908),(1676,1333088032106094600),(1677,1153045214564835473),(1678,2924853),(1679,1108003719927685270),(1680,1612349146315546697),(1681,140204444623049),(1682,36875853429412795251048468),(1684,117112082899092),(1685,1612349146516873289),(1686,196828621193286),(1687,210563859497030),(1688,950360688592978068),(1689,136904768413865),(1690,1108007568553951367),(1691,122608030015634),(1692,1121518367436087431),(1693,6789221567176096497796),(1694,1026875697132200023),(1695,1121528813937500375),(1696,1108003719927357575),(1697,34156213174253781957345348),(1698,9408961009155191537833),(1699,1153045214429700177),(1700,77380661420850671200747726),(1701,9335174032860353724600),(1702,139102516822173),(1703,139102651064477),(1704,138003609215111),(1705,1153060607929073821),(1706,1324083581899038729),(1707,1031445275242733716),(1708,1031445275242733749),(1709,118209647952019),(1710,120960574455955),(1711,9933226007),(1712,1031441426146295955),(1713,110513268006935),(1714,1044949476249747625),(1715,1144032512986611838),(1716,126035018141776923609833493),(1717,1657386792661884945),(1718,140754200477877),(1719,4612172453921891459101),(1720,1108007568822427783),(1721,136904768676021),(1722,1139534415078768836),(1723,959367887847833764),(1724,140754200223913),(1725,1657386792661942313),(1726,1711436585126035509),(1727,1720497661725851761),(1728,108314244595845),(1730,120960709206173),(1731,77380661380308926490812592),(1732,1062977070777794597),(1733,1117020815994978345),(1734,110510986133639),(1735,9187478466036428816584),(1736,120960709206197),(1737,1108007568822427798),(1738,9076626847212990808211),(1739,1148554809748234424),(1740,954862087519248519),(1741,8892375602350102446216),(1742,125908377215123),(1743,110513267851399),(1744,110513268121735),(1745,1139532208941039644),(1746,15302656100),(1747,968375087236456583),(1748,1144037465621381325),(1749,4686036005155297222729),(1750,16712007863),(1751,968375087236563079),(1752,12544348973408069525524),(1753,118209849499795),(1754,139652338819167),(1755,140754200477879),(1756,8560320698774741164228),(1757,17181909175),(1758,940942028867029695485570416676),(1759,61147003104704680988997221355635703874),(1760,122060220457095),(1761,5192925808548567145361565156081878),(1762,120960573808661),(1763,1391662868097286164),(1764,122060220211335),(1765,1720444884026613847),(1766,2576128491667288936085707345477676),(1767,1013429776952729733),(1768,1139547611097530583),(1769,1139547611097129129),(1770,136349979156614),(1771,136902688039081),(1772,1612342547567656967),(1773,12617996332616565121031),(1775,2150158272886700134584118252052486),(1777,101166412382353),(1779,1148557009912447198),(1780,314470926191611300160465256496),(1781,13577312605487772540976),(1782,136904567087273),(1783,9150413823508030398610),(1784,1008926177124515936),(1785,262470492037476332790507159556),(1786,12101501009351378804804),(1787,11363649242107862130708),(1789,562997787881807901),(1790,1067474069576982676),(1791,1107986125795221654),(1792,103915929854108),(1793,119687567288493311217205314),(1794,631424986976139917556459077794),(1795,2150158272886700121074969509773318),(1796,120960574890117),(1797,117110606332085),(1798,12349235336),(1799,1720444885033427006),(1800,9224480046622017249461),(1801,63473212974271281556346314211920805919),(1802,1121522215726686392),(1804,1153058409174081720),(1805,3726656681889508171817),(1806,117110337503365),(1807,1477228511902638148),(1808,118209849516168),(1809,1819524075560099884),(1810,5192928283521914457920796161130702),(1811,7342533810797765787782),(1812,74357129229043508522041494),(1813,117661570228375),(1814,8117549285463402102917),(1816,1842030525804879918),(1817,15237582613719651262526),(1818,2292182188181463838263381710028846),(1819,1044949476249747601),(1820,262463237560108839246212947972),(1821,115465624213973144688967742),(1822,6247244621162532862840330308976646),(1823,13134536690777708732457),(1824,1711436585126027349),(1826,49183585942886397634496186158338424836),(1827,113263121064103),(1828,1441221703773937712),(1829,12349145109),(1830,2292187139941215097370564656316460),(1831,38387896287276902206029894),(1832,2576175538224854070442836162461740),(1833,2150158273491421285300415744196626),(1834,68916889244808478203641988),(1835,13209409048328048140361),(1836,1531274456680013892),(1837,32644723813294625893433412),(1838,76170591758968490735272132),(1839,119989023840511190087385094),(1840,9408979023552627589310),(1841,208915598770235),(1842,13577884562641187070032),(1843,1657386792527724561),(1844,402913099930017104501769097896782230339588),(1845,208915598762037),(1846,11363649242107258052628),(1848,1720444882952626227),(1849,77380587593330982452273328),(1850,139100503318685),(1852,17614096576439003012277372519050453031),(1853,1144053405720756252),(1854,1148518522441482390),(1855,1387137825308483604),(1856,9408695262138332397718),(1857,119688268305299409180672066),(1858,1139534415615410204),(1859,1139532213974204444),(1860,42372976196676532995588376372647837832),(1861,9445872508951267451037),(1862,9371594577064925405193),(1863,1107989974287311011),(1864,402911936165800019398463729708489234235396),(1866,77380587593330983257538729),(1867,76473302878739515617616004),(1869,119860593524918),(1870,1657394489444663337),(1871,123155772080159),(1872,1139533863309451360),(1873,1148557008301703388),(1874,1135026966690889852),(1875,1085491218744901801),(1876,981897982156111924),(1877,101167217795220),(1878,1914091971422289968),(1879,981897982156013608),(1880,59243416400319521383055493),(1881,114859316620739711664037924),(1882,900812843401150480),(1883,1819512527668027438),(1884,756690507694317608),(1885,12215091297),(1887,195719848296484),(1888,11275567144),(1889,15302099044),(1890,1148557008301703325),(1891,101166412365969),(1892,13134644792563807584292),(1893,92369446043679),(1894,98965710602271),(1895,1008892638194090080),(1896,68010268698575899948548112),(1899,139644487065687),(1900,3136185199805092503558),(1901,3579051185406581317638),(1902,633902378470275643323539177662),(1903,101165607075987),(1904,1139503068191457308),(1905,981897982155915292),(1906,109960827248712),(1907,126035128804232467466305562),(1908,42374274372402552339819033733354406036),(1909,138548129792031),(1910,1657386790648414255),(1911,756674562762661928),(1912,1008876141962584151),(1913,945894393560868001293164683326),(1915,34894767857394245355081533601558246973763150692380),(1917,56494725384528362084999568864028565510),(1918,115463779539564123392483348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c3e18edf1bdd 0x345645787e71a2a 0x34541958bf716b5 0xbd42834bf78fce) (w 0x241268ac51d02be 0xf5442f4bf797ee 0x21c412d8bf69a4f 0x2e6c6f687d097ef)) (q (w 0x21d26c1c0dd07de 0x1dea6c1cd831bda 0x31c69d45378a6e 0x2bd43d780fd0176) (w 0x21d405982670be2 0x19241898d831bda 0x37b44394d3b97ee 0xa942d785a29b07))) (q (q (w 0x5ac39e82491a42 0xfbc38f8ba10e22 0x34ec6c145a38ae2 0x295a189c31317ee) (w 0x16fc2814a57815a 0x34ee09783c69743 0x1f726c1c3131591 0x24426eec8e11736)) (q (w 0x1fac6f0cb9f141e 0x377422d8db5024e 0x21d26eec3ef0846 0xa0c1f78869020e) (w 0x12746f0410788b6 0x191c6ee4de188b6 0x379606e80b30506 0x2cc4f88acf1149)))) (q (q (q (w 0x15046b787bb018e 0xfbc46a875f11b6 0x247c4044d6f8166 0xb543eb87670a4a) (w 0x2b644f8806f1afa 0x1f7c3f287cb0a82 0x116c05983ef024e 0x37407480e51ade)) (q (w 0xc5c33148099bca 0x24442068e030162 0x1db448f897b0852 0x2b646be82e50ece) (w 0x3c45e987e50a82 0xfbc059845b024e 0x219c06e81270fbe 0x360c1898de51012))) (q (q (w 0x35be1418ddc9013 0x26dc6eecc4b1149 0x3c4133846308a6 0x282c20649b78bae) (w 0x1db4452897b00f2 0x17c44db8b9f1512 0xa0c1f788d511c2 0x2e5a4dbc2670166)) (q (w 0x37d44d08d2103aa 0x2b442a686df0e72 0x2ba42d785f30bea 0x116c5e98a8905ba) (w 0x3b643324de587de 0x49c5cf803f0eda 0x116c14183ef0cf2 0x379462588b28ccb))))) (q (q (q (q (w 0x199447685d701e2 0x2cc1418d6f136e 0x2b433949b78a42 0xa0c459807901fe) (w 0x19946f04d6f84ce 0xa0c0838d6f0ccb 0x26dc433845b0166 0x20246c183130cae)) (q (w 0xecc4ea8efa820f 0x13c472d80370e66 0xb74274830b163e 0x150407880b307de) (w 0x37744f8864711b6 0x174c05988d511b6 0xc5c00048098c8e 0x10a4488840d092e))) (q (q (w 0x1d9c3b6891f12f6 0x49c3f285411afa 0x116c5e986470166 0x1a0a000c3ef1012) (w 0x10340588127182a 0x1d9c3b689dd12f6 0x150456c8d7d05ca 0x2cc1f78001156e)) (q (w 0x202422d864701e2 0x29c2000c80918da 0x408348098dbe 0x1992000cd830626) (w 0xfbc65e41078506 0x26de55788de8ccb 0x3b6a000c0010626 0x277420784291816)))) (q (q (q (w 0x1b7c36e8973123e 0xb741de830b14e2 0x242a4f8c4e907de 0x2c7e1f782dd12ce) (w 0xef4517c30b145d 0x143a5e9c3ef05ba 0x1cf42d783370072 0x38438885a50dc6)) (q (w 0x169618583ef061a 0x1094490c9210665 0x19b41a884ab0766 0x118c22984090b4a) (w 0x2dc058830b07de 0x360c6f680008b4b 0x418988668003 0x41e08388748627))) (q (q (w 0x60008abd0625 0xd12189c5771341 0x114c4d04cbd874a 0xb7456c4d6f88c6) (w 0x153e465854e95b3 0x232e1de8ac51215 0x2b1607c8acf1d69 0xc2c48585af0731)) (q (w 0x15c424e839991ca 0x1cf43bf8b8c9b07 0x3bea6eec7110e26 0x284c21283071ca6) (w 0x1de43bd845312e6 0x12b44a080df01c2 0x24ba070cb9b175e 0x336c47440818102)))))) (q (q (q (q (q (w 0x361c19443078286 0x378625b885e9b0f 0x2fdc6f2c267188d 0x37e628d8be09bdf) (w 0x2cc141815116f1 0x2fdc6fc8def04ba 0x169456c4b798002 0x97463c45a587de)) (q (w 0x21a25bccb7917ee 0x99c2f6851b02a2 0x31e20a8cbf70002 0x5445fb8e1784ce) (w 0x26920a8cdef16f2 0x54443989a584ce 0x2fda0a8cbf70002 0x2b625bcc00119ae))) (q (q (w 0x16946714cd788b6 0xfbc46d87dd0a82 0x1f922d2c4e905ba 0x27c43328def893e) (w 0x3c405985a508b6 0x44a98b790e1e 0x232a2d2cbf704ba 0x116c4a988a71a7a)) (q (w 0x2de42d288d511ce 0x2fdc6fc825d07de 0xc0a2d2c1510002 0x1b7c39c886f0a42) (w 0x2b645748ad10a7e 0x2fdc00083ef05ba 0x218422d80b30506 0x2fdc000895510ce)))) (q (q (q (w 0x27c628d85e48607 0x41c43482670ba6 0x2de626487de820f 0x2fdc181810710cd) (w 0x16940a880b30002 0x40a889b68003 0x41e34c8e028003 0x17b20a8c955114d)) (q (w 0x21820a8c1510a36 0xc446f9430392a6 0x2c1465545a5862e 0x2fde25682ab0c7a) (w 0x241c1858ddd0849 0x32e44884d3d91fe 0x12b41558d3d01ba 0x194448388ff0fce))) (q (q (w 0x22bc56483ef0c8a 0x32e26eec00110e2 0x244265cc2ab095a 0x1f9c2568cb91ac6) (w 0x43288cb991fe 0x19145644d639592 0x37746b18001120e 0x19de33b82c09ac7)) (q (w 0x10326b1c9c31ac5 0x1f0a4a6c40f129a 0x405980b51aa6 0x47c76287c29aa7) (w 0x1fc44838ddd8fce 0x38be46e84950002 0x390e237847f10bd 0x38ba08dc11b0fcd))))) (q (q (q (q (w 0x48c3f34e6f910a 0x358c6a988dc9cef 0x3a4e02b8b289aa7 0x2afc2f785af1689) (w 0x22bc16e8d630002 0x270c56687e707de 0x1c4c4b989190efe 0x2b448389110e1a)) (q (w 0x394041887c9d33 0x120c40d825b1dd2 0x12f425b885f10e2 0x2d43e18d531d32) (w 0x39bc00080b3015a 0x3a9c65c4d5391ba 0x270c16a82dd115e 0x24443868973081e))) (q (q (w 0x265cc3ef120e 0x39bc6a98cb91bba 0x2d044574ddd91ba 0x32d437f4e9991ba) (w 0x3a641f782dd081e 0x377425e84b710be 0x354c65c8d630002 0x3e265ace6f11ba)) (q (w 0x21c465cc25b1d26 0xb740568e6f07de 0x32d406e8a57115e 0x96c58f8cf29aa7) (w 0x32d4737887101ba 0x159c42f4cb59aa6 0x3a8c49b84bd096e 0x206c12d8a3b0906)))) (q (q (q (w 0xf0e10083c29aa7 0x2eda65aca551969 0x392a5c2cb850b8a 0xaac6554bb79386) (w 0x274c6308a629bbb 0x158c6ee89070bb6 0x2e145dd88ff0ac2 0x2c4c207844d05aa)) (q (w 0x1c344b9881b07de 0x2edc48887130efe 0x21f43f3806f02be 0x23fa5dbc87111ba) (w 0x32e416a8e950b46 0x295c3e188af0906 0x21c41f780ad016a 0x377447f45a39386))) (q (q (w 0x103c22682d51d2a 0x25cc3bf85a31626 0xfbc488870d0e26 0x187405a8ba68b47) (w 0x28ec6a985630f86 0x1f9c2d189070bf6 0x21c446e881b176e 0x56408745a39386)) (q (w 0x43e2aa8c7b170a 0x295e3138d3d19e5 0x24b4212830b115d 0x169c37f83a3123e) (w 0x217c05a83d1081a 0x120c237847f0f86 0x145c2aa810f089a 0x43e40d83ef14ae))))))) (q (q (q (q (q (q (w 0xc2c4578079177d 0x2f6c1cf83a3084a 0x217c37f84bd123e 0x1134237847f081a) (w 0x158c3e1861d016a 0x17ec2ed8a3b1aa6 0x168c06e810f120e 0x206c1f788711386)) (q (w 0x371c687410f91ba 0x113424187c3016a 0x2cc717810e8b47 0x465a88e91ac6) (w 0x274c76e410f94aa 0x2604310856308ee 0x279c1a78232925b 0x23821a7c9c112e6))) (q (q (w 0x432786411de2 0xaac65d49c3821e 0xfbc62587dd114a 0x193446d85d711c2) (w 0x43c000864f0c82 0x43c32788671386 0x360c3eb49c38002 0x1f441f785d71896)) (q (w 0x43c3268ab7024e 0x270a51dc9c30002 0x43208a3b153a 0xfbc6c149c3821e) (w 0x219c6f2886e9477 0x2e1613385ec94af 0x270c52bc9a514ad 0x1aca5d3c10f093a)))) (q (q (q (w 0x1b74199840b0772 0x138c3ee4bb78dfe 0x2edc16b8dbf075e 0x1c443a6873d0c7a) (w 0x181c1f7871f15ee 0x1294254849501e2 0x15c405980b5095a 0x12744e1830b174e)) (q (w 0x43c1338aad0002 0x7dc26f4aad815a 0x12745568955114a 0x270c0878001092a) (w 0x43a556c0b3016a 0xe625d3c9c314ae 0x2ab41f783998ae2 0x370a65acba7177f))) (q (q (w 0x22940fb84ed0b7a 0x99c4aa81510bce 0x108c5d3858d196a 0x189c4e18001021e) (w 0x1f420a8c0b3016a 0x43c09387e51ba6 0x21820fbc1510002 0x32d64aa88ad1ba6)) (q (w 0x1f5a5dfcbbf03ed 0x2444389877f195a 0x2efc0978ac501ba 0x270c087826712aa) (w 0x7dc0a88aad015a 0x374c6fc88e682a3 0x113464141f7963e 0xc2c58f86b910d2))))) (q (q (q (q (w 0x148424e85e50b7a 0x270c0fb826710de 0x1274000810f02a2 0x255443041f7974e) (w 0x270c0fb8cb4955b 0x1f720fbc001021e 0x1fcc4344ac598fe 0x99c56285ed0a36)) (q (w 0x4256832b0b1a 0x7dc0a889c3021e 0x360c0fb83ef0732 0x2ab20a8c3ef03ee) (w 0x7de4e1810f134a 0x24645a2415182a2 0x1c2c38685ef12e6 0x13a416e83ef0e3e))) (q (q (w 0x89c2f78b448e17 0x1a6a113c9731232 0x1ce45cb894f0aea 0xb74274870b044e) (w 0x1a6e05b830b07de 0x1fce12e8df91685 0x219c2e9826718e9 0x5fc34d87f310ea)) (q (w 0x253a3f9ca5701e2 0x1b7c39c8a710b1e 0xb742748ce3044e 0x23b463c88d48b1f) (w 0x219a4d2c25d1bf2 0x163c4d288751c2e 0xfbc1858a570fe6 0x408780b30fe7)))) (q (q (q (w 0x242a4d2c1511386 0x1a6c113870d1bde 0x5fc1f782dd09d2 0x29c66fc8c6c94af) (w 0x295c58f8bd31bdd 0x163a52bcdd314e2 0x27c443788690d36 0x21d42e982671a8a)) (q (w 0x5fc1f780f114ae 0x2cc4d2858f8616 0x5444e18001021e 0x2d43e3400183ee) (w 0x13a416e822682a3 0x2a5c1db810683ef 0x1c3439c83331216 0x272a113c1f70dbe))) (q (q (w 0x10324d2c14b05ba 0x17dc2d249c99392 0x33243868c130b76 0x16ee27483ef1222) (w 0x24f421380dd1719 0x393a52bc91f13ba 0x29c62d982170b4a 0x10321dfc3bf16e9)) (q (w 0x21ba4bac3ef12ea 0x21a2556c8690a26 0x31f2562c8610a32 0x298a58fc011027e) (w 0x18de2fd8637074e 0x2b6a138c2710ba1 0x1cf46334adb87de 0x1c3438889190dc6)))))) (q (q (q (q (q (w 0x21445268a2b09d2 0xcac1f78825109e 0x293464d484f8616 0x15425a1c32b10a2) (w 0x273a2a8c9c11232 0xb744d28b458b6e 0xf8c3c749a58296 0x2efe1628e06974f)) (q (w 0x1c1452e87290f25 0x29741194bd38e12 0x8cc4ed87929827 0x31f628c85e298cf) (w 0x2f62656c1c302c9 0x26825ecc0b71b8e 0x2d145ec4cb58af2 0x140a5ecc0b705ca))) (q (q (w 0x135265cc4ff1d2e 0x24f447a4cbb8e4a 0x2f8c3c948f593ba 0x27044b98919081a) (w 0x33261f08e7297c7 0x4c004800f0de5 0x28c61778a3099c7 0x2b22679ce8b04dd)) (q (w 0x19342f54d3d8ca2 0x354e62d88749a8b 0x2f144304d639a8a 0x22cc620855d0b3e) (w 0x358c326851f0ffe 0x1034093809c9ac7 0x247c4ea8bdd1222 0x1cd439587330d4e)))) (q (q (q (w 0x22926dfc3ef093a 0x351428f8ab518fe 0x371e5e9840c9a8b 0x2dc2748dbf09e5) (w 0x21a41f7814b1b8e 0x187c310853f089a 0x16f42f14df98c9a 0x219a6fcc64d1bf2)) (q (w 0x38be05a87af1d16 0x188429f844d1b8e 0x16f4434864d0c3e 0x218428f8df90bc6) (w 0x358c32683ef1a8a 0x175c50285e49a8b 0x2124421851f0c9a 0x2f126a2cd450bcb))) (q (q (w 0x160e51a829d0b06 0x1aec29f872919c9 0x358e0a58233138e 0x116422785a51455) (w 0xfbc3958dbf123e 0x169a6dfc0b1016e 0x36ea1e6c3cd0b0a 0x147c43045858c9a)) (q (w 0xf3474d4d539aa6 0x14fc30e848b08ee 0x1ebc6df8a3519ca 0x4b442e87f710d6) (w 0xfbc13b8d630296 0x147c32685e30b7a 0xf3643081270fbe 0x21a41f78e2f1ac5))))) (q (q (q (q (w 0x147c1e685e30b7a 0x19342c28d5310c2 0xf362f28d4504ee 0x29522f2c59f1789) (w 0x3a2c5ad4d45879a 0x23743f388af0c86 0x190e1e68d45120e 0x113c3948c0119c9)) (q (w 0x85c11789c90d76 0xb9413f8279039e 0x13a40a589cf05c6 0x302c4b78a2a9a8b) (w 0x22ba4b7c09d007e 0x33ce52a88dd19e6 0x1e4c206844f1801 0x1a7c4e089731232))) (q (q (w 0x28ac486803f1a8a 0x52c4e782e30c0e 0x351613f84e907de 0x1d0c60582170cb9) (w 0x29742a8873d045e 0x52c38a870d0e22 0x1840a3455189d2 0x17dc5d18c010cfe)) (q (w 0x1ca469289c919ca 0x1a0c35d82170d46 0x351401f81270466 0x181c2a88a2b121a) (w 0x52c4e782e305ca 0x3002030c4e907de 0x1e4c13c8b2314b2 0x297448c82331cfe)))) (q (q (q (w 0x2c4c38a870d089e 0x273c17180611222 0x13a40a5860707de 0x1a240824061893a) (w 0x11044f086f9054e 0xe3460283c70bee 0x1cf4391877f09aa 0x1c4448f8713025e)) (q (w 0xb8c20489110e1a 0x36fc0938a3912de 0x4b403080b70162 0xfbc32888dd093a) (w 0x52c44a88f30b1a 0x23a43218cf309d2 0x2d7a0a3c3cd10ae 0x15542de85bf139a))) (q (q (w 0x144c2f185130c9a 0xf360a3864d078f 0x25742ed866f1c85 0x26ec0dd85008883) (w 0xe9c3c3820e8aa3 0x17145af858b037a 0x169c0ef84410aa2 0x155446e8cc907c2)) (q (w 0xf3452a88af0a2a 0x34f41e68871028e 0x175c4134147879a 0x19341e6c5e3074f) (w 0x51c41e882d0a3e 0x11062ae85e4828f 0x16dc10b821511b1 0x27742d3c22d0aa3)))))))) (q (q (q (q (q (q (q (w 0x24e438486ff14ba 0x113413b81450292 0x110430e8981138e 0x221c476830b0bf6) (w 0xfbc4d288e3101e 0x275414c45e58c9a 0x7dc18587330dbe 0x23b447d8b2b1c7e)) (q (w 0xa66078832b07de 0x4ac40784950cc9 0x18842cf8441089a 0x19342f585d71882) (w 0x111c20246438bf6 0x4ac008813f0ba2 0x175c326859f0882 0x386c3de44478bf6))) (q (q (w 0x160c23b8b1e8b3f 0x111c30e844d0b3e 0x2d414c85fb0c86 0x17ac27585d70bca) (w 0x160e20384230c9a 0x18b431482a71645 0x190e0a587068bcb 0x242c38681f70fbd)) (q (w 0xfbc2c1849d024e 0x111c4a545838c9a 0x213c5a1885b089a 0x101c2f584eb0b06) (w 0x19340a386070846 0x26944344447899a 0x11344b1458387de 0x21a41f786430532)))) (q (q (q (w 0x19be2c1864d0a7e 0x193433789810531 0x21ac66642998b06 0x1b7c4ea8df50d0a) (w 0xb7427b88070e66 0x19be42e83ef0296 0x297453b85b70455 0x333433687091746)) (q (w 0x14bc36f8df50d0a 0x52c16e866f100e 0x2c405b885d07de 0x160e2c1827710d2) (w 0x2f0439542998532 0x52c24e83ef09ee 0x113433244f785ba 0x193427b853f0c4a))) (q (q (w 0x160c14c8869093a 0xa660a384471086 0x3102223c483130d 0x202c2f588e10882) (w 0x3b62220cc7f0c9a 0x1c343428425095a 0xc2c38581f70dbe 0x19341f789a505ba)) (q (w 0x160e63f88d489ef 0xf22220c44109ee 0xccc1a6805d06ce 0x1c741858c9b066e) (w 0x13de34281330dfa 0x201c05a86df01e2 0x181c1f789a505ba 0x11042c182770b1a))))) (q (q (q (q (w 0x14fc22686428883 0x160e2fd8c410c42 0x275a321c12517e9 0x178c2de8621089a) (w 0x120c2cf466f8c9a 0x1684312459f889a 0x1934433866f0b3e 0xfbc4d280b50882)) (q (w 0x201c36f84f68b3f 0xb7405a859f04ee 0x163430383ef134a 0x51c14c844110ba) (w 0xa640a3844110d2 0x100e20188428883 0x17aa14cc2990882 0xa62220c64d0a26))) (q (q (w 0x89a14cc64d078e 0xfbc185870b09d2 0xb7441488370c9a 0xf1e63f8832844f) (w 0x89e4128827044e 0x89c41a8441104d 0x3332113c1470532 0x1b944ea8df50d0a)) (q (w 0x38fa14cc2dd07de 0x225447982990e66 0x10946a383328533 0x1cac399891f0dca) (w 0x1944241830b1c7e 0x2d43e1829911ba 0xa661f782dd134a 0x3042220c2271591)))) (q (q (q (w 0x1ae473f8459089e 0x16cc45544f7893a 0x348227bc4f7045a 0xb54342882b0afa) (w 0xa2411981430a0a 0x1c1452e89dd0dc6 0xa0420687090dfe 0x241c2db87c3016a)) (q (w 0x171422685a30906 0xfbc5af899b1302 0x23a42aa889511e6 0x1aca2cfc6510532) (w 0x109449c843f0952 0x1ad435e891f13aa 0xfbc16a82d710da 0x38f221fc4cd0c0e))) (q (q (w 0x2a04384805914ba 0x10fe1f7843f081e 0x5940028029125d 0x320c2fe85551776) (w 0x1092014c6510906 0xf222d0c30b0fe2 0xd9c37e871d069a 0xcdc199813300ba)) (q (w 0x25cc371840b0d0a 0xb542d0870d0e22 0xc2c21f80ad0052 0x28d44ae81cd120e) (w 0xfbc0858483053a 0x2254479858d0c0e 0x133414c88e91036 0x11042cf82770ca2)))))) (q (q (q (q (q (w 0x51c1138857107a 0x277418588d88053 0x271c37f81450292 0x10342db8217042a) (w 0xfbc22685a30c2e 0x23a42aa889511e6 0xd362cf86510532 0x143c540805b143d)) (q (w 0x1ce42db8217042a 0xb544f38cf90616 0xa7c0d881c31776 0xfbc1a68c830bfe) (w 0x23a42aa889511e6 0x167c13b86510532 0xa442b87c3016a 0x51c113883d0882))) (q (q (w 0x24f424e8e708053 0x51e1f7840d0dfe 0x29e40c580390cf5 0x109438a812f0d4e) (w 0x7f424e814b01e2 0x227447d8e688073 0x14fc27942279206 0x9e42db82271882)) (q (w 0x1a9c0a582331392 0x297473f87050e52 0x85c5ec840d0e12 0x2722113c14b1392) (w 0x1c2452e8233028e 0x21ba0a3c3ef081a 0x36ec433429984be 0xd9e6dd886e869b)))) (q (q (q (w 0x2af21e4c1cb0221 0x11061a6843f9b76 0x89c38482771825 0x21d2113c14b081a) (w 0x1d3c2ca459f9b76 0x1a9c48f8bdc8b43 0x17ec2cf45a38266 0x4b43de45eb8c42)) (q (w 0x2f8c29f85a08c2f 0x30242d245a18c4a 0x1ca410b8bf31b96 0x1aec69289dd127a) (w 0x358c11985ef0d6a 0xb9417185a104ee 0x13a42b889cf058a 0x16860fe814b07de))) (q (q (w 0x2a52337cc7f10d1 0x31fc43a467b8b12 0x9dc6b185fb0cff 0xfbc113844d0bd6) (w 0x344450f42278cde 0x1ca4297854514f2 0x2f4c10b82150d4e 0x27245ec87090e0a)) (q (w 0x16822f5c14b081a 0xfbc1b385eb089a 0x110401482270cde 0x18745b6888c844f) (w 0x370c5a086428b43 0x14a22f5c4831166 0x17ec60b888d1682 0x120c01484230bd6))))) (q (q (q (q (w 0x2cf467245eb8882 0x17bc10a887e8c87 0x151430e8a1f1c46 0x19a4321852f0a7e) (w 0x13a42b8873702de 0x3c40a5836703fa 0xfbc24185eb0cde 0x89c05880b70052)) (q (w 0x31fc3d745eb8882 0x89c05a85eb0cdf 0x36ec41342278882 0x20cc63f88268883) (w 0x89e11384408bd7 0x26c04a81dd0421 0x1c6c4fb8ede8d13 0x1ace43a8b531b42))) (q (q (w 0x193c372ca9d11c1 0x1dd460446f98c82 0x224403046fd981e 0xdb2030c8e711de) (w 0x1b4c394888b054e 0x8bc35a86bb123e 0xb940b6854514e2 0x15c44e787370c86)) (q (w 0x1bf40fe83ef09d2 0x51c2278459093a 0x31b403080f10296 0x8bc10b8e9080c3) (w 0x3732117c69d0d6a 0x8bc49e8a5711e2 0xb8c0b7816d0a8a 0x273c39b864305ca)))) (q (q (q (w 0x219c12f84e90ae2 0x220c46b81fd0296 0x1be403088db11aa 0x89c014864f07de) (w 0x21d412f86b280c3 0x2d432087c71166 0x1ace55b88da86db 0x322c38846d38c9e)) (q (w 0x2e8c1dd84270aee 0x3c41f781331db2 0x2f72383c44f093a 0x2f72385c69f0e1a) (w 0x1e043bd86a71426 0x18a42bc83128e3b 0x9fc13c85af0e3a 0x1c2c48c880709ea))) (q (q (w 0x116422781270e0e 0x1bf40fe83ef0812 0xc4e078849d0296 0x15142dd82150d5d) (w 0x190c3348ed902da 0x15c418b81270e6e 0xfbc24e86fd0072 0x52c07880b1016e)) (q (w 0x3adc724403983fa 0x5b42a281cf0cd2 0x190c363869d02de 0x97c2b88a570e6e) (w 0x52c07883ef10ce 0x3bc432788d703fa 0x2dc32786d30072 0x1841b68da50162))))))) (q (q (q (q (q (q (w 0xe6113864f0052 0x1eac416825f037d 0xe44138833025a 0x178a01cc2270c9e) (w 0x6fe28c80618ba6 0x21d20e7c5ff1839 0x6fe0df8227848a 0x31fc430436d956a)) (q (w 0xdb40df85bb914a 0x89c45941bf8072 0x6fe01c81bf0c82 0x1872113c5fb1259) (w 0x1821b6c5610916 0xfc34140618c82 0x3c40a386b90292 0x134c3a785988dfb))) (q (q (w 0x134c2cc4707869e 0xfc51587110ea6 0x166607883ef0e0e 0x52401f81270d05) (w 0x11340a386b91626 0x3c424e82770c42 0x127437e8b12807f 0x15c42cc4147824e)) (q (w 0x1bf62b88eac8b33 0x14fc2cc84270e22 0xfc0a3844d0c3a 0xfe0fe849d07de) (w 0xaec0a3c93d1955 0x1884226840d0dfe 0x166624e83ef04ee 0x1c4383c02d1abd)))) (q (q (q (w 0x247c5d08cb91222 0x8b467c86b505aa 0x16fc01f82170b32 0xfbc1b385e30b7a) (w 0xfe28c849d09da 0xfc2ccc245104d 0x113c1da87a8807f 0x10346bd859508b2)) (q (w 0x1ad437f874d1cfe 0x218412f857114ae 0xfc41688ad03fa 0x181c1f7849d01e2) (w 0x3a1c310403f89da 0x20aa1dac5bd0bae 0x1c761608e7f0552 0xed613b82810769))) (q (q (w 0xb043bacb2f0fa1 0x189c1f7834f0d92 0xc5c0c78424869f 0x8c383418f82de) (w 0x247c5d08cb91222 0x8b467c86b505aa 0x7f40c7834f042e 0x175c1f785bf06ce)) (q (w 0x3c428c85e3076a 0x175c57d84ed007e 0xfc2dd85190bc6 0xfe0148039037e) (w 0xfc41683a718f9 0x388c643403f8072 0xfbc76c8669084e 0x127407880b1016e))))) (q (q (q (q (w 0x15c40c78127069f 0x91424e83ef10d6 0xabc11543a784fe 0x1b3c52e877f0582) (w 0x6740a287150e26 0x19a41a784270d86 0x2c405b83ef1db2 0x63c093849d01e2)) (q (w 0x12741f7886b0ae2 0x2adc1d3824503fa 0x1664416419d956a 0x1dd4580419d833a) (w 0x15c424184e5075e 0x7f431388670f5e 0x2bec28c85e30bae 0x14642f185d706ce))) (q (q (w 0x14641e6819d016a 0xa401f819d0b76 0x2af201fc1bf0072 0x6fe55a819d848a) (w 0xd3e43382451149 0x35ec2ca83690f51 0x193c0df834e874f 0xb040a386c6837f)) (q (w 0xe40df803e828f 0xfe56b84028073 0x9dc2d340398072 0x103c22682df0c42) (w 0x25cc39e8e7f1272 0x1c54386871114ba 0x240c2fd830b1216 0x6fe1f788ef1122)))) (q (q (q (w 0xd3e1f78bc10e99 0x1c543d48a5d1cfd 0x242c2b98459089e 0xfbc4d286071196) (w 0xd3c2ce859b01e2 0x6fc1a7c3bd03fa 0x242c2048920837f 0xef41f788cb0616)) (q (w 0x6fe0df8ab7076b 0x15bc6bd87190e9d 0x1f8470343cd8256 0x8a4205818b00b2) (w 0x1a9c4b982c1099e 0x35ec3ac874f0d9e 0x4ac66a856f054a 0x3b5c2e983cc8807))) (q (q (w 0x100a1e6c3bd092a 0x2c40788ed70ba6 0x37bc1de81fd079a 0x125424d8497093e) (w 0x6fe55983ef037e 0x18921e6c3751119 0x73e51a8621039e 0x100e0df867f11c1)) (q (w 0x169e3e3811f0fd5 0x16ee46d8c7f10dd 0x20ac02c816f0311 0x73c31081cd04ee) (w 0x25cc73f8939089a 0x1c5438686a714ba 0x158c4e988668c4b 0x79c51a8c410ac7)))))) (q (q (q (q (q (w 0x109424a812b19aa 0x202c46b830b0c4a 0x174c2fd88d51106 0x305a361c3ef134a) (w 0x101411147078a52 0x2bc427c84b70026 0x174c63f8c17024a 0x69414a84830c3a)) (q (w 0x69638385fb06da 0x101c2dd81fd0d86 0x1542111c32b0846 0x39fc687829585be) (w 0x1c4452e89e70e7a 0x101614087150e1a 0xd4c1ad848f17f1 0x4ac66a8d4903ce))) (q (q (w 0xc2c2028425092a 0x220c40588d70f76 0x174c2fd83ef080e 0x123e31b867a880b) (w 0x24e43fb844d17f1 0xc2c212870d12e6 0x17ec1f7848f18fe 0x24e227cc4050ba6)) (q (w 0x38044c3844d17ae 0x13e620283ef09f2 0x138a14fc26b053d 0x12540958d49073e) (w 0x17ec111840509f2 0x28d411342238ba6 0x202c2e988670566 0xecc7038bb6844f)))) (q (q (q (w 0x18740b7853f0b2e 0x15bc21d84770a22 0x89c31b8a951be2 0x1cf43a988d506da) (w 0x1c34388891f03ee 0x17ec30383ef0846 0x236c0fe88d70ba6 0x158c46a41f78616)) (q (w 0x161c51a85831882 0x12540958cd51a92 0xfbc40581f71216 0x2c405a85d30bf6) (w 0x108c20381a501e2 0x1eea095c2230656 0x88c05a812b0cde 0x17aa095c1bf0806))) (q (q (w 0x1872095c12b037e 0xe6447341a5879a 0x13dc2f789aa837f 0x73c73f81cd0bca) (w 0x11642278a5d0efe 0x1ae438a8713089a 0x205c477830b1216 0x3c46c1849d07de)) (q (w 0xfbc4d2849d037e 0x6fc6c187c0837f 0xe9a0dfc3ef025a 0x1c1452e87531cfe) (w 0xe620e7c1fd0e12 0x6fc46d81f79de2 0x25320dfc3ef0256 0x88e25484a5039e))))) (q (q (q (q (w 0x14c4299899717a9 0xe9e57d8398844f 0x6fc63f83cd90de 0x2b6a0dfc12b07de) (w 0xc2c0ba43138626 0x28ec0fb417587de 0x4ac1f786b303ef 0x137c24a83988807)) (q (w 0x21bc3d783ef0906 0x6fc05a840318fe 0x360c2f541bf8256 0x4ac0df883b07de) (w 0x1a146fa8dde8257 0x6fe2048459089e 0x394c201c05914b5 0x135424d84971c0e))) (q (q (w 0x286439381bf0816 0x1d3c3a8875712e6 0x101605883bd07de 0x7da21dc6d30255) (w 0x7de37c864f07de 0x1b9c36e81450b45 0x6fc2bb87a906a2 0x35ec2ce8459089e)) (q (w 0x181c1f7840502ea 0xc4c1de80f103fa 0x303c4ca8bd482eb 0x5d60fe849d02ea) (w 0x2cca0dfc91b11f9 0xc4e1d983930aee 0x4ae09581f70875 0xfa0fbcab31065)))) (q (q (q (w 0xe601480390256 0x15cc726403f94aa 0xf6403f83848257 0xe4e2b082ef0916) (w 0x137c74c8d071bc1 0x237432288af0906 0xfc3f38b5b120e 0x378426f43d98072)) (q (w 0x10ee0a2822a880b 0x2a0a114c2291c89 0x25e41194477818e 0x372c4788e7889ef) (w 0x8bc4ee893d17e6 0x5bc2a2854305ca 0x13a439b8643139e 0x225447983ef0296))) (q (q (w 0x15c441e885703fa 0xf64014803911fe 0x181c1f78222845f 0x372c18881ce8447) (w 0x1bfc48f893d084a 0x2b7c6e541cf8ae2 0x1b6c3a1846b0aa6 0x11ae1548e230cce)) (q (w 0x15c333816d0311 0xc142a983450e86 0x284c3a984250b2a 0x1dec3be83af0d4e) (w 0x11ac6558b010f02 0x103c20682d506d6 0x9fc13c8223039e 0x7f430383ef0502))))))))) (q (q (q (q (q (q (q (q (w 0x3bdc212446b8ae2 0x1c7227cc91f127a 0xdac27c86c70d6a 0x63c0e7840f081a) (w 0x7f430383ef0446 0x52451244f98ae2 0x1e7a27bc63109ee 0xebc094834500ee)) (q (w 0x1d4c2128d7b060a 0x38f435a86bb123e 0xdac22a84f70552 0x73c207840d05aa) (w 0x23cc30383ef031e 0x15c445781fd112a 0x8bc23584f90fe2 0x20f444a88f314aa))) (q (q (w 0x23fc1ec88af10ae 0x8aa0e7c0290072 0x1b2449e89c11516 0x1f9c15582c10d8e) (w 0x340c6bd422f8fe2 0x1a9c47a8759092a 0x9e41148a1f0d3a 0x11ae2b881fd04fe)) (q (w 0x63c3348e23028d 0x8bc0a287f103fa 0xfc46e848308d6 0x2d405b80b10f86) (w 0x23cc1f783d9039e 0x23fc0fe8857112a 0x51e01c883d0052 0x1f0c01f844711b9)))) (q (q (q (w 0x241c42b82770502 0x22141a7403f8072 0x46c485418f91fe 0x225447986250e3e) (w 0xfbc4d288e91036 0x237413786450bf6 0x23fc0fe8907031e 0x51c42b883d0052)) (q (w 0x32d46f4411b8072 0x25d415d8459089e 0x9e413f8313093a 0xee45ba8130831f) (w 0x3734371868f05ae 0x25342bc87051d6e 0x181c25684a50446 0x9e413f82810626))) (q (q (w 0x7f41f789a5031e 0x225447983ef0732 0x46c41e814710ae 0x63e014803911fe) (w 0x24f44e08a8b0459 0x73e16086c70d92 0x63c47f81fd17ca 0xa442b883d0236)) (q (w 0xe408d87f10072 0x63e03188968237 0x15c41148a1f16b9 0x9fc13c803f0616) (w 0x51c0fe889511e6 0x2dc01488ff107a 0xe442b811b0162 0x88e44283b4807f))))) (q (q (q (q (w 0x1c443a98ae7126d 0x298c2b784951216 0x111c14e89d3178a 0x88c46e86450906) (w 0x23fc0fe881b07de 0x21c42ed80b50f86 0x51c41e8029120e 0x88e01c88570236)) (q (w 0x15e411581450d5d 0xab43178a8b0cd2 0x247c49e89c11bb6 0xaac16086c70d92) (w 0x2c43f381fd095a 0x225441e88ff016e 0xa401f83ef11e6 0xe442b811b0446))) (q (q (w 0x8a610c8b7c807f 0xcd2117c25b1365 0xb14174427f84ce 0xaee2ed8e04855b) (w 0x1a0a174c5dd1c51 0x292450a434f81e2 0x3ce13180f2876b 0x28ca1ecc4671a15)) (q (w 0x14bc71a44478a5e 0xb1e16385a488d7 0x4aa09cc5130271 0x173c20d412b8a62) (w 0xa6c06b8489047a 0x7244c585688537 0x13ec67582ff0c42 0x170420c837b0bda)))) (q (q (q (w 0x179c2de847b0c3a 0x98c1da44f78c9e 0x13e61328c78876b 0x352a2a1c2650ff9) (w 0x4b473d45518a3e 0x9642eb8c7511c2 0x158c12c87fc8ac7 0x16fc09c45638072)) (q (w 0x150c43a4139997e 0x1f8a2b1c0390ac6 0x35ea2c1c3ef18aa 0x1bfc3a6840d09a6) (w 0x4b43e0857114ae 0x33b42a8849d07de 0x15462eb82591cea 0x175c2a88c751d41))) (q (q (w 0x15462b1803904b2 0x3240978c770f1d 0x894502812d0f5e 0xa9c235458790c2) (w 0x1d4c1608dcb0b2a 0x1c141c386cf127a 0x103474d87090dfe 0x1134237847f039a)) (q (w 0x9dc14981fd0ae2 0x27d4562886f1b86 0x17b470c8a870b7a 0x219c3278a0518ea) (w 0x108c3fb88610b0e 0x2174313822507de 0x73601c85630aa2 0x3b8463f812d1065)))))) (q (q (q (q (q (w 0xe411281cd104e 0xcac5278a80839b 0x336c0c18582870f 0x49c3d2418387de) (w 0x2bb473a846b825a 0x2af443345519cea 0x31fc2c3c5510b07 0x2ab40c183868b2f)) (q (w 0xfbc203858d0272 0x17b41e6830b0656 0x28142c3864f0b2e 0x37ca0c1c22507de) (w 0x20d21c3c3b900b6 0x20ec4b981390fc6 0x127448583990e1a 0xf1c19583ef080e))) (q (q (w 0x4e60c1882704b2 0x7320c1c3d31d5d 0x4e601c85630272 0x25540e6c8a90001) (w 0x190447d89c2878f 0x7322b1c3c7079b 0x2f8418141cd8a4a 0xbf428343038c9e)) (q (w 0x2af46eb8ab485fb 0x161c69988668b0f 0x7360e682670606 0x309c00043038272) (w 0x165e47d80008b0f 0x1f8c38287290b0d 0x22c3c3ef05ba 0x174c32089f111c6)))) (q (q (q (w 0xc0c13385870b2e 0x360c46b45878272 0x21ac6e98c7f11de 0xc0c2c383ef0002) (w 0x193c5c241398272 0x17f42378dc28607 0x168e163850e8b0f 0x4e4479810f0235)) (q (w 0x169673a8b1a8237 0x16ee4388e7504dd 0x373208dc11b0272 0xe1c19b41398772) (w 0x375407e43878666 0x101609284048bd7 0x390c312c4bd18dd 0x19144578e99080a))) (q (q (w 0x17dc4d0440591ba 0x160c2a880388bef 0xa40ba88fe8aa3 0x20f408d8857028e) (w 0x51e2d288708053 0x154446e89070052 0x189c2a182228053 0x88e2a88a5482eb)) (q (w 0x23722a1c06b01f5 0xa6014822302ea 0x29fc07f8b8902cd 0x31d42e18847047e) (w 0x2b4211826518fe 0x5d601c80290236 0x2b12111cbbf070d 0x31fc43a8aad074e))))) (q (q (q (q (w 0x13b4132864f0bda 0xe401483ef02ea 0xa6014803909f2 0x212201cc0b50f5d) (w 0x1ef20bac7b5016a 0xa42dd4387816a 0xc5c1a74029807e 0x2b45678028807f)) (q (w 0x163c3f943a78236 0xf3601483cd0ac6 0x13e65f0886b0001 0x46d2869b11dd) (w 0xf1c27c851b0a42 0xa4078817f0236 0xe9e1d3870e878f 0x12741de8ccf181d))) (q (q (w 0x14bc29888d711de 0xa41d385518002 0x2941e3864d079a 0x368c6e140a58052) (w 0x146c2de80b50002 0x2e1463a8c790e02 0x294266864f1bca 0xa4133811b0846)) (q (w 0x95471589bc814b 0x13e432685508237 0x2944b283a70b2e 0xb7472d42558052) (w 0x23bc47183bd0616 0x4297853311ae 0xe9c12a851b0a42 0x73401442558052)))) (q (q (q (w 0xb7461f8738839b 0x429888e31a56 0x193c4a98703039a 0x294131840704aa) (w 0x7cc35840a58052 0x43c01441cd83f2 0x1e8a014c0a511e6 0x1e445640a58246)) (q (w 0x270448c8c66821f 0xaac3e642558296 0xf1e32785e2874f 0x26e21e6c5fd1119) (w 0x108227cc0c307fa 0xbe45508551805a 0x17ec44489368ac7 0x2661ce80988b1f))) (q (q (w 0xb322cbc2150459 0xbdc1b0800f0026 0x1a0405c45a585f2 0x1f2a05cc0f10cba) (w 0x8043c545bb823e 0x47c3f2463183fa 0x2fc067875e8c6f 0xb441668d748cbb)) (q (w 0x3c004801306c2 0x1394092876b07b6 0x199e328847b1326 0x19a64038dc50465) (w 0x8ca33dc2ff1ae9 0x15c056818b1412 0x20aa340c10101fa 0x1a440984035806a))))))) (q (q (q (q (q (q (w 0x1a464bc853c8d07 0x106234dccc10bd9 0x24cc58d469d87f6 0x1742361c8570d73) (w 0x4fc0a0836107f6 0x2bc41688270827f 0x130c0098009001e 0x4fe76e85fb027e)) (q (w 0x21843c7805d1651 0xb5462e8ab1104e 0x35342d4842107da 0x38040ed84890196) (w 0x147c290826b056a 0x36ec2e985e30a26 0x14f20a0cde7092a 0x1cac52e891f1072))) (q (q (w 0x52c1408ce50e6a 0x2ab441387af10c2 0x210c28f85210b1a 0x3104310853f0912) (w 0x12541d4839d0282 0x3b7409f85811bce 0x147c289876b09d6 0x133421185e31b76)) (q (w 0x4fe62b85d30bf6 0x5062ae81bd0b51 0x29d20edc2810f5d 0x317420c42718346) (w 0x28aa1cec61d19d6 0x297448f853d0b72 0x178a261c7350e56 0x17041ce44eb8a3e)))) (q (q (q (w 0x99434d439d8b7a 0x1a6e68e82328abb 0x5360a682e109e9 0xb8623d8ceb0cf5) (w 0x8da33dc56f1cad 0x20544cd8a290b8a 0x8de28985551906 0x69440685c705c1)) (q (w 0x32043b0455588f6 0xd8416845c588f6 0x1b4e25e84e286c3 0x107a36dc05d1a31) (w 0x95612a861d015a 0xd12102c205035d 0x16c41cc441f80ee 0x122475d439991ca))) (q (q (w 0x15cc188894e8df3 0x1c0e06584208e03 0xd2a383c5711b95 0x1c3e17880790a3a) (w 0x399238cc5311a55 0x15fa38ec52f0a62 0x34ac5cb86ab03aa 0x64175457f8e32)) (q (w 0x380a00cc3390666 0x2842175c0190daa 0x2416846ab8a3a 0x12b42d8890a8e33) (w 0x1d0e49e891f157e 0x13921a7c3f7069d 0x223a1fbc47b0aaa 0x33c689476181a2))))) (q (q (q (q (w 0x17ec32285a08ed7 0x5ac5ac45a188f6 0x24f47794775868a 0x14123c9c57113ba) (w 0xd3a3d4c16305f2 0x2afc485842b182a 0x17bc38687390ef2 0x956185861d04aa)) (q (w 0xd3a0dfc1bf19c9 0x242c2158c1500b6 0x1d0c71982b90316 0x130c353891f13ba) (w 0xc2c0a587350e56 0x1be412a42b9893a 0x193412ac2d50a7e 0x21bc27a814d19ca))) (q (q (w 0x52c24e83990572 0x2184434887509d2 0x1844338843104e 0x4fa030cac91b5a) (w 0x53412a413f8c9a 0x127415c8a3919ca 0x13a40a5813f10ea 0x219c421882710c2)) (q (w 0x19346dd858d155a 0x186030852b0a52 0x132a09fc49d0731 0x136c2e382e106a6) (w 0x11ec2aa85871b86 0x28e41988d7a829b 0x1a9c48c874d0316 0x18f43a0873913ba)))) (q (q (q (w 0x23fc0a5857103fa 0x193c474883d120e 0x199c21185a1029a 0x199c294414d80c2) (w 0x62e327839d078e 0x18423d814d115e 0x5340c58856829b 0x2372030c06108f6)) (q (w 0x1842ae80610d72 0x51e0a388dc829b 0x62e0a680610c9a 0x106a0a3c14700c1) (w 0x2b542e0898f0c32 0x14a40a380d104ca 0x51e030814d0316 0x1840a387610cce))) (q (q (w 0x18ac13b8b9880c3 0x15143748e230582 0x372c1dc83b30a7e 0x1d343be8d7b0b2a) (w 0x1d044ee873d0d9e 0x241c0fe85710c7a 0x22bc474883d11fe 0x1944322889511e6)) (q (w 0x51c23d80610c9e 0x51e16e872c80c3 0x8e41018acb0329 0x1d4003807b02b6) (w 0x49c3f0414d84c2 0xef438e418b91ae 0x16e44e7425591de 0x9860a582dd19b2)))))) (q (q (q (q (q (w 0x3024394876f1545 0xae629a852f0296 0x39aa170ce470491 0xfe42184331924a) (w 0x21ac12f88f2869f 0x62c63c88f2873b 0x1f820c5c8fb073a 0x149441b439d8556)) (q (w 0x2f5412a81fd1152 0x125431744c391de 0x13d612482e9054a 0x24f41ce85351251) (w 0x36b447784c30e9a 0x97c63f8c9911ae 0x350439886ea873b 0x177412685cf0442))) (q (q (w 0x2e92261c25f01da 0xa940b585310a66 0x3384286452b8986 0x14ac24a8433060a) (w 0x3b429985310a6a 0x130e26182a502d6 0x214c27a83310ef1 0x23dc261824f0432)) (q (w 0x1774298825f073a 0xcc643588f301da 0x62a1cec2dd184d 0x30220c5c8c90662) (w 0x14c40a5894f13be 0x130e0fe8b268663 0x2a8a286c7690f59 0x47c3e2452b8a7e)))) (q (q (q (w 0x3a0c22b80b88a6b 0x2e607886630dda 0x155646f86531201 0x161e210876b0831) (w 0x1ebc2d0c11f0fa1 0x47c3e0461d84be 0x93c0c88d328d73 0x19437a822101ca)) (q (w 0x97612e85d700de 0x2ff237cca0718f1 0x1c763038baf127e 0x6160c28e390455) (w 0x226a396c5bf1441 0x11bc26f47618c8a 0x1dae02982528ed3 0x1fc642580291099))) (q (q (w 0x30323f9c31b0861 0xb7460647f79232 0x20565e58df6901f 0x31ba3f9c4b90fe5) (w 0xa43d848178972 0x17645ed47b1985e 0x211e25c8d1a9073 0x18ba427c4b50ed1)) (q (w 0x3732317c4a10aee 0x26a436c28504f6 0x23ba43fc3e50416 0x12ec730488597aa) (w 0x60427948878bb2 0x1de43bd89190e76 0x13a4601857115c2 0xa2c21d41818a82))))) (q (q (q (q (w 0xb3c16884308877 0x222e09387ca9113 0x226e432802910c5 0x154e35887470aa5) (w 0x31fc3a3c127116d 0x23263298ca6913b 0x9dc46cc98d0479 0x89415586c5023e)) (q (w 0x22f410c81fd0fb2 0x22e445d863c91cb 0x2b54472882f0a36 0x230c63f88c10bae) (w 0x232445e825f18f2 0x9dc14388d891cb 0x150462748d9844a 0x312c45c8bfd105e))) (q (q (w 0x2d8447288a10a32 0x31e446185d715aa 0x230446c88c9117a 0x236612f821918fe) (w 0x2e74127804f0ff1 0x31e446c88b501da 0x1fe610c825f0bae 0x1fe446ccad3116d)) (q (w 0x239663c88d88ff3 0x5ea44ec89d1181 0x194c6dd48f7809e 0x402488c8d911f7) (w 0x1d1a12ec25f04ba 0x22d23a3c25f18f2 0x200c24a84ad086a 0x200e14182c0886b)))) (q (q (q (w 0x1e0436781fd0556 0x20bc3fc884b1806 0x230c21a8911117a 0x175c12f825d0e8e) (w 0x1b1212ec7d9113a 0xaac417843583fa 0x31e46d688c30a36 0x1f6448888bd04be)) (q (w 0x22dc63f88c10506 0x1d1e3fc884b15a6 0x1d1c38e86f91185 0x22dc63f88c10506) (w 0x3b445a87d915a6 0x212c48888bd04ba 0x47c3d6425d8ff2 0x1c7612f875c8df3))) (q (q (w 0xada3a3c6471315 0x443ae85d704be 0x6b40d4800d000e 0x1c7432389e88353) (w 0xade6d6875c835b 0x6a640d86270351 0x1c762e98641091d 0x202a3fcc5f30255)) (q (w 0x1f2c6db8649024e 0x6a438d85d30eba 0x44003800d1036 0x364af84b0800f) (w 0x1372008c4bb1071 0x113430a41a987ba 0x329421b44b18842 0xfe42ee80ed0fa6)))))))) (q (q (q (q (q (q (w 0xb5427784b09037 0x20e618483328963 0x48c3b2489d871a 0x12044f649118f96) (w 0x24860588e5e9237 0x2bda496c39b0649 0x24f42b88e0f18d6 0x116c0a38cba9267)) (q (w 0x151c48a4937877a 0x317c284491585ae 0x16bc5e4494b8a16 0x257623e8420929b) (w 0x16524afc3dd09c9 0x15042b885f101ea 0x12d423684de81eb 0x2596076875c92c7))) (q (q (w 0x259421b85d5112d 0x1c4b2c2d1059e 0x25d6229861092df 0x2452196c32d09e1) (w 0x1464510491588c6 0x217c6748c2112f3 0xb341af82d30b1a 0x181c003835506b2)) (q (w 0x261e23e84189303 0x1ec24cacce90de1 0xb344c087171aea 0xd541ac896f05a2) (w 0x1c124c0c00706be 0x25362068a69129a 0x1ec438b89791329 0x25bc16682d30b1a)))) (q (q (q (w 0x1c1af835506b2 0x1ab42d78814932b 0x15040a586bf1582 0x163430389790de2) (w 0x1074056835505a6 0xb341688419089a 0x2e4a356c995000e 0x106435687170912)) (q (w 0x37c416882cd132a 0xd7c1aa83591302 0xd7c6718897000e 0x1ab6003835506b2) (w 0x217c2928079068d 0xb3c16686ad0dde 0xd541ac835f19c6 0x2bbc37a46ad800e))) (q (q (w 0xb3435fc6eb0166 0xd7c4b78c2f05a2 0x1d8c003835506b2 0xb3457748158d5a) (w 0xebc20f498185a2 0x1bbc1e188fd0eca 0x2c643028c791be2 0x20542c682cd12f2)) (q (w 0x1d8c12c82190ba2 0xd7c67185d70d5a 0xb3c168835506b2 0x1dbc3a982d3000e) (w 0x8642e885ef1582 0x1bc42a0875d0bae 0xb4c2c6885f12f2 0xd7c67182d1059a))))) (q (q (q (q (w 0x1d8c003835506b2 0x18121e1c6070d5a 0x99458c860598f2 0x181c4bc86ad0ec6) (w 0x2054166858d05a6 0xd541ac835f19c6 0x175c7084765800e 0x116c6f887650eba)) (q (w 0xb3416984190dea 0xd541ac835f05a2 0x11343568763000e 0x1ec21e1c8970786) (w 0xb341e1871715de 0xd641af896f05a2 0x1ab43b1800706aa 0xb4411286be8787))) (q (q (w 0xd644b78c2f059a 0x1ab6003835f06aa 0x1f2a35fc0071301 0x1d9622d88cb093e) (w 0x25bc61783c307de 0x1c1af835506b2 0x6ac13a8cc6902b 0x1ab440a8df10c0a)) (q (w 0x1afc3d887170dea 0xd641aa835f12de 0x175c10c85d104b2 0x9d6169800705a2) (w 0x1d722e8c25918f1 0x4377427584ea 0x30bc37580008c0b 0xd7c1aa835912de)))) (q (q (q (w 0x15ac2824001800e 0x70c59046ad82ca 0x20566fe85050d7f 0x92438d82a50d89) (w 0x68c0bd825f18f2 0x7f46748c210d5a 0x1d7400086ef0506 0xb34169858d1be2)) (q (w 0xa438b82750ec6 0xd541ac896f185e 0x606e800706be 0xf0c01487650e2d) (w 0xd644b78c2f07de 0x4003835f06aa 0xef40a388088003 0x1bac6748604828f))) (q (q (w 0x25bc61780290e2e 0x1c1af835506b2 0x6ee0dd81c08c0b 0x70620782950459) (w 0x11340a187fb1af9 0x2b405b8815030a 0x3b8c14181fd0382 0x25cc492873d1752)) (q (w 0x1c3438886a714ba 0xc2c38f81b10e2a 0x288428d86ef0d5a 0xb0c37582d30b1a) (w 0x9d43b183ef059a 0x30bc01487170786 0xd7c1aa835912de 0x1bc2000c001000e)))))) (q (q (q (q (w 0x9d43b180010c0a 0x6162dd80148003 0xb4400086f5130e 0x1c6a0e0c007059a) (w 0x37c44b78c2f027e 0xd7c1aa83590382 0x397214ac3c3000e 0x70416882cd0c0e)) (q (w 0xd7c1aa80010dea 0x19047124001800e 0xa5400087170bf6 0xd644b7858d0382) (w 0x3482000c00706be 0x444b41c18ae2 0xb4e25a8d34852b 0xfbc2058a2d1c3d))) (q (q (w 0x103e32287688787 0x2cc22ddcdb91441 0x1072302c5b10b5e 0x181430646ad819e) (w 0x1d9607489e48c0b 0x1da607280e90e95 0x1d2a3fdc0d10479 0x2404c06b00c6)) (q (w 0x2fc40098c2b0012 0x49427284b707aa 0x1072000c64909be 0x3aca27ecd2909fa) (w 0x16e45334815924a 0x8c633a82310b66 0x27044928aa90a79 0x20564e088148ceb)))) (q (q (w 0x223a4c0c45b1211 0x32142f1488f8b8a 0x24d42e085c706f6 0x102a1bdc41b0842) (w 0x102e4b9891912e2 0x322249ac2651c15 0x8d649a823504ca 0x25c61fe8cb30e35)) (q (w 0x32bc4c3cdad10e9 0x8d40b1897115de 0x8d649a81c304ca 0x2bbc6948acd05fd) (w 0x2bfc13285e90b82 0x99411a815d02b6 0x241c42d88c3133a 0x46b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9408961005855583207625),(3,163),(4,119860593524869),(6,2150173131189928875084353894891550),(7,119860593524871),(8,1148557009174143191),(9,119860593524883),(10,702641815212294172),(12,812186592452325406393152118854),(15,990895282651840645),(20,16979255381),(26,51178016225478991900676069276831260692),(28,819740899793084437),(31,3210053240893223354372),(37,13825794191),(38,113263121064079),(39,12349399175),(48,9335079439123485098071),(54,7674750854955835465861),(64,66498963638429799104528517),(65,66498963782544987180384389),(67,108313439240333),(68,8154397711225463095432),(71,7674777876554807648392),(76,8228180198764080906376),(78,135120634614169604),(82,139647641436191),(84,101717107875892),(85,8080475631340185878675),(89,761166616981053492),(92,2535563671855190644012429787316228),(96,846777897163399315),(98,1026937826452086931),(105,6936804533563372576901),(106,1031445275242373253),(112,172884213733421723996520405304915253436447),(120,67),(121,76171514145718367237251220),(122,4686036006804832878640),(131,89162190343223924555874370),(135,1080956828496298056),(141,574473094896295818595895672964),(144,10470162529),(146,140752589652175),(149,34156249986663390040768556),(153,15089819494550180372486),(154,1153061707440685271),(155,563003285439946772),(156,172882219891447854267765631997890252881964),(157,13422362653),(158,1148557009912299708),(159,572019281593294921),(160,77380587593335930254500013),(163,37783101282034714451451974),(166,815244451823886469),(168,9371648620261259255829),(169,10773348923201055662084),(178,810742502202318980),(179,1026915284316102788),(180,1026919682631049348),(184,32038674249289998237229062),(186,7379508363184359145493),(189,95668787273862),(190,100067437764742),(192,4686036006804833157161),(193,68010121075103512023670824),(194,85771705958532),(197,876630),(199,1116972981668618372),(206,136904567234657),(208,1769972931565568044),(210,77380587633869427754893521),(212,1013431976714674321),(214,9408961006400036716676),(215,102266259734690),(221,1031448572636569773),(223,4169450604948820926500),(224,13208440776057699360841),(230,1842034377115516977),(231,38386863039906499495591956),(232,14094753694022032130095),(233,309519165702432890982991708228),(235,130870278536229392593764366),(236,70124486759215669168898182),(237,100066027610165),(244,16108085391),(247,1387177408666705956),(250,2271892347914856037619194541916176),(251,15033761832),(255,4169450589554852831249),(258,8892168410377017901201),(273,3657476037802967030885190633887544271446360070),(275,508965587604021296),(276,125906363785349),(279,104465886945415),(280,37782326446705681499455508),(282,1144005023517802548),(283,77380587629366377950445736),(284,6789217066326187851933),(285,1112492474403037348),(290,136904567234743),(292,855785096552431766),(296,9076653869361651949718),(298,1657456611449118793),(302,136903426236500),(304,30528992889953937791459348),(310,1135011022027194523),(311,2031772),(312,12819284141),(314,9187293780513253261425),(319,136902687924374),(324,11363433064927097757716),(329,1139514621721690274),(330,80273342496881),(332,136905305301104),(333,1139527816062607517),(335,860291444757594268),(336,138551150149807),(337,1121531562514907305),(342,30225949719762040749342724),(343,7748667831708851914846762539794462),(347,1121523860363067524),(348,563008784071827497),(349,77078245444448234050519202),(353,80273342496835),(355,32039855025575894636969988),(357,196821105123395),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,9076811514592211124359),(368,62267059304103678118912150),(371,14315051745353585434628),(372,8191322743814277611670),(373,3657466508899914249398273591088798048700645442),(374,990909029768831124),(381,1026937276964864197),(382,584377824689800799288105926788),(383,1026932878649892996),(384,1026937276696404100),(385,1139547610493493417),(387,74961813274545293651157012),(390,12617964804669790478343),(393,4685981949314176983088),(396,12027664488512367419398),(400,122060220784775),(401,117661570236615),(402,113263121064070),(403,117661167575174),(404,117661570228358),(406,107598382897339361682595911),(407,1153060607928934588),(408,481940690163900457),(410,110513268007062),(422,140754200297568),(423,1108007568553976006),(424,15053020595190753755202),(426,923326993851793540),(428,932334193106534532),(430,77078319244940828349309135),(431,986377388634980484),(432,65894242622850078675615876),(435,140754200428656),(438,9445872513899338244253),(445,77380587629365827590594708),(447,1080994217999442092),(451,8412417914134711410709),(454,196819158704207),(456,1657386792527716423),(457,9335083938325132976273),(458,1657386791655301168),(459,1121531560635859113),(460,572019281391968329),(462,1603340297994674249),(467,92367500075048),(474,9187509996730573037737),(477,123314603042287727034376258),(479,12101501001654058950673),(481,3394592769464752218180),(483,1139547611433074913),(484,8744603462786566275220),(486,77380587588826833874542796),(491,1117025213370474697),(492,4612068857384486019092),(495,8892253978219175354504),(506,1540300897656692809),(507,77380587588826834210037960),(513,99136086609449551411879943),(514,1148557009844174920),(517,126034243351505880654315556),(519,1148557008301703387),(520,309517654545131344501353709588),(527,936859236700815505),(535,64987548226602916770021510),(537,122060220711062),(538,4686036006802215632937),(540,1013428127551529110),(541,11363757328498919055401),(542,15053034108739421585474),(543,17181909089),(544,140754199838760),(545,1144037465621504206),(547,309519165997544756919495245870),(548,140752589643931),(549,9408852908469007302810),(565,1278049),(571,990895282651799685),(583,77380661434359820815155374),(588,119688342092277903713206338),(600,940898810617582739228304310309),(601,2555846082366163931527589801771038),(609,4169459615997574561833),(610,139653010940118),(612,1148554810352246968),(629,1153058410315260105),(634,945851176566060885467527635054),(635,1139547610023633080),(636,139102516387987),(638,8597142120531425009812),(646,12080873524),(661,1711498158918287413),(666,138548935098399),(667,1724939136999809097),(668,139654017376430),(669,70126110207823587592184006),(670,11363649245956354228265),(673,82473305383045),(679,277331515939669825596911108140),(680,990909029164556421),(681,307042076882518952194490089516),(682,9482761497890326970464),(686,1153058408100176040),(689,8560320698775479427205),(692,1080994217999302828),(693,1135039063399170220),(694,1135037413527748780),(703,59485508672314142920595023586627493954),(705,1835190),(706,139104932995255),(707,70126147137343280272277672),(708,131957436039342),(709,139654017433774),(711,1153061709319733421),(712,8195039380925048233427537897537589),(715,1387141674538803220),(716,1121522214786891816),(719,140754536046718),(720,1490973),(721,7261365111017629898738028647694340),(722,1031444175731146949),(723,17046929534),(733,76171182117838041390915780),(738,77380587629359780612186260),(744,1148554809278128309),(754,945824577910232236332455313452),(757,1116993873194958982),(763,2576170584952838601561957374214188),(764,10920963408737201324040),(769,4686035992509906731039),(770,114852565035852490252918857),(777,309521885785527021148983107625),(779,125354795368545),(782,16711622812),(786,1153061707440578761),(791,14093884491595690663998),(792,92368641335345),(794,9445881521099935432926),(795,16107044893),(797,1153061708313116862),(798,13208440776057900687433),(801,4169459615997775708196),(814,1008923424519667808),(815,8560253131035562279046),(816,1769950938648330244),(817,1787965337157812228),(818,3726665691837676298313),(819,139104395993301),(820,8458527442285725207711897794977828),(821,3318039),(822,1842008532686258180),(823,1139547610023165980),(824,15385147558008749203476),(825,4612100396326377136148),(826,126035128835757662777286697),(827,4169450593402741030960),(828,4686035998007800537158),(829,13209409119246548131913),(831,1144053410284970110),(832,55616121995740172823896100),(833,1842025026166161424),(834,12101455965657785245703),(835,1134989028035821620),(836,72543223797123918272233608),(837,3318043),(839,3318049),(840,30527664611779644701933609),(841,3219749),(842,3252517),(844,3252519),(845,1607818055877165076),(846,120960977641668),(848,1445681871416770568),(849,3481897),(850,34155733401264832295256072),(851,3547433),(852,14352044320389790793794),(853,8449626716386238996644),(854,117112082825349),(855,1819512527466643500),(856,1842030525603495980),(857,16107962480),(859,1031445275242299525),(860,131951865233439),(863,990887036851560596),(865,9445872512798751989812),(866,4686036006802215632944),(871,3547457),(872,3187015),(873,1153061707440586959),(874,3252549),(875,3252551),(876,3318087),(877,1333105624627838993),(880,38387564128778437632598024),(881,3481929),(882,17047486590),(884,14942340130748496445506),(885,80273342496875),(886,14610298737421724516418),(887,756685010740740136),(888,1026900988382969956),(889,900800198816596040),(890,954843394345042004),(892,98966515908639),(894,1914099668205010992),(896,1612350795784314959),(897,120960574849181),(899,1720444884227940439),(901,15348082927576656674823),(903,1031441426616492201),(905,3514711),(907,1134987379439861884),(908,65894242622850079749456006),(909,1143994578694602878),(910,9408979025202901401774),(911,1540278906820042774),(912,1080944183911415920),(915,3514721),(916,3481957),(918,76171440408285519812329668),(919,3449189),(920,12349259909),(923,4058738588918745473062),(925,3449191),(926,3481959),(929,1860056470931447839),(930,2271899778577775274351287710793772),(931,1148554810352017592),(932,1117016417478754461),(933,963850593599782998),(937,3481969),(938,76169374120719644240347284),(941,71335072983970160288530573),(942,100065357119620),(943,1008886589873487968),(944,77078356133921527447609550),(945,810728206269186100),(946,1148518522441506951),(948,963870935705747542),(949,74356280566225577106915463),(954,108206535606375262758961250),(955,309519165997544756919897989124),(963,1153054010859307153),(964,7933045808784207134888),(968,77078356138425126470566036),(969,15237582624165011726398),(974,131951059410985),(979,1153054010859290829),(980,8707894651364685815941),(984,9335034403677772824780),(985,76472860084835697019748486),(996,1013427028240867476),(997,80273342496798),(1001,122060220833975),(1002,118207634505758),(1009,12544240880419607224340),(1014,138554573168781),(1016,1139528367697461300),(1017,9076811512392852299977),(1018,1121518367436087446),(1019,229255422976068),(1020,309522188459762320574771576876),(1021,959370087072440498),(1022,140204713124024),(1024,1148550411231920335),(1025,1441220604396478512),(1026,9408960992110882447510),(1027,15385039458423552778281),(1028,963850594338021462),(1030,1153060607123661005),(1031,1603340847750488137),(1032,138548934582325),(1033,51177427936563469212387987540404125700),(1034,15385147558008749203492),(1035,1153045214095073481),(1036,1121523864859746468),(1037,968391031296286854),(1038,968382783885336742),(1040,1121514518138241171),(1041,1117016417277452433),(1045,51177427936563469212387987541813526534),(1052,1477224663544832068),(1059,1153045214095073425),(1063,1153060607929049303),(1071,136354073264332),(1078,2576175536713622981926657091674158),(1084,887309742778802308),(1085,1121528813736091831),(1086,136351724003460),(1087,8892235962170593083528),(1088,4612194980714644938793),(1090,202326246514736),(1091,1148557008301646014),(1092,74357129229031411410845828),(1093,80273342496865),(1094,77380587633869427754893516),(1095,77380587629365827926139028),(1097,77075810226508334890238102),(1099,136349240836228),(1100,886464203772174832613747662885),(1101,139102583947446),(1102,13209345991335188439108),(1103,13577366650332836864017),(1109,1720444884831969359),(1117,1616862093603905637),(1124,1121528813467394229),(1125,34155733495852522185310281),(1132,15034122324),(1138,1148554808405721172),(1144,210015244632123),(1146,1860056472676450342),(1147,101166748074151),(1148,1013431976714641553),(1149,136905372737719),(1150,1657386792527724585),(1157,1540282755446358089),(1158,1540284404713799759),(1159,1720444885033271358),(1160,80274013601924),(1161,779213455781740692),(1162,114860497212371975625351241),(1163,1720444882952806462),(1164,3416421),(1165,1013431975708008605),(1166,1148536116574019782),(1167,3383639),(1168,14647097636781151133702),(1169,3468379739161714933768),(1170,3416445),(1171,1589839396126556220),(1172,1720444884832100414),(1173,1153061708313116883),(1174,114912388505734),(1175,8117549263472565567628),(1176,1540282755446104086),(1177,8377090783557078043459013709586502),(1179,37783101282034715055530057),(1180,1531274456680013844),(1181,1148541614467727510),(1182,3383679),(1183,3137917),(1184,4686035995259021262879),(1185,959382182840926341),(1186,3121521),(1187,37783433377478385121067088),(1188,1148557009912430812),(1189,108210888628095210616373320),(1190,309517654545131344502293037076),(1191,196819964174406),(1192,120960574963893),(1193,1153058407294894249),(1194,140754200109225),(1195,3726656681889508171798),(1196,3121473),(1197,9445854463210032070728),(1198,1013427027301343380),(1199,1153045214430601361),(1200,9445818456959444811977),(1201,1153045214363574485),(1202,968362990125498500),(1203,1544781406935744532),(1204,12415565864),(1205,37783433282875301464260644),(1206,999917328266281095),(1207,118207298977924),(1209,3416405),(1210,14020088513048997437500),(1211,8707894651363880632489),(1212,623997044287571273169042481348),(1213,3449173),(1214,7933005284632488460420),(1215,1013427028241260745),(1216,9372080965826292457557),(1217,1153058407294869673),(1218,3137857),(1219,139654688735358),(1220,37783433377478384651042854),(1221,1153058409979388088),(1222,81919253839900),(1223,1112492474403037332),(1224,828761847775805576),(1225,1153054010859290825),(1228,100065558036532),(1230,1143996227424780340),(1231,1607847196626649136),(1232,262470492037476332793191841836),(1233,140754200223928),(1235,1441214007326769193),(1236,5571488736138276519967),(1238,136904768676024),(1239,120960709206164),(1240,9408695262688423854230),(1242,900818887359651892),(1243,16913268860),(1246,70126110207819738898301060),(1247,105015844151461),(1248,3416373),(1249,1157518020081016917),(1250,9445872508950931939516),(1253,25692699239112873404039188),(1255,30528992889958886600376340),(1256,15033860148),(1257,1148522920622260386),(1258,3514709),(1260,5111761501465225093724939937620132),(1261,1153060607592603709),(1262,3383655),(1265,950360688727212182),(1267,15384967400829514850324),(1269,140752589553757),(1271,110513268105349),(1273,9224371956933029240979),(1275,139648111247486),(1276,3121509),(1277,37783433282875301464145940),(1278,959379434061930644),(1279,14362574934),(1280,110510986133649),(1281,14362091606),(1282,16711622708),(1283,136903426252884),(1285,101165137199125),(1286,101165606961285),(1287,3121495),(1289,3449175),(1291,1724930340168548422),(1292,3449161),(1293,9445881522749001547998),(1294,1878069772278267964),(1295,262463237744544753136515039236),(1297,623994324093810174514053849224),(1299,1603349094557589540),(1301,12618144956902162448454),(1303,26297272892449869982629908),(1304,9335097462319832735945),(1307,9408956494009484419229),(1308,1603336997244936233),(1310,633901471333153050184327495884),(1311,1148555905367113890),(1312,1711436586065731629),(1313,14020088513050473570349),(1314,12544240884268099321929),(1315,3121493),(1317,8855464086055177527368),(1318,8412616116498780954676),(1319,1026930678417760325),(1320,14020088513049064480837),(1321,1531305793096949828),(1322,2031713),(1326,3547445),(1327,1121496924677243028),(1328,562996686222671901),(1330,12101573072442572193860),(1333,940942028867029695485570678852),(1334,851279847053607069),(1335,15385147558010427047996),(1337,1157562001888608368),(1340,10920981453922841731110),(1341,1121499673590669445),(1342,756674562896945192),(1343,828761849185280148),(1346,1121499673590669476),(1347,1121528813467541688),(1348,309521885785499995704404811836),(1350,12544222866021097775172),(1351,229259248238693),(1352,117656267702335),(1353,98964569841716),(1354,9445881522749001547966),(1355,13209192868947253592087),(1356,819740900598718549),(1357,109959686193215),(1358,17046683745),(1359,12214853695),(1361,1711436586065690677),(1362,1108003719927218271),(1363,7674638263315883761806),(1365,1153058407294886057),(1367,16912449633),(1368,936835043887792261),(1369,11275083816),(1370,13422567496),(1371,16107044961),(1372,1179745),(1373,74355948497810652570984616),(1374,1491041),(1376,14020088513050473963612),(1377,1008928926910300366),(1379,101165137297417),(1380,2031840),(1381,6494042135699504857224),(1383,136902687924372),(1384,15385147560759206117436),(1385,14227873876),(1386,136905708339381),(1388,37783101282031965672456265),(1390,139648446742625),(1392,4686036006805302919216),(1393,1711436585125765173),(1394,120960574455877),(1396,309517654545131344502293340220),(1397,118211795779732),(1398,15033663584),(1399,117112082825397),(1401,1080962875139153972),(1402,4612235505416387600413),(1404,12544348967910376710164),(1406,1720444884832100446),(1408,38387564232372776082063408),(1409,38388006967750141026107440),(1410,3137895),(1411,1013431426018943123),(1412,17047216301),(1413,30528771538038851413549064),(1414,1607853794636169276),(1415,1108009218089869510),(1416,118210789040275),(1418,1121528813467394217),(1419,4058675554468357259286),(1421,16644276321),(1422,9076694401758298259591),(1426,196818151981094),(1429,9371972920119111884869),(1430,1148541614467629239),(1434,117110337675414),(1435,4686036006804832878630),(1436,1153054010859290769),(1437,101167217918085),(1439,1612358493842317382),(1442,30528513261094473547677716),(1443,140752588628049),(1444,1153054010859307215),(1445,1153054010859249871),(1446,1153054010859167901),(1447,1153045214564933789),(1448,1153045214363574429),(1449,110513267908741),(1450,14020088513050473963580),(1451,1144052858179518559),(1457,1080981571735781447),(1458,37783433377477284535599152),(1459,60755311648188494861353012),(1460,12416524340),(1461,118211795779765),(1463,1013430327111630998),(1464,38388006967749041380261936),(1465,1148541614467629206),(1467,1612349145577234470),(1468,9408961006402586574878),(1469,1135011021691650204),(1471,140752589668433),(1472,9187491959238963527804),(1473,16644833436),(1475,196819964174374),(1476,117659959222405),(1477,828762947891413055),(1478,945894395664112099662886740062),(1479,1657394489444892720),(1480,4686035992510107738141),(1482,77075810226509984157679766),(1483,1612344197774909478),(1485,4686035992509906411542),(1486,76775866172376166591283348),(1487,1711437685778513980),(1488,1112516666678870180),(1489,123314344747336099095494722),(1491,1013424828613836816),(1492,12544348966810663952413),(1493,959382179284066437),(1494,1720444885033402430),(1495,1720444885033213983),(1496,138550680191037),(1497,633902378211998707192077582498),(1498,1135017067729715261),(1500,1130533264211607716),(1502,98966516506685),(1503,262470492295739760873408970758),(1505,7859263343234412232836),(1507,824257697989820468),(1510,77380661420849021933306062),(1511,12101573072442572177416),(1512,1032498819066746063026261762116),(1519,1531277205727518788),(1523,1612380484343308389),(1524,7674777890300112208007),(1525,1148536116574019785),(1526,1139527817807634633),(1527,990909030104211589),(1528,1013429776953188487),(1529,1612358493171130438),(1531,4685981957011295248415),(1532,77380587633858430155210914),(1533,14020097521898996146236),(1535,1711436584052031547),(1537,1720444885033427038),(1539,9408979023553701462238),(1542,195720318328900),(1543,210015244607582),(1544,63473212927221098099327446318045315116),(1547,140204444549345),(1548,114861087508179586625601596),(1549,7268863942938726662278),(1551,13134644785966536564809),(1553,118207567093831),(1554,119687788577355255106830352),(1556,1720444884026376251),(1558,65894390187793823386845316),(1560,1445725307562344510),(1561,140202431144134),(1562,37783101282035264676986933),(1563,13208868674100882423846),(1564,8412674679794329354372),(1565,122408425186410819356295234),(1566,1148554810352271575),(1569,1121528813937500344),(1570,16644177951),(1571,1121528813467402409),(1572,828761849185280133),(1573,136905708085417),(1574,1711471770639106140),(1575,14056927951404959309865),(1576,122060220711095),(1577,1720444885033402462),(1580,628949711471195463610590109880),(1581,140204444623080),(1584,1148554259522642124),(1585,16912711804),(1586,1108003719121461331),(1588,131405062922374),(1590,15301640289),(1592,4686036006805302902864),(1593,68010231742057156204273716),(1594,1139547611433017528),(1596,140204444491960),(1597,9335178533710866424028),(1598,1153058410315161801),(1599,139104932864183),(1606,74356870952120574220091540),(1607,9076626847213796098183),(1608,9335047913923944972316),(1609,1108007568553951415),(1610,101167217647749),(1611,101165607035013),(1612,1139547611097391288),(1614,7342560826347343609896),(1615,1148554810352271544),(1616,7785431311700773118084),(1617,1121531562515046584),(1619,140754199961781),(1620,1612350795582922825),(1621,1720444884227964990),(1622,851279296895164548),(1624,4612172462718655627300),(1625,12349243527),(1627,756691059061342248),(1630,7674777890300112265352),(1631,9335174032860353700024),(1633,309514329740850469241388236838),(1634,1108003720128938134),(1635,74355948497810652570960040),(1637,9076653871010986516646),(1640,4686022496006420807760),(1641,120960709206212),(1643,37783101282034714451525705),(1645,3726625153942531899412),(1646,1031445275242807497),(1647,77380144848956865694474416),(1649,981897982156275784),(1650,195720318328868),(1651,1153054010859307209),(1652,563012082606710825),(1653,120960574963845),(1654,109961632555080),(1655,101166412439685),(1656,8892344050210917433480),(1658,1139547610023649464),(1659,1139547610023706844),(1661,1044949476249731241),(1662,990909029500035205),(1663,1139534415213011125),(1664,9335065932723052249140),(1665,123709958094929),(1666,1013430876867518665),(1668,9445881516150522241214),(1670,8449545644995674964101),(1673,70126147096801536703266948),(1674,1062975419631083653),(1675,1031441426750709908),(1679,1108003719927685270),(1680,1612349146315546697),(1681,140204444623049),(1682,36875853429412795251048468),(1683,9150598490336890831049),(1684,117112082899092),(1685,1612349146516873289),(1686,196828621193286),(1687,210563859497030),(1688,950360688592978068),(1689,136904768413865),(1691,122608030015634),(1692,1121518367436087431),(1693,101553901355195060925857864),(1695,1121528813937500375),(1697,34156213174253781957345348),(1700,77380661420850671200747726),(1702,139102516822173),(1703,139102651064477),(1704,138003609215111),(1706,1324083581899038729),(1707,1031445275242733716),(1708,1031445275242733749),(1709,118209647952019),(1710,120960574455955),(1712,1031441426146295955),(1714,1044949476249747625),(1715,1144032512986611838),(1716,126035018141776923609833493),(1717,1657386792661884945),(1718,140754200477877),(1719,2535563671855448907461402672087084),(1720,1108007568822427783),(1721,136904768676021),(1723,959367887847833764),(1724,140754200223913),(1725,1657386792661942313),(1726,1711436585126035509),(1727,1720497661725851761),(1728,108314244595845),(1730,120960709206173),(1731,5192928280801204057383138422554758),(1732,1062977070777794597),(1733,1117020815994978345),(1734,110510986133639),(1735,9187478466036428816584),(1736,120960709206197),(1737,1108007568822427798),(1738,9076626847212990808211),(1739,1148554809748234424),(1740,954862087519248519),(1741,8892375602350102446216),(1742,125908377215123),(1743,110513267851399),(1744,110513268121735),(1747,968375087236456583),(1748,1144037465621381325),(1749,4686036005155297222729),(1750,16712007863),(1751,968375087236563079),(1752,12544348973408069525524),(1753,118209849499795),(1754,139652338819167),(1757,17181909175),(1758,940942028867029695485570416676),(1760,122060220457095),(1764,122060220211335),(1765,1720444884026613847),(1766,2576128491667288936085707345477676),(1767,1013429776952729733),(1768,1139547611097530583),(1770,136349979156614),(1771,136902688039081),(1772,1612342547567656967),(1774,1720444884227964959),(1775,2150158272886700134584118252052486),(1777,101166412382353),(1778,136905372737705),(1780,314470926191611300160465256496),(1781,13577312605487772540976),(1782,136904567087273),(1784,1008926177124515936),(1787,11363649242107862130708),(1789,562997787881807901),(1790,1067474069576982676),(1791,1107986125795221654),(1792,103915929854108),(1793,119687567288493311217205314),(1796,120960574890117),(1798,12349235336),(1799,1720444885033427006),(1801,63473212974271281556346314211920805919),(1802,1121522215726686392),(1803,140204444491945),(1805,3726656681889508171817),(1806,117110337503365),(1808,118209849516168),(1809,1819524075560099884),(1811,7342533810797765787782),(1814,8117549285463402102917),(1816,1842030525804879918),(1819,1044949476249747601),(1820,262463237560108839246212947972),(1821,115465624213973144688967742),(1823,13134536690777708732457),(1824,1711436585126027349),(1825,1139547060267884750),(1827,113263121064103),(1829,12349145109),(1831,38387896287276902206029894),(1832,2576175538224854070442836162461740),(1834,68916889244808478203641988),(1836,1531274456680013892),(1838,76170591758968490735272132),(1841,208915598770235),(1843,1657386792527724561),(1845,208915598762037),(1846,11363649242107258052628),(1850,139100503318685),(1851,2031633),(1854,1148518522441482390),(1855,1387137825308483604),(1856,9408695262138332397718),(1857,119688268305299409180672066),(1858,1139534415615410204),(1860,42372976196676532995588376372647837832),(1862,9371594577064925405193),(1863,1107989974287311011),(1870,1657394489444663337),(1871,123155772080159),(1874,1135026966690889852),(1876,981897982156111924),(1877,101167217795220),(1879,981897982156013608),(1880,59243416400319521383055493),(1881,114859316620739711664037924),(1884,756690507694317608),(1887,195719848296484),(1888,11275567144),(1889,15302099044),(1891,101166412365969),(1892,13134644792563807584292),(1893,92369446043679),(1894,98965710602271),(1895,1008892638194090080),(1896,68010268698575899948548112),(1900,3136185199805092503558),(1903,101165607075987),(1906,109960827248712),(1907,126035128804232467466305562),(1909,138548129792031),(1910,1657386790648414255),(1911,756674562762661928),(1912,1008876141962584151),(1918,115463779539564123392483348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344a2a8c0310aa1 0x8c081493585e2 0x24d468b4971819e 0x26566748908926b) (w 0x7f44b889f70d01 0x242432982831206 0x21d463f8dbb04be 0x2a7447088410286)) (q (w 0x200e0fe88028d03 0x25c2340c681120d 0x8bc43a497184ce 0x40c58480bf0e36) (w 0x261c28d819302d2 0x241c133822512e2 0x8be46182350d02 0x8d624384750011))) (q (q (w 0x442340c4790f4d 0x422053c0a1014e 0x152430a4445888a 0x9b408b428f851e) (w 0x144c2f641138226 0x12d46c9426d8ca6 0xf4432984da92e3 0x1ab617986ac932f)) (q (w 0x106a4cdc0cb0f8d 0x32c4ae49a588ea 0x26ae12f80fc92bb 0x288a4d9c47d09b9) (w 0xbd468a834b07aa 0x26ee28f8dd09373 0x271e45b8c791185 0x27263fe8c7911bd)))) (q (q (q (w 0x272447084f71211 0x1ac77549c7938e 0x32c40849cd8206 0x7f407e82c10d0e) (w 0x146c216883f01ba 0x18f40e088eb0b6a 0x1dec3638a130e76 0x15541858cab0f26)) (q (w 0x22c44398dbb1b5a 0x13dc4e384ad0556 0x101c2668da10fd2 0x1c5c5c08daf11a2) (w 0x1a1e27b80cf017e 0x40c20d80251785 0x9623e895d1966 0x207c439868718c6))) (q (q (w 0x2d40e7468789ee 0x124240fc7c51022 0x224e3c35306b6 0x216a4ebcc2d0636) (w 0xf4c75449df96e2 0x48c3e749e187ba 0x268c34387f093cb 0x36ec42149e990b2)) (q (w 0x25fc178897893db 0x10b24bcc5c10b7e 0x21b40988ee70232 0x182c223868d0b6a) (w 0x6840e083690766 0x1cec6b58d7b0b2a 0x9ec14382851426 0x1b143bc877b0e9a))))) (q (q (q (q (w 0x7f42b88e0f0f26 0x214c422816d1526 0xaa415384468233 0x16547078dcb0766) (w 0x1cf43a6877d1af6 0x26d408c851113ba 0x7f44248571108a 0x4046d3896e8233)) (q (w 0x213407688210e62 0x91428d88250232 0x13344218a051b5a 0x192442d865310aa) (w 0x4664f6864f10b2 0x20e1ab84810105 0x3ea216c7871d99 0x36b4421460b818e))) (q (q (w 0x1fc470480608d1b 0x193c2724793909a 0x2784766484590b2 0x1e4c42787cf108a) (w 0x46432789e904ce 0x4a43c6479390b2 0x120c3f887ad108e 0x193c3c9847b1a02)) (q (w 0x15044ef479390b2 0x21543ce84311256 0x211c1d7839b073e 0x1e4c25c84e31696) (w 0x177c4b4811910a2 0x2222efc68d0bc2 0x373c07d84e30752 0x1e32422c35b00d6)))) (q (q (q (w 0x2e2442289df93ca 0x113434685e10bbe 0x20c63945df84be 0x1be4422c005018e) (w 0x26a2efc7cf0bbe 0xf9c013c103004e 0x20940fd878d00d6 0x203a4f2c1eb1bca)) (q (w 0x212c4f4c76d0e5e 0x40c5de80cf0c2a 0x7f4412806f19de 0x1e4c4f288550a82) (w 0x10424f2c11910a2 0x31c4258bbd149a 0x104642880ad019e 0x2dc44f8cc7910b5))) (q (q (w 0x40c035878d0782 0x104442485df13ca 0x1e4c22688510a82 0x10b43e744118232) (w 0x2ef24fac653085b 0x48c160878d192e 0x125431687810d9e 0x1e4c2f882ab13ea)) (q (w 0x104442a89f10f9e 0x177c424844d13ca 0xc5b3850c8823 0x2e222efc41100e2) (w 0x31c42280fb102e 0x177c12f85e10a1a 0x1046346841100e2 0x137c3d685e116a5)))))) (q (q (q (q (q (w 0x604560849508ce 0x216c2f88af3189e 0x209442585410002 0x147c2928e0910aa) (w 0x46442887930d1a 0x5fc29444118822 0x104434681190bbf 0x3144421462d8b1a)) (q (w 0x2fcc31e8305109a 0x214420888491176 0x385c42d87930232 0x1e32346c62d104a) (w 0xebc1e081eb004e 0x1a3424a8cd115c2 0x1bc70b885b0be2 0x1504316882512d2))) (q (q (w 0x21243c9811910a2 0x194c4f640278822 0x3aa2013c02710aa 0x278427244118f4e) (w 0x216c3248ecd0c5b 0x147c70d88488d1b 0x1a3424086f88f27 0x12dc25e87cf1d52)) (q (w 0x60442a468d90b6 0x2cc42c88250f26 0x108c429884b0fe2 0x211623e850c8f27) (w 0x125408c88510f26 0x17b23c9c44d0d1a 0x1e4e26b8793140a 0x1754429ca050bcd)))) (q (q (q (w 0x135c3c9884d13c3 0x2134585884a8f27 0x1e3425a895d00ba 0xf6c1f38ea905fe) (w 0x13940928849075e 0x37943298993104a 0x1e4c013811910a2 0x369c49c884c80bb)) (q (w 0x2b405d898d0ec6 0x28145e380fd0202 0x2b043b6897b1086 0x1434085805d10aa) (w 0x17c408c8851004e 0x7fc412405d8d1a 0x1943c68849149a 0x26343b180631b42))) (q (q (w 0x42c07e81010176 0x210c5e38a050232 0x2e2c48741ff804e 0x1d9c3b1893d009e) (w 0x2ef407e8b55017e 0x7fc3d684671096 0x9c4218a05178e 0x150402e85f1092a)) (q (w 0x176346811910a2 0x21543298b3913bd 0x104202ec79300ba 0x193c3f8884f0972) (w 0x199c3c9805d10b2 0x3aa217fc05d10b2 0x4940d2880d0bfa 0x193c3c9811909ca))))) (q (q (q (q (w 0x69617f805d10b2 0x1fc4427862d13bd 0x17442c864f034a 0x69626f805d8f26) (w 0xebc63c8c7110b5 0x694226805d09c6 0x46442888590a82 0xe7c31a42ff90aa)) (q (w 0x2dc475485ef10b6 0xebc1b9847116ca 0x25a40fe84e30df2 0x21642a087cf05fe) (w 0x464428885500ba 0x178a17fc1a5089a 0x175440b8d790a52 0x69417f8d010fe2))) (q (q (w 0x211426f41a58232 0x1d8a0d2c1a500ba 0x10b40d242ff81ce 0x3ac17f41a580ba) (w 0x104645d8bf285ff 0xbfe17f8433060a 0x18c407a81ff1779 0x26d42a0807700f2)) (q (w 0x213445d8af3129e 0x216c327885905fe 0x69432988550c92 0x464428802700ba) (w 0x4045e3884280bb 0x27440138a0500ba 0xf3c65e8ab0804f 0x1934275405d80e2)))) (q (q (q (w 0x1cbc196894e8233 0x13a43b3876d13ba 0x7fe2a08c0c834b 0xbfe22d892709a9) (w 0xcb66198d710649 0x2472216c5dd1925 0x13ae1cf839b1256 0x1c7a1a7c5d5069d)) (q (w 0x1b5400c450d964a 0x277449e8e3a8bfb 0x1ac049462d8ae2 0x10c418285088127) (w 0x1d8231ac3ed0b6a 0x1c4650468d8976 0x1d8617983448df3 0x301a3b1c3531b51))) (q (q (w 0x1e362c084c10bb2 0x13523c9c2d71519 0x93a250c4a10762 0x1eb62ee822101de) (w 0x1d3a3e7c0cf1755 0x227c2a087f18fee 0x209645d894e8fef 0x34e43fa80a1059d)) (q (w 0x18045e640a1869e 0x2fe40f38a1a869f 0x26ba3fac5fb0c72 0x2861fc8ceb0142) (w 0x210e48c89251831 0x1fc62b887f10b29 0x211600280c70105 0x212e42480c90f69))))))) (q (q (q (q (q (q (w 0x21366ee8b0517e5 0xf1418c86d10ded 0x2b8402083890402 0x22ec285882519a2) (w 0x15042f884e90ae2 0xe26133883e8633 0x12a4711836f0dd1 0x314c315860f0c22)) (q (w 0x297449e87731b96 0x1bd21b7c5f10d6a 0xe121e2c0e901ca 0xa1c3db462b8eb6) (w 0x1bde14a87208da3 0x2e72390c4850c45 0x1d6e10c8a7f1126 0x209641780291061))) (q (q (w 0x21463cc81230fb9 0x2d41ec41218242 0x31143f343d994c2 0x22fc01488ce90ab) (w 0xdf41bb862a90b3 0x3b9a1bbc3810706 0xd621bec3f108a6 0x26fa1c1c0bf019e)) (q (w 0x87414a485b843e 0x249e1218163047a 0x17bc2d78d2d0c7d 0xb040da860e9273) (w 0x11e442f4285850a 0x3b43b4497b88da 0x103e25b840e8ed3 0xb4a2e2c64f0b89)))) (q (q (q (w 0x193c44742d387fe 0x13ae26084ea911f 0x20a2a9c52f0aa5 0xa341ec4083800a) (w 0x102e16e840a87b3 0x32323adceab0eb5 0x1cc4dc498d9a3e 0x2540ee8090936b)) (q (w 0x14fc6c449b98136 0xb542048d7d102a 0x44a4dfc283124a 0x44a3f6c7ed1bfa) (w 0x8840554087810e 0x27464e98bb28157 0x27424efc9d31995 0x274a4e8c0070bb6))) (q (q (w 0x2437b49e5800e 0x27c60d18b7a93db 0xe124fac6531671 0x17c456049f78abe) (w 0x39c075875e9413 0x5ac40e88609423 0x22ec2088b87060a 0x228c6b9851b114e)) (q (w 0x193c45888a90166 0x99463c88b30ae2 0x228432988ad1092 0x24f447881709427) (w 0x1d9c0f981f90082 0x262407a8411142b 0x3cc5da88a717f6 0x15c450980d1004a))))) (q (q (q (q (w 0x22b445487ff02fe 0x193c45885f10ca6 0x21241328c791166 0x40c011827481e7) (w 0x30442582431966 0x99413b8287176a 0x22b432788b11092 0x2a6c36240238ca6)) (q (w 0x3cc41681fd0046 0x193c32988b1115a 0x21241328c791166 0x8c65388608047) (w 0x30c6ae40239092 0x1ffe2898d3e81e7 0x21cc43a841110d1 0xf4c25c84dc9093))) (q (q (w 0x262615581ce9097 0x354421883d50649 0x171c2de835309b6 0x288628f8d3e9427) (w 0x13ac7528b4f18c5 0x192426f84e306e6 0x13ac2714a238976 0x137c1b984e2944b)) (q (w 0xfbc4b3871e9453 0x25bc677853492cf 0x1f8a29ac0eb0fd2 0x2d5c1cc4a2d87de) (w 0x240470b88b11212 0x21cc2eb8b15072e 0x21ca519c8d1107e 0x2fcc0b58305103a)))) (q (q (q (w 0x35ac3a689dd170e 0x383429a4a358ae2 0x28d43d080750202 0x2404458851b11d6) (w 0x311c1cb85e91212 0x20fc51985d51446 0x113426f43898712 0x14d612f8872872f)) (q (w 0x1c5a511cdbb10e5 0x28ce12f8da10e62 0x2cea51ac2ab0fd1 0x9c1328b810432) (w 0x31c4e64a3b90e6 0x1fa45ab82ab103e 0x242412f80ed1702 0x288c2aa81fd0c92))) (q (q (w 0x21cc51d8389099a 0x27360318eea903f 0x28ca305c0710c15 0x97c2eb824f0442) (w 0x204476f8a329477 0x1b3412f81fd0582 0x28ec0b58a790d46 0x155412288eb0712)) (q (w 0x242451a84cd1446 0x2342351ca230c92 0x18c6d387a10dc2 0x97c08080571162) (w 0x5ac35082c08dc3 0x88405d824f1022 0x1cc402b86e10e2e 0x175c0fe810101fa)))))) (q (q (q (q (q (w 0x21cc3518a3504be 0x288c2aa86491212 0xe2640f8389099a 0x2f438b89cd0fd1) (w 0x99408080fd0e62 0xe2640f8389004e 0xe2446085350d0d 0xd0c1bc853a8713)) (q (w 0x15565a289ca8a6b 0x275a17cc2f915d5 0x11b466e46a19236 0x18cc4d846a387f6) (w 0x1fa603e887e8dc3 0x26dc40fc3891209 0x246e0a4866c90ff 0x1e824dbc2590bd1))) (q (q (w 0x11b44a847a1825e 0x207c46f49cb87f6 0x27365c480fa903f 0x10341f883f3177d) (w 0x3ac6cf43f18826 0x39c200893a87e7 0x9dc0a18cb08827 0x288e2a0823d047e)) (q (w 0x151c095c12b1a41 0x28d632589609467 0x1bda173c6a905cd 0x4045a98e0d00a2) (w 0x15d40b6850a8d53 0xee44cf8c1e8a17 0x82c102499f8a82 0x18164f48604840b)))) (q (q (q (w 0x389a370c6e11b75 0x12324f4c31f00ee 0x316a246c35306b6 0x116c72c4a3b8a26) (w 0x1c942d88a1c9493 0x150e0638542943b 0x117c26a83690c19 0xd3e1ad834e86d3)) (q (w 0x132013c02710ad 0x12f45a4404d874a 0xdae1b58a50874b 0x1d6a306c45d1181) (w 0x9a23adc5c104ae 0x215e07d80fd00ea 0x35da526cb3f15f9 0xd3a528c21904ae))) (q (q (w 0x19c37b4a57897e 0x364a52cc60b01f6 0xbb252dc5d9097e 0x298606882ed88f2) (w 0x27bc6d983f30ded 0x298e60d8aea93df 0x1bdc11084010f11 0x3b41f983350e62)) (q (w 0x14c0238344866b 0x11c02282488f13 0x11e25a8960808b 0x118622d84610f6d) (w 0x3942010c02106b1 0x7241e4445f88be 0x29ba0e4c9130a02 0x193c42743c9937e))))) (q (q (q (q (w 0x16ce2d98aa2909f 0x2312489c38911bd 0xc1463249618052 0x116c0a3893715b2) (w 0x24de091878e828f 0x3062012c0cb0049 0x1c144ea87290ee2 0x48c3e649bf945a)) (q (w 0x299e59d8026945b 0xe222d9c5b30459 0x27043344a6998fe 0x113433a46698296) (w 0x1cc437b46698cd2 0x9e4153869094e3 0x33a44684691842a 0x394035829494eb))) (q (q (w 0x26ac53bc1031966 0x29dc07e49ab8196 0x9842da855494ef 0x24644928dbc84c3) (w 0x11140884a818a82 0x1dcc4f58b9e8223 0x111614183e114ba 0x98616e814b04c1)) (q (w 0x21fa11ac23519d5 0xb424f5c0291b62 0x2a0e07d854300c6 0x5fc47680611329) (w 0x24644928a6a932b 0x15740134a6b8a82 0x8d611a8c388abb 0x210a4b0c961116d)))) (q (q (q (w 0x9a545c54105ba 0x25bc3d84a8d95aa 0x11ec004800f0026 0x298c01347b188fe) (w 0xefc20586de94c7 0x2a6e1f78cd69527 0x2a024d2c3fb1349 0x24942a088430962)) (q (w 0x210e5138aa28963 0x32464a8cb312dd 0x24ba132c2651b66 0xb74417448b8916) (w 0x19043fa496f905a 0x99613280268feb 0xf541e58bf10e31 0xd8600483608e33))) (q (q (w 0x1e62513ceb9107d 0x15446984aa18246 0x1ee206ccbef01b2 0x3c4f64aa9850e) (w 0x1204583847113db 0x27b600989ec955b 0x2ac64af8b51108e 0x27b21b0c00f06c1)) (q (w 0x2fea242c473090a 0xf544f64abf924a 0x1ca43b988429583 0xa0c11586bb14ba) (w 0x49425b89ec9087 0x2ab24afc95f09be 0x632480010c4a 0xa345fd8ded114d)))))))) (q (q (q (q (q (q (q (w 0xb9a312ce171166 0x115c234801d803a 0x1c0460684f30166 0x229c52584e91412) (w 0x22a443b86251bda 0x1cec3bc89251232 0x22cc2f88afd0ef6 0x218424a88ad1c2e)) (q (w 0x1896131802685cf 0x119c22b83910039 0x28245f98c0d09e6 0x21dc4538a4b09d2) (w 0x218200ec8ad1152 0xd8c00e83919bda 0x228c25a84b919c6 0x249439d875305ce))) (q (q (w 0x1de43bd877d1232 0x22cc3da85f115fa 0x7624a8e17115a 0xbc466e85cb12ed) (w 0x14fc226846710c6 0x1de44928aa30c22 0x76c43a85f115fa 0x37b4013886f0f5e)) (q (w 0xa1c5fd42e7876a 0x2b162928d3310d2 0x14945628d3310e9 0x303416a8cfa958b) (w 0x23b4555854109b2 0x1cbc601852510ea 0x2b143b3876d127a 0x12541c4801d05ce)))) (q (q (q (w 0x34cc4374aab9c2e 0xe2400e85251556 0x2b1649f8bfa9557 0x26dc5de8acd9806) (w 0x1f043de87c70bae 0x385c1738aab0f5e 0xe2400e8525092a 0x1aa426c8d64803b)) (q (w 0x1494087826712aa 0x229a087c01d115a 0x300c6f68779157e 0x125470b88b310c2) (w 0x1e43548d6485cf 0x99c4a984d91557 0x741c482e70a4a 0xc1442442e7821e))) (q (q (w 0x1a46eb84d90692 0x21262928983076a 0x1de44538a4b151d 0x21846018ded150a) (w 0x125470b88491166 0x9dc06980c104ea 0xa0c0138263003a 0x76087838905ce)) (q (w 0x33d445080291145 0x7413380d389ee 0x7600e864f12aa 0x77c0d1856d19bd) (w 0xf8429d8a3d0a72 0x766f2801c821f 0x165436c81b31c45 0x1d4c4a58e0f19ca))))) (q (q (q (q (w 0x1dbc1c6893d0e5e 0x28244a387670eda 0x15042b888bb09d2 0x1b5c74141b38be2) (w 0x118c18c838f1296 0x22ec20885710366 0x194c32788ad0712 0x13a44548877099a)) (q (w 0x251a0d9c8a31346 0x2dfc2f88571072e 0xe2452581b31386 0x99c6f280d3115a) (w 0x22cc454801d09da 0x229a069c8a11c2e 0x3d2069c0d30722 0x10445518b37142a))) (q (q (w 0x292c2f885710506 0xe4434388ad114e 0x34c13380231bca 0x385c0bf88a91166) (w 0xebc16a8d4281a7 0xc1403c8d65068e 0x6ce27485410822 0x21a20efc5710a4a)) (q (w 0x34c0ef82639bae 0x25e41338ca283bf 0x1634069860703be 0x77c181891283bf) (w 0x77e0698525099a 0x24da0d9c5710365 0x36c55587d107c6 0x16342928acf1c1a)))) (q (q (q (w 0x37b44da807904ce 0x149411281b304c6 0x36e13383890b1a 0x9c1da81b304c5) (w 0x34c1c4852501b6 0x34c29281df0606 0x14946d6886e81b7 0xb444441b39bca)) (q (w 0x175419a83f303b2 0x1e47068acf0a4a 0x6cc069402d84ce 0x13a461a40db81b6) (w 0xbe017865e8367 0x1fac6b283e30149 0x9fc292871b00a2 0x29613380791c1a))) (q (q (w 0xb40528003005d 0x36c6f28079159e 0x149400e8e17000e 0x11f4079401d81a6) (w 0x15140a78642805b 0xc49a402f83f2 0x170437c8ad50cbe 0x36741788519083a)) (q (w 0xa457c887e814b 0x36e2ea8b0e81a7 0x210441d8eef0731 0x76622086490ca6) (w 0xfbc2f88eef1c9d 0x133401489130616 0x97c41341df9076 0x77c42085d30bce)))))) (q (q (q (q (q (w 0x98e47d882683bf 0x3aba13ac48919f9 0x139426f83d5096a 0xfe43f9427f902e) (w 0xd5c1e642e78baa 0x174c25b834e8607 0xc0e23983028633 0x12141a7c5a519a5)) (q (w 0xe3e09f8840871b 0x286a1c8ccdd1119 0x1764260891d0746 0xed606589fc872f) (w 0xd0c1a585631939 0xbc420c83fd0b96 0x13744d28182879b 0x257423e80cb05ee))) (q (q (w 0x48c08f878b0f56 0x161a17bc82f1066 0x11f476043d585e2 0x11f4765441d935e) (w 0x10740658eca88e7 0x49c419441d8f9a 0x35e06b80268a73 0x14ee3038a270506)) (q (w 0x20ea2a2c6491ad9 0x265a2b1c8410ae2 0x14c21745878972 0x3b421682e90866) (w 0x10be511802685d3 0x19ca064c0c9004d 0x12fc19646438506 0x874013432d86b6)))) (q (q (q (w 0x19ce12f8c8e843b 0x1254413825f05d1 0x9a174c5711606 0xa5c013468794f6) (w 0x5560aa8026852f 0x9a11fc23f004d 0x8f4013425184a2 0x96612c8026847b)) (q (w 0x9a068c0d1004d 0x90c01342418482 0x2f605e80268487 0x9a066c0cd004d) (w 0x95c013415b82b6 0x86610c802684af 0x9a10dc21b004d 0x57401342918522))) (q (q (w 0x58e0b1802682bb 0x592134c22504d1 0x8940b44165844a 0x1b5e4a8802682d3) (w 0x9a36cca85004d 0x297c013484994da 0x2236577802690ef 0x9a451cb6b004d)) (q (w 0x1d54013493594fe 0xa4e14980268eab 0x9a49bcb9d004d 0x2f440134947972a) (w 0x31606280269297 0x9a4a8cd59004d 0x33fc01349539ab6 0x25e66bb802692ab))))) (q (q (q (q (w 0x9a150c2250541 0x89468949839892 0x26d66c88026932f 0x9a40cc819004d) (w 0x8946cc49c3992a 0x8ee11d8026942b 0x9a50dcdff004d 0x89470042298452)) (q (w 0x28f673a80269447 0x9a525ce7d004d 0x8e4013498f931e 0x30606080268473) (w 0x5d214dc29b004d 0x89414f4175844a 0x1ea63d48026853f 0x9a0a6c14d004d))) (q (q (w 0x264401348c99192 0x297e6b980269323 0x44a3fdc7fb004d 0x8946564113844a) (w 0x1d963b2802694db 0xdda2e8c5d1004d 0x8940434377844a 0x18ae112862a810f)) (q (w 0x1fb2493c927004d 0x272c01347ed844a 0x29ee69880269397 0x9a528ca51004d) (w 0x27bc01349b7936e 0x1d6e3ad802693df 0x9a42bc22510ad 0x3640134a6194c2)))) (q (q (q (w 0x89611283d481b3 0x32ca013c545004d 0x31c75843d5942a 0x29fe0a282328a8b) (w 0x2a1623a848713d9 0x155c2d683710a0d 0x13c0c8817a8aaf 0x2b022d6c101049e)) (q (w 0xb8c5354a8f8796 0x24947208d6f1342 0xa441204a6b8a82 0x349c272421b8436) (w 0xa4640b874916a2 0x942555c3f917d5 0x29b4282425184ae 0x106421085cb019e))) (q (q (w 0x1ade06786b694db 0x16ce4e089250b65 0x3a4bfc3f912fd 0x3ac18f843916de) (w 0x2fc0038419059a 0x25fe4bf83f91c12 0x106a166c0070599 0x384a4bfc3f912fe)) (q (w 0x39c21c4abf8be2 0x25fc23c846d0026 0xd146e480209583 0x17744384021882e) (w 0xfe44f682e70fe6 0xb9e4bf847908da 0xfe4010894306b1 0x12e419080070636))))))) (q (q (q (q (q (q (w 0xb9c1f08ac112fe 0x25fc1738a2112f6 0x11bc23f89d68043 0x3345b4824285cf) (w 0x105e014887e8637 0x8fa3f9c65313c1 0x12ec51245c38b86 0x44608881169287)) (q (w 0x4922fcc1450bf1 0x124e1a9835b0926 0x25ee5a58e4309c9 0x25fe06380bb06a9) (w 0x170e50285c310a5 0x20243cb81230fb5 0x12c445a4809800a 0x227c3fb874f05ba))) (q (q (w 0x40a45acec70f2e 0x27fa4e6c9cd04be 0x202640489cd018e 0x31fc53a88fb1199) (w 0x2736463883110ca 0x1d3c44f8de30f2d 0x150445a80ad0b66 0x31fc3b488d10506)) (q (w 0x2334133801d1012 0x231c4e688651bca 0x30a42fb45b3919e 0xecc1dc893d1252) (w 0x350c39581f303f2 0x13a416e880f0fe2 0x22ec5f345f78ae2 0x2324468824f119a)))) (q (q (q (w 0x31fc3b485d70432 0x281463c88d310ca 0x231c46788090b66 0x1e5e5628e0e8b67) (w 0x24da44fcdbb10c9 0x22d61418aa90192 0x175c45a8a910d89 0x7f4432876904be)) (q (w 0x194c46888d3119a 0x20c444f864f0c92 0x21923b4c8cf1012 0x233c2d987691bda) (w 0x16cc50188c48b67 0x170c2e084fc8b67 0x18162a086048ed3 0xfa44dc480988b6))) (q (q (w 0x1ec497835b06ae 0xfa60028003018e 0x15aa44fc64710a5 0x87411e461b8c36) (w 0x231e0648102916b 0x345a468c0c901f9 0x9a407f48d38196 0x72c01949299712)) (q (w 0x24a2019c1610a0a 0x25043f341618576 0x113448282830397 0xaec3d98ac88577) (w 0x5846ab88cf120e 0xe0c16785cb0066 0x14641d1831d0742 0x1c3c17883450696))))) (q (q (q (q (w 0x171c1fc8d9d0df2 0x186c1204161800e 0xcc0b081630f52 0xc741c182cf1aae) (w 0xd142e585cf06a6 0x1c37c834b0a2a 0x3ea019c2f11b3a 0xcc194805101a2)) (q (w 0x1be4178834507f2 0x3ea0b0cd9d000e 0xfe41948051082a 0x1c37c82f1068a) (w 0x1b120b1cd9d0066 0x23fc48289070f3a 0xa944e98689107a 0x2044194805104a6))) (q (q (w 0x90413481008483 0x15942b0832900a2 0xddc0b1862b0e06 0xd84194878902c2) (w 0xd1428c85150066 0x1704178870f0696 0xfe41fd85cb0b9e 0xce6ce80070df2)) (q (w 0x2e0a0b0c3730921 0x58411281638a32 0x36741fd80330e32 0xdd42b54161800e) (w 0x312c4bb815907ae 0x172c2e082f10d56 0x1e7a112c03307f6 0x90646e83cf025e)))) (q (q (q (w 0x27f4052c0a506c2 0xcc38c81610196 0xfe46ce83fb000e 0xe6c0044161844a) (w 0x16dc2858812844b 0x8cc11681450292 0x7c60f88eec8577 0xd1c1ba839b06c1)) (q (w 0x172c178851d12ee 0x367400386f907f6 0x28c411243458066 0x8962e58347132e) (w 0x12141ba8a6d0e41 0x9041fd85c706c2 0x58411285190a2a 0xcc38c86f905e2))) (q (q (w 0xd146ce83fb000e 0x3441b980a482c3 0x1c641a2816112a2 0x1c1fd83f90066) (w 0x2fa44f640339b3a 0xbc4351847917e2 0x367437b806719ba 0x2e0a052c0330d5a)) (q (w 0x18745c1416198fa 0x328c32d8160844b 0xe6c242872d044a 0xbc446980a5067e) (w 0x5860198cdd06e6 0x19c0b08163068d 0x1ab46ce86f7014a 0x586178803311a6)))))) (q (q (q (q (q (w 0x2940b081630695 0xbc46ce86f700ce 0x58601986ad11a6 0xd2c1a18067059d) (w 0xf84469812082c7 0x3674356816307ca 0x58428a8033000e 0xfec1b0403385e2)) (q (w 0x1443b5412187fa 0x30e0618d6082c3 0x34220b1c3e11365 0xec33642258c96) (w 0x2acc20e88328483 0xdbc3b98a42859f 0x136a19fc5f114ba 0x18f47684343951e))) (q (q (w 0x1cec17b8123106a 0x210441d8baf0ef6 0x193c3248653107e 0xb3c418840709be) (w 0x11cc3e6883d099a 0x353217bc1f70f9a 0x8dc03081190b82 0x1fd2030c4890c9a)) (q (w 0x4b464841198ba6 0xc0c54784e4846f 0x193c1a2c47b0607 0xd4e019883d0b1a) (w 0xbdc16786270989 0x19042ae436186a6 0xdbe41e83611082 0x32c511829f0e39)))) (q (q (q (w 0x8dc09e858f06f6 0xd84420864106de 0x20f42c683531066 0x20cc320838e846f) (w 0x20c441e8c7f1b76 0x209c11b882d059e 0x4b43338832846f 0x8dc41d80610f56)) (q (w 0x18641e82cf1062 0xf3211bc4411079 0x8dc26b84d90a32 0xbdc41e8ab31066) (w 0x7fc29d8ae486a7 0x246441d84d7159a 0x194c2b18c530ef2 0x20cc11b86491082))) (q (q (w 0x20fc17b84951566 0x20b2030c83d00c2 0x18441a83530732 0x192432988411076) (w 0x12545598833046e 0x20f4167883105ee 0x4046d38cb680c3 0x209c076825f14ee)) (q (w 0x20f4167c78b046f 0x20b41cc8d6b1062 0x1eac3be87530ae2 0x1de44928b9f08ce) (w 0x1664030882f1806 0x324659892685ef 0x175c4db435392d2 0x289c141835286c3))))) (q (q (q (q (w 0x20f430382f704ee 0x5c6020817085ef 0x20fc41e8c7f03ed 0x6e416042f785ee) (w 0x209a0dcc1f90b2a 0x36b441342f785ee 0xbdc41d851306a7 0x1ffc0fb42f7907a)) (q (w 0x2f345098eae86df 0x1ffc52b84db09d6 0x3aba1b9c4bb0bb2 0x176447c832d1096) (w 0x28b43c581a90976 0x210455988330976 0x98c0ef41a985ee 0x20b4030882f107a))) (q (q (w 0x77e2e9864918fa 0x20cc0d48831107a 0x6a617b88411566 0xc92131c4af0f99) (w 0x36e2ea80db05a6 0x193c427818309b5 0x111c4d0883f06c6 0x1e2c0da87cd094e)) (q (w 0x20dc6b5859b0b26 0x60e41984951052 0x24f47078cf7107d 0x60a0dac3a70e9a) (w 0x20f413181b51a06 0x6a424a8a7d1066 0x36c75741838ae2 0x1e2c26e83dd07a6)))) (q (q (q (w 0x1df43a9883d1ad6 0xa9c2b8832b1852 0x340a131c49503ee 0x6a453e8833092a) (w 0x6d40f9859a85a7 0x29f441982d3107a 0x12542b882630306 0xedc19941838352)) (q (w 0xdbc41e41b585ae 0x1e2a0c1c1831076 0x128c41988f90246 0x20b40d487cd092a) (w 0x19241b941838306 0x2acc41981831082 0x77c4184183907a 0x60c41e8ab31066))) (q (q (w 0x77c777884083bf 0x60e0d481831062 0x105a0d4cb91082d 0xd6c06d41df9bf6) (w 0x18c41e082e881b7 0x1ffc41d82370f16 0x120c41f882d107a 0x20f211bcec10306)) (q (w 0x192441e426383b2 0x12042388eaf1286 0x20c411b88410306 0x60e4168ec104c6) (w 0x7da11bc1e30759 0x24841f841838306 0x16c46bf863484c7 0x16640c142d38ae2))))))))) (q (q (q (q (q (q (q (q (w 0x17541e34183907a 0x146460b42e98a32 0xc962f0883c85ef 0x14d407386ef16a6) (w 0x10e425c8321102e 0x11c475789d70796 0x60c03087ef0902 0x12d40918ed086df)) (q (w 0x1f3437780831d5e 0xdbc682832b01ce 0xd4c41e4083996e 0x175441e43418682) (w 0x1bbc2008341086e 0x32dc041860b01f6 0xfcc19289bc8107 0x20c001831f00ce))) (q (q (w 0x60c030836f04fe 0x2052041c7cd0a72 0xa0c6be8ad109de 0x17a13fc92508b6) (w 0x2c4330867d025e 0xef45e783330076 0x20fc3fb82ce8077 0x1844b7882d078e)) (q (w 0x163429485d5106a 0x7dc41e80830306 0x2d2c5a68eae859f 0x36c167883b0ca6) (w 0x20f455988330106 0x147c1ae810e8107 0x12dc26d42cf8ca6 0xd5c238810f064b)))) (q (q (q (w 0xb3c757434187c2 0x264a167c18300c2 0x147c1a082cf0902 0x20f432988250306) (w 0x20b2167c08300c2 0x20c418883d03b2 0x7e413d8a6a83b3 0x2b34380877903e6)) (q (w 0x22ec2b88c5315c2 0x3bbc13dc4170a82 0xb3c41d80011082 0x20a441b883d03b2) (w 0x20c4188183106a 0x3b040fb8061105e 0x1914207834280c3 0x11bc3d840838976))) (q (q (w 0x76623f89c48307 0x217a0fbc66710b1 0xe7447142cf896a 0x21e43ad43419152) (w 0x34436b85510842 0x288c310434394a2 0x18821a9c5fb091e 0x2eba1b7c61f06fe)) (q (w 0x10ca1b9cbfb127e 0x17cc4ba43758d42 0xaec50f8dd886ef 0x16dc10a82170292) (w 0x90215dc22d0466 0x5e19d8333002e 0x906230860d0f89 0x241a19dca9910c5))))) (q (q (q (q (w 0x3821bdc8cf0732 0x399a070c3ef0506 0x10419b437f8782 0x66e0cd80608083) (w 0x8f20aec15d00c1 0x87411f438f8b9e 0x2f445a439b817a 0xe864e1879e873b)) (q (w 0x225a1d1c0ed1435 0x2a4a1d3c0e701d6 0xe3c21b43b785ba 0x12607580ff0092) (w 0x1821c7ca49082d 0x19403042a38546 0xede0a583b680cb 0x2182073c0e71041))) (q (q (w 0x1821e3c8690066 0x16a200ec01d1102 0x65c03043cb8ab2 0x92c0b98848832f) (w 0x2a605482191d1e 0x78c3e5807b0125 0x2aec12580e901ca 0x21244f289470152)) (q (w 0x95c2ed8219052e 0x1e1412b8219047a 0x4bc00387a50192 0x442049c12d024e) (w 0x69c14b807d014e 0x2cc71087b8814f 0x44612b87b70f7e 0x1f640598e210fb5)))) (q (q (q (w 0x8e4088811f0fc2 0x8640d1815512f2 0x1f2a088c07504ae 0x1d9408f81e39386) (w 0x95c088894701ca 0x21dc3e14239800e 0x33c20a6c14d02b6 0x1d7c1ac820d0096)) (q (w 0x532025c0750dee 0x39411c804b019a 0x4444e989470496 0x24c00385db0432) (w 0x1f0a025c76504ae 0x21dc74482470152 0x56c037831b01f2 0x95c2ed8219019a))) (q (q (w 0x39405e80fc8153 0x1d9412b80a91222 0x4a408f87848153 0x1c02580a90223) (w 0x286c47b8a4a8097 0x53612b85db0153 0x53407480e503c5 0x95c094811f0f0a)) (q (w 0x17443f3414d8096 0xe8444b41e38fba 0x21e44ae83c4841b 0x8e607280e9002a) (w 0x3a412b85d10419 0x24c0f1812301ca 0x92c5658cc6852f 0x29c03589d31576)))))) (q (q (q (q (q (w 0x1e643af80c900f6 0x3a407282970f76 0x95c00385db0432 0x12c0a681e30246) (w 0x95c02580a90126 0xf6c4fb404b8bb6 0x2ae44284093810a 0x2a612b88d0814f)) (q (w 0x53606680bd0309 0x1f2c094806b0f09 0x1ac3c141858f4a 0x61408f8123002a) (w 0x3f4659810301ca 0x175c08887c2802b 0x13c080824f00c6 0x86400a814d01d2))) (q (q (w 0x95c49b401584ae 0x560548014809f 0x2a63f381230419 0x8644648a670ded) (w 0x3a407280a904ae 0x1d7a00ac257002a 0x270c05340a99116 0x95c07480e50152)) (q (w 0x175c49b4111802a 0x61600a87dc829b 0x3f20f1c0c908d5 0x6140f182570222) (w 0x3240a688dc830b 0x61408f81270f76 0x12c12b80150222 0x4462568398802b)))) (q (q (q (w 0x27b20a6c65103b1 0x122a0c2c4bf0982 0xf9420f41d986ae 0x19346dd875c83c7) (w 0xd7c1ac86f710be 0x83638b800706aa 0x278214bc52300c1 0xf84547431b8c9a)) (q (w 0xc66324831886af 0xcb21d0c679082d 0x1ac2a2432d8bb2 0xf3657a8416878b) (w 0x19ca1e7c25f1355 0x14bc2a743e58bae 0xfee297874487e3 0x38b220accc3082d))) (q (q (w 0x17c40e84005800a 0x99e133806083a3 0x18246b4441d8bda 0x2cc2748957101e) (w 0x1cf4371889900c2 0xcac27683410e22 0x1c3448c8ebf12ce 0xb7420b83ef0e3e)) (q (w 0xd0629080608167 0x182103c20700c1 0x55c03042098412 0x5560aa806082af) (w 0x18220fc51b00c1 0x145c03044418a4a 0x11be28e806088c3 0x182101c20300c1))))) (q (q (q (q (w 0x1e4030407580ea 0x1be037806080f3 0x182034c06900c1 0x96c030415b82b6) (w 0x6460c8806084b7 0x1820b9c17300c1 0x57c030415982b2 0x1ce039806082bf)) (q (w 0x1820c9c19300c1 0x5dc030418d831a 0x11ce312806082ef 0x1820cac19500c1) (w 0x5fc0bd40618332 0x59e0bf816682f7 0x83a0b2c17f02c9 0x5fc108419982fe))) (q (q (w 0x8460bf852c841f 0x9a223fc17f0a4d 0x71c0b2417f82fe 0x17a20e3c4ff0a06) (w 0x122e2ea826984ce 0x1fea247c079068d 0x310a248c21904ae 0x2a4251c2670682)) (q (w 0x15fa054c6f7112e 0xadc44b41b5836a 0x17542638888856f 0xd641af86f70fe6) (w 0x227a1acc897000e 0x116c3af44a78ba6 0x1d2c3ae8e1b1192 0x223437a84a706b2)))) (q (q (q (w 0x1c16882cd041a 0x1bcc28986f10152 0x1bdc44b82b70a3e 0x15543858ed886b3) (w 0xfbc05980e1100e 0x12be141814b05ba 0x1bd472e86530bcd 0x175c12f874b095e)) (q (w 0x1bac161875d12ca 0xd541688607059a 0x147c379800706be 0x1bdc15b85130de2) (w 0x225c0548359041a 0x2a40d6871a8153 0x268a054c8970dee 0x1e40cb41ad8ca6))) (q (q (w 0x1040c3420d84b6 0x10636f869f00b2 0x20720c3c45b1af9 0x3fc6ea831f02ee) (w 0xade12d807901da 0x275452e87711d65 0xa5c1a442c38e12 0x365405442cd80f2)) (q (w 0x96c03780650322 0xb3e25c82ce8323 0x4c00780090151 0x2d2c67380db0013) (w 0x25a007c6531452 0x2a2009c09b0086 0x10e706810101d2 0xb4602180450151))))))) (q (q (q (q (q (q (w 0x8b400dc01b02a5 0x68413e821503de 0x2ec05443558d26 0x331468f82e086b3) (w 0xd62170c5dd07f2 0x3b408080fd1b4e 0x2a21afc73106b3 0x5ea257c0e901ca)) (q (w 0x8843d689b10566 0x1c403c80670152 0x179a260c0ed01fe 0x10dc72382490c66) (w 0x174c076842d04be 0x99a263cd1f098b 0x136e2f385e30bbe 0xacc3198dc102f5))) (q (q (w 0x36b412789b1083e 0x174c076825f1b76 0x141620f848a8a07 0x10cc433825f0dc1) (w 0x10042e78a1112fa 0x97c43344339016 0x219a28bc0ff0a2b 0x145e063851701da)) (q (w 0x202c20086f90866 0x145e03885168867 0x25fc433825f0981 0x296c21b8df1063e) (w 0x10cc5f585171422 0xc7e46e85d31016 0x1ce03980690151 0x10ce39c83af0ee9)))) (q (q (q (w 0x219c3ee83cf1541 0x172c280443791ba 0xb82260c41b0fda 0xf9405442e181da) (w 0x92a1f2c5cf07fa 0x323c3aa89f102f6 0x176c12b82190922 0x174c134425781a2)) (q (w 0x191c20e43fd883e 0x1e643a7837e8a2f 0x56c52844b18962 0x14760c881008a37) (w 0x30da28bc3410a2d 0x2e3427a849502d6 0x13d62b889dd127a 0x24f46558c230c59))) (q (q (w 0x148e70e80428a43 0x214c06887690bd9 0x57440c4525940a 0x14a620f8dac8a4f) (w 0x56e066815b0485 0x34452883e509f9 0x186436b436186c2 0x97c22085e88a5b)) (q (w 0x71e2e581c68a5f 0x78612681e102f5 0x3be11080ef0f5a 0x93a114c22906c1) (w 0x1d7c072822103c2 0x97c2eb806700e2 0x3940c88dac80cf 0x175c032806f0ebe))))) (q (q (q (q (w 0x236c1a0819680e3 0x1ca45cb81ff02d6 0x50c37f870513ba 0x3fc0568cdb0fc6) (w 0x2cc1f782dd01ba 0x23540388267082e 0x99c28e40718a52 0x12c20f0cdad0bae)) (q (w 0x27241e785410506 0x146c5fb88e11d3e 0x39432e80a90fba 0xd0446d81e101d2) (w 0x235403888b71b5a 0x149a038c2670a52 0x1c443341e1883e 0x5f40cb4071914a))) (q (q (w 0x216c030417d8336 0x6ba030c249049e 0x274c10f824902e6 0x11046d641ff9126) (w 0x1c60388867043f 0x12c62f485d710cd 0x2a041258433037d 0x9dc4e981430062)) (q (w 0x3343438983047e 0x237c67485410432 0x175c274880b0ffa 0x22dc1828760837f) (w 0x2c0413d884d075e 0x23842b884ad0556 0x3943af87dd037e 0x235c441886701d2)))) (q (q (q (w 0x236c0fe851911aa 0x40403884b10a3e 0x6fc0338866837f 0x177a033c51500e2) (w 0x6fe6dd8dad0c8e 0x219a11fc89d0171 0x13b40388067037e 0x236c21b8aec837f)) (q (w 0x92e0df88d51476 0x282a025c04b10cd 0x84c0bd822d008a 0x200c152824d0492) (w 0x11614186cf14ba 0x12cc18680df0445 0x242c48a8377072a 0x1c543ac87730852))) (q (q (w 0x235c44186e70e12 0x37e1f784170616 0x5e40c48ecf158d 0x114159824902d6) (w 0x1842022c6a703fa 0x123456181799272 0x249439e83e9089a 0x29c386871100d6)) (q (w 0xa9406e84af0e3e 0x37c3678803008a 0x12c14183d90f76 0x22dc4b0841707de) (w 0x19c452830b0846 0x236c0fe85d30c4e 0x2354433825f0992 0x1161258071037e)))))) (q (q (q (q (q (w 0x18641f68b9b11bd 0x1f7406c84fd01ba 0xd845288491009e 0x19c6dd8dad01a2) (w 0x175c502804511c2 0x13e30187dc8097 0x12c45b841707de 0x238403388a50616)) (q (w 0x237a025c867008a 0x144c65f85010a56 0xe6206cc4e70b5e 0x36406fc8db1de2) (w 0x12c433825f0bae 0x19c452804511c2 0x23c4154813881b3 0x1d343be89a70b36))) (q (q (w 0x1d044ee873d0d9e 0x7f42b883990382 0x238446b888311b6 0x4e42898dac8273) (w 0x219c49280d90273 0x1c403388a5008a 0x11409c886681b3 0x1c40a28067114a)) (q (w 0xd940fa41398096 0x62419c857103f6 0x5bc02c86850a22 0x242c25684a9013a) (w 0xfd409c85b50852 0x1a7c36f870d0e72 0x50c0a4814501b2 0x220c29e822b11aa)))) (q (q (q (w 0x2384025830b11ae 0x1c403388a5008a 0xf9406a85de813b 0x36ec6d6841b0c9a) (w 0x237c3dd89610912 0x2b404e82830502 0x1c4033804b10ce 0x37c47040718846)) (q (w 0x27603388a5008a 0x1f74301858511bd 0x219c18585b9013a 0x19c452804511c2) (w 0x1ad43a187dc813b 0x238404e807101b3 0x1c603388a5008a 0x13a04ec571067d))) (q (q (w 0x2294185822d0b72 0x114470807100ce 0x238406c804b0506 0x12e03388a5008a) (w 0x237c6dd864d01bd 0x11447088670096 0x2374025c067114a 0x7bc48d8350809f)) (q (w 0x2a2033c4470a8e 0x19403781930736 0x3662ed89de80e3 0x1a4030c061032d) (w 0xd0464f406982ee 0x85c71c85a281bf 0x153422986091a4a 0x1ca44ea8ce5081a))))) (q (q (q (q (w 0x1ad435d86bd13ba 0x273c11982e305ca 0x105c1f784e90296 0xbc40e384188273) (w 0x53c27941938a32 0x1534586814f8a9a 0x9ac1b741bf8516 0x2a20e0c2b504e2)) (q (w 0x10044b686f91a1a 0x5040cc85a8838f 0x71c0e041418b16 0x13ac0f385fb165a) (w 0x440c183ab072e 0x1c04182e70976 0x7740cc4083910e 0x16ac1e58d8a8333))) (q (q (w 0xc920e0c3d10b02 0xf4400441c788da 0xf6c2af85a883cf 0x258c340800883eb) (w 0x12f400441fb9696 0x88e25b80088427 0x8ae032806f0151 0x22a2125c25b0a39)) (q (w 0x13c462424d84aa 0x7360e6835084ab 0x10c201dc4090075 0x18ec2e38d5118d2) (w 0x1a32135c5d90c72 0x388213dc6451286 0xe7c27042b384b6 0x191434680110906)))) (q (q (q (w 0xc5428440118976 0x3ac0328100856b 0x5ac5bb42e58152 0xc562ad800885cf) (w 0x22192c4810011 0x192c1968b491452 0x156417e433f8976 0x20e322808285fb)) (q (w 0x1e412d8b530085 0x1bb42a3861486c3 0x5e21b2ce8306ee 0x231a0bcc92513ba) (w 0x5f21b7c07912d2 0xad2029c19700a6 0x1ddc2d782ad0ae6 0xddc30a86110a8e))) (q (q (w 0x5f6492845b15a2 0x22156c22b0201 0x38fc43442b587b6 0xe5e1878402872b) (w 0x18fc74081e502f5 0x276c2ca416182c2 0x83a1cdc1fd134e 0x296c1ba41dd83ba)) (q (w 0x77404a43758976 0xe4e1c9847e83bb 0x521cfc73105a1 0x3b412843ab9006) (w 0xf2e056811284a3 0x38da1e8c059177d 0x2ffa1f4c0ed13d2 0xa0c4b5427d84fa)))))))) (q (q (q (q (q (q (q (w 0xc9623883248807 0x34430c804914c5 0x96c1704049936a 0x67c1fd8ae2881b) (w 0x10a606780a8833f 0x34a2218c0650565 0x1c6a219c3f901a2 0x3a7221bc0bb018e)) (q (w 0xf4419c4471877a 0x52c20543338666 0x10ec29e83f087a3 0x3b41258dac8817) (w 0x10ee2ee89070497 0x2a40bb89e3098d 0x3b411580ff018e 0x4f452a447f81ce))) (q (q (w 0x96c07681ff053a 0x97c3f34491800e 0x10ec22684908963 0x97c23f443b957a) (w 0x241448488730baa 0x154a21dc45b0876 0x164c4f3823309de 0x1d4c15f81f903e6)) (q (w 0x1de43be8de914ba 0xef431785770f02 0x73c2bc8e3088ff 0x11fc5d181cd1bd2) (w 0x165c2678459089e 0x11fc05b803a88ff 0x1dec15f8a5d1432 0x15c46558de90f02)))) (q (q (q (w 0x3c4211818b099e 0x15c43a68dea8077 0x133c15e816b11ea 0x181c01d82a50492) (w 0x12c4195843b01da 0x14ba01dcab7024e 0x22ba15bc2b70bba 0xec2ee82b70496)) (q (w 0x1104134403b957a 0x9a609387d70497 0x295415bc3411ba1 0x1724311403b8076) (w 0x353c01d8ad2857b 0x46425f83148077 0xafe003878d1292 0x6141a98567053d))) (q (q (w 0x252408c813d0c82 0x11aa18ac0070baa 0xafc18a403b8076 0x11346c2846a857f) (w 0xc5422d8ad2862b 0xee01d8aaf062b 0xd4e0a5869b1471 0x592033c16f00cd)) (q (w 0xdb40c2429d853a 0x1c2fd81190c82 0xd7e12f835e8877 0x11346a78d851181) (w 0x36b4434447f95a6 0x11fc23544918bbe 0x15cc2cd447f862a 0x5bc49084d30dda))))) (q (q (q (q (w 0x1a9c3a78a79110a 0x113c51c87351232 0x7f4078840908b2 0x12c6076835e82df) (w 0x5bc636843b1539 0xd9a21dcaaf089a 0x2e8a21dc43b14e6 0x286452680170612)) (q (w 0x1d4426789dd127a 0x2c41de84710e9a 0x1f5a00bc0f10812 0x1f7c00b87d1048a) (w 0x108c0b781270316 0x12c4437443b8876 0x91401c443b8876 0x5441c380170f6a))) (q (q (w 0x1efc3e082bf02de 0x101c226843b0482 0x12c455e401788ba 0x140c2e784c682a3) (w 0x5be2ea824501da 0x297449e82af1bed 0x2c046bd87590e9a 0xabe0fe8c3b0776)) (q (w 0xabc16482c5139d 0x1abc35881a10d82 0x1a44017873702da 0x49c2b8814b09d2) (w 0x24f477e41a183fa 0x1d643a684cf14ba 0xcea157c57108e2 0x6843da87bd048a)))) (q (q (q (w 0x1f0415f87c7055e 0x5c0a882410f7e 0x101c227845d08b2 0xc5401d844d08fe) (w 0x974431401794aa 0x29542268d8502a3 0x374428986168343 0x144c30e89ac855f)) (q (w 0xd4a157c2af11d6 0x26bc16a80ad03b6 0x32646dd8a0719a6 0x2b41a941db8c9a) (w 0x204466989af05aa 0x68415781db1182 0x295418a803b089a 0x193421f403b802e))) (q (q (w 0x68425888728343 0x19346dd833a83b7 0xec20381db0482 0x5e18a8a55002e) (w 0x36a01dc65303f5 0x139415a8653008e 0x2622023c5870ca6 0xd4c47641db8506)) (q (w 0x4d6324813483f7 0x22120c64d0699 0x9042c3884f0f4e 0x12c443342418c9a) (w 0x2ee2162c017055f 0xdb41b8832f053a 0x2426d88450ac2 0x1754272812506ae)))))) (q (q (q (q (q (w 0x99c14ec64f109e 0x113412082c519ea 0x2c0774241802e 0xecc223400b8baa) (w 0x3be2b88ae11606 0x122a164ce7f0575 0x113402343158682 0xf4c1ee8008865f)) (q (w 0xd3654f84348677 0x11c258828310de 0x4d443a436d889a 0x244c22684b106da) (w 0x90616280170482 0x2d4c1f98e0d0151 0x31c05442c580f2 0x8ac080810301d6))) (q (q (w 0x90413382c501ce 0x162c10281f48483 0x288c0a085ff035e 0x156c1ed814d18f6) (w 0x193c15f85870012 0xfda0a0c007109e 0x213c66980210b4a 0x281c0a6c64f024a)) (q (w 0x239a0a0ccf50282 0xb5405685a506a6 0x334c4d784b9096a 0x7d600388bd0142) (w 0x33ac010882105a1 0x974076825f07f2 0x10d415282ab0fa2 0x244c408804703ea)))) (q (q (q (w 0x7ea023caed0282 0x12d416a80ad0b4a 0x28466989af0972 0x11c3e388c30502) (w 0x11e0038aed026a 0x26bc67580bf05c9 0x5440a0c26707f2 0x98446a4047808e)) (q (w 0x26ec6e888a50a26 0xa9c154855283eb 0x269c1448e6d171e 0x13d436386b50e9a) (w 0x7f443380ed04be 0xa0405a81f511b6 0xb020fac8e11226 0x23c437481cd1c46))) (q (q (w 0x1b7c39c8779113a 0xb742b889e70d92 0x13a42b888a5005e 0x17a446a88db0882) (w 0x7d41338505056e 0xa0448982bf11c2 0x2d422a846508ce 0x175422688d70f76)) (q (w 0x736197802f81e2 0x137c24a8a9f039d 0x2d4140886f03fa 0x7d63278c7f0f5e) (w 0x97c152800b073d 0x1f043d7843501da 0x7d4489881108ce 0x2e0e6802f089a))))) (q (q (q (q (w 0x1f1c233867f1225 0x113401781350016 0x32a4155800c8017 0x13a445d8797159a) (w 0x1f1c3e087bd003a 0x119c22984630f7e 0x141467a89131022 0x4d400584a304ce)) (q (w 0x9040788047005e 0x2e00b844d0846 0x3112006c0751889 0xb3a017c4dd07ce) (w 0x19444bd84df07b6 0x2440d18112808f 0xf7c009809701ee 0xf2c0ed409780fe))) (q (q (w 0x17aa09ac1eb0416 0x1fc09a8013012e 0xe9c62289050fce 0xb3c483884507b6) (w 0x1f9c24a84b90976 0xbe3f3802f008e 0x2c226801711ba 0x22bc1828336808f)) (q (w 0x280442b8b1100ae 0x102450c81d901f6 0x269c0e786cb015a 0x241c3f382ab092a) (w 0xb3c03f8845074e 0x2ac432a8d4f117e 0x5c46e84bb089a 0x2c02388ff03fa)))) (q (q (q (w 0x6ac107801280af 0x28c69b8dd5034e 0x15c13b8115022e 0x12d44118047089a) (w 0x5c46e82cf00fe 0xacc43840478016 0x2c023805780ea 0x11e00587e7188a)) (q (w 0x208c1ff842d10e1 0x11c26e87e7188a 0x113400b800b11ba 0x1f9c02b8c44802f) (w 0x15e584829e808f 0x2e005801704dd 0x5e026892d0129 0x230a026c28b14fd))) (q (q (w 0xea404c40979302 0x12d425c834e8133 0x121c23a80088147 0x10e44b88008822b) (w 0x68e00381ae826b 0xa4a0d3c007147d 0x1c3c841ab800e 0x73600386f8835f)) (q (w 0x2820e7c0070705 0x1c10240a1800e 0x76e0038a8283b3 0x462012c0070049) (w 0x1c11c4119800e 0x816003834283f7 0x3620ffc00703fd 0x1c1ba40d9800e))))))) (q (q (q (q (q (w 0x1e00383e8841f 0xbe211cc2d50365 0x4743f340cf819e 0x9061d88838823b) (w 0x40407e80bb0455 0x263420081da8177 0x75a145c5dd0513 0x2543c0816d0116)) (q (w 0x3dc03f8ddd0aa6 0xd6442f84951c7e 0xa2442584dd117e 0xee42418d4f003e) (w 0x9dc13c879f075e 0x48c5c78d7b120a 0x1d3440181b9134e 0xaac29086c70e56))) (q (q (w 0x3b42ee89710fce 0x9bc483857110e2 0x23fc0fe88af1592 0x2b4338401f808e) (w 0x200c08486c90392 0x58415282b113ca 0x2dcc2e385cf0b96 0xa0c2ec84bb1276)) (q (w 0x33a4474887101da 0xcb42098011120a 0x2c47f8211003e 0x46023826f1592) (w 0x1e7c43880ed0515 0xc846ea87e70246 0x4401787490972 0x21c2008c26f1592)))) (q (q (q (w 0x7e137801106c2 0x48c3cf8393000d 0x17744b8813506ae 0xa4432a887101da) (w 0x2b2413780110fce 0x3b44384007803e 0x2b240088007041e 0x5fc5a9400784de)) (q (w 0x1d2421c80ed074e 0x4400f8007005e 0x200a003c26f1592 0xa0c1558b9f12b2) (w 0x248449283648023 0x62418783090d3e 0x7e0fe82830d4a 0x28242b881a518e1))) (q (q (w 0x11e4004402f8a82 0xaea045c4b90146 0x1dcc0a282cb14ba 0x19c430889fb0e72) (w 0x443eb40958be2 0x15a415e40a39162 0x1214584876300ae 0x1f4c6628d1f163a)) (q (w 0x3534076840d1036 0x31c3d240f787f2 0x4b408181010faa 0x39c1158267024e) (w 0x3dc4334109800e 0x3de28282670baa 0x13d407f86ff14a5 0x22dc16e886701da))))) (w 0x238401788df01ee 0x2c08488db11aa 0x39c11582670a0a 0xf7800e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9408961005855583051933),(2,990911778010669189),(3,16644759605),(4,14631420108),(5,14429167669),(6,136348636086303),(7,1121528813467713751),(8,38388006967740242669674527),(9,936845489248239751),(10,1499188),(11,7379593925533656744070),(12,812186592452325406393152118854),(13,10773348923201055662101),(14,616562146253667680506291388469),(15,1393950400152250758885029375301192953184296968),(16,123709488275657),(17,1121520015695740980),(18,123709353820317),(19,1148554810687758388),(20,16979255381),(22,123709353599123),(23,4686036006804833140809),(25,15369674953),(26,51178016225478991900676069276831260692),(28,819740899793084437),(29,1121528813467656405),(31,3210053240893223354372),(32,15348019869485292093447),(33,101167351791748),(34,1148554809210306647),(35,16644759592),(36,77682819070744941636812852),(37,136904230830167),(38,11363757328498583478292),(39,15033172055),(41,70125040170552226535768104),(43,1144019321397411893),(46,7637857377803532640389),(48,609136623815170812868958421032),(50,9195020328),(51,28135300469020532069232304747031250388287192621074),(52,609136624442364624320559374376),(54,7674750854955835465861),(55,9195003944),(56,1049439877441421352),(57,110510717607976),(58,9731907624),(60,13490004008),(64,66498963638429799104528517),(65,9408979020254092648649),(67,623988277988702333652834582581),(68,8154397711225463095432),(69,8449622218285310992597),(71,7674777876554807648392),(73,72846082657519208192385181),(74,21104030014092484748396365612954492948),(75,9372081013107238641757),(76,1004416528169443464),(78,6267579042081445952136738779922485),(80,1121518367771648213),(81,623982230776794342070380044329),(82,1080989819751538889),(83,1835152),(84,9798992004),(85,8080498149338322731155),(89,454911396825079830),(92,2535563671855190644012429787316228),(93,101165607075880),(94,10000425012),(96,846777895552704564),(97,1031441426146369683),(98,1026937826451808308),(100,10537312308),(102,10000310324),(103,125908511531141),(104,14295408692),(105,1531271707766267924),(106,1031445275242373253),(107,117108525670452),(108,9408681751889541693606),(109,1121520016971981000),(111,1148554810351878184),(112,2576175536713327825012629216600095),(115,136903627702419),(119,21104030014088857897150548729462652974),(120,67),(121,120960574529683),(122,4686036006804832878640),(123,628946083771259786297063415848),(131,89162190343223924555874370),(135,42540448221151261597989143113291628745),(136,572019280922091551),(137,76170443977819527712964661),(138,121510330744989),(140,1148557009912316124),(141,574473094896295818595895672964),(142,16643235857),(144,117112150016204),(146,140752589652175),(149,59485244966323649692154917557346189356),(153,15089819494550180372486),(155,563003285439946772),(156,2150185508172285532135217745436692),(157,13422362653),(158,1148557009912299708),(159,572019281593294921),(160,1121517267924459560),(163,609131483703406362285637804105),(166,76473745650161623049625813),(167,13134644785966536368173),(168,16711843924),(169,10773348923201055662084),(170,95118829191208),(171,95118829854760),(172,125905692565544),(173,846777893941313576),(174,125905154768936),(175,125905155432488),(177,8892344075504248758429),(178,774709854475821097),(179,1026915284114505769),(180,1026915284114505781),(183,1148554809546825911),(184,32039153918680209994088487),(185,100617059360808),(186,7379400237759766896661),(187,100616522227752),(188,69294386546878825179656394506584506428),(189,95668719894569),(190,567650473512517737174283131059254327394308),(191,1116994424627699753),(192,4686036006804833157161),(193,139103322218702),(194,1148549861341847756),(195,14020088505352818696245),(197,876630),(198,91820295004200),(199,1116972981668618372),(200,9076847523593658114088),(201,616563358684819084082625814569),(202,6789194543930004275240),(203,8560118003803140194344),(204,797231701709414441),(205,8560118009300698333224),(206,136904567234657),(207,63140865378312755687914631901024313397),(208,139104932995169),(209,12483674284),(211,140204578291884),(212,572004987136368669),(213,139100905914420),(214,1121528813467656376),(215,9408979020803848446100),(217,4612194980716792545333),(218,32704756629012435985860191938066136579382457188418),(221,1031448572636569773),(223,4612235513113841410093),(224,42540468493657344677027518490929897513),(227,9445881507354026614992),(229,9150157086438265118780),(230,116011966808201),(231,117111881113734),(232,14094753694022233456687),(233,309519165702432890982991708228),(236,132503634845841),(237,7785233146720233341073),(238,594274089530524593621742714921),(239,47834460495901),(240,1121522215591247912),(241,1085478024404041873),(243,1085491219885859020),(244,16108085391),(247,1387177408666705956),(248,1657386790648406057),(250,42041886280968502798124339788358524969),(251,1139547061341659350),(253,8301859074923093983260),(255,9408668240540165390376),(257,97318524297256),(258,120960574742580),(259,97318390079528),(260,132503030833192),(262,8560194574342788775976),(264,1117024664621219881),(265,1148541615004664012),(268,12282388532),(269,842263300809064500),(270,12013690932),(271,136902688038952),(273,1148541615004565708),(274,1148550411231813822),(275,508965587604021296),(276,9187509990133436178484),(277,9799016488),(279,139649050722388),(280,37782326446705681499455508),(282,68916630976878448095764628),(283,71939277558301698171461799),(284,7268580177124170367029),(285,1112492474402897972),(286,846777896961998900),(287,32704756627650309536322462834281711902519810113540),(288,1477234009393668164),(289,846777896022474804),(290,136904567234743),(292,855785096552431766),(293,136905708085288),(294,1657456617690325089),(296,1108003718585311284),(298,15034138720),(299,77078319118813095914799145),(300,136901614297140),(301,12416639016),(302,136903426236500),(304,3726625148993387438100),(305,65969835572562788519445135619644628998),(306,1121514515252518964),(307,16711622696),(308,1121531553655619624),(309,9445881505704490631358),(310,1121528813736173752),(311,2031772),(312,12819284141),(314,1139527817203261573),(317,1148557009308360919),(318,1711436584052023349),(319,15385147562959034818613),(322,14020966716627682312237),(324,74356870907057636556046481),(327,14020088508101261893661),(330,80273342496881),(331,132506789158952),(332,136905305301104),(333,1139527816062410804),(334,5132066196407287939256600177844265),(336,138551150108725),(337,1121531562514907176),(342,101165137281064),(343,1121519466947256416),(345,118209782022184),(346,1085491219885859022),(348,563008784071827497),(349,487335527000796349506957941368260634419220),(353,12581242458804897357860),(355,32039855025575894636969988),(356,59489200073339398133173576827180228628),(358,1085481872896081960),(361,115465624749957576580276307),(368,7933059328379652079799),(371,1612380483202244681),(372,9335174023513431007433),(373,3657466508899914249398273591088798048700645442),(374,1013427027905683604),(379,1148554809546907849),(381,1026937276964864197),(382,4888635187877106499887900612919428),(383,37783433305411993446514748),(384,1026937276696404100),(385,633901773527669425849100837065),(387,74961813274545293651157012),(390,12617964804669790478343),(393,4685981949314176983088),(394,136905372655656),(396,1148554810285105371),(397,1139547611097391156),(399,9408848402119392469088),(401,117661570236615),(402,123709890871453),(403,117661167575174),(404,117661570228358),(406,140202431144136),(408,481940690163900457),(409,54500497985454437562986660933270839314),(410,1080982121559294135),(413,123709689569425),(415,1148550411231879368),(416,136905372803112),(418,77380587588826834210037961),(422,6715186868710013370409),(424,15053020595190753755202),(426,7971749583082149293950498632990760),(427,123709689569481),(430,77078319244940828349309135),(431,1121514516997447830),(432,110513200799784),(435,140754200428656),(436,114860939934234693262360653),(437,1711436586065436741),(439,110511455109160),(441,38388006967745192753856543),(443,1711436583985127484),(445,9372062999807368347721),(446,15385147559110341468186),(447,1657386792527667217),(452,138555177050236),(454,76473413559224851750363342),(455,1531277205459083332),(456,5192923331761425184928329394389193),(458,107602810480701474429378601),(459,12101573072442571956231),(460,572019281391968329),(461,7464719093149544858080135938031657),(462,103366442246196),(463,855785096552300690),(464,572010484829167686),(465,1108003718115483700),(466,1153061708514468047),(469,11806740434632982380585),(474,117111747322013),(475,250093207781356225953725227025),(479,12101501001654058950673),(481,3394592769464752218180),(482,882795697455374469),(483,117110202990664),(484,8458339278116590256567403608973333),(486,549486988999696413),(487,9187437916043837841521),(488,126034243351505880654192681),(490,954864286542389301),(491,1117025213370474697),(492,68725181423645),(498,9187437931438745485444),(504,33853944789819433645621292),(506,1540300897656692809),(509,277331515718263861816842534956),(510,140204444524584),(513,4612235508163019161636),(514,1148557009844174920),(517,419248647505930095806747381927993737068585),(519,140204712927451),(520,572025879736918086),(522,29319919505400516607180838),(523,8322211925),(526,140754200363048),(527,136904835899432),(532,117107988775046),(535,455615737116792050061786447924),(536,118209782013992),(537,118211795853364),(538,4686036006802215632937),(539,1144000627015204990),(542,15053034108739421585474),(543,17181909089),(544,136904835670056),(545,1144037465621504206),(546,765124324423164410108444647477),(547,309519165997544756919495245870),(548,140752589643931),(549,9408852908469007302810),(559,314474553005963631645182869548),(560,132506789388328),(565,1278049),(567,128108474212392),(568,13577375657531823169577),(569,136901613223976),(571,990895282651799685),(578,1139542661952872654),(582,1135030266232471759),(583,1044945627757707304),(584,9187559537975673782313),(585,9445867996554674692252),(588,119688342092277903713206338),(592,12987079838376689000521),(593,136905372737576),(595,140204444622900),(599,12282159236),(600,136903627563165),(608,41875550220003123746487804135908474933),(609,4169459615997574561833),(610,77078208447370699675861175),(612,1148554810352246968),(634,124829523803925104213090417),(635,1139547610023633080),(636,139102516387987),(642,136904567349288),(645,1612350795582660649),(646,108211478820309032923086870),(650,136904231559264),(651,140204444622888),(657,117110337888392),(658,1153058408100331572),(660,136904567087144),(662,9482765981704517034036),(667,1724939136999809097),(670,11363649245956354228265),(673,86321730297989),(683,77380144830940816575168676),(694,1135037413527748780),(703,59485508672314142920595023586627493954),(705,1835190),(708,131957436039342),(712,8195039380925048233427537897537589),(719,140754536046718),(720,1490973),(722,1031444175731146949),(723,17046929534),(726,74357534917800991592398998),(729,1753174),(733,76171182117838041390915780),(737,1153058404811571252),(738,9335174023513430990996),(751,1080992018976014377),(754,945824577910232236332455313452),(763,2576145826757548934032338765496382),(764,10920963413135516311560),(766,983023526799527498958405967942),(769,4686035992509906731039),(770,4612194980716792684617),(777,309521885785527021148983107625),(782,16711622812),(795,16107044893),(798,13208440776057900687433),(801,563000536660877332),(815,8560253131035562279046),(817,1787965337157812228),(818,3726665691837676298313),(819,139104395993301),(820,126038375570805974517588009),(821,3318039),(823,1139547610023165980),(824,15385147558008749203476),(826,126035128835757662777286697),(827,4169450593402741030960),(829,13209409119246548131913),(832,1153054010859233485),(833,1842025026166161424),(837,3318043),(839,3318049),(842,3252517),(844,3252519),(846,120960977641668),(851,3547433),(852,8855342488319442526344),(854,117112082866309),(857,16107962480),(859,125908847075461),(860,131951865233439),(863,990887036851560596),(865,9445872512798751989812),(866,4686036006802215632944),(871,3547457),(872,954848891298807869),(873,1153061707440586959),(874,3252549),(876,1121499673590530100),(877,1333105624627838993),(881,3481929),(882,17047486590),(884,14942340130748496445506),(886,14610298737421724516418),(894,1914099668205010992),(899,1720444884227940439),(901,15348082927576656674823),(905,3514711),(911,1540278906820042774),(915,3514721),(919,3449189),(920,12349259909),(926,3481959),(931,1148554810352017592),(932,1117016417478754461),(937,3481969),(945,139653010940109),(955,309519165997544756919897989124),(963,1153054010859307153),(966,1148557009375387855),(969,12544222866021097775177),(971,4686036006804832895036),(976,138548129792097),(996,1013427028240867476),(999,117112082342021),(1001,122060220833975),(1012,8892235962171398430856),(1014,76171182140351087094431797),(1016,4685981960860525428784),(1017,1121528813467656244),(1019,4612194980715517476881),(1020,309522188459762320574771576876),(1022,140204713124024),(1023,1121528813736173783),(1024,1148550411231920335),(1025,11806479219254102499369),(1026,9408960992110882447510),(1027,15385039458423552778281),(1028,4612194980717128228937),(1030,1153060607123661005),(1034,15385147558008749203492),(1035,1153045214095073481),(1036,1121523864859607092),(1037,968391031296286854),(1039,16912449632),(1041,1117016417277452433),(1045,51177427936563469212387987541813526534),(1057,4612172462716038299684),(1058,123708816728197),(1059,1153045214095073425),(1065,140754200477748),(1066,2031760),(1068,139104865665236),(1071,136354073264332),(1078,2576175536713622981926657091674158),(1085,1121528813736091831),(1086,136351724003460),(1087,2064508),(1094,117112082825268),(1095,9335174029560744943764),(1099,136349240836228),(1101,139102583947446),(1105,118211795779636),(1109,1720444884831969359),(1117,1616862093603905637),(1123,101165606961204),(1125,34155733495852522185310281),(1132,15034122324),(1138,1148554808405721172),(1148,1013431976714641553),(1149,136905372737719),(1150,1657386792527724585),(1157,1540282755446358089),(1158,1540284404713799759),(1159,1720444885033271358),(1161,138555176222816),(1162,114860497212371975625351241),(1163,1720444882952806462),(1164,3416421),(1166,1148536116574019782),(1167,3383639),(1168,14647097636781151133702),(1169,3468379739161714933768),(1170,3416445),(1173,1153061708313116883),(1175,8117549263472565567628),(1176,1540282755446104086),(1177,8377090783557078043459013709586502),(1178,828760199582089268),(1180,108208269802994469883043910),(1182,3383679),(1184,4686035995259021262879),(1185,1153061707440644303),(1186,3121521),(1188,1148557009912430812),(1189,1032498819066385770107799896116),(1190,309517654545131344502293037076),(1191,196819964174406),(1193,118207835955252),(1194,1139534415213010996),(1197,9445854463210032070728),(1198,123709353918621),(1199,9445881515600766533777),(1204,12415565864),(1209,3416405),(1218,3137857),(1219,139654688735358),(1221,1153058409979388088),(1223,1112492474402766900),(1224,828748653166395444),(1225,1153054010859290825),(1226,5152296604368117580712124495601705),(1228,100065558036532),(1229,1144031413340717084),(1230,1143996227424780340),(1231,37783101282035263670394928),(1234,120410818715796),(1235,1441214007326769193),(1236,5571488736138276519967),(1241,1013431976244936861),(1242,120960709206068),(1244,7674773355910401163398),(1245,1139547611097391305),(1247,2535568626033531506717101809696788),(1248,3416373),(1249,101164801630260),(1251,1135030266232430748),(1253,123709756710964),(1256,9445881516150320717996),(1258,3514709),(1260,5111761501465225093724939937620132),(1262,3383655),(1264,140754200223796),(1266,140200551833772),(1269,1531277205459083284),(1271,1080982121559294004),(1273,9224371956933029240979),(1274,1121528813467697297),(1276,3121509),(1282,16711622708),(1283,136903426252884),(1286,101165606961285),(1287,3121495),(1290,954848892909838389),(1291,1724930340168548422),(1292,3449161),(1294,1589839394113216572),(1301,12618144956902162448454),(1303,26297272892449869982629908),(1305,487305120910400204753272916978563048489004),(1306,9408924968812025708745),(1307,9408956494009484419229),(1309,140204444623077),(1310,139100503121972),(1312,1711436586065731629),(1314,12544240884268099321929),(1315,3121493),(1318,14094924830807268507718),(1319,1026930678417760325),(1322,2031713),(1324,8855342465227416567954),(1326,3547445),(1327,136904768675892),(1328,1013427027905683508),(1330,12101573072442572193860),(1332,136904298651772),(1335,15385147558010427047996),(1336,1080965075706200198),(1339,828762946683412593),(1341,950360687451996212),(1346,1080985420899664029),(1347,1121528813467541688),(1348,309521885785499995704404811836),(1349,126035128889805807785943100),(1350,136905708339252),(1354,9445881522749001547966),(1355,13209192868947253592087),(1357,37783101282034714585768009),(1358,17046683745),(1359,12214853695),(1360,123154966773791),(1361,1711436586065690677),(1362,1108003719927218271),(1363,7674638263315883761806),(1365,1148536116775346377),(1366,1080987620459790493),(1367,16912449633),(1370,13422567496),(1371,16107044961),(1372,1179745),(1374,1491041),(1375,7748194943146652653865704089813023),(1380,2031840),(1382,4686036006804833157180),(1384,15385147560759206117436),(1385,14227873876),(1388,37783101282031965672456265),(1390,139648446742625),(1396,309517654545131344502293340220),(1412,17047216301),(1419,4058675554468357259286),(1421,16644276321),(1422,9076694401758298259591),(1429,9371972920119111884869),(1434,117110337675414),(1435,4686036006804832878630),(1436,1153054010859290769),(1443,140752588628049),(1449,110513267908741),(1450,14020088513050473963580),(1457,1080981571735781447),(1467,1612349145577234470),(1468,9408961006402586574878),(1473,16644833436),(1476,117659959222405),(1479,1657394489444892720),(1483,1612344197774909478),(1485,4686035992509906411542),(1487,1711437685778513980),(1488,1112516666678870180),(1491,1013424828613836816),(1492,12544348966810663952413),(1494,1720444885033402430),(1495,1720444885033213983),(1496,138550680191037),(1503,262470492295739760873408970758),(1519,1531277205727518788),(1526,1139527817807634633),(1533,14020097521898996146236),(1537,1720444885033427038),(1543,210015244607582),(1544,63473212927221098099327446318045315116),(1547,140204444549345),(1554,119687788577355255106830352),(1560,1445725307562344510),(1564,8412674679794329354372),(1566,1148554810352271575),(1574,1711471770639106140),(1575,14056927951404959309865),(1577,1720444885033402462),(1580,628949711471195463610590109880),(1584,1148554259522642124),(1590,15301640289),(1594,1139547611433017528),(1596,140204444491960),(1598,1153058410315161801),(1599,139104932864183),(1620,1612350795582922825),(1621,1720444884227964990),(1625,12349243527),(1634,1108003720128938134),(1651,1153054010859307209),(1652,563012082606710825),(1654,109961632555080),(1658,1139547610023649464),(1662,990909029500035205),(1679,1108003719927685270),(1680,1612349146315546697),(1681,140204444623049),(1685,1612349146516873289),(1687,210563859497030),(1692,1121518367436087431),(1693,101553901355195060925857864),(1700,77380661420850671200747726),(1702,139102516822173),(1703,139102651064477),(1706,1324083581899038729),(1715,1144032512986611838),(1717,1657386792661884945),(1719,2535563671855448907461402672087084),(1725,1657386792661942313),(1726,1711436585126035509),(1728,108314244595845),(1730,120960709206173),(1731,5192928280801204057383138422554758),(1734,110510986133639),(1735,9187478466036428816584),(1739,1148554809748234424),(1741,8892375602350102446216),(1744,110513268121735),(1749,4686036005155297222729),(1750,16712007863),(1754,139652338819167),(1757,17181909175),(1766,2576128491667288936085707345477676),(1768,1139547611097530583),(1770,136349979156614),(1775,2150158272886700134584118252052486),(1793,119687567288493311217205314),(1796,120960574890117),(1802,1121522215726686392),(1805,3726656681889508171817),(1806,117110337503365),(1809,1819524075560099884),(1823,13134536690777708732457),(1829,12349145109),(1831,38387896287276902206029894),(1834,68916889244808478203641988),(1841,208915598770235),(1845,208915598762037),(1851,2031633),(1855,1387137825308483604),(1858,1139534415615410204),(1862,9371594577064925405193),(1889,15302099044),(1892,13134644792563807584292),(1903,101165607075987),(1906,109960827248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4040758e1d0529 0x1312080c2670456 0x4261fc80ed100a 0x40655b80e70201) (w 0x23ac45c8e4b0c85 0x2b4c0a38aae826b 0x8ac28285d5026a 0x4d613387fd01ce)) (q (w 0x2ada0a3c2b310dd 0x219a080c101026a 0x244c30288b70212 0x1ff408088db11aa) (w 0x99c282800b01ee 0x73c08140f7800e 0x50426b8d391b1e 0x8ac13385d50bce))) (q (q (w 0x2cac0d9410181ce 0x13d209ac8ed1186 0x2e7c434876701da 0x51c1418135005e) (w 0x244c073822b0a0a 0x17541338c75099a 0x2c07b8c790202 0x2182017c00704ce)) (q (w 0x39c115802f0566 0x13ec311402f800e 0x12142e480570d3a 0x195c58e8d4d071a) (w 0xb846628d1f0bbe 0x97c40d8dad1b76 0x17541fc8abd01da 0x1e4c131849880af)))) (q (q (q (w 0xb4c1cb84d50942 0x277449e8a190e4e 0x1d343a8875712e6 0x3de1de84710e9e) (w 0x3dc43a84b10f8d 0x15c0c58151025a 0x15e07885d50846 0x1b1c4d382a5073d)) (q (w 0xa04076825f09ea 0x238415787bb10ce 0x53202bc0e700ae 0x120c14e40f788f6) (w 0xa9412f82e08203 0x4414186c50fa2 0x3de0fe80f70712 0x1d3408f8e850735))) (q (q (w 0x4a43d741358d8e 0x137c19d84830f1e 0x24f4655849509c6 0x193c3e882ab026a) (w 0x4d62b880db18fe 0x1524098868f1c45 0x1dbc3a98b8f1ad6 0xa0c36283d9173e)) (q (w 0x54409a83890022 0x7f4266857101ee 0x1f4a008c4230316 0xf5453840f78116) (w 0x33a447680f706be 0x3b412f8c7f0712 0x36c073801110ea 0x2c003802f00ae))))) (q (q (q (q (w 0x47c1af87c08023 0x4443780ed0fca 0x97c2c14011800e 0x12c43e240578ffa) (w 0x5bc3ef40f790e6 0x33a4098c1270fa2 0x3de02b812d01ee 0x219c674816f11a9)) (q (w 0x15e02b80f711be 0x18442f789431a91 0xa0c40186c9124a 0x9ac152827b0712) (w 0x15e02b84bb0c92 0x3de0b785df1b59 0x2c008805710de 0x28a008c02f000e))) (q (q (w 0x218455a88a518fe 0x218202bc8ad1166 0xbc008805701ee 0x1a008c0070016) (w 0x1754125402f8202 0x14e029848e80af 0x67448982e910cd 0xd3443a40a3848a)) (q (w 0x21bc0518283048a 0x4c2051c24500ae 0x187418f80a309da 0x4470a80a305ee) (w 0x97c19a40a3800e 0x7d2080cabd01ef 0x193c01788170306 0x33a4010838902a2)))) (q (q (q (w 0x15c43a886910ce 0x1c00880a30202 0xbe003801101ee 0xbc07bc0f710dd) (w 0x31e2017c0070022 0x4c643488d504be 0x244c3fe80830a29 0x15c080813119d2)) (q (w 0x44051802f01ee 0x110c72a4011800e 0x1f4c68f80030ec6 0x3b42ea83f91036) (w 0xbe71f87de8007 0x2af4001c87b0005 0x1cbc0174083899a 0x2e7c093876d0fae))) (q (q (w 0x2abc43d825d0506 0x6840418315157a 0xc4334083953a 0x211c0c140038076) (w 0x1a9c36d878f1672 0x21a40a58e3f0e6a 0x144c433886110c6 0xee3268dd11b76)) (q (w 0x219c43087ff0729 0xbe01787d68147 0x12541af800f0f75 0xbc155811f121e) (w 0x54405180ed10f6 0x1d9c3b6893d0e5e 0xec4898283173e 0x3e18a80830006)))))) (q (q (q (q (q (w 0xd7c1ea87310151 0x3c43a80ed04be 0xe07380830006 0x3e00181091579) (w 0x24497878d0919 0xd44054836300f6 0xa241208bdf01d6 0x10436f89d50266)) (q (w 0xe43c783d10e66 0x293c71f814b015a 0x21844348261076e 0xcb407380f10baa) (w 0xc28b8a3b099a 0x3c0a884230316 0x3c19f8866801f 0xe00186471b76))) (q (q (w 0x36b2007c5d50496 0xc55e802f8a3e 0x184c1558abe8077 0x13a43bc87d103de) (w 0x111433a83630296 0x194c2f8810f10d2 0x219c43a80210ffe 0x244c141800f005e)) (q (w 0x147c4dd80f10076 0xc28f8c3d0006 0xe00580070022 0x15c44ee82e71265) (w 0x1c4c48640078616 0xc442548e4e8017 0x2142b28384801f 0x8623e8a348023)))) (q (q (q (w 0x1c8c30783690815 0xf0a01dc7670d6a 0x28744654083977e 0x18a2042c3bd09aa) (w 0x30c41d540a3942e 0x2fc21440f78be2 0x1ae035818e817f 0x406522814b0585)) (q (w 0x494406882307d5 0x8aa084c47b09ca 0x9bc05d852301ca 0x21c412d88bf021f) (w 0xa3c5198d7c8263 0x1bfc4ea89dd0ee2 0x2ea42d785f30bea 0x23fc44a8467079a))) (q (q (w 0x4c420b88af07de 0xdea09ac003119e 0x241c3f38141895a 0x28ba0a3c003119e) (w 0x6ec3cf82d50782 0xfbc0ac8195040e 0x26fa0a6c8cf115e 0x53447482dd0a82)) (q (w 0x37540bb824f0b9a 0x105c45780f9015a 0x96c0ff85db119e 0x233c20b8283001a) (w 0x21c445781470006 0x180404081a6801b 0x15bc308863f089a 0x5cc1238b171272))))) (q (q (q (q (w 0x20606e85db02d6 0x81c10180d90345 0x2040ca81230f3e 0x1c3438889250e7a) (w 0xfbc0af830b0e3e 0x1f9c46788af082e 0x55c089408181ba 0x11343cf83c500f6)) (q (w 0x150456c874f06fe 0x20447482fb1516 0x1bc42280c718c2 0x1f9c006887d01ca) (w 0xa0c09a87c3028e 0x101c1f78029082e 0xc46788af0262 0x21c412d8a5511ba))) (q (q (w 0xd84137400d91fe 0x43a006c871001a 0x1f9a03dc87104b6 0x22fc20b83ef0c06) (w 0xc467830b00f6 0x11841834081915e 0x37540bb8061032a 0x47c3e180f9015a)) (q (w 0x176c0ff87e70412 0x21c412d8081120e 0x1ec45f83ef001a 0x18600188cf115e) (w 0x66c630820913a1 0x1f0c230815f108a 0x192c059811f11d2 0x21f43f38b9b120e)))) (q (q (q (w 0x295446e806101ba 0xfbc006887104b6 0x22bc03d88bf082e 0xbf2030c003119e) (w 0x24c42f40d98aae 0x364180835d0e92 0x47c3e18dd50156 0x93c3f38209031a)) (q (w 0x192c2ed81ff0322 0x3941108081120e 0x184115806500de 0x2374001807b10b2) (w 0x34438825b14aa 0x924584816880c3 0xcc05f8177041a 0x233c48381a9117e))) (q (q (w 0x1f9c1b087c30006 0x21c412d8d8101fe 0x295446e80791b36 0x1960068061052e) (w 0x7fc03482091b0d 0xc032864b0bb6 0xb3414b887104b6 0x2374030800d07c2)) (q (w 0x894194406594aa 0x65c0d48247120e 0x3a41798031117e 0x1f0c3f3806510fa) (w 0xa5c1b08d9b059a 0x3403083e100f2 0xc467887104b6 0x92006ca5511ba))))))) (q (q (q (q (q (q (w 0x504457403182fe 0x1f9c00188cf120e 0x103c084406191fe 0x71426040658c8a) (w 0x76c1088087125e 0xb420d89a503f6 0x241467488e901aa 0x11f44ae80cb00ca)) (q (w 0x22fc030826f0216 0x21c40068a5511ba 0xddc374406591fe 0x1c143be8591122a) (w 0x1a614186cd0ede 0x22bc479889501c1 0xc4678907082e 0x12ac6ef407b8fce))) (q (q (w 0x242c15d891506ee 0x27044b98925061a 0x1b1c364891f13ba 0xa944f289a70362) (w 0x20620b828307de 0x1f455380130121 0x45c08982a1037a 0x7a40f280548027)) (q (w 0x18fc03588970b12 0xcec191860113e6 0x1562a184dd07a6 0x2b452e873d0591) (w 0x1fc00987150e22 0x318425e84d91216 0x233c4798895092a 0x295446e800d0006)))) (q (q (q (w 0x18fc15085888027 0xcec43e860108ee 0x4c26e805507a6 0x176c01483ef12be) (w 0x1e7c44a88f30102 0x105c14187e70246 0x21c403081df0f86 0x23fc00188cf00ca)) (q (w 0x3452a88dd115e 0x5ec0f282368027 0x18c110832704a6 0x1c3202ac0fb00d6) (w 0x15406e871f0792 0x190c25e83d3015a 0x1e7c009844d155a 0x225410880810246))) (q (q (w 0xa0c2ed83ef11e6 0x77c3e18ce911d2 0x295446e8061115e 0x19420b88ff10e2) (w 0x1f9c0068003119e 0x1a0463087868027 0x1ec45f40558c96 0xb40ed841a80c3)) (q (w 0x42c1ad800503f6 0x16065895d080e 0x32c00289a50995 0xc13788711366) (w 0x4c52a88dd07ce 0x1673b879f00c2 0x233c002844d0395 0xc0fb89050506))))) (q (q (q (q (w 0x241c52a88dd0026 0xb044c28bac800b 0x39dc59c879e80c3 0x237400980050c96) (w 0x82c0e0406594aa 0x31844e88e770f3e 0x192c03284810e92 0x21c4009826f000a)) (q (w 0x160068a5511ba 0xc482803110b1 0x4e0068a5511ba 0x13e4065887d14b1) (w 0x1f0a018c85904ea 0xc40094065823a 0x4e0028003120a 0x12b443882ab01ed))) (q (q (w 0x23fc13780130fce 0xc4678907001a 0x2b401a8dd48063 0x7b4036887d01f6) (w 0x2494160828503d6 0x1e043bc86cf14ba 0x21c41418baf0556 0x24142f8826f0fce)) (q (w 0xf8c03b803103ee 0x23cc44a890710aa 0x140068003119e 0x222018ca5511ba) (w 0x17201acdd5011a 0xd407d887d05ea 0xd603b83e3155a 0xbbc00881dd0135)))) (q (q (q (w 0xd447c8c6100fe 0x21541f1807710e2 0x9bc0098ce911d2 0x2374002800d11fe) (w 0x3632006c03114aa 0x26e40f18a1500a2 0x124c630838106f2 0x1544c98787080a)) (q (w 0xcac032879f00ee 0x34325800507c2 0x4652a88dd0062 0x444c98a3719cd) (w 0x14018800d0c96 0x952002ca5511ba 0xe42006c00308d6 0x178c2de85c117da))) (q (q (w 0x4e12288ec8023 0x111a018c4410839 0x29a400240358952 0x15603a852280a3) (w 0x10443ef81230f36 0x398c3fc894e80bb 0x24944ee814f16aa 0x267c3a7874d1232)) (q (w 0x1543d1820106fe 0x17447684e90a82 0x97c078852918f2 0x75422340558616) (w 0x34842878ca91afa 0x17cc2fa89dd0ee2 0xf3437f89d50b5e 0x97405a846701a6)))))) (q (q (q (q (q (w 0xa04002830b00aa 0x15600185b301e2 0x7402ec529114d 0x156140800500aa) (w 0x115c2348dcd01dd 0x19a026c095009a 0x1c1c5c78d7b0716 0x24f43a98a4d16ee)) (q (w 0x2e7c3b3876f13ba 0xaa402680af021a 0x15c421a809d054e 0x13618581fd0502) (w 0x148c53b8063017d 0x97c63c81290f46 0x77c12e8227009a 0x1400185b301e2))) (q (q (w 0x4ec028805503fa 0x13631b800d0b42 0x11ec00885190605 0x244c001889b0c9e) (w 0x134002800d099a 0x193c63e83448023 0x97400680050bae 0xc2d980290022)) (q (w 0x3400284cd1226 0x2944344011809a 0xa34006832b003a 0xa6008804d000a) (w 0x1f42028c0030b65 0x305c43a88630352 0x1401480510882 0xa631b804d001a)))) (q (q (q (w 0x134014821f0009 0x21bc67488688053 0x44026800d014a 0xf6443140558052) (w 0x1f7a02ac01100aa 0x134674811f048a 0xa40088055000a 0x19bc48940118c6e)) (q (w 0x440068005099a 0x1ef420887c68053 0x1ebc12f852918f2 0x1400187b90616) (w 0x1ed410f87ae809b 0x340148005009a 0x1eba026c0110f82 0xaac3d240558022))) (q (q (w 0x97c63c87c7086a 0x3402a87c10506 0x14008804d0052 0x111c37e8068801b) (w 0xaa41538313094a 0x7f41418399086a 0x10642e585ba8023 0x40a014c2f10696)) (q (w 0x13613380cb0456 0x2abc002800d09f2 0x64a02ac00304aa 0x1adc1f2406599fa) (w 0x266c4ca88751a9a 0x19e244810b000a 0x1f4406583e51a99 0x3409387d704ea))))) (q (q (q (q (w 0x1a6001800504aa 0x247c4ee867b1529 0x167433b874d054a 0x252413b84950a7e) (w 0x174c320813d0232 0xcac09f83bd00ce 0x16cc006848900d2 0x95402a81fd000a)) (q (w 0xf3c3d040558006 0x106c67e83e480cf 0x19c00240698196 0x3412a805510e6) (w 0x105c56940558006 0x15445b80030b66 0x15600185b3082e 0x1a41f286b70bbd))) (q (q (w 0x21bc033c0cb1b5a 0x122427c8d4d009a 0x3402a8901117a 0xc00285b3082e) (w 0xe24065888e80ab 0x16cc20b805502a2 0x15600680050006 0xd1c32f831d1509)) (q (w 0xbc406180730052 0x251412640298882 0x15d46aa406b9cd6 0x28646958b970672) (w 0x35f43b3876d13ba 0x15041de830b099e 0x22cc1fe88a680db 0x35f40db801a80e7)))) (q (q (q (w 0x1b7c4928671102a 0x380c34a86d50032 0xdc28640198506 0x19f434b805f1aaa) (w 0xb6c0f981f906aa 0x1d4c53283390b3a 0x297448f89dd1432 0x1dcc3b3876d0ede)) (q (w 0x133c00c85471afa 0x1cc18583bd025e 0x1b200cc49d01e2 0x13a40e982d9020e) (w 0xc2c07884070032 0x127c00287d700d6 0x15400185b304aa 0x1134079804c8033))) (q (q (w 0x1455a8283010a 0x95402a85b3001a 0x1faa00cc0190006 0x6e13385e90ba6) (w 0x110412a849f093a 0x1400180190b66 0x2b34220801a809b 0xa0c303802918da)) (q (w 0xc12a8019009a 0x49c02a8005001a 0x17f200cc00304aa 0x1b7200dce031432) (w 0x35f2026c6df02f2 0xbac2a388fd128a 0xef424a84cf009a 0x13667482830616)))))))) (q (q (q (q (q (q (q (w 0x19dc36585470035 0x33a40fe82831006 0x174c026401b877a 0x1fac185801b054a) (w 0x1f4200dc13f093e 0x1134093841b00ce 0xa0c078801b010a 0x1542d9806b0196)) (q (w 0xc12a8019000a 0x218200dc00d080e 0x6c0978795079e 0x34002800304aa) (w 0xf1c1e780a68037 0x6400d832b19d2 0x2adc02a800d000a 0x9200cc00304aa))) (q (q (w 0x64006800504ce 0x140435f81648037 0x3542d281250bc2 0x11f420d85cb134a) (w 0x257401284910fda 0x6c674847d0196 0x6400280550c0e 0xa4434401b801a)) (q (w 0x181c0068003043e 0xa0c1958019003a 0xa6002801b00aa 0xa4032806910d1) (w 0x6c1958283003a 0x6423e800500aa 0xa64012401b801a 0x6c002800d0032)))) (q (q (q (w 0x1dc42a481868033 0x27ac11889d502a6 0x4aa00dc45b0506 0x184413e85490b5e) (w 0x1c44492873d030e 0xf0c16b82830e1a 0xfbc4658497077a 0x16bc54b402988b6)) (q (w 0x1b7449289dd0c22 0x1c7c01b83390dbe 0x1a6400d81330052 0x126c70183510d2a) (w 0x232c16b82df092e 0x5441f7845b0786 0xa0c18583bd00d6 0x640028ab501e2))) (q (q (w 0xc2d9825500aa 0x1440481508037 0x6c55a80550032 0x54200dc00304aa) (w 0x7a026c0050032 0x125c0418037007a 0x232c486871f0162 0xfbc22d80290c86)) (q (w 0x16cc07883bd009a 0x2ad402a806b0006 0x6e00182550036 0x35bc6e683111c9d) (w 0x7e2f883ef08c6 0x4dc014c01915a5 0xde02a800304aa 0xff432f82390fbd))))) (q (q (q (q (w 0x3fc32b87d101d2 0x181c133803100f2 0xdc056844108b6 0x954014800500aa) (w 0x954093801b0006 0xfc21240378006 0x291c13e403d884e 0x7c43bb8447071e)) (q (w 0xf424b84d111fa 0xfbc386874f121a 0x2dc05880f1024e 0x1dda01fc45b0c86) (w 0x61c1bb873f0016 0xa0c492817d15a2 0x2c405b803f07de 0x116c01b8ce90c86))) (q (q (w 0xcac12a85b30052 0x1acc02a80030036 0x35ac341843c8017 0x1d9c3a68b9f1546) (w 0x3c3e8825f000e 0x42c18583990c06 0xfbc0788283099a 0x2182003c5710be2)) (q (w 0xa0c003801d00ba 0x1540058051009a 0x21a2003c005001a 0x2ec1fe80dd0166) (w 0x283200dc87504ce 0x2ec07284af0456 0x144026801b04be 0x6e0038005001a)))) (q (q (q (w 0x1c00d801d00e5 0x154141800b000a 0x48c5d38348800f 0x1f4413380790d52) (w 0x1400383610882 0x42003c00b001a 0x5443eb81fd044e 0xa0c00c86c50556)) (q (w 0x1400381fd00aa 0x4600185b301e2 0x192400dcdbb0fa1 0x18c021401d8fd6) (w 0x97c53b80c7086e 0x2ab2014c8750f46 0xde4af833b0da6 0xc6401b8dbb0f1d))) (q (q (w 0x7409180290c92 0x2c00680050022 0x5241638d2e8023 0x16dc10b8dcd0bca) (w 0x2741168e7f0466 0xa9c15485710be2 0x7614181fd0d8a 0x1ce400e8dcd06f9)) (q (w 0x130c28481050a8e 0x20ac71183170d16 0x8b473f85b7042e 0xa9c15482ab0ae2) (w 0xa0c04e81fd0d8a 0x2904492870a803b 0x3c00f80b9028a 0xfbc2f880f108c6)))))) (q (q (q (q (q (w 0x7f436282a70552 0x3e05b80b10506 0x300c3838035171d 0x1d9c3b7893d0ea6) (w 0x39ac007801c803f 0xaa4153801f173e 0x7f414181510d8a 0x4c43a400f81e2)) (q (w 0x16cc00780010027 0xc0038ce90022 0x154006810b000a 0x239a000c00b0032) (w 0x3843f240078166 0x3e4778891115a 0x2d4c05484af1dbd 0x3c437825f1b42))) (q (q (w 0xc4668019117a 0x1400680550002 0x240c3248366801b 0x140058001001a) (w 0x14cc29b8c0e8003 0xa9c1f8400b8a62 0xdac0e8890f0bf2 0x1a9c492877f1546)) (q (w 0x1c5438687130d9e 0xa0c18589230856 0xc44051400d8be2 0x2af2007c4a90af6) (w 0x1400083411b5a 0x114449e8c108023 0x14f4201854b0d6a 0x16cc24e80f11086)))) (q (q (q (w 0x52c2f882830006 0x117c33a870c8033 0x642dc82151456 0x16cc07884e9037e) (w 0x15f42f882830006 0x27c73f401d8af6 0x67c1fd86630076 0x183c1b484510dda)) (q (w 0x297449287230c22 0x16c38a870d123e 0x1634006842b00b2 0xa0c24e80f10002) (w 0x742bd857d0be2 0xc2d9830b1b56 0x140d08000801b 0x1e9412f8b34803f))) (q (q (w 0x3409687d101ba 0x2c00f8aaf024e 0x44002849d02a2 0x2e54e80030b66) (w 0x2c0008647087d 0xbc439400b800a 0x4002801f1162 0x147c453400d8016)) (q (w 0x7e1e38dad0a26 0x19ac10b80e31261 0x747118019062e 0x744629890f1156) (w 0x127409385f1037e 0x13a400185b30506 0x147c4c340198572 0x1c343bc80191166))))) (q (q (q (q (w 0xa0c00f86690d92 0x2c0008005001a 0x97c430400d8022 0x189c3238d2312b6) (w 0x14000858d001a 0x2e00281510016 0x1400086671225 0x1e3a006c00304aa)) (q (w 0x2504091844d13ea 0xa0c6dd88750fa2 0x432985b3001a 0xc0058255000a) (w 0x11b4224844a801b 0x1a041d280090242 0x9540008653001a 0x2e00280030016))) (q (q (w 0x542006c4a304a9 0x6d2005c0050016 0x125c24d89dd0dc6 0x5ac6da84148023) (w 0x57c2e684af049e 0xb5429f850709fe 0x116c4928a6f1afa 0xd0413384170506)) (q (w 0xe8443a85d70002 0x2c00185b30616 0x36d44854019800a 0xfbc47680190e1a) (w 0x2c2d9830b0742 0x99c5bc40198006 0x49c00280010032 0x152c39c857e8033)))) (q (q (q (w 0x2ba456884970936 0xe8400c82dd0cca 0x42c682830616 0x105c22d83ef01e2) (w 0x6600580030b66 0xc2c09383a10fd5 0x7600185b30016 0x14264825f0fa1)) (q (w 0x1f7c093801d0002 0x641418101024e 0x2c1f7841708b6 0x3400cc0030b66) (w 0x3600080050006 0x194c27281250569 0xce40708e8c803b 0x242c38886e30036))) (q (q (w 0x137c2728495075e 0x3418583ef01e2 0x2ce42d9800b082e 0x140008653089a) (w 0x7e001801904aa 0xcca014cdbb10d5 0x28641fa890b168e 0x1d9c3b680b1123e)) (q (w 0x17c40078b9f0c86 0xa0c000865307de 0x954002800b082e 0xc2d9830b0032) (w 0xa400f859f001a 0x6412a80010ca6 0x7200fc0050006 0xc9432984df096e))))))) (q (q (q (q (q (q (w 0x47c3de801d874a 0x194c00f8a3b0036 0x6412a80050002 0x1ce411f40198006) (w 0x201c02084630dbe 0x386c19880b1016e 0x98416e814b09d2 0x34141830b0032)) (q (w 0xc2d9800b082e 0x380c69d84d4801b 0x291c0c340198df6 0x105c171854b071e) (w 0x7e03c81028037 0xa63a384c9114d 0xf2009c0131165 0x49c24e8b9f141e))) (q (q (w 0x341f780050026 0x190c05b80b10506 0xc2d9841708b6 0x28ec43440138016) (w 0x4c014c02904be 0x4027800d000a 0x3092009c0030b66 0xbfc321812f1242)) (q (w 0xe8424e800f062e 0xfbc078858d0be2 0x105c141845b001a 0x4c000804f0036) (w 0x3e00185b30016 0xc2d98a9d009d 0xae400c400f801e 0x66486870b1242)))) (q (q (q (w 0x191c0188ab5009d 0x140068001001e 0x62007c0030b66 0x9fc321870d0e4a) (w 0x4c00d800f0296 0x42c6804f08b6 0x2c1f7841701e2 0x3e00680030b66)) (q (w 0x2b407e89a90fad 0x97c13688a70272 0x3c445488b310c2 0x14251800d07de) (w 0x105c141800f0002 0x4e00185b30016 0x264c22689410fa1 0x16cc00584170506))) (q (q (w 0x4c4c5825f0006 0x14000800f0ca6 0x262c12f88748033 0x400786530026) (w 0x72009c019000a 0x5d409c40198ca6 0x3407888a9114e 0x2c20b82830946)) (q (w 0x6451d80030b66 0x14000800f0026 0xe443581388037 0x6c4c5825f0052) (w 0x128c14180130032 0x105c006800f0ca6 0x3c400080050016 0x79a000c0030b66))))) (q (q (q (q (w 0x2004111400387b6 0xbb423e87eb0042 0x2e06587c8800b 0x2a2006c12704a9) (w 0x71c004400f80c6 0x4e32583a50d02 0x418d401987ce 0x28142ea80488037)) (q (w 0x2c6a00ec00113c2 0x744aa88dd1a9e 0x78200ec87f0002 0x193429240218002) (w 0x28f458d40298002 0x4019802910e2 0x133432c86c28053 0xbe00080290c4e))) (q (q (w 0xc600080330451 0xc41e3813f10dd 0xa62768029005e 0x8bc53d852d0485) (w 0x295450285250ffa 0xcc06884070052 0x21c2014c0010b66 0x95423d85c5040a)) (q (w 0x7400080d10052 0x400a401d90fe 0x423982a28053 0x36211800c805f) (w 0xc6000801510e1 0xd6000865710a5 0x10cc05481851a71 0x297a01bc00101ce)))) (q (q (q (w 0xd201cc0010a26 0x33c00e8607006e 0xc401c80330baa 0x34e407380a8806b) (w 0xcc01a80db0116 0xce01885b3019e 0xc201acbb10699 0x2af402540218042)) (q (w 0x40188a0504da 0x9401a8874806f 0x21bc55e825518f2 0x743038a05006e) (w 0xc401080330846 0x5600080150002 0x27ba00ec00112d1 0x105c2d940218002))) (q (q (w 0x32cc4e180a88067 0x29a01bc0010192 0x4266846b04ca 0xee000823c8073) (w 0x35a01ec0010485 0x405e403f8002 0x10e00080cc8083 0x862024c0010439)) (q (w 0x44cc404b8002 0x14600086d8809b 0x2a3202ac0011409 0x444640598002) (w 0x17600088a280b7 0x6aa02fc0011269 0x44a540638002 0x19e00080c480cb)))))) (q (q (q (q (q (w 0x2782034c00112a5 0x44da406b8002 0x1ce000881880db 0x263a03dc0010475) (w 0x4060407d8002 0x206000899c80ff 0x297a041c0011321 0x401140858002)) (q (w 0x21e000842e8047 0x2982044c00114f5 0x414d408b8002 0x24600089ca811b) (w 0x962049c00104c9 0x401340958002 0x26e00080c8804f 0x170a04ec00101a1))) (q (q (w 0x410d409f8002 0x29600087f28147 0xe72055c00102b9 0x40aa40af8002) (w 0x2d600084a68163 0xe8a05bc0010a49 0x403840b98002 0x2ee000815a80e3)) (q (w 0x231a05ec00106dd 0x412b40bf8002 0x600082508183 0x9a061c05519e9) (w 0x240c47f80c58ba6 0x3ec2a1800e818f 0x154136400f8136 0x1ec4ec8ba08193)))) (q (q (q (w 0x21bc064887080f7 0x245a064cabd10ce 0x22ba065c3ed154a 0x16fc03d40238046) (w 0x11bc0558267005e 0x1ee2828870805f 0x48c5d880930f1d 0x33d42b8887300c2)) (q (w 0x219c155887100aa 0x2af43e8887503fa 0x21c2030c07b0192 0x219c03085d9004e) (w 0x4443e84027957a 0x99c4308d9710ea 0x3242c6802f083e 0x21c4432889b10ce))) (q (q (w 0xbe55e8015004e 0x1e3c13b807f006d 0x6a4091834d0f5e 0x32402a8c7910ea) (w 0x21c4431803310ca 0x219c0178015004e 0x5601487d1157a 0x68a013c27700c9)) (q (w 0x1a401e82730162 0xbe05d80a90082 0x31b201ec3151591 0xf42d94041802a) (w 0x195c03585b2807b 0xf65648627007a 0x40a013c02714dd 0x18605480438086))))) (q (q (q (q (w 0xe656480390b65 0x405c8063005d 0x99c2ea88670862 0x2b2401e85b30072) (w 0x2844e38d8e805f 0x1b44e384428073 0x18e02a8ac8807b 0x189c0318c590bd1)) (q (w 0x82032cac90baa 0x2b2403289bb00aa 0x33b401b8ee480cb 0x2b24032805501ce) (w 0x39c01b8ab880cb 0x1940318ac90656 0x49c01487d080c7 0x1de415280ca80cb))) (q (q (w 0x11aa000c0ed0002 0xdc550406380c6 0x15428f87dd01ce 0x2b2403188db010a) (w 0x175428f85e880d3 0xe601e803880db 0x9c544800110cd 0xe445b846705ba)) (q (w 0x147c2f88287114a 0x21402a801b10fe 0x235446d85d50c4e 0x18c03487bb1592) (w 0x842ef4001802a 0xbc01cc08500aa 0x54000858d1592 0xa443440018b66)))) (q (q (q (w 0xa4437402f802a 0x22402f8166807b 0x54704841b0b9e 0x15403e85e880bf) (w 0x70c356816680c7 0x17a403980630b82 0x147c00a809d00aa 0x194027800080c7)) (q (w 0x1c405f86b88003 0x11c0d680850fca 0x3f2023c001003a 0x29401c40658136) (w 0x5400080470062 0x27408140478b66 0xc4251800080d3 0x1f605987d880f7))) (q (q (w 0x2dc03d80630061 0x1fe00080310ca6 0x40188055150d 0x119c03287ae8127) (w 0x1540598e1b01ba 0x8c44d838902a2 0xbc000807f0126 0x1ec01880470846)) (q (w 0xc447d8000808f 0x21a201ec03d008e 0x16340104047802a 0xc42d98055007a) (w 0x1ee00a8ec28043 0xa1c36887bf0bed 0xf43cb803d0a82 0x2fc034807b153e))))))))) (q (q (q (q (q (q (w 0x8401185df00e2 0x30c02a887f010a 0x16cc078803d0b1a 0x8600a80010062) (w 0x175407680b90b59 0x846d680950096 0xdca010c0310b66 0x234137407b84ee)) (q (w 0x1fe000801d09ee 0x18f4011804d003d 0x101c010803d1176 0x133403f881f008e) (w 0x2fea00fc01d0002 0x50c13b8ec913f2 0x173c04482d50076 0x11f401f800b0842))) (q (q (w 0x207c01a8001007a 0x1334438805509ee 0x11c01e801f0002 0x142c1b5886c803f) (w 0x1fc40c080f5189e 0x21ac2b884e91176 0x105c0a888be806b 0x1ec03e403b8042)) (q (w 0x1bc06e80a9015e 0x2fc0328cb30046 0xf4000809b017a 0x21a401d801d0042) (w 0x5c2000c015003e 0x2cdc15482a703f2 0x2ec4208879701ea 0x181c000804710d6)))) (q (q (q (w 0x600f803d0076 0x17c40fe885d0069 0x7c43184170a82 0x4023803d0042) (w 0x4546c240018052 0x8bc039401d9556 0x1b9200fc001080e 0x8600080310946)) (q (w 0x99c01ac0e70559 0x359a01dc03100ae 0x214038803b0086 0x401882670b66) (w 0x404080fe8077 0x11041338052807b 0x13cc16a8b2b0286 0x18543b6872f09e2))) (q (q (w 0x20c3e38467050e 0x99c01e80330a82 0x23b4018890309d2 0x4010803b0846) (w 0x204081403d802a 0x10e000803104ce 0x22cc2208b890235 0x37402184070166)) (q (w 0x108c4768031007a 0xf600080150076 0x230c0198b2b0fed 0x1c43d188b3003e) (w 0x108c01e807500f2 0x23b401089030076 0x54000803104ce 0x16cc02b80348043))))) (q (q (q (q (w 0x3fa01dc03104ce 0xec0228ad3013a 0xc4010826718f2 0xc413380688077) (w 0x99c01a85b2807b 0xc401085d30496 0x1c140088664806b 0x2a6c5228b630dfe)) (q (w 0xfbc22d8041156a 0xd42118045082e 0x31e406f885d0076 0x842e9824b04ce) (w 0x2392008c0010062 0xf4018802104ce 0x39c0758060806b 0x842e9824b04ce))) (q (q (w 0x9a201dc0110062 0x1a01ec0310ba6 0x2a6c3ef4007802a 0xcc093803d000e) (w 0xd401d85b304aa 0x31e406f801101ba 0x54018802104ce 0x1c03885e8800f)) (q (w 0xc413380210ba6 0x1dc46268050800f 0x27ac4a689d50286 0xfbc0258087015a) (w 0xa400340118a82 0x240c0318906800f 0x230c00380011166 0x281c3a340218002)))) (q (q (q (w 0xd645f88a1117a 0x23a00ec01d115d 0x59c05181a303b2 0x1dc3f480fb1712) (w 0xf5c004812f0f3e 0xfc45789a5076a 0x540038035003a 0x23740108b8311fe)) (q (w 0xee05a88ac803b 0x7401d8d230d65 0x26200ec0290042 0x7340b187a303b2) (w 0xb400580a30246 0x2440458009000a 0x240c04085a70002 0x400e88b3045e))) (q (q (w 0xd5c10989b2800b 0x4a005c0910116 0x2c45680038006 0x6641d640138122) (w 0x16c2b6833d0b52 0x16041ae892b04e2 0xd5c3258019044a 0x2440458009097a)) (q (w 0x2740d78015000e 0x31447f81af0182 0x7404e80130046 0x230a002c007000a) (w 0x160008005006a 0x2472004c0010dc9 0x1f3c01580eb002e 0x19c0078c39046a)))))) (q (q (q (q (w 0x342d983f900ba 0xfc19580b50fce 0x2e0a006c015014e 0x24002800d016a) (w 0x230c05a88be800b 0x162002c0050002 0x14359400d8bbe 0x241c329809e800b)) (q (w 0x4002822f0102 0x4e06288be801f 0x3c00980910005 0x40634003800a) (w 0x19242ef85e2801f 0x5e00380150ba6 0xe0028003001d 0x1c00a800d115d))) (q (q (w 0x1ab465980a8800b 0x113404385cf0092 0x2743fe805f10fe 0x1c434887100aa) (w 0x174c002400d802a 0xc2c6800d115e 0x1646c80290012 0x241c02a80250b4d)) (q (w 0x2c137400d8002 0x14011800d018a 0x3600988c28017 0x1600080050016) (w 0x7c005c5d300b1 0xcac2c68ac90bbe 0x540038003000a 0x177c00588c2801f)))) (q (q (q (w 0x14195800f117e 0x5400380030b1a 0x5c00f400b8002 0x3400a80070bbe) (w 0x1419580030b1a 0xe00080310016 0xdc56e4005880e 0x9c36f83bf0f46)) (q (w 0x1b44598b2b01ce 0x6c02a8909012e 0xc003800111da 0x2382002c005002a) (w 0xe40008005014a 0x160188015000e 0x14018864700d5 0x1401c8030800b))) (q (q (w 0x22002c015000e 0x1f5a004c0311a46 0x116c09380411c36 0x1401985b304aa) (w 0x1e00380030012 0x1543e880110fc9 0x14019845b0b66 0xbc09380030062)) (w 0x1c00285b3009e 0x401488748007 0x18031018a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h51 h52 h58 h59 h64 h76 h79 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1202 32),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,(R u32 Z1512 32),Z2370,Z3412⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4163,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,Z1762,(R Z2589 u122 122),Z3708⟩,⟨Z990,(R u101 Z1940 101),Z2840,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1277 121),(R (R Z2169 u108 108) u122 122),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1548 u96 96),Z2390,Z3510⟩,⟨(R u16 Z781 16),Z1809,Z2691,Z3756⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2897,Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1339 u122 122),Z2299,Z3291⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2425,Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),Z1854,Z2764,Z3792⟩,⟨(R u85 Z1106 85),Z2030,(R u121 Z2937 121),Z3957⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4053 u27 27),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u76 Z1434 76),Z2345,Z3319⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,Z1728,(R Z2485 u80 80),Z3654⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),Z2796,Z3861⟩,⟨(R u85 Z1166 85),Z2054,Z3096,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,Z2135,Z3166⟩,⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1517,Z2374,Z3443⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4167,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u51 Z1771 51),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3715⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1959 37),(R Z2855 u115 115),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1305,(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1562 32),Z2399,Z3517⟩,⟨(R u32 (R u16 Z791 16) 32),(R Z1817 u115 115),(R Z2696 u115 115),Z3763⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),Z2909,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1388,(R u101 Z2317 101),Z3296⟩,⟨⟨(R u76 Z497 76),Z4127,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2433 u79 79),Z3615⟩,⟨Z897,(R Z1869 u108 108),Z2768,Z3820⟩,⟨(R u85 Z1111 85),Z2035,(R u121 Z2941 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z177,(R Z4057 u27 27),Z177,Z177⟩,(R Z1442 u96 96),Z2349,Z3325⟩,⟨⟨(R u76 Z546 76),(R Z4145 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1735,(R u57 (R u51 Z2490 51) 57),Z3661⟩,⟨Z934,(R u37 Z1908 37),Z2802,Z3874⟩,⟨(R u85 Z1171 85),Z2058,(R (R Z3102 u108 108) u122 122),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1230 u96 96),(R Z2142 u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4095,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1532,Z2379,Z3475⟩,⟨(R Z718 u80 80),(R u51 Z1782 51),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3721⟩,⟨Z1025,(R u37 Z1970 37),Z2863,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1313 u58 58),(R Z2217 u108 108),(R Z3237 u59 59)⟩,⟨⟨Z469,Z4112,Z469,Z469⟩,Z1592,Z2404,Z3525⟩,⟨(R u16 (R Z799 u12 12) 16),Z1831,(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨Z1076,Z2016,(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1392,Z2332,Z3304⟩,⟨⟨(R u76 Z501 76),Z4131,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u101 (R u65 Z1703 65) 101),(R u16 Z2444 16),Z3620⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),Z2777,Z3828⟩,⟨(R u21 Z1131 21),Z2045,(R (R u121 Z2945 121) u122 122),(R (R Z3965 u27 27) u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4062 u27 27) u60 60),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1484 85),Z2359,Z3331⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1752,(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨(R Z957 u27 27),(R u101 Z1932 101),(R u51 Z2811 51),Z3878⟩,⟨Z1189,(R u57 Z2070 57),(R u57 Z3106 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4011 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1265 121),(R (R Z2164 u108 108) u122 122),Z3200⟩,⟨⟨(R Z404 u80 80),Z4099,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1544,Z2385,Z3501⟩,⟨(R u16 Z725 16),Z1787,Z2687,Z3746⟩,⟨Z1040,Z1983,(R Z2883 u64 64),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1331,(R Z2221 u108 108),Z3260⟩,⟨⟨(R Z481 u12 12),Z4116,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u32 Z1608 32),Z2413,Z3566⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨(R u21 Z1085 21),Z2023,(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨Z151,Z4048,Z151,Z151⟩,Z1424,Z2340,(R Z3315 u96 96)⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,Z1724,Z2469,Z3645⟩,⟨Z922,(R u101 Z1894 101),Z2792,Z3832⟩,⟨(R u85 Z1156 85),Z2050,(R u121 Z3037 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4080,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u32 Z1501 32),Z2366,Z3341⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4159,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1758,Z2568,Z3690⟩,⟨Z979,(R u101 Z1936 101),Z2815,Z3882⟩,⟨(R u32 Z1197 32),(R u121 Z2093 121),(R u57 Z3118 57),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1214,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z291,Z4085,Z291,Z291⟩,(R u32 Z1513 32),Z2371,Z3424⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4164,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1763,(R Z2591 u122 122),Z3710⟩,⟨Z992,(R u101 Z1941 101),Z2841,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1282,Z2170,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1550 u96 96),Z2392,Z3512⟩,⟨(R u32 (R u16 Z785 16) 32),(R Z1812 u115 115),Z2692,Z3758⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z2900,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4034 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1340 u122 122),(R u101 Z2304 101),Z3292⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,Z1659,(R Z2430 u79 79),Z3611⟩,⟨Z883,(R Z1865 u108 108),Z2765,Z3810⟩,⟨(R u85 Z1107 85),Z2031,(R u121 Z2938 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4054 u27 27),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1435,Z2346,Z3321⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4142,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1729,(R (R Z2486 u80 80) u108 108),Z3656⟩,⟨Z929,Z1905,Z2797,Z3866⟩,⟨(R u85 Z1167 85),Z2055,(R (R Z3099 u108 108) u122 122),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R (R Z2138 u44 44) u58 58),Z3178⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,Z1518,Z2375,Z3447⟩,⟨Z671,(R u51 Z1773 51),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3716⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1960 37),(R Z2858 u115 115),Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R u32 Z1563 32),Z2400,Z3519⟩,⟨(R u16 Z792 16),Z1818,(R Z2697 u115 115),Z3775⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z2910,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1389,Z2325,Z3298⟩,⟨⟨(R u76 Z498 76),Z4128,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2434 u79 79),Z3616⟩,⟨Z898,(R Z1870 u108 108),Z2770,Z3823⟩,⟨(R u85 Z1112 85),Z2042,(R u121 Z2942 121),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4059 u27 27),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1475 85),Z2353,Z3326⟩,⟨⟨(R u76 Z547 76),Z4146,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1737,(R Z2537 u115 115),Z3663⟩,⟨Z936,(R u37 Z1910 37),Z2803,Z3875⟩,⟨Z1182,Z2060,(R Z3103 u108 108),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R Z400 u80 80),Z4096,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1533,Z2380,Z3489⟩,⟨(R Z719 u80 80),Z1783,Z2684,Z3722⟩,⟨Z1031,(R u37 Z1971 37),(R (R Z2880 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R (R Z1314 u28 28) u58 58),(R Z2218 u108 108),Z3247⟩,⟨⟨Z477,Z4113,Z477,Z477⟩,Z1597,Z2406,Z3543⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3782⟩,⟨(R u21 Z1077 21),Z2017,(R u57 Z2925 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1393,Z2335,Z3307⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,(R u101 (R u65 Z1704 65) 101),(R u16 Z2450 16),Z3632⟩,⟨Z906,(R u101 Z1889 101),Z2778,Z3829⟩,⟨(R u21 Z1133 21),Z2046,(R u121 Z3026 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z183,(R Z4063 u27 27),Z183,Z183⟩,(R u85 Z1487 85),Z2361,Z3333⟩,⟨⟨(R Z564 u79 79),(R Z4156 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1753,(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨Z967,(R u101 Z1933 101),(R u51 Z2812 51),Z3879⟩,⟨(R u32 Z1191 32),(R u57 Z2074 57),(R u57 Z3111 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4012 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1268 121),(R (R Z2166 u108 108) u122 122),Z3204⟩,⟨⟨(R Z405 u80 80),Z4100,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1545,Z2387,Z3505⟩,⟨(R u16 Z731 16),Z1796,Z2688,Z3747⟩,⟨Z1041,(R u101 Z1985 101),(R (R Z2884 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1336 u122 122),Z2276,Z3261⟩,⟨⟨(R u76 Z486 76),Z4119,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u32 (R u16 Z1609 16) 32),Z2414,Z3568⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨(R u85 Z1103 85),Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩⟩,⟨⟨⟨Z157,Z4049,Z157,Z157⟩,(R u76 Z1428 76),Z2341,(R Z3316 u96 96)⟩,⟨⟨Z510,Z4137,Z510,Z510⟩,Z1725,(R Z2482 u108 108),Z3649⟩,⟨Z923,(R u101 Z1895 101),Z2793,Z3833⟩,⟨(R u85 Z1157 85),Z2051,(R u121 Z3038 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z284,Z4081,Z284,Z284⟩,(R u32 Z1504 32),Z2367,Z3351⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4160,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1759,Z2579,Z3691⟩,⟨(R Z985 u115 115),(R u101 Z1937 101),(R u51 Z2823 51),Z3883⟩,⟨(R u32 Z1199 32),(R u121 Z2096 121),(R u121 Z3132 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1218,Z2112,Z3155⟩,⟨⟨Z293,Z4086,Z293,Z293⟩,(R u32 Z1515 32),Z2372,Z3427⟩,⟨⟨(R Z639 u5 5),(R Z4165 u60 60),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1765,(R Z2592 u122 122),Z3712⟩,⟨(R (R Z1011 u28 28) u52 52),Z1957,Z2842,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1553,Z2394,Z3514⟩,⟨(R u16 Z786 16),(R Z1814 u115 115),Z2693,Z3759⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),Z2903,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1378,(R u101 Z2311 101),Z3293⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R u37 (R u1 Z1666 1) 37),(R Z2431 u79 79),Z3613⟩,⟨Z894,(R Z1866 u108 108),Z2766,Z3816⟩,⟨(R u85 Z1108 85),Z2033,(R u121 Z2939 121),Z3959⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4055 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u76 Z1436 76),Z2347,Z3322⟩,⟨⟨(R u76 Z541 76),Z4143,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1732,(R (R Z2487 u80 80) u108 108),Z3658⟩,⟨Z930,(R u37 Z1906 37),Z2798,Z3868⟩,⟨(R u85 Z1168 85),Z2056,(R Z3100 u122 122),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,Z1519,Z2376,Z3470⟩,⟨(R u16 Z684 16),Z1774,(R (R u51 Z2617 51) u52 52),Z3718⟩,⟨Z1018,(R u37 Z1961 37),Z2859,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z459,Z4110,Z459,Z459⟩,Z1569,Z2401,Z3521⟩,⟨(R u32 (R u16 Z793 16) 32),Z1819,(R Z2698 u115 115),Z3776⟩,⟨(R u85 Z1069 85),Z2009,Z2911,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1390,Z2329,Z3301⟩,⟨⟨(R u76 Z499 76),Z4129,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3617⟩,⟨Z899,(R u37 Z1873 37),Z2771,Z3826⟩,⟨Z1129,Z2043,(R u121 Z2943 121),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z180,(R Z4060 u27 27),Z180,Z180⟩,(R u85 Z1481 85),Z2356,Z3327⟩,⟨⟨(R u76 Z548 76),Z4147,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1749,Z2541,Z3665⟩,⟨(R u51 Z943 51),(R u37 Z1911 37),Z2804,Z3876⟩,⟨(R u32 Z1187 32),Z2064,(R (R Z3104 u108 108) u122 122),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1242 57),Z2150,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z401 u80 80),(R Z4097 u60 60),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1536,Z2382,Z3491⟩,⟨(R Z721 u80 80),(R u51 Z1784 51),Z2685,Z3724⟩,⟨Z1036,(R u37 Z1972 37),(R (R Z2881 u52 52) u64 64),Z3906⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1319,(R Z2219 u108 108),Z3258⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,(R (R Z1600 u79 79) u96 96),Z2409,Z3563⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1841 u52 52),(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨(R u21 Z1080 21),Z2019,(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z1422,Z2336,(R Z3312 u96 96)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,Z1712,(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨Z920,(R u101 Z1890 101),Z2790,Z3830⟩,⟨(R u21 Z1142 21),Z2048,(R u121 Z3028 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4064 u27 27),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1488 85),Z2362,Z3337⟩,⟨⟨(R u76 Z593 76),(R Z4157 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1754,(R (R Z2565 u52 52) u58 58),Z3680⟩,⟨Z968,(R u101 Z1934 101),(R u51 Z2813 51),Z3880⟩,⟨(R u32 Z1193 32),(R u57 Z2076 57),(R u57 Z3112 57),(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1271 121),(R (R Z2167 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1546,Z2388,Z3508⟩,⟨(R u16 Z779 16),Z1798,Z2689,Z3749⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R (R Z2885 u52 52) u64 64),Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4031 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1337 u122 122),(R u37 Z2278 37),Z3262⟩,⟨⟨(R u76 Z488 76),Z4120,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u32 (R u16 Z1614 16) 32),Z2416,Z3569⟩,⟨(R u85 (R u65 Z868 65) 85),Z1847,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨(R u85 Z1104 85),Z2028,(R u121 Z2935 121),Z3953⟩⟩,⟨⟨⟨Z160,(R Z4051 u27 27),Z160,Z160⟩,Z1429,Z2342,Z3317⟩,⟨⟨Z512,(R Z4138 u60 60),Z512,Z512⟩,Z1726,(R (R Z2483 u80 80) u108 108),Z3652⟩,⟨Z924,(R u101 Z1896 101),Z2794,Z3835⟩,⟨(R u85 Z1158 85),Z2052,(R u121 Z3041 121),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z287,Z4082,Z287,Z287⟩,Z1507,Z2368,Z3352⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4161,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,Z1760,Z2583,Z3696⟩,⟨(R Z988 u115 115),(R u101 Z1938 101),(R u51 Z2824 51),Z3884⟩,⟨(R u32 Z1200 32),(R u121 Z2100 121),(R u121 Z3137 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,Z2117,Z3158⟩,⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1516 32),Z2373,Z3428⟩,⟨⟨Z651,(R Z4166 u60 60),Z651,Z651⟩,Z1770,(R Z2593 u122 122),Z3713⟩,⟨(R (R Z1013 u28 28) u52 52),Z1958,Z2852,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4018 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1296,(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1557 32),Z2398,Z3515⟩,⟨(R u32 (R u16 Z787 16) 32),(R Z1815 u115 115),(R Z2695 u115 115),Z3762⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z2906,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1384,(R u101 Z2313 101),Z3295⟩,⟨⟨(R u76 Z496 76),Z4125,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2432 u79 79),Z3614⟩,⟨Z896,(R Z1868 u108 108),Z2767,Z3817⟩,⟨(R u85 Z1109 85),Z2034,(R u121 Z2940 121),Z3960⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4056 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u76 Z1440 76),Z2348,Z3323⟩,⟨⟨(R u76 Z542 76),Z4144,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1734,Z2488,Z3660⟩,⟨Z932,(R u37 Z1907 37),Z2799,Z3873⟩,⟨(R u85 Z1170 85),Z2057,(R (R Z3101 u108 108) u122 122),(R (R Z3978 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1229 u96 96),(R (R Z2141 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z336,Z4094,Z336,Z336⟩,Z1520,Z2377,Z3473⟩,⟨Z715,(R u51 Z1775 51),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3719⟩,⟨Z1019,(R u37 Z1969 37),Z2862,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1312 u28 28) u58 58),Z2211,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z465,(R Z4111 u60 60),Z465,Z465⟩,(R Z1579 u27 27),Z2402,Z3524⟩,⟨(R u32 (R u16 Z797 16) 32),Z1822,(R u37 (R u21 Z2710 21) 37),Z3778⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z2923 57),(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1391,Z2330,Z3302⟩,⟨⟨(R u76 Z500 76),(R Z4130 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u101 (R u65 Z1698 65) 101),(R u16 Z2439 16),Z3619⟩,⟨Z901,(R u37 Z1879 37),Z2776,Z3827⟩,⟨(R u21 Z1130 21),Z2044,(R u121 Z2944 121),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4061 u27 27),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1482 85),Z2358,Z3328⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,Z1750,Z2560,Z3666⟩,⟨(R u51 Z946 51),(R u37 Z1913 37),Z2806,Z3877⟩,⟨Z1188,(R u57 Z2067 57),Z3105,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1245 57),Z2161,Z3194⟩,⟨⟨(R Z403 u80 80),(R Z4098 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1543,Z2383,Z3500⟩,⟨(R Z723 u80 80),(R u51 Z1785 51),Z2686,Z3735⟩,⟨Z1039,(R u37 Z1974 37),(R Z2882 u52 52),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1325,(R Z2220 u108 108),Z3259⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,(R (R Z1603 u79 79) u96 96),Z2411,Z3564⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1842 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨(R u21 Z1083 21),Z2022,(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨Z141,(R Z4047 u60 60),Z141,Z141⟩,(R u76 Z1423 76),Z2339,(R Z3314 u96 96)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,Z1723,Z2464,Z3642⟩,⟨Z921,(R u101 Z1891 101),Z2791,Z3831⟩,⟨Z1154,Z2049,(R u121 Z3029 121),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4079,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1500,Z2365,Z3339⟩,⟨⟨(R u76 Z605 76),Z4158,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1755,(R (R Z2567 u52 52) u58 58),Z3689⟩,⟨Z970,(R u101 Z1935 101),Z2814,Z3881⟩,⟨Z1194,(R u57 Z2080 57),(R u57 Z3117 57),(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R u1 Z414 1),Z4102,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1547 u96 96),Z2389,Z3509⟩,⟨(R u32 (R u16 Z780 16) 32),Z1800,Z2690,Z3752⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),Z2886,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1338 u122 122),(R u37 Z2287 37),Z3263⟩,⟨⟨(R u76 Z489 76),(R Z4121 u60 60),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u32 (R u16 Z1620 16) 32),Z2420,Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),Z1850,Z2753,Z3791⟩,⟨(R u85 Z1105 85),Z2029,(R u121 Z2936 121),Z3955⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4052 u27 27),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u76 Z1430 76),Z2343,Z3318⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1727,(R (R Z2484 u80 80) u108 108),Z3653⟩,⟨Z925,(R u101 Z1898 101),Z2795,Z3854⟩,⟨(R u85 Z1159 85),Z2053,Z3087,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,(R u32 Z1511 32),Z2369,Z3359⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4162 u60 60),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1761,(R Z2588 u122 122),Z3707⟩,⟨Z989,(R u101 Z1939 101),Z2830,Z3885⟩,⟨Z1201,(R u121 Z2102 121),(R u121 Z3138 121),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
