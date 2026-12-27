import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (lf 57349) (lf 8855301943827497320592) (lf 51682885550102) (lf 141303956119745)) (node (lf 1543675923) (lf 68723570810925) (lf 12913288357382577635406) (lf 3211601)) (node (lf 14966595735) (lf 55531042021381) (lf 1974501) (lf 1376363)) (node (lf 1433773) (lf 7449862223) (lf 679987) (lf 16644595832))) (node (node (lf 1409359877) (lf 32988906012692) (lf 16711950553) (lf 3211529)) (node (lf 172037) (lf 11732696719620923932726) (lf 1843297) (lf 3252619)) (node (lf 6509830161) (lf 13893165191) (lf 1941613) (lf 15772057652)) (node (lf 7315365933) (lf 53331750395921) (lf 16712114357) (lf 125358687682646))) (node (node (lf 4764803079) (lf 30239925518358) (lf 53332555817045) (lf 3309863)) (node (lf 3691175943) (lf 140200551833775) (lf 9445746397716005191840) (lf 139647641436176)) (node (lf 55528894341157) (lf 876635) (lf 62129856897103) (lf 12214829110)) (node (lf 11879702695) (lf 5839167571) (lf 8523849851) (lf 126459138850916))) (node (node (lf 11342520453) (lf 12819341499) (lf 123709890978005) (lf 3195205)) (node (lf 2147663892) (lf 1153027620231151776) (lf 1892455) (lf 16107044899)) (node (lf 100617059377319) (lf 6241755205) (lf 62129856946225) (lf 14228676692)) (node (lf 62126769446929) (lf 46734747664404) (lf 69827176546398) (lf 16644923512)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 9076770979996205891734) (lf 1157561459784024256)) (node (lf 10134659219) (lf 106115557138605) (lf 123710025162959) (lf 3244383)) (node (lf 999887088542466190) (lf 15369674949) (lf 1974441) (lf 1376380)) (node (lf 1532079) (lf 14966989007) (lf 2007267) (lf 17047249022))) (node (node (lf 4630683653) (lf 846776247694688404) (lf 8255152219) (lf 3244301)) (node (lf 5704425477) (lf 106115691405495) (lf 53332555735073) (lf 3277179)) (node (lf 15100813457) (lf 127008023044231) (lf 68727060930637) (lf 139650057355316)) (node (lf 15906250925) (lf 12396716465226540220432) (lf 17114800375) (lf 131955757547606))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 6241869909) (lf 3244331)) (node (lf 47832446984199) (lf 35738356260897) (lf 6913040483) (lf 12215148598)) (node (lf 10773348923200854310916) (lf 1794253) (lf 69826438291535) (lf 116561118134336)) (node (lf 16040452263) (lf 5839151123) (lf 8523833403) (lf 136354743648356))) (node (node (lf 112161729912964) (lf 4362575931) (lf 121510666338508) (lf 3162439)) (node (lf 1270064576834265106) (lf 1597507) (lf 60480052543558) (lf 1335420)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 62129789829168) (lf 15033983072)) (node (lf 97318524493969) (lf 9003002018649834406084) (lf 9445881521099734106334) (lf 17047576702)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 14564384981) (lf 3227907)) (node (lf 12013723795) (lf 35738356244535) (lf 15101321423) (lf 3342687)) (node (lf 1318945) (lf 125908377182341) (lf 893035) (lf 12080144436)) (node (lf 1053944579064430754) (lf 16040845519) (lf 2023635) (lf 126458065109076))) (node (node (lf 11074084997) (lf 9002857884217955877012) (lf 14967087323) (lf 3244315)) (node (lf 46732801122309) (lf 12953575607) (lf 436900847076114464) (lf 98965710602256)) (node (lf 319523) (lf 1777873) (lf 110016382146554406048989228) (lf 117659958689846)) (node (lf 4228259887) (lf 123709085573265) (lf 17114783959) (lf 125359358771296))) (node (node (lf 11208417415) (lf 9076653868811560468630) (lf 6510321749) (lf 3178801)) (node (lf 118209782145171) (lf 292768064666468384) (lf 59930162520133) (lf 14228414548)) (node (lf 125906229502117) (lf 1925327) (lf 140203907735783) (lf 126456722931776)) (node (lf 8781505959783715618958) (lf 14295916691) (lf 68727732019293) (lf 15772467302))) (node (node (lf 927837190414786694) (lf 8389107771) (lf 53332690001999) (lf 3342663)) (node (lf 6241624091) (lf 811075) (lf 131407143297191) (lf 12886278208)) (node (lf 11879653541) (lf 8707854109071898083468) (lf 17248952557) (lf 15436636262)) (node (lf 106114751766673) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 16644014200)))) (node (node (node (lf 1597587) (lf 1482805) (lf 16711885015) (lf 3318163)) (node (lf 3556941843) (lf 69823350956079) (lf 17114587355) (lf 3342701)) (node (lf 4362346513) (lf 56630687883271) (lf 1941739) (lf 123157382692916)) (node (lf 7315267629) (lf 1712209) (lf 1859763) (lf 136353669906516))) (node (node (lf 13221798021) (lf 34638307680279) (lf 14967070875) (lf 3227941)) (node (lf 116558232961156) (lf 17114341567) (lf 141302345474265) (lf 15771762704)) (node (lf 1466531) (lf 647235) (lf 1080994218402152620) (lf 12214689846)) (node (lf 7449468967) (lf 16175079633) (lf 16577650871) (lf 131956428636256))) (node (node (lf 1140924421) (lf 8254890043) (lf 68725718556749) (lf 3309887)) (node (lf 118209782145159) (lf 141300197728433) (lf 59380406698020) (lf 15302156388)) (node (lf 56628540203047) (lf 1679437) (lf 9372026984762366017710) (lf 136352327729216)) (node (lf 62125695688721) (lf 1744981) (lf 68726725247036) (lf 139653412798566))) (node (node (lf 7674638256168252850316) (lf 4362575917) (lf 69825364418639) (lf 3260747)) (node (lf 270233571573268492) (lf 1859779) (lf 1974503) (lf 14362673238)) (node (lf 483375) (lf 7449747535) (lf 1007699) (lf 1925315)) (node (lf 132503030800529) (lf 52232641372183) (lf 141304358969537) (lf 132503030800529))))) (node (node (node (node (lf 155653) (lf 1466419) (lf 9076798002144061571270) (lf 141303419248833)) (node (lf 5570207763) (lf 8389107765) (lf 123710025195735) (lf 3342673)) (node (lf 10403111055) (lf 11953868503918561476612) (lf 2040037) (lf 1925288)) (node (lf 1417379) (lf 7449731087) (lf 67076786634802) (lf 1015875))) (node (node (lf 2483101701) (lf 29140413874196) (lf 1117015867454570708) (lf 3227913)) (node (lf 434197) (lf 11732696719620923932718) (lf 53332690051153) (lf 3187075)) (node (lf 6510092321) (lf 15503909063) (lf 68727060930661) (lf 131953475846196)) (node (lf 11879686309) (lf 62127843418129) (lf 16443547861) (lf 126458199326806))) (node (node (lf 2617434119) (lf 34088551759894) (lf 68725987057755) (lf 3326247)) (node (lf 5838659591) (lf 17114325175) (lf 9445746397716005126304) (lf 1376291)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 62129856897071) (lf 139650191573046)) (node (lf 12819243183) (lf 6107603027) (lf 8389615707) (lf 15301697636))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 123709890928845) (lf 3227973)) (node (lf 1476558856) (lf 9445602264933595480224) (lf 61029808365639) (lf 16107462768)) (node (lf 127005338443943) (lf 7315497029) (lf 62129856716849) (lf 14362001475)) (node (lf 11215908654132681342992) (lf 50583239688212) (lf 69827176546366) (lf 1015915)))) (node (node (node (lf 1204357) (lf 3959873587) (lf 9076798002144061472918) (lf 3162371)) (node (lf 10403094675) (lf 105565801365676) (lf 140202833862871) (lf 3277151)) (node (lf 999903581619568790) (lf 14295801989) (lf 2039977) (lf 17047027838)) (node (lf 1925295) (lf 16040730831) (lf 2007251) (lf 117661971955796))) (node (node (lf 4630814725) (lf 1098981675319574692) (lf 6376087635) (lf 3277079)) (node (lf 5704687637) (lf 12953575611) (lf 53332622934096) (lf 3342715)) (node (lf 15101075617) (lf 8486466157489704943750) (lf 68727060930605) (lf 105565330604086)) (node (lf 12684992677) (lf 15101206735) (lf 16712130775) (lf 136353804124246))) (node (node (lf 11208302727) (lf 1107989974220161174) (lf 8389369947) (lf 3260715)) (node (lf 10256777044238822162438) (lf 35738356162593) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 99517413531813) (lf 1925325) (lf 69826438291503) (lf 117660629778496)) (node (lf 12819226767) (lf 102157552558725185994768402) (lf 114248139091603012690067514) (lf 15301836900))) (node (node (lf 11745239183) (lf 68723839311931) (lf 1826911) (lf 3211591)) (node (lf 12550627475) (lf 565315) (lf 60480052543526) (lf 17046986878)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 62129789599792) (lf 15301640259)) (node (lf 106114751783057) (lf 8117540287063797563540) (lf 9445881521099734106302) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 136903762043093) (lf 3252619)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 17114603743) (lf 3309923)) (node (lf 270353) (lf 1630279) (lf 909419) (lf 13087703092)) (node (lf 1417261) (lf 14966972559) (lf 2023603) (lf 14227955796))) (node (node (lf 10000375941) (lf 1098981675319459988) (lf 14832853203) (lf 3293467)) (node (lf 117110136283283) (lf 140200686117047) (lf 53332622835744) (lf 13087408144)) (node (lf 811043) (lf 972891882010476680) (lf 110016824881924623630434348) (lf 123157516910646)) (node (lf 7449485359) (lf 15101206733) (lf 17114783927) (lf 126458870415456))) (node (node (lf 13355901063) (lf 1531963) (lf 68725987057741) (lf 3211569)) (node (lf 12282159239) (lf 35738289045536) (lf 55531981545509) (lf 14362632278)) (node (lf 125906229436549) (lf 1794243) (lf 140203907735759) (lf 12885778496)) (node (lf 1450033) (lf 14698602707) (lf 68727664902236) (lf 131956831289446))) (node (node (lf 1187857) (lf 35738221977645) (lf 69825498701911) (lf 3162443)) (node (lf 4093911061) (lf 1614019) (lf 9076870067985174806694) (lf 1376323)) (node (lf 792726454291169416) (lf 1695823) (lf 17248952497) (lf 876611)) (node (lf 132504104607917) (lf 9003002018649834291348) (lf 9408965512754617893054) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 33538661834789) (lf 15101272277) (lf 3326211)) (node (lf 5704425491) (lf 69823216705591) (lf 140202699579599) (lf 3211631)) (node (lf 6509830161) (lf 12027664488512300269574) (lf 1958123) (lf 125356405981236)) (node (lf 4094009381) (lf 62128917192783) (lf 1728691) (lf 14228095060))) (node (node (lf 1105927) (lf 34638307581975) (lf 14698569883) (lf 3326245)) (node (lf 1237015) (lf 12819325111) (lf 141302345441441) (lf 131951059927056)) (node (lf 1859747) (lf 745551) (lf 1080994218401956012) (lf 15772074038)) (node (lf 4228243471) (lf 15101206673) (lf 2039929) (lf 136354475212896))) (node (node (lf 1188959098322862084) (lf 4228341811) (lf 6241820749) (lf 3326271)) (node (lf 2214780949) (lf 141300197728417) (lf 55531914428452) (lf 15436374118)) (node (lf 56628540137479) (lf 5436448837) (lf 8855513644349823500462) (lf 12885917760)) (node (lf 35737416605713) (lf 51132995510293) (lf 2089087) (lf 16107044971))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 12913153249393756520526) (lf 3293515)) (node (lf 414364153214615572) (lf 1613893) (lf 16175128745) (lf 15033761888)) (node (lf 876591) (lf 6375989319) (lf 1007667) (lf 16107044931)) (node (lf 132504104607889) (lf 51682885648454) (lf 141304358904033) (lf 132504104607889))))) (node (node (node (node (lf 548871) (lf 3691421747) (lf 8191327264458147414166) (lf 1157564758855909600)) (node (lf 1812127763) (lf 8389107757) (lf 140202833862875) (lf 3277139)) (node (lf 14966546575) (lf 11953940561512599404548) (lf 1876137) (lf 16107503728)) (node (lf 1925293) (lf 4058707078566841466894) (lf 2023669) (lf 1597564))) (node (node (lf 4630585349) (lf 32988905898004) (lf 1794139) (lf 3260681)) (node (lf 696341) (lf 11732696719620923899950) (lf 53332690051105) (lf 3195259)) (node (lf 53330676293649) (lf 14430036103) (lf 62129722662989) (lf 136351522422836)) (node (lf 12685025453) (lf 62128917192721) (lf 16443547829) (lf 14362173526))) (node (node (lf 4764917767) (lf 105015642742935) (lf 6510321755) (lf 3162411)) (node (lf 5838921751) (lf 17114325167) (lf 9445746397715736690848) (lf 1376419)) (node (lf 55528894275589) (lf 1695949) (lf 69826572574799) (lf 12885450816)) (node (lf 16040468655) (lf 5704933395) (lf 8389615675) (lf 15772450916))) (node (node (lf 756683911430455428) (lf 1548349) (lf 1008927827197329612) (lf 3293509)) (node (lf 2147663880) (lf 1153027620231053472) (lf 56631493189671) (lf 16644333688)) (node (lf 100616656707719) (lf 7315628109) (lf 62129722499121) (lf 14362894422)) (node (lf 11216124826914795126800) (lf 121510330785989) (lf 69827176415294) (lf 1925244)))) (node (node (node (lf 1335429) (lf 3691405331) (lf 9076798001593970114710) (lf 3187075)) (node (lf 14161191059) (lf 103916332548268) (lf 15101321431) (lf 3293535)) (node (lf 999903581619568782) (lf 125908377247941) (lf 1117024664420122792) (lf 100067638165556)) (node (lf 1532067) (lf 14966972615) (lf 2007219) (lf 123159530176596))) (node (node (lf 9463472261) (lf 1098981675319574676) (lf 8255168603) (lf 3293463)) (node (lf 3556941829) (lf 140200686117051) (lf 436900847076114464) (lf 10939924496)) (node (lf 123708011454609) (lf 14564253893) (lf 68726792429645) (lf 13087719478)) (node (lf 1433647) (lf 14027448465) (lf 16712130743) (lf 14362312790))) (node (node (lf 13355786375) (lf 1107986125593821334) (lf 53332555767885) (lf 3309867)) (node (lf 12282159251) (lf 35738289143856) (lf 8634112179769926238370) (lf 1335363)) (node (lf 99517145063557) (lf 1695939) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 16040583343) (lf 14430150867) (lf 17114816731) (lf 139653278580836))) (node (node (lf 13892722831) (lf 4094124085) (lf 53332690034775) (lf 3227975)) (node (lf 14698111123) (lf 581699) (lf 56631426072614) (lf 12080971828)) (node (lf 97318121824421) (lf 15906611405) (lf 62129655382064) (lf 15302418532)) (node (lf 132504104607919) (lf 9003002018649834406036) (lf 9445881521099733975230) (lf 16107143280)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 15101272279) (lf 3260675)) (node (lf 1220629) (lf 35738356211759) (lf 140202699612375) (lf 3178861)) (node (lf 532513) (lf 56630687948871) (lf 876643) (lf 116560312827956)) (node (lf 3288703013) (lf 16040714383) (lf 2056403) (lf 15772319828))) (node (node (lf 11074183301) (lf 1499191) (lf 16846135515) (lf 3178789)) (node (lf 117110136283269) (lf 12953575599) (lf 53332488618016) (lf 116557896908816)) (node (lf 1351843) (lf 647245) (lf 110016824868412175078228012) (lf 125356540198966)) (node (lf 4228243495) (lf 132506252353741) (lf 16577781975) (lf 15033262176))) (node (node (lf 1122313) (lf 4228358203) (lf 6510321741) (lf 3211583)) (node (lf 14429642887) (lf 35738154827808) (lf 59930162274341) (lf 15033720928)) (node (lf 1368103) (lf 1925339) (lf 140203907735727) (lf 15772155968)) (node (lf 35737416622097) (lf 14430134419) (lf 68727664902204) (lf 136354877866086))) (node (node (lf 26940249612297) (lf 4362575925) (lf 69825498701903) (lf 3195211)) (node (lf 6241624097) (lf 1630403) (lf 1892581) (lf 1597608)) (node (lf 385069) (lf 5436465223) (lf 9445818464107209818288) (lf 1925187)) (node (lf 106114751733905) (lf 1761367) (lf 141304358969585) (lf 17046683772)))) (node (node (node (lf 1089541) (lf 33538661720085) (lf 136904298930389) (lf 3350935)) (node (lf 3556941843) (lf 69823216672815) (lf 14967038159) (lf 3285391)) (node (lf 6510092321) (lf 12027736546106338197510) (lf 1925347) (lf 126455917625396)) (node (lf 3020201997) (lf 53331750412305) (lf 9224480056518695862450) (lf 139652204838996))) (node (node (lf 1543577607) (lf 34088551858214) (lf 9224371956933029675162) (lf 3211559)) (node (lf 3691175955) (lf 140200551866551) (lf 9445746397716005191888) (lf 136349106503696)) (node (lf 1351717) (lf 876623) (lf 1957999) (lf 131953610063926)) (node (lf 7449600047) (lf 16174948497) (lf 1153058410315284696) (lf 15033401440))) (node (node (lf 11342520455) (lf 4228341787) (lf 8389369941) (lf 3350935)) (node (lf 2214780937) (lf 869299194305052832) (lf 59380406452260) (lf 1335403)) (node (lf 10846928735012479320070) (lf 6241787981) (lf 9372022478413690945710) (lf 139650862661696)) (node (lf 62126769446957) (lf 50583239802948) (lf 69827243532351) (lf 16108052592))) (node (node (lf 7674638256168252833928) (lf 8389140541) (lf 12913288357932669026390) (lf 3342667)) (node (lf 414364153214566412) (lf 55531042086981) (lf 2040039) (lf 15302197348)) (node (lf 876603) (lf 7449731143) (lf 811091) (lf 16107724912)) (node (lf 8855301943827497320616) (lf 51682885648406) (lf 141304358904001) (lf 8855301943827497320616))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 9076798002144061571222) (lf 1157564758855909568)) (node (lf 3025491222364862709779) (lf 106115557187765) (lf 15101321435) (lf 3211615)) (node (lf 855771900466610318) (lf 14295867589) (lf 2040049) (lf 16644374648)) (node (lf 1433763) (lf 14027448519) (lf 2056437) (lf 17046683715))) (node (node (lf 2483200005) (lf 134702859460757) (lf 6376104027) (lf 3326217)) (node (lf 3556941829) (lf 11732696719070832541742) (lf 53332689952801) (lf 3219847)) (node (lf 12953329809) (lf 127008023109831) (lf 62129722662957) (lf 12080611380)) (node (lf 11879686285) (lf 12396644407632502292496) (lf 16443416757) (lf 15772336214))) (node (node (lf 4765048839) (lf 855784546461073558) (lf 68725718605909) (lf 3195179)) (node (lf 47832446984211) (lf 1581121) (lf 9445746396616225063072) (lf 12080930868)) (node (lf 10773132750418740527108) (lf 1679555) (lf 69826572574767) (lf 13087801408)) (node (lf 12819226791) (lf 6107619411) (lf 8523833435) (lf 131956697071716))) (node (node (lf 9887797121270329483268) (lf 35738222026805) (lf 123160135155916) (lf 3342661)) (node (lf 2147647496) (lf 1153027620096835744) (lf 61029808136231) (lf 1015843)) (node (lf 127005875314855) (lf 14832771277) (lf 62129789829200) (lf 15033172035)) (node (lf 106114751783081) (lf 121510330671253) (lf 69826371108926) (lf 17046683755)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 123709622509781) (lf 3195139)) (node (lf 10403111059) (lf 1564735) (lf 140202833862863) (lf 3318163)) (node (lf 999903581619536014) (lf 117111747289221) (lf 1925227) (lf 105565196386356)) (node (lf 1925307) (lf 16040714439) (lf 2056439) (lf 125358553464916))) (node (node (lf 10000343173) (lf 1098977826827436180) (lf 4501428942933745877018) (lf 3326231)) (node (lf 5704687637) (lf 106115691372719) (lf 53332622934048) (lf 11275468816)) (node (lf 303139) (lf 1712327) (lf 68726792429613) (lf 116560447045686)) (node (lf 3288719399) (lf 132506252353743) (lf 17114783975) (lf 139652339056726))) (node (node (lf 10134610055) (lf 1107989974220062870) (lf 68725987057749) (lf 3326251)) (node (lf 14429642899) (lf 35738289143840) (lf 1876069) (lf 1597603)) (node (lf 125906229469349) (lf 1794255) (lf 110621361578709332567638062) (lf 125357211287616)) (node (lf 16040452239) (lf 14698586323) (lf 17114816699) (lf 15435915366))) (node (node (lf 13892706439) (lf 68723570860085) (lf 69825498701915) (lf 3293511)) (node (lf 4093911067) (lf 680003) (lf 60480052314150) (lf 12215189558)) (node (lf 11879653543) (lf 14832738445) (lf 17248952559) (lf 15435874371)) (node (lf 106114751766697) (lf 9002984002601856041108) (lf 9445881521099197104318) (lf 139654083887216)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 136904298930391) (lf 3293443)) (node (lf 172051) (lf 69823350956087) (lf 14967070935) (lf 3309933)) (node (lf 794657) (lf 56630151012359) (lf 1007723) (lf 117659824472116)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 2056371) (lf 131955623329876))) (node (node (lf 13221666949) (lf 34638307680295) (lf 14832853147) (lf 3195173)) (node (lf 98966046916740) (lf 140200686117039) (lf 123709890961617) (lf 123154966773776)) (node (lf 1368227) (lf 745549) (lf 132507057627309) (lf 126456051843126)) (node (lf 3154436111) (lf 123709085556881) (lf 16577781943) (lf 15772418144))) (node (node (lf 1140924423) (lf 4094124083) (lf 8389402717) (lf 3277119)) (node (lf 14429905047) (lf 141300197744829) (lf 59380406698052) (lf 15301640227)) (node (lf 30239724199943) (lf 1053962173398220994) (lf 140203773452463) (lf 131954281152576)) (node (lf 62126769446959) (lf 14698569875) (lf 68727664771132) (lf 15436054630))) (node (node (lf 7674566190327676371080) (lf 68723839311925) (lf 69825364451415) (lf 3244363)) (node (lf 6241624085) (lf 1728707) (lf 15504023721) (lf 14228455508)) (node (lf 483373) (lf 6376005711) (lf 1007715) (lf 1597547)) (node (lf 132504104607913) (lf 52232641470535) (lf 141304358969569) (lf 132504104607913)))) (node (node (node (lf 872488965) (lf 32988906012708) (lf 16711885013) (lf 3178761)) (node (lf 46732801122323) (lf 11732417495893935570990) (lf 17114587351) (lf 3342703)) (node (lf 4362346513) (lf 14430101703) (lf 2056427) (lf 12080472116)) (node (lf 7315234853) (lf 62128917192781) (lf 16712114389) (lf 123159664394326))) (node (node (lf 2617319431) (lf 34088551858198) (lf 1810525) (lf 3227943)) (node (lf 5838659603) (lf 12819292335) (lf 8302034753247350751392) (lf 9664692240)) (node (lf 29140078338053) (lf 745539) (lf 69826572574823) (lf 136351656640566)) (node (lf 4058562945784431820814) (lf 1728595) (lf 2056315) (lf 139653010145376))) (node (node (lf 9731907717) (lf 8254906427) (lf 8389369933) (lf 3178821)) (node (lf 17593662603272) (lf 1153027620231151792) (lf 9003074083391570215076) (lf 1925283)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 1974385) (lf 14227767363)) (node (lf 62125695672337) (lf 50583239802900) (lf 69826438225983) (lf 16643981419))) (node (node (lf 1204243) (lf 4094074925) (lf 12913288357932669026382) (lf 3178833)) (node (lf 10805797015) (lf 46734412128261) (lf 1892521) (lf 15436415078)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 811059) (lf 16643981379)) (node (lf 8855234388183685070992) (lf 47834259308566) (lf 141304358772929) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea2e5c5170b95 0x93a3fbc31508e2 0x8ca123c2470b26 0x92a114c2290b1a) (w 0x17042f24233841e 0x1fe61e083fc849f 0x1fee2e9857907b9 0xab615682b70321)) (q (w 0x131a15bc5790bc9 0x2ac11047fd8bfe 0x100a400c2050fff 0x382401c5b10936) (w 0x18d40a448058156 0x201e003860b0c1a 0x178a404c0c501c1 0x16542f4480b8a7e))) (q (q (w 0x15ec11f480d8b22 0x20462c083fc901f 0xfae1f9858b07d5 0xf7a1f9c205047d) (w 0x16c420348138782 0x10142c8840a902b 0x205e244831f080b 0x2d440cc30b07dd)) (q (w 0x207605182209037 0x15f4274481f84ea 0x1d6a411c3fb1043 0x209e3de88258256) (w 0xaae15582b50321 0x1d6215ac4c909d1 0x19d2414c7bb0256 0x17fc260482b8d4e)))) (q (q (q (w 0x1c92416c12b0926 0x2052417c6ed0a16 0x1c5439483cd093e 0xae42f648318e2e) (w 0x20d62be83fa9067 0x20de15c82b10e85 0x92a41cc2c3048d 0x1d3a41dc5b30586)) (q (w 0x92a41ec6f10a0a 0x13fc3a8483f8b72 0x20ec39548418de2 0xc8c20448438eba) (w 0x211e2e085e0908b 0x101a424c2050445 0x15e42f0484b891a 0xfa2427c3fb109b))) (q (q (w 0xf041f04851860e 0x21562e085e290a7 0x102a42bc20f1075 0x102e2d8849f064a) (w 0x52c0a787c50321 0xc942024859826a 0x217614b85e490b7 0x122c42d485f8b82)) (q (w 0x218e2c9822c90c3 0x8f2432c1ef0321 0xfaa0dbc1bb036e 0x11ac25841bb860e) (w 0x186630c862c8963 0xd0c326868f0cf5 0x16ac2de462d82fe 0x21a60b2824c90cf))))) (q (q (q (q (w 0x21ae05982130459 0xdfe1bf8383109d 0x6a1c1c1f705bd 0xa3c125484f864a) (w 0x5fc30e864e90db 0x21be2d9824a8c9f 0x21c61588165048d 0x179a439c2b9021d)) (q (w 0x83c11648758a7e 0x18be30e862e90ef 0x1b9637287810035 0xb4a3c0c0231091) (w 0x5841234879852e 0xaf615e819090f7 0x213a43ec2b10495 0x171c2f2484f85ea))) (q (q (w 0x16442cd824c90ff 0x220e2d9824c9103 0x5fa442c58107c1 0x16a42de464d8c9a) (w 0x221e21b84c08b7b 0x1324444c53f09d1 0x22360fb82e49117 0x21ce095849310e5)) (q (w 0x932447c45701f9 0x4e436488918b72 0xa0c2eb4893826e 0x148c2ec489588ae) (w 0x226621a859c912f 0x8f244dc5c10bad 0x1604110489d852e 0xd0c415869a913f)))) (q (q (q (w 0x1a84308469b8a9a 0x228e00386491143 0xd0c00388a10ced 0x229622984aa9143) (w 0x19da453c205043d 0x15dc26c48a98d42 0x22b623983fa9157 0x8f2457c57f0479)) (q (w 0x187430d48b1840a 0x187610980928c37 0x22ce1ee857d09ad 0x8b415d81ab0321) (w 0x22d61078233045e 0x174a45bc2150321 0x2bc1ef48b98b82 0x22f609184ae9177))) (q (q (w 0x22fe39a85230e79 0x1bda460c5cf0321 0x14ac2ea48c3883e 0x231e2b085d4918b) (w 0x1a464c3a50965 0xf7a308c6130c22 0x175a309c2230b02 0x9dc2eb48cb84ca)) (q (w 0x233e05d80e0919b 0x8aa468c3630ba5 0x2ac42448d3841e 0x228e451817e91ab) (w 0x2ac46bc57b0441 0x1bb4466c8cd04ee 0x19240bf48d98de2 0xf7c2bc85d28c93)))))) (q (q (q (q (q (w 0x23762bd85d291b7 0xd0a46fc57709ad 0xa1c0c846778cee 0x238e2bc85d691c3) (w 0x11441f148e587ba 0x23a60d5822c91cf 0x2172475c0ab0445 0x15ec2f2485d8af6)) (q (w 0x1834305800691db 0x183622883de8c17 0x12ba477c451095d 0xacc2f548f1822e) (w 0x230628f88c091e7 0x12662e684990be5 0x1bc247ac12705b9 0x25407048f782ce))) (q (q (w 0x90247dc0bb11f3 0x158c25948fd840a 0xffc2c082408ac7 0x240629185d291ff) (w 0x39a481c2c30be5 0x11ac2034905814e 0x24262bd85d6920f 0x11cc385490b8442)) (q (w 0x85c2ce490d8df2 0x23dc395490f87a2 0x2446228881291ef 0x1752489c3cd080d) (w 0x1a1a48ac52b0502 0x1204415c3431056 0x238614488e0922f 0x12fa0d5c1ab0515)))) (q (q (q (w 0x45416a4919891a 0x11742eb491b84fa 0x204a48fc283123b 0x248e057892188ba) (w 0x2382410c82107fd 0x249617282e103d6 0xab2493c0a51241 0x24a617082e703e2)) (q (w 0x1ea20bc41710cd 0x14fc2f0486780d6 0x24b622e83de9257 0x105a497c5570321) (w 0x100a20bc5a10c02 0x120c20149318912 0xf54204493387a6 0x17b249ac5b901a2))) (q (q (w 0x24de2dc82b30916 0x17b249cc7e511c1 0x1324275493b8926 0x19863538660927b) (w 0x210a48ec5c11239 0x4f411448438176 0x250623484bc927f 0x250e2a4854b0c59)) (q (w 0x24f24a2c57d09d9 0x7b417249478a7e 0x252e2bb84e89293 0xaaa4a6c3b3098d) (w 0x253e17082e703e6 0x17524a8c48d0989 0xc4c27949538a46 0x8b413081aa92ab))))) (q (q (q (q (w 0x70417241ab845e 0x255e14488e10556 0xb8417381f10555 0x7ac03581d092b3) (w 0xa2447089570556 0x7cc0c8495792b2 0xb8417382a9055e 0x25164a283fe92b7)) (q (w 0x25762d982b30491 0x8a2489c40f1225 0x24da4afc02f0062 0xb6443349378bfe) (w 0x16242cc822a85b3 0x186e30d80068b13 0x23ca433c1ed11c1 0x23824b0c5870b0a))) (q (q (w 0x258e17382e5055e 0xa2a15ec2c10579 0x11742ec41898312 0x16940a9822e8583) (w 0x25960e4824882a7 0x83c11981c70499 0x23a6474822e838f 0x91a40ac48b1029)) (q (w 0x15a24b3c155051e 0x99449f49698a7e 0x25ae26484ec927f 0x8ca0e3c1c71169) (w 0xe5a45ac2b30b66 0x23042f5496d80da 0x4ac15582e492df 0x4400480b892e3)))) (q (q (q (w 0x25d6028824892e7 0x24b24bbc1c51181 0xac41234979815e 0x25f6189833292f7) (w 0x23024bfc27d0e81 0x26062f885ed0aaa 0x198a4c1c27d0fad 0xc14454c3431152)) (q (w 0x258c433895a930b 0xa240f982e690cf 0x17bc2c785f085cf 0x157628d855c8bdf) (w 0x156a195c2f50655 0x146c2ac455b8a36 0x133617c84cc8ab3 0x5aa2f8c415102d))) (q (q (w 0x4dc0b4416b826e 0x14ee28c853a82d3 0x8ca29cc5190a71 0x144429a48178b5a) (w 0x14ce28885328a6b 0x572298c5110a61 0x4c40af415d8262 0x57e17783ca8263)) (q (w 0xc6a182c2eb0609 0xbb418e431b85da 0x51e0978146863b 0xc0a1e5c5130a9d) (w 0x144c2a6430385d6 0x132e28a84ca8a9b 0x21820a4c12f0291 0x34c438454f882a))))))) (q (q (q (q (q (q (w 0x102e06a840a90c3 0x2562421c0c51085 0x11e41bf4871824e 0x250e289894286ff) (w 0x201a4abc12712ad 0x185c0034807825e 0x183e30780068c2f 0x5fa003c615000d)) (q (w 0x191c0bf46158c8a 0x5fe325817e8c8b 0xd0a323c6730685 0x19e41a1464b8cea) (w 0x19d633d83428ce7 0x57a1a1c67d0685 0x1a4c265415f8d0a 0x19e635485ca8997))) (q (q (w 0x172a33dc6ab0b95 0x1a8c33445cb8d4a 0x185635186148cd3 0x18da323c6a30c8d) (w 0x1a9c30746378d4e 0x191635386448c1f 0x172a325c6a70c95 0x1a8431145cb8d4e)) (q (w 0x18e635086388c47 0x198a31fc6a10c7d 0x1a8433646638d42 0x189634e86248cdb) (w 0x5fa003c69d000d 0x1a74339417f8d3a 0x18ce34786328ce7 0x19ba332c68f0cc9)))) (q (q (q (w 0x1a3c346466f8d1e 0x185e34786168cfb 0x196a33ac68f0ce9 0x197431d465b8cba) (w 0x190e32e86428c77 0x6a313c65d0c4d 0xd3400d465d8ef2 0xbde17b801a869b)) (q (w 0x6a179c2f30035 0xba400d46858eee 0xbd617a801a85d3 0x6a17cc2f90035) (w 0xd4c00d4347868e 0x1a3637a801a86a7 0x6a347c76d0035 0x1d1c00d46938ec2))) (q (q (w 0x1a863c2801a8d3b 0x6a351c7890035 0x1d9400d46a58efa 0x1aa6396801a8d4f) (w 0x6a355c7710035 0x1c4c00d46f58ed2 0x6e359801a8e27 0xd5a00cc01906ad)) (q (w 0x3c1ab46b38d9e 0x5600a8356801f 0x19721abc6df0d65 0x4ec266465d8dbe) (w 0x1a1636e8684899b 0xbe2174c6cd05d1 0x4cc26542f98276 0x1a36362868c8997))))) (q (q (q (q (w 0x1a4a347c6d90d1d 0x1b2c34e46938da2 0x1a8637486a08d3b 0x1a92351c6eb0d45) (w 0x1b4c35346a58dc6 0x1aa636486a88d4f 0x1bd2355c6db0d55 0x1b1c38946b38daa)) (q (w 0x6e356801a8d9f 0x1ab62ec852109bd 0x1bd610482071145 0x3c00a80190dc9) (w 0x9d416a47138fc2 0x23a4145822c8e5b 0x8822e7c5970b9e 0xaf44374747840a))) (q (q (w 0x1c8c29f871c8ec3 0x1da60a6822e8ecb 0xbda2e7c5870b9d 0x25da3b6c88102ca) (w 0xb842f685ef034a 0x16c424f82b905ca 0x1dde101823e8ee3 0xc0a3bcc0350455)) (q (w 0x15dc2e9477d8cbe 0xf0c450478589b2 0x22141104789878a 0x7c40f581908fc3) (w 0x220605e861083e3 0xd0a43fc46f10fd 0x159a442c39b073e 0x144c2b449598a4a)))) (q (q (q (w 0x33c049495b8a22 0x2941ef496387aa 0x32c003862a92ef 0x19d434b8534800f) (w 0x18ae106823e8a6b 0x35c43e4987817a 0xd0a43ec5b9041e 0x44446749898702)) (q (w 0x263623784ae9317 0x5e4152498f8882 0x160411f41798542 0xa9626885828543) (w 0x200a268c4451319 0x25c30b498d863e 0x5400c869c9323 0x15ec11e4993801e))) (q (q (w 0x3c00a86a2932b 0xae417149978fd2 0x266e15882dc9333 0x1f324cec39f0969) (w 0x144c2b3499f89b2 0x136436b49a18a22 0x2202097c12f0266 0x36435141338182)) (q (w 0x216e06a885a9103 0x1e0c4d1c52309ad 0x269617582f10ed6 0x1f8a4d3c44f0969) (w 0x26a628885170baa 0x1e124d5c5c112a5 0x195a4d6c523089e 0x26be12a82a302fe)))))) (q (q (q (q (q (w 0x174a4d8c2b30be5 0x82c2c149b38a2e 0x26de2e285d6936b 0xae42f949b984e2) (w 0x206e2d3881a9377 0x26f60d881b30bc5 0x26fe17782eb07b9 0x27060d881b30bcd)) (q (w 0x6c40d789951379 0x26662fe8998932b 0xea433fc6470cfd 0x27163ed877b1387) (w 0x271e2da83230805 0xa4181861b0ccd 0x104420349c985d6 0x145426c49cb879a))) (q (q (w 0xb7c1448980939b 0x90a4e7c5fd0566 0x26ca4e8c1b1035e 0x65c2ec49b38a22) (w 0x14b417e88b293a7 0x26de13589b693ab 0x24f24ebc04509d9 0x13624ecc1b3035e)) (q (w 0xbf43c449db8992 0x27764df83df07c6 0x277e1bd838109d1 0xc0a021c04313ad) (w 0x132426b49d786b6 0x278e45a87f493c3 0xcee19d83370751 0xea633b80970c21)))) (q (q (q (w 0x279628b85130bc1 0x279e14985c90bc9 0x1fd24f4c3db1391 0x27ae3f6875b0bfa) (w 0x10a4f6c5a70f35 0xde42f049ef8992 0x27324f8c4750966 0x65c2ea49cd8a22)) (q (w 0xa4c16749f38a5e 0x27de46f85d493eb 0x27ca01cc03905e5 0x1a3a4f9c52f1156) (w 0x27e60078019002a 0x21124e9c19913a5 0x8ca4fdc3cd0822 0x2d435049fd8b72))) (q (q (w 0x24e6374893893ff 0x94201cc1350071 0x11ac2024a0181ae 0x264a502c0bb1407) (w 0x166c20349938eaa 0xd6c1af88b2940f 0x280e1898a029413 0x119a505c5c90bc5)) (q (w 0xbd2506c3ef06d6 0xd7c3fd4a0f8032 0x1a5c29847fb86b6 0x1a7c2a64a118cea) (w 0x27d613589f49427 0x260250ac29905a5 0x16cc15989cf03e6 0x5435349cf8bfa))))) (q (q (q (q (w 0x285e3d38019001e 0x1022153c657054d 0x195e2dc832501b2 0x18b250cc3070665) (w 0xf0c1ee49e793ce 0x217642e823e9437 0x26062fe82ad1301 0x7cc0f682ad12dd)) (q (w 0xae42f7496f8bfa 0x7ec09382e2943b 0x10441e689c683f7 0x271e1bb84ae85c7) (w 0x287e23a846f0ce9 0x288623a846f0ced 0x265e3f48019132d 0x288e1e6841307d9))) (q (q (w 0x2382512c0d71075 0x21c44ab8925039a 0x113c2574957824e 0xe861d084b4944f) (w 0x642514c457095d 0x1fa20f6c1f303da 0x8aa515c51f0bd2 0x28aa516c139026a)) (q (w 0x113c3a04a2b8a36 0x113c29188b2945f 0x1e544ab86b49167 0xc945074a318da2) (w 0x543524a0f863e 0xbd2519c7dd0032 0xf3440d4a358166 0x28e62e185d2946f)))) (q (q (q (w 0x217251dc27b05a9 0x1474266485d852e 0x28f605983ee899b 0x156a3bcc7790459) (w 0x1241994a3f839a 0x290e2e0880a9483 0x291619280d90809 0x2892523c3d505ed)) (q (w 0x2944964a25841e 0x292e4ec82d29493 0x12ca526c49f0be5 0x11c18d49df93be) (w 0x271e4e384b4949f 0x294614a81590479 0x4cc529c15b0481 0x295632686490c2e))) (q (q (w 0x295e1bc837509d1 0xb403c49df93be 0x76c16a402d80f6 0x29660b0824880f3) (w 0x1bc252dc19f028d 0x2a41f14a5d8a12 0x9dc2ea4a5f8602 0x298e08b8a2894c3)) (q (w 0x91a532c11d11dd 0xeac2624a678176 0x1c2535c49114d3 0x1c608581090396) (w 0x1a2084c53f108d 0x1ec0d3803306de 0x167c1f7406980ee 0x69e291856880ef)))))))) (q (q (q (q (q (q (q (w 0x25ba0e5c52313ed 0x16f24b7c5af0aa2 0x9dc0e545bd8bf2 0x29b61d2856c8bf3) (w 0x29be17382ad05c1 0x197e305865f0609 0x2592538c2651135 0x34c34641cd839a)) (q (w 0xf342044965819a 0x2d4059868c94e7 0x16b44ba881694eb 0xe442ad4817841e) (w 0x25d602881688723 0xe1253bc5450bc1 0xf341f4437f86fe 0x17b40e688c0870b))) (q (q (w 0x243253cc2bd0bde 0xc241f44a7b90fa 0x7040b44a7d8836 0x110c23684ae82d3) (w 0x9ec4e982d48383 0x10541dc84c493a7 0x109c21583de94ff 0x2a0606283fe8857)) (q (w 0xf82541c2ef05da 0x2a1617582ef0156 0x382543c0a507c1 0xdc1f64a89822a) (w 0x2a362cf8a8b87d2 0x12d2547c11701c1 0x113c4df4a91822e 0x8b41098038937f)))) (q (q (q (w 0x28c07040398452 0x239a54ac1171527 0x231c2f148e7814a 0x2a5e2aa85ee918f) (w 0x12f2429c0af10a5 0xfb254cc3b9082a 0x88254dc4070b0a 0xbac26b4a9d84ea)) (q (w 0x4a425f4a9f85e2 0x2a8e2918a9e9543 0x2a962d785510bd1 0x2a9e17782ed1159) (w 0x17ba554c27d059d 0x2a722a9c553091e 0xc241f74a9d815e 0x21162da88449557))) (q (q (w 0x17ba556c5090de5 0x18e40a44aaf8926 0x2ace14182209563 0x81440e4ab58146) (w 0x207e102881e903b 0xe36203838d0811 0x2ade2d58413080d 0xdae1f6836b07dd)) (q (w 0xb3a506ca0d07d9 0x14f42744ab984ee 0x2af609484c49577 0x14e2018053080d) (w 0x2afe2d583cd0826 0x28fe2f48a3f0bd9 0x2aaa560c47310bd 0x4844644aab8b46))))) (q (q (q (q (w 0x10ec21b83ec9587 0x2b1605b83ee8877 0x216a563c115059d 0x2aca564c48d082a) (w 0x10e44434ab3840a 0x221e18483ea8873 0x1bca565c11905a9 0xf445554acd8a0a)) (q (w 0x2b4624884be959f 0x1dac3bd8aa30f05 0xb32551caad159a 0x173421e4aad852e) (w 0xe2c2f74acd890a 0xf3c5664ad38712 0x2b5613d88c4959b 0x81456bc297047d))) (q (q (w 0x2af256dc0c515b3 0x9dc10f4abd8926 0xe16184838495bb 0x94256fc3d3080d) (w 0x6e41e54ae18b72 0x2b8e2d989028797 0x932572c59b0495 0x80c1104ae782ce)) (q (w 0x8ba575c24b15d3 0x17a2576c20f0b4a 0xbb44444aef8916 0x53c576488985e2) (w 0x2bc6408824095db 0x10142038329148d 0x20445143298b6a 0x8f452882410522)))) (q (q (q (w 0x228e108822a847b 0x922432c1e710c9 0x109c1a14a478b6e 0x16d44fd4af386ca) (w 0xa6c14e862c93f7 0x13b40dc815c95eb 0xeb44b64af789d2 0x17fc0958770875b)) (q (w 0xf44059861c8ee3 0xeac1d9801492db 0x2bee408823e95f3 0x3c5194afd818a) (w 0x186c5794a338fba 0x175c11085d5004e 0xbc0b94af3843e 0x1bd41104aff806a))) (q (q (w 0xe162d183848deb 0x175a580c5c11129 0x118c4284b038502 0x2ac6558864890a3) (w 0x156a582c19f0bb1 0x87a0e7c1cf072a 0xffa1cac281160a 0x2c160648241008e)) (q (w 0x1da252cc2af14b1 0x21a2583c5a7016a 0x104451b486981b2 0x1b84291812e946f) (w 0x1b0c28285090dae 0x1b0e45489d6825f 0x932097c12f0dcd 0x45455446d781ae)))))) (q (q (q (q (q (w 0x1b9e15f82468dc3 0x22a62f9846b07f9 0x2aaa426c84d07f9 0x24aa584c3cd0822) (w 0x11cc2f04b0b88d6 0x115c25a4b0d8b82 0x2c462358a28961f 0x2522589c415080d)) (q (w 0x29bc17388e1055a 0x2236159888c9293 0x29be2d1830907e1 0x131a4cec44d1339) (w 0x11cc45e4b158712 0xee420d84c6917b 0xdd42bc88ac962f 0x168c1f64b1993e2))) (q (q (w 0xbc617884ca9637 0x2ada265c59f1445 0x10441c24a23879a 0x29f62d18a7c870b) (w 0x2752434c5b910d1 0x144429a49d588b2 0x25262fe89488a6b 0x28ea4f9c19513e5)) (q (w 0x16cc53c4a3b83ba 0x28261ae8a0894f3 0x1af23fdc4590ff5 0x1db255bc70700c6) (w 0x24d42dc84091126 0x110422683428edb 0x4bc0508990963b 0x2c7e06b872a9323)))) (q (q (q (w 0x197a590c1450445 0xeec263465f825e 0x56412a8a549647 0x2c960978241047e) (w 0x13aa261c3b90985 0x22be0d981b1115e 0x27e2593c0c501c5 0x106c25e49f98f8a)) (q (w 0x2044e44b298772 0x20609780e701ca 0x1efa595c0bf07f9 0xc544504b2d8c06) (w 0x4bc3fc83fb017e 0x192c343847e9143 0x2cc63c387e7165f 0x28d2599c52509ad))) (q (q (w 0xcb41f64a35816a 0xf72196ca3507e2 0x186c32f8343088e 0x8341204a35825e) (w 0x23441ee4b35818e 0x46c25a4b3788b2 0x2cee22b889a9673 0x254a59ec52313b5)) (q (w 0x24ba455c5231156 0x24be2d784f30a36 0x5400780190035 0x2c542604b3f8d72) (w 0x6bc0dc856a962b 0x29de2bc8a769683 0x257249dc2b91275 0x47c03c4b4382ce))))) (q (q (q (q (w 0x124026840480f3 0x12340678328809b 0x18b2005c0170016 0x136c26c83630a4e) (w 0xc8c4994b45825e 0x11dc2f04b478b6a 0x203c2f14b498b8e 0x2d36338831c9697)) (q (w 0x18b217fc2ff07c1 0x2d3e097847708f2 0x12ba3ffc2070ffd 0x250a5a8c4b306ba) (w 0x4bc3054943825e 0x183e097860e8c17 0x186a3c4c12f0f11 0x4bc308461b825e))) (q (q (w 0x185e09786168c23 0x193a326c12f0c99 0x4bc324464f825e 0x185609786148c93) (w 0x5fa322c12f0c89 0x4bc4ee417f825e 0x1e097800693bb 0x18b24f3c12f13cd)) (q (w 0x4bc4f4462d825e 0xea609783a893d3 0x26ba4e4c12f1391 0x4bc09949af825e) (w 0x29560978a548267 0x2bd211ec12f0479 0x4bc37a4af5825e 0x2bce0978af28deb)))) (q (q (q (w 0x4c2097c12f1561 0x1932558c6170c82 0x18d40a44b538c2e 0x270c0ed862c96ab) (w 0x16c305861e96af 0x192431f815c8c3f 0x2d6e23c85e696b3 0x6400780150d65)) (q (w 0x186c1a146b38f6e 0x2d7e08e8a2896bb 0x2d86120857f09d5 0x2d8e0ac829d1161) (w 0xf542dc80d1080d 0x170c296862c96cb 0x2d9e2eb85d90b8a 0x87c1108027100d))) (q (q (w 0x17841bb8566900f 0x11b433b4b698a8a 0x58445b4b6b88e2 0x242a45bc2470ec2) (w 0x2b9a5b6c45d015e 0xbc1994ae78b6e 0x8fa5b7c30b07d6 0x1c0a5b8c205018a)) (q (w 0x7dc3814b7389fe 0x7d43814b758fba 0x2de622783de96ef 0x1c0a5bdc473049d) (w 0x23432e416f82de 0x147c3bc822d0b3a 0x19b418e408d8a3a 0x164c3bc4b7d8cee))))))) (q (q (q (q (q (q (w 0x250c2f147798b0a 0xa3c5218b7496ff 0xae43f48b730fa2 0x14fc0d34b758fca) (w 0x2e0605580e2834f 0x11e41af867f074d 0x21342b58b4908e6 0x1dd4287853f12d2)) (q (w 0x2e0e295862c8cff 0x25d612489750495 0x15a25c2c5df0485 0x2e1e578840109ce) (w 0x74c2ff8a6d0d65 0xd541a881f5167e 0x7dc3ee85230696 0x3145c3434b8e06))) (q (q (w 0x16cc23587a70e76 0xd2c2f585ef0b62 0x1f740e987e50a46 0x146c5ba870303ee) (w 0x14143e2434b8a3e 0xd562d88a4c86a3 0x1c0a536c51b0a3e 0x2ce21a5c34b06a2)) (q (w 0x148c1a84b3f874a 0x16725c3c96916eb 0x147428f83cd0b72 0x1fa25c4c5a7041e) (w 0x7dc3ee834b170e 0xd2e3f281d30e06 0x10025c3c0c515e1 0x13e40ff4b8b818a)))) (q (q (q (w 0x2ddc0c5818509fe 0x2d321a5c34b0fa2 0xf242c14b4d8c36 0x2e3606383fc96ef) (w 0x2e3e132891d1271 0x61427c84ff03f9 0x240a5c8c34b0316 0x240e28d851f08d6)) (q (w 0xde01b808b05e9 0x217623980c510b9 0x2a025c9c37716b9 0x17ca150c0c50542) (w 0xa3c14b87e90b5e 0x1c825cac51b0a3e 0x29443164b9784ea 0x171c1af81a114ae))) (q (q (w 0x15ac505857b0aee 0x143c29f880b12d2 0x2e443e881d30eea 0x2e661a58755052e) (w 0x1f740fc81190d71 0xa5c55682d31732 0x2e661a5875503a6 0x15dc27483f90cfd)) (q (w 0x1f7429f880b0bce 0x1f440e986b903f2 0x74c33f41f99722 0x2d9a33fcb910fa2) (w 0x10b433c847f094a 0xffc1fe8583062a 0x9040ad86110792 0x5fc32484c90eea))))) (q (q (q (q (w 0x10b628786450d0e 0x10b4064823b0479 0x8841488141028a 0x143c16682d5043e) (w 0x81452881d30eea 0xd2c3aa8b910fa2 0x8f61a5875504ea 0x10b614b8a4d0fd1)) (q (w 0x146c28f848b0be5 0x1ae62cd8b128cf3 0x10b2589c4930be5 0x10b628d851f051e) (w 0x2d9e0cd81a109b1 0x10b414b85b10fd1 0x147c2d88aee885b 0x35c1234aef8a36))) (q (q (w 0xa3c05d82509737 0xc640648944973b 0xa3c09182d28193 0x25161a5875503a6) (w 0x8ac132811d05a9 0x1e9c39d823d0e42 0x16142c985b10b66 0x14143e289450bd6)) (q (w 0x176c0e9851b0a3e 0xd2c3aa870302e2 0x7f42858608847b 0x614250823d0ae6) (w 0x192211ec34b0316 0x174a4a2c1470c72 0x275c5cfc5c3088e 0xe9c34086610c96)))) (q (q (q (w 0x15b4015835b14ae 0x1dd428784d909ae 0x2e443e884c903a6 0x1cc28287c50a46) (w 0x1f7410081fd0fca 0xd2c0c581850ae6 0xa3c5574573847a 0x9f41664aaf8a36)) (q (w 0xd2c3aa8aaf03a6 0x1f9411e87b70ae6 0x15ce2858702847b 0xa3c14b8b9b0e75) (w 0x8f45cc87e8955f 0x16142c9822a9723 0x2e465c887029733 0xd2c3aa820f172d))) (q (q (w 0x74c55782cd0dae 0x8f43f4834b0eaa 0x1b5e5c8873b0b72 0x7f436b81f90f4d) (w 0x6140c5820100e6 0x7e611e87e90696 0x1cea0fec5090e05 0xa3c14b867f14ce)) (q (w 0x1f7410081f900e6 0x1d540c5818503fa 0x1e9c11e87e90696 0x123420141f98dae) (w 0x8f6327869e8403 0x87a0b7c16f03f1 0x150c31641f9827a 0x19fe2e085d48697)))))) (q (q (q (q (q (w 0x290a36bc2971485 0x14943164a67851e 0x16cc4794aaf8a4e 0x1f72479c51b0a3e) (w 0xac417241fd83fa 0x2e2e2398b8a8fbb 0x296e26d8a5b09ad 0x178259dc2651675)) (q (w 0x12fa5c8c4750a92 0x286a5cbc48d081e 0x185434a4b9b888e 0x2e8e05587e09743) (w 0x15b25d2c2931415 0x193a5d3c5251412 0x105448c4ba98372 0xdd453b83fa9233))) (q (q (w 0x2eae0aa824894ef 0x14a45d6c4590ba5 0x2ec606287f8975f 0x19e25d9c2c31625) (w 0x109c2e94bb58b62 0x36c4094bb78b86 0xd543d34bb98ff2 0x147c2278a271772)) (q (w 0x110c4424bbb8a36 0x186a5dec4af0966 0x16725dfc0bf0186 0x17525e0c7210b4e) (w 0x1f425e1c5c504de 0x2d642754bc589fe 0x24ac42685770186 0x143c1498bc50a7e)))) (q (q (q (w 0x2f1e11a870303fa 0x2f1a5e4c1970c59 0x170414c873b15aa 0x2c4a42fc1fd10be) (w 0xa3c28d851f0b66 0x1edc3f2885f0fd2 0x15a4294862c9627 0x2b543e884e7062a)) (q (w 0x124c2bc83c7172a 0x2bc414a840107fa 0x2c4c39d80c50522 0x7f43db87750a1e) (w 0x217e3f2885f0fd2 0x11c1e480210c21 0xff407280e10c92 0x3141488af10802))) (q (q (w 0x75c1658b130e76 0x1dd4287885f03ba 0x147c5d942cb83fa 0x1cec42fc5b30a36) (w 0xb2c1278afd0fd2 0x23ca165c7e50f6e 0x1f4408487e90bfe 0x1f943db870309fe)) (q (w 0xb2e165875503fa 0x1c0c0fe892b1789 0x2c92589c57911e7 0x13642b481970056) (w 0x1f1429189531346 0x24bc3e8850509ce 0x15f41e48b130fd2 0x20440aa83130af2))))) (q (q (q (q (w 0x314578840107fa 0x1b7c0c282cb0e76 0x1dd428e850f031e 0xb2e0fe87e50e06) (w 0x19e43f485c111e5 0x1e9c3db85b9051e 0x1fa233cc7e50596 0x1edc12788f390be)) (q (w 0x2bd233cc6790fca 0x175422c84470a56 0x17043ba850f1136 0x2c4c13282dc9627) (w 0x2c4e0fe828f02de 0x4ac58982e30f29 0x1514246842d0eaa 0x170449585e10fa2))) (q (q (w 0x7f416587a70f6e 0x1fa433c873b0fca 0x1e9c3db828f176a 0x8145e04b138596) (w 0x244c05d823f0406 0x2c9628e851f079a 0x1c0c1a8c95306a1 0x169426f4bb383fa)) (q (w 0x2f1e3e288591783 0x17fc3aa827d1765 0x7741664bb395de 0x53c5e04bcb84f6) (w 0xc0446a87c50e42 0x2a41f082fb0056 0x15e42e28a5114aa 0x147428c850f0af6)))) (q (q (q (w 0x29465d987030eea 0x1e545b987d11796 0x16c42ff8755164a 0x93c3f48aef0916) (w 0x7f43f287b7130e 0x19e439d82cb0f4e 0x841d442cb9626 0x38407283c70736)) (q (w 0xff402384b316a2 0x143c57881170802 0x31416581fd0eea 0x1c0c0848bc48753) (w 0xc0a33cc1fd0fca 0x268c01589d7114a 0x1f1429184c913b6 0x5e432a86610a0a))) (q (q (w 0xb1c11a84ff0fa2 0x16cc14785eb0c12 0x15cc28d851f0fd2 0xb2c25081fd0abe) (w 0x1fa45dd87030fca 0xb2c3f2828f0cf2 0x113c5dc8a2682f3 0x229608b82ca8cc3)) (q (w 0x2d444ef84430d85 0xac45284af0966 0x148c26489db1346 0x1f4433085050f8a) (w 0x1dd428787a716e6 0x1f940fe82cb0e06 0x48c15987548d87 0x2ae2452ca271776))))))))) (q (q (q (q (q (q (q (q (w 0xacc52649d78246 0x2e2439089d70eaa 0x16cc36188a50f2a 0x147c0bc824f0fd2) (w 0x5e616587e50a36 0x5e60bc83a90e75 0x1fa21d4c2651189 0x147c147867906aa)) (q (w 0xd560bc87a70a36 0x28a409182b90ea9 0xd5412787e914da 0x1f9416581790f4e) (w 0xd741b2856682f3 0x45416a81dd169e 0x143c2ef82990526 0xb2e0bc81fd0eea))) (q (q (w 0x188c1aac11300b5 0xa5c16746238cee 0x1fa42d989028cf3 0xfc47f46c388e6) (w 0x231606288a58082 0x11561cf84550969 0x240e3ba850f165d 0x286c29182fb178d)) (q (w 0x63c0c58427176e 0x5e4381851d0a32 0x1f9228cc1fd0fca 0x22aa514c7a7124e) (w 0x8bc13287c5027a 0x1c0c107887715da 0x18f2526c1fd0fca 0x4c41058a6d8c8a)))) (q (q (q (w 0x90c11f8547008e 0x2b541508a4310aa 0x1f9428785c1052e 0xea416e4aed83fa) (w 0x1dd4287828f15ea 0x1f942e081fd02de 0x151c02381308753 0xa8452188550486)) (q (w 0x143c1a186430752 0x11e40fe87e50eea 0x1dda1d4c17908ee 0x1dde16e822d051e) (w 0x197408a88610ea9 0x83c5268b070166 0x174a589c5a70e06 0xea429485d501ea))) (q (q (w 0x4440fe87e50b82 0x17fc50e4bbb818a 0x4543aa8bbb0fd2 0x11ac28d8b130e76) (w 0xb3a50ec7b702f2 0x9f40b28247051e 0x2cc070865d0176 0x83c5268b07012a)) (q (w 0x2c4e2d387e50e06 0x5e43818b75176d 0x20825bac1fd0fca 0x240c3e8837b0702) (w 0x16a481c46b172a 0x189413d8b9580f2 0x11fc343868b0c8a 0xa4414a8903066a))))) (q (q (q (q (w 0x844628b751552 0x31457680e101ca 0x5e42878b130e76 0x1c843ca8a1d0fca) (w 0x2cc430865c88ff 0x1c0c1078a4d160e 0x14a42ea46258b4e 0x4ac3bb83a904ca)) (q (w 0x7f43f2816f0b82 0x254c42c43a9818a 0x8bc407865d84ca 0x17bc2c9828f045a) (w 0xea43f485ff1456 0x1cec06280e1012a 0x287423f87550c4a 0x1c8451487950b4e))) (q (q (w 0x1c0c0c7818b0a36 0x1e9c3db817908d6 0xb721d4c1fd0fca 0x614146c2b1051a) (w 0xea410c816f031e 0x11fe08a87550222 0x14a42e9835d0acd 0xd7448a8af486bb)) (q (w 0x170423c84770bbe 0x1f940bc87750a1e 0x17ba312cb7103fa 0xa3c31287e90bfe) (w 0x1d5423f873b16e2 0x5e4235851b022a 0x11fe1d487a70f6e 0xb2e3f282cb1135)))) (q (q (q (w 0xb2c3f485b30be5 0x147c13b82cf051e 0x1e9c0bc846b0a36 0xb2e23f83a90fca) (w 0xb2c3aa812b0519 0x1edc0b7818f030a 0x5ca146c3a90432 0x17fc3aa827703f2)) (q (w 0x1fa40aa80550bde 0x189412080e5051e 0x1cec10280c516e2 0x1e9c1d4847f051a) (w 0x11ac381816f0a36 0x7e63db87e502f2 0x1fa4146ca670fa1 0x35c42f8ae70466))) (q (q (w 0x1c0c0fe820f0b72 0x29443ca42cb8fca 0x290c3f485b1164a 0x2f2c4c38b730fa2) (w 0x11ac165873b085a 0x1edc0fe87e502f2 0x62c5c743a983f2 0x1a1c5d7864a88ff)) (q (w 0xa3c2f1854508f6 0x143c28c847f05ba 0x7f40bc816f0eea 0x1f12312c7e50b82) (w 0x226c4a9843f070a 0x5bc14782dd04ca 0x1f942e0811103fa 0x2c942da87d08d17)))))) (q (q (q (q (q (w 0x1e5434587779486 0xfd40bc846b0c4a 0x1d5443e873b0222 0x1f943db81f90752) (w 0x17fc577468b83fa 0xea43aa868b0fd2 0x18b21d4c1f90f6e 0xb4c0eb8561175a)) (q (w 0x2b543ba850f0a32 0x1e52345c7e503fa 0x1f442da868b164a 0x10b42f18a430a8a) (w 0x11ac4fa82cb0e76 0x1f942e081fd02f2 0x1a2e22e85d28597 0x2342d287c50a46))) (q (q (w 0x16e4434879508fe 0x17040fe820f1712 0x1892046c7030fca 0xd4223fc7b70256) (w 0xa3c09582dd04ca 0x1f942e081fd02de 0x11fc3ca87770e06 0xb2c3aa808d0e76)) (q (w 0x7f43f2817908d6 0xea40fc83f50f6e 0xb2e3db88f3011b 0x1e54348851908f9) (w 0x2c9413581d70c9e 0x1cec16782d31796 0x17fc14787550596 0x1fa42d88aef176a)))) (q (q (q (w 0x11ac28783a9011a 0x1edc0fe87e502f2 0x244a046c1f907ea 0x29b409842cb81ae) (w 0x10fc04a8b1a86a3 0x254c2eb82210f8a 0x2f121d4c1fd0fca 0x247c390447d9486)) (q (w 0x11fe3f285c1011a 0xb2a28cc35d0c59 0x5e423582cb8b72 0xea2312c7950f6e) (w 0x189439d82050506 0x11fc3ca840f079a 0x7e43db87e50b82 0x2eca1d4c08d0e42))) (q (q (w 0x1cec3a380db101e 0x1d5413b82cf10be 0x2bbc5da85ff051e 0x23439083a90fd2) (w 0x2363f287b703f2 0x35c573828d0465 0x1f94381820f0b72 0x2cec16f41f983fa)) (q (w 0x5bc147842d0eaa 0x12843f285db0c0a 0x1e9c0fe855f0ae6 0x1cec23e817908e6) (w 0x1c0c23987a703f2 0x7f43f2808d02f2 0x129446582dc83f3 0x1974117428d8222))))) (q (q (q (q (w 0xa340708095045a 0x16140b7818f0316 0x182428f85f30b26 0x11ac0fc87e90bde) (w 0x157c2b9851b02f2 0x1f9404684a103fa 0x14a42b3416f8e06 0x195432d864b110a)) (q (w 0x2a040da84e70546 0x15ec2bc85c50482 0x18243e882c702de 0xa3c2f985ef0b5e) (w 0x1dd4287851b0a3e 0x1f94250846b0abe 0x15cc0fc87e903fa 0x1cec062846d08e2))) (q (q (w 0x62e0bc808d0d86 0x139c0ac8ad50a31 0x24bc15c87d10eaa 0xc4c0b7820b02aa) (w 0xa84407823f0486 0x1b0c39d80c50316 0x1b7c0c2847108da 0x1dd428e850f031e)) (q (w 0x7f43f2808d02f2 0x18220b7c1f90fd2 0x16c42f485f30572 0x7e43f4816f0f4e) (w 0x11ac2af851b0a3e 0x7f404684a102f2 0xa4c326416f8ae6 0x2c043f241858532)))) (q (q (q (w 0x1d1c04c8af28317 0x1dd42878915135e 0x157c2f78609058e 0x56c0da84710942) (w 0x1e9c06282050482 0x1f442d9873b0b62 0x11ac14785f30b5e 0x1fa428d851f02f2)) (q (w 0x1f940b787210316 0x63e046857303fa 0x192c32284530729 0x63c2e282a30caa) (w 0x11c42368241036a 0x1e9c1638205018a 0x16cc2d886090e76 0x62c3f485f30bde))) (q (q (w 0x143c28d851f051e 0x5e4235855f0eea 0x7f43f2808d0942 0x62e0b787210ae6) (w 0x1f940c5847d0e05 0x16cc4d8418f83fa 0x26ea0fcc51b0a3e 0x1cec5b887a70b62)) (q (w 0x1d540c787e903f2 0x5bc390818b13ae 0x11ac28d851f011a 0x202a046c7e502f2) (w 0xf0459b416f9296 0x62e1be834282f3 0x13ba0c7c64302b9 0x15dc27541f982aa))))))) (q (q (q (q (q (q (w 0xa3629f892b03fb 0xe821d4c4430c59 0x56c06443a188a6 0x6d40de84ea8193) (w 0x11f61cc8332885b 0x11fe1c083770ad5 0x2efc30d831907fd 0x14661be88468a1f)) (q (w 0x16a28dc47907f6 0x454073451d823e 0x15ce2fd870a8a3f 0x17ba312c4f90dfd) (w 0x1752321c2c30bf6 0xac4119465d8a5e 0x1f5c3a0875b0b6e 0x1b7e32a82a28d87))) (q (q (w 0x1c0e05289210e11 0xd8418088c50c45 0xf844048b270856 0xf04540837b07be) (w 0x2402311c0c50ff2 0x17142ea4721889e 0x1d564bd87408e77 0x160a3bac5670fb5)) (q (w 0xa5c2f1477789ca 0x1e9e1b0865e8f2b 0x261232fc0250cbd 0xffc071837b004a) (w 0x1f1601280e68f6f 0xd843fc842b0f6d 0x1ede1e083df07c2 0x90a3e8c4f50dfd)))) (q (q (q (w 0x15b23f2cb4b09ce 0x20ec39447e983c2 0x16dc2d987d890b3 0x3d4112485f849a) (w 0x240e09184b491e7 0x247e13981410449 0x17942f384290315 0x2efc0c5c617030a)) (q (w 0xd840558301123e 0x1472490c0c3017e 0xffc07180e10082 0xd5228ec627177e) (w 0xffc07180e10082 0x11e41a18627177e 0xc0421583df06c2 0xd561e080ab07c2))) (q (q (w 0x9401588f31209 0x196c14f48f3977e 0x1972497c1bd0686 0x17ec261465d84f6) (w 0x26c6135873a8987 0x21d20c5c61b0315 0x6424b3c28d12ce 0x93415482af026e)) (q (w 0x160a4ddc08d0496 0x159a50ec5170a2a 0xd0a514c37506fa 0x9542f24a2b8b8e) (w 0x1b2c15e4a4d8b92 0x19da528c08d0566 0xf82536c459088e 0x19ea3d3c3df0f4e))))) (q (q (q (q (w 0x160a12cc42904b2 0x13e43a8442984be 0x4e409b824895db 0x21e063808695df) (w 0x2bce2d982b30bd9 0xab2315c0c70c55 0x2340c842ad811a 0xaae04682aa8323)) (q (w 0x23820e3c08d038d 0x2344a748e1811a 0x219e0468866929f 0x21c215ec08d0579) (w 0x2344b84871811a 0x2496046892492e3 0x3a3b0c08d0ec1 0x234494400f811a))) (q (q (w 0x7c604681f09253 0x6200ac08d0029 0x2344c04019811a 0x255e04689569303) (w 0x25220f6c08d03d9 0x2344b74949811a 0x283e0468a0e92df 0x219253cc08d14f1)) (q (w 0x23457c4865811a 0x23604688b695f3 0x1f8a45bc2370b05 0x155c49c4b139366) (w 0x17fc15c85ef05c2 0x26d62e289b49637 0xb72592c60310cd 0x3c3674b3783a6)))) (q (q (q (w 0x2dce06982469677 0x19325bac37b165d 0x24fc2ec4b89852a 0x1744152493f8f0a) (w 0x174600c86a0854b 0xecc1d58af9001e 0x6400a86aa971f 0x18c1994bad801e)) (q (w 0x2ece1e08976975f 0x291a2aac55511c1 0x7dc3ee4bb58586 0xb8414388648fbb) (w 0xb8615c85ff05ca 0x2eee2ff85fd0f71 0x24fa5e0c8bb0e51 0x814582493f8a46))) (q (q (w 0x297652e8756978b 0xb7a5e3c5090fdd 0xa2415645558aaa 0x6400a8b3a855b) (w 0x1ab617d86ac9677 0x1a32046c2c30119 0x1f325e6c00f0032 0x16144314bcf8a0a)) (q (w 0x2f4626a814890c7 0x87a5e9c2770bb1 0x1414377421f8af6 0x542e84bd58e6a) (w 0x2ac38c45d1801e 0x2f6610f85d697af 0x8ba5edc4ff0fb1 0x136a5eec139026a)))))) (q (q (q (q (q (w 0x13fc38e4bdf8992 0x2f8e29e85ee97c3 0x2a025f2c4511765 0x116c3a08b750782) (w 0x2a8c5d9842708ba 0x9ac1674b7597ca 0x2fa637482e097cf 0x5540b384ef0f65)) (q (w 0xb0c1bd83810492 0x116c3b385b3165e 0x2dd41078bb3084e 0x20ea5f5cbe50df6) (w 0x4445f6c0e10176 0x4545f64bef841e 0x2945f78be90eb6 0x2fac4938703041e))) (q (q (w 0x59c0e74b7596ea 0x2fae02b80e497d3 0x2dd65ba89270e4d 0x188e31180c50f6d) (w 0x2f964938be50f79 0x1c243ad88610d41 0x13540cf8b5490c3 0x15ec01585d50c16)) (q (w 0x2fc5d18221044a 0x17ba5aac0ab0186 0x17fc4bd887317d2 0x130c3a0875b0586) (w 0x75439644c3904a 0x67437a80670e5b 0x18a431880e901f2 0x1ffc112802b0c22)))) (q (q (q (w 0x2fc2618275022a 0xdec1ff80bb0186 0xf0454283e1165e 0x1284213843f08d6) (w 0x2dd4057870317ca 0x19e5d9845b08ba 0x67639b84f50e69 0x18d42c184d30291)) (q (w 0x21c30d860b0cf6 0xac13680f104fe 0x1174424822107c2 0x2f141028aa3015e) (w 0x109c1e08b7500ce 0x53c46940679766 0xaec0c840f18b4a 0x249c3fa427f857e))) (q (q (w 0x2ee4257406780ce 0x11f215dc06708a2 0xafe07384b300aa 0x13fc18088a10ea1) (w 0x160a22dc3c1107a 0x2c8430d84d304b2 0x9661f082230442 0x1c8a23ec5050e35)) (q (w 0x14243f644d38a12 0x18c627f87d68c53 0x4e409b88830d91 0xb464ec82d08cf7) (w 0x2ec22e88570e81 0x1b260338bb30ff2 0x13ac51a857702f1 0x14f400e8315127a))))) (q (q (q (q (w 0x59c2f986cf0e3a 0x20e4161815502ca 0xfec2cb82170926 0x30c05f872710b2) (w 0x1c342d987f90176 0xf0436487110e32 0x1b2638182bb00ce 0x1b22412c5c3085d)) (q (w 0x1fb2364c0671762 0x29b441348398bf6 0x99401582dd0c22 0x1ecc1108223062a) (w 0x20ec0b381ef0406 0x1d9c3a6897b011a 0xf8445d86d50df6 0x2d52046c2c30782))) (q (q (w 0xac3d3483d84ee 0x80c12cc22304b2 0xf041f087671076 0x2fc1fd808d107a) (w 0x1fe439980bb0186 0xf045eb88bb1762 0x1d9c364821900ce 0x9641ef408d8576)) (q (w 0x20dc437425987c2 0x1b2215dc0bb1086 0x124c26148439246 0xf7c21f88430176) (w 0x2bc03387f90782 0x236364808d0e06 0x31c052897904b1 0x8145e28aa30ff2)))) (q (q (q (w 0x1b2403383c1011a 0x2be05586c8811b 0x1884326872d00b5 0x197c3078617123e) (w 0x81c11280e70056 0x2a1454e8275022a 0xf7c1b083fb008a 0x1fe405f83c107c2)) (q (w 0x19c364808d015e 0x2be00a8bcc811b 0x278a063c2a90321 0x1d0c3fc80bb0cc2) (w 0x11445e044c39762 0x19c1e087bf0986 0x5b44cd44c3811a 0x5842c288e10456))) (q (q (w 0x20dc4bd812b0466 0x1ca410787f90176 0x1c2c5d887430dd6 0x23403384c31246) (w 0x8ce046875d0fea 0x112407380251141 0xf841ef8361022a 0x83c57387d9014a)) (q (w 0x1e1c38583c10e52 0x2ec0468bb10e86 0x8cc03387f90186 0x108c09182be8987) (w 0x16ec1fa83d90f7e 0xf8417d83fb0626 0x15aa211c3c10156 0xe9c4ed85330a86)))))))) (q (q (q (q (q (q (q (w 0xb4c166811f0436 0x247c32689d9085a 0x1e9c30b86830d32 0x12841f08361177e) (w 0x81c2bf88bb0846 0x2fc41e80ab04b2 0x130c3c387f90186 0x8cc04683fb062a)) (q (w 0x2f3a033c0670782 0x1c2c1f080670602 0x23426183c10156 0x19e046870b17b6) (w 0xb4a046c20f15cd 0x4c210dc29503ae 0xdd41a14233836a 0x12cc4c78b51177e))) (q (q (w 0xbb423980db0152 0x19c45684730ff2 0x9661e0860d0782 0x1cca1d3c4ff0d55) (w 0x33443044238256 0x5343a0820f1376 0x130e11488630296 0x3342c2876910c1)) (q (w 0x58410787550492 0x130c49c8741055e 0x14ce55186228987 0x1de45d544c38986) (w 0x1fc29f80b9127a 0xffc02b861b16fa 0xd0c0898bbf01be 0x1afc1f08ba70602)))) (q (q (q (w 0xac44cd81d303ea 0x2c943c187cb0fda 0x11e423b83c107b2 0x15e078820f00ce) (w 0x1d5457f808910c1 0xa1c49c886502c2 0x1ef43a086e900ae 0x249c05284c3104e)) (q (w 0x294299870304b2 0x37e0b28b7280af 0x1c9c49380570eb5 0x138c1784057924e) (w 0x1cec12d82a50b06 0x96e2e085e1149a 0xa962c184e316f9 0x17841be82eb125d))) (q (q (w 0xa92178c3c107f6 0x19d412d82f10472 0x1784175804506fa 0x116422383e107f6) (w 0x170412788130ff2 0xa3211cc0670782 0x2ec361897b02aa 0x1ba459287ed0ff2)) (q (w 0x19c41387bd0e82 0x15c052823904b2 0x1d6a12cc0571762 0x15c12c80a50472) (w 0x29411c872684b3 0x31a02bc05704b2 0x2a430d40c7855e 0x4543e242398136))))) (q (q (q (q (w 0xd841a1851d04b3 0x29440983e105d6 0x11e423b80570782 0x151c2f142a580ce) (w 0x130e1e08a8685e3 0x188413c8b950a3d 0x114176860f0316 0xd8412c83c107f6)) (q (w 0xa943fc80a51026 0x2fc261806700ae 0x2f8202bc2a50ff2 0x4dc4bd418b862a) (w 0xa96429805684b3 0xb32261c6030eb5 0xac5e844e3937a 0x9dc2ea8225033e))) (q (q (w 0x14ce2a385688a3b 0x15c1aa88f30f6d 0x11dc1b0834307b6 0xa94175806708f2) (w 0x29b2310cbb306ab 0xf7404f80b10c22 0x147414f462387c2 0x19d431c865504b6)) (q (w 0xf6c2238a6d0c96 0x188c0de85c102f2 0xfec022884706fa 0x2d4a0bcc3c1150a) (w 0x2c0c526809f0162 0x6f40bc889b07be 0x1fe41fd8847008a 0xf042e0824f150a)))) (q (q (q (w 0x5e6310805700ce 0x39c01582c90449 0x248405f865f0f4e 0xd841ed82eb0782) (w 0x96e54e88ed008a 0xf041fd805700ce 0x116a164c6210ff2 0x130c3ee445b85d6)) (q (w 0x130e25087ed104e 0xf041fd804508b6 0x191432a829e88b7 0x27040cc85c90a3b) (w 0x28a42b585e10bce 0x259c5be837506fa 0x114164844908b6 0xf043fc80bb07f6))) (q (q (w 0xbac0bc862100ce 0x88a164c2a506c2 0x96c1fd445b8292 0xa7a12dc7f90782) (w 0x15fc10388ed085a 0x196c450802b11d6 0x13fc3eb8315163a 0x1ef4220804505d6)) (q (w 0x96c3fc83c107f6 0xd84164806702f2 0x5e602b8621054a 0x10b40ae863f0ced) (w 0x21d414684c90892 0x141439b8735062a 0x1fe41fd804509fe 0x19c1e085090e7a)))))) (q (q (q (q (q (w 0xa941b082eb0c42 0xf0445d406782f2 0x19e381805700ce 0x2ec20aec28f166d) (w 0xf0445d806706aa 0x1444345405780ae 0x15e02b87e30a2e 0x19e06980cd0dc9)) (q (w 0x1fc20bcca5911c1 0x29402b83c1125a 0x83c0bc425b8a16 0x4360e7810c82f3) (w 0x17ba152c5050f91 0xb262fe81f70aaa 0x252a1aac3a50fd1 0x237c48044418a7e))) (q (q (w 0x15563088b6a8893 0x14ca0b5c16b15fd 0x52c0c84621937a 0x84611682290422) (w 0x13aa311caf516fd 0x2e0a31fc54302b2 0x170448046618a52 0x1b0e01283e08d07)) (q (w 0x2982271c29909c5 0x17ca364c27711ae 0x1f82396c10f039e 0x34c350473b8056) (w 0x111c3164755819a 0x6d44d7445988b2 0x14c23d3c2410ed3 0x78416a47b79742)))) (q (q (q (w 0x117446647c5823e 0x204e2d7810c8ff3 0x24ea41bc3b5098d 0x1c4c2e684391026) (w 0x1304262836715a6 0xae424985ef0256 0x1da614087689027 0x2bcc4b081610721)) (q (w 0xe462c6858712ba 0x163618c831516b9 0x88411182730291 0x210e2a28b5a907b) (w 0x2efa429c2911711 0xd0c07080e700b2 0x218621f897690af 0x892431c6630609))) (q (q (w 0x164c04948738046 0x30c18c88208127 0xa640ee8b589143 0x2ec4b348ad8526) (w 0x7142ad48cd87fa 0x235e2bb892a838b 0x250a46fc5070e0d 0x23ce2f285e10526)) (q (w 0x14d2490c6750309 0x121c51949238736 0xd2e2a0834a925f 0x2c1a49cc415168d) (w 0xd844f4494b841e 0x24ee2ff893a92cf 0x2d32177c2ef0f11 0xbb432f478985da))))) (q (q (q (q (w 0x21e10680868cbf 0x842106c5fd1119 0x2f740e34211945a 0xcb62d3832c911b) (w 0x26123b6c2350ed9 0xbb45be497785d6 0x130e16384c292f3 0x2aba330c5110cc1)) (q (w 0xbb42c649858a22 0x204e2ff88128b1b 0x22ba1a5c5130695 0x8d415d48af82b2) (w 0x26ee0958b1a8577 0x29da4e0c29b1415 0x27345a249d986ee 0x197e020865e939b))) (q (q (w 0x2db2043c3c9010d 0x176c15d49e38506 0x26ee24989ba8577 0x9424f4c0f507c5) (w 0x15a251ac58f0b2e 0xa943834a6d8342 0xecc1d5800e854b 0x2a16282870694ef)) (q (w 0x193a543c48f14d1 0x2b4254ec1dd03ae 0xa5c3774aaf8756 0x2b9e06986a295a3) (w 0x38257fc4851465 0xec425f4b03817e 0x2c6658c84b29637 0x1e22591c41b1645)))) (q (q (q (w 0x454378478986f6 0x5fe0bf82a6964b 0xb3a0e1c1c30321 0x2ba408a8a89173a) (w 0x9e432642a784ea 0x171c2174ae984d2 0x136a217c477078e 0x81c1104b45804a)) (q (w 0x13cc2cc8a46968f 0xadc189853d051e 0x16dc1fe8401109a 0x14f44aa83fa969b) (w 0x2ac24aac5e7056e 0x28743224b558792 0x4c4558863d0792 0x8c462819b04aa))) (q (q (w 0x9045938747036a 0x2a8c102884916e2 0xa745aa4a1d818a 0x2a8c57e8af107fa) (w 0x65416a4afd818a 0x10025aac273044a 0x106c4434b5b808e 0x5400c82f2910f)) (q (w 0xc36188830d06ae 0x2bf2188c4ff0dd9 0x2bf60628af116b6 0xe9a5adc50b0dd9) (w 0xe9e00b800d0026 0x2d7623b83c707f9 0x1aba5b6c3c91719 0x2541f54b7383c2))))))) (q (q (q (q (q (q (w 0x284e3278a1296eb 0x8aa5bec2fb13c1 0x45c4044b7f8296 0x2e2608888f89707) (w 0x2f8a47fc0c511fd 0x3141508821051e 0x2e562ad85ee971b 0x12f25cec089016d)) (q (w 0x15d25d0c41b0766 0xd5c17b455d8aba 0xebc24884c48aeb 0x2e342358400974f) (w 0xa6c3264b8d818a 0x2ec60dc862c9757 0x1e25dcc06d00d1 0x10fc478407984f2))) (q (q (w 0x24ac2bc88cc9783 0x28b651686c6919b 0xb5416781dd10a5 0x39c00f80f8978b) (w 0xc5415a40f98142 0x11cc58c4bcd8a82 0x17840de854c9633 0x11b422284ae8a9b)) (q (w 0x2f462808704979f 0x6c5ebc1f502e5 0x12bc222888497b7 0x14fc5a444458966) (w 0x2f1410d8ae897bb 0x1dd25f1c67517c3 0x2f123bac5110a26 0x26142b64be595d2)))) (q (q (q (w 0x2fb622a8be297d3 0x2fbe05380990c35 0xfde2be83f709d1 0x2d1648281451689) (w 0x37a573c0cd15cd 0x9426e4bf184fe 0x3c17b4bf38046 0xa9e05182a697eb)) (q (w 0x18d430587730c29 0x81c10480c30292 0x3845aa82250362 0x28c16a82cf0442) (w 0x21cc073477384ea 0x9d4051877310e7 0xa642a585e28ee7 0x2fe609586f097ef))) (q (q (w 0x10b25fdc99115d1 0x4ac58b4bfd8afe 0x2d2c2ee88b6962f 0x2ffe0ca8968916f) (w 0x10023f2c7e50541 0x2caa600c0c30632 0x26445f24b2b8792 0x324601c1151512)) (q (w 0x2fc43514c05818a 0x301e444877a97e3 0x22da3b9c1150ee5 0x177c2004c0987ee) (w 0x31415088211817 0x2bfe2478afe981b 0x1c2a47ac1f511e9 0xa6c2f24ad195a2))))) (q (q (q (q (w 0xe3c2ad4c0f8b92 0x28d420681c909e2 0x16cc2f685ef0b2a 0x122c20a84028393) (w 0x16e449b8595071f 0x1f3c27f870089e3 0x304e22785d69823 0x11c18d818f0ce1)) (q (w 0x5ec19e84e909d6 0x63e60885150a26 0x30461e6840f0805 0x298638f8a610ea5) (w 0x100a572cae5080d 0x35c5724c158b16 0x5b60b682de95cb 0x12fa44fc89f07bd))) (q (q (w 0x2c6a60bc48708c2 0xddc41a4b1b8922 0x180c3ee483594ae 0x25c414381ec8fbb) (w 0x24ea143c2e7129e 0x4ec2ce42e78b62 0x1214579494f8272 0x306618f840292e3)) (q (w 0x3062449c0d71125 0x103260cc489082a 0x12245344c1b81ae 0x13e45d64c1d882a) (w 0x161460a4bad9466 0xe3e2d8838e982b 0x80620a85b50401 0x307e60e898b0be1)))) (q (q (q (w 0x26be13e8285135d 0x308623a85450bcd 0x2072611c02507c5 0x84070481d8506) (w 0x50c26c402181ca 0x274c4db86488287 0x39c01e89dc984b 0x119a613ca5f01c2)) (q (w 0x169c1f583ef0866 0x30ae158883e9853 0x30b6186846307d1 0x25b4617c0eb0515) (w 0xf401282ee9863 0x38407383e307be 0xfc02084ec9867 0x270a61ac9ef01ca))) (q (q (w 0xb4a0eac1d503ae 0xfc5a949d193a2 0x90c01080e50416 0x2d4e4c389d1047e) (w 0x30de17a82f70805 0x256261cc0570e95 0x170c3304959873e 0x11ac4234c3b8b8a)) (q (w 0x1f7609587dc987b 0x192261fc8e10421 0x28a40ca831b0cda 0xb32514c9db12d2) (w 0x5c3464c4184ee 0x11ea621c013001a 0xa5c5a5482b9056 0x311e27f868c988b)))))) (q (q (q (q (q (w 0x3126009800d002e 0x312e1f5843f0bb1 0x312a626c5090d19 0x1a32625c2fb09aa) (w 0xf141ef4c4f8a0a 0x1a3204fc09f18a3 0x3400b8c538a16 0xeac1ab4c558026)) (q (w 0x1304262846108c6 0x2536231894c98af 0x315c247848506ae 0x9944714c578bfe) (w 0x238c1ef4c5987be 0x28b404a8c5891c7 0x1b1c09a8139045e 0xa5c50086a898b3))) (q (q (w 0x4c0068139002e 0x78a62dc28f026e 0x346274c5d8ca6 0x13a262fc013002e) (w 0x1b62527c4eb149e 0x2943684c5f98be 0x4d409c822f0b4e 0xff2630c6c7012a)) (q (w 0x1b4c5df8c6396d6 0xc0c20886670cc6 0x114c17d857d07d6 0x1e1426e84d9087e) (w 0x3434986dd0d9a 0x318a26ec013002e 0xc0c36986630186 0x15e422989670822)))) (q (q (q (w 0x27dc4a985d91896 0x26434984dd043a 0x148c63080ab014e 0x3437486dd0d9a) (w 0x137604a8013002e 0xd0c333c4431471 0x29bc1df87f70a1e 0x148429d835906da)) (q (w 0xc2436986ab09be 0x1a4c58484f50b46 0x60c05580a70132 0x4d4009800d002e) (w 0x1ba436e86cd0276 0x115c2ec436d812a 0xc2426f85210a1f 0x8c413286e90276))) (q (q (w 0x14ee09a81390b4a 0x1b4422786ad11c9 0x169411882650a76 0x137436c836d0d8e) (w 0x4d409c855f012a 0x1baa1b6c6e90276 0x1aac33d824714ce 0x3400b86a9011a)) (q (w 0x275a046c1370026 0x23457086cf051e 0x2fc05e86a70d52 0xf45f983550c3e) (w 0x48c07080e70176 0x148c36681370272 0x34374836d18be 0x2366218013002e))))) (q (q (q (q (w 0x3409b813517b5 0x1b2c6218013002e 0x1aa21aac055011a 0x5c05d80bd04b2) (w 0x38212cc013001a 0x1b2c12c83550242 0x964071836d011a 0x96604686cb06da)) (q (w 0xfc020896b074d 0x38407181210c3e 0x110c4c443a78d9a 0xe8459f84b30ace) (w 0x37430d8355074a 0xe9c36e86cd007a 0x1ba42918c4304b2 0x2f5a06ec36d18be))) (q (q (w 0x39c090801b00c6 0x4dc09a80dd04b3 0x4c00b800d06da 0x37604686cb1886) (w 0x1b2c06e8bf304b1 0x317c2918c43011a 0x3400b86e906da 0x23609b81350026)) (q (w 0x254206ec48b1225 0xd9c26042598256 0x117410c8c5886ab 0x1a3a1b6c6e90da2) (w 0xdb42d28227127e 0x3437486d108ba 0x1302113c013002e 0xe1436c436d88c2)))) (q (q (q (w 0xe9e2eb8953087e 0xe9a26ec6e90b7e 0x9942d886eb0b82 0x253a1d3c2270dd2) (w 0x169c1e683a709ba 0x137a113c265044e 0x254c36c83a78612 0x1754290813b026a)) (q (w 0x13762d386e904ca 0x1540898bdb0d89 0x25743548b271012 0x25426e85c10dd6) (w 0x4d409c85a7045e 0x63414586e9026e 0x4c00b800d0306 0x169c51682270da6))) (q (q (w 0x1b9410c80570d26 0x4c00b800d18aa 0x8a42d380b88307 0x4d40068017145a) (w 0x60c35382270432 0x60e0098017001a 0x238a0c6c3230401 0x35c441420188ba)) (q (w 0x1762113c1370272 0x231c556428b87b6 0x1aa21edc5c1052e 0x5c00986e9103a) (w 0x16cc15344dd801a 0x1b3c34e84dd026e 0x4c00b800d0306 0x157c3038b22854f)))))))))) (q (q (q (q (q (w 0x6c36a8129087e 0xa9c375889b0f8a 0x1ba434e8277011a 0x3462a81830d9e) (w 0x1b4226ec013002e 0x1b9426e853b80ae 0x4c00b800d18aa 0x14842d183a689bb)) (q (w 0x4d44a985d50db2 0x1ba437585c10276 0x315437280570d26 0xa0c0098017001a) (w 0x3437481830d9e 0x315a09ac013002e 0x1b5409dc12b0836 0x14ec09a84dd011a))) (q (q (w 0x340098c550dca 0x307c2ad4135802e 0x61c2af82b90bde 0x23436a85ff0916) (w 0x5c00681350d4e 0x1b3c62480ab0026 0x5c00680130306 0x1d1c11386a8830f)) (q (w 0x9d4009800d002e 0x1b440c3869d0156 0x4d435381830d9e 0x4ec0098017001a) (w 0x23604686d5054e 0x1b3a09dc03f01c5 0x5c0068183103a 0x9420c3c6e90026)))) (q (q (q (w 0x1aa42dc80d70562 0x1a9c09b8139030e 0x4c00b800d026a 0xf6c44986a88273) (w 0x4d4353869d04ee 0x60c367808d0dd6 0x4c00b800d0272 0xeec48c408d8dd2)) (q (w 0x55427986aa826b 0x2d2c121853d0a7e 0x103405d80d70d52 0x23417b82f505f2) (w 0x2f1413d88528273 0xbdc17a838e8307 0x10442044187811a 0x89e04682f705ea))) (q (q (w 0x89c2358a270d25 0x45417b82f5081a 0x61c35986a10b62 0x2341a98347069a) (w 0x2edc442425181ae 0x115c25784b50aca 0x774167826b0c9e 0xba4342821b05a6)) (q (w 0x1acc12886a9022a 0xd4c1a3834d030e 0x30da153c6a1011a 0x16c4046849f0832) (w 0xc1450d888485f3 0x8448084b5133a 0x193c20886650d26 0x17b451d81830b7e))))) (q (w 0x1a1422b82f90c12 0x61c359811505d2 0xd4c1a3834d058e 0xa4414a828f0abe) (w 0x127c2068c370176 0x16c404682f705ea 0xc1c6a1054e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994340335139282386731012),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,2147663877),(22,7674638256168252850309),(27,7342691439533838475398),(28,9002898420463094104198),(33,56631425687559),(38,999917878961578119),(41,9076798002144061571207),(43,8120885333),(51,1116993323036344440),(52,66800826099900788803485832),(56,67102983767830900373586054),(59,9187451443338951557268),(60,4362444817),(64,3099395315890183536646),(67,391843405895991315),(70,1335409),(73,9113637413006729183379),(79,50583239565331),(87,119860593524904),(99,869299743725289634),(100,56630687752199),(110,9408947486809692741782),(111,104465886945415),(120,1031427681043259561),(124,32987496529925),(132,572025879736934494),(134,72544367756494956485935258),(151,32040223829836485148057604),(152,1324114368627269638),(153,1787965339640979460),(154,1013430876867133585),(156,4990022472860903490243846715875390),(157,21441953300487),(161,486444291670253573),(163,1315079681447600132),(164,1315106069726666756),(169,1031423832416747653),(174,869298092913451057),(175,14757800630218742456338),(180,1035925232349929606),(181,569507430690105025280703774853),(182,77378373754336013704290469),(183,4685981961960171290686),(188,74356059200793093166407842),(191,38085074311363111413989420),(193,631414405185401050965301796919),(194,14905541226988472623148),(195,77077323003619972412899441),(196,105565801275564),(197,6641589022706522185780),(198,127008694264018),(199,7181353014),(200,102266259734690),(206,100062404050998),(211,4686036006804967432240),(213,9002875904114224939156),(219,30239925592079),(221,990910679573176468),(224,563003285842878496),(225,860289795288826018),(226,1080995317645164721),(227,74357940741665912989597844),(228,633902377990552206066352316566),(229,563012082606833724),(230,1108016912255041711),(231,131957436235919),(234,2150158271677774314969489882882095),(246,1085473625552068770),(248,869296994543485073),(252,91816603738182),(253,9445818439365111021713),(254,67627347927078),(256,68725181480980),(262,9408924951217222000800),(264,9002857884217687482516),(269,508942495712141344),(271,67623992074276),(275,609131486950199977186226634865),(276,103366241058964),(281,1324114369768120326),(284,1842018981268070406),(286,1652879341253935148),(291,104465886920854),(295,69827377741886),(296,631414406550514156716124151873),(300,9445746394417134698689),(301,11342110805),(319,105015642783906),(323,77380144799395826363547808),(325,4612172453921019101205),(326,572019281996005414),(336,47833453936695),(338,16643981412),(341,106115691282594),(342,9408708777335999340706),(346,60480052568134),(347,69825297276990),(349,9408663734186053992471),(350,1148522920622260386),(351,65289300052602024003633172),(352,68726725189692),(356,631422266007399389527205552290),(357,1013431976379195575),(360,31133566390147655244570656),(364,636364051456599911014700556424),(368,77077322904560024413290656),(369,127008492937429),(371,1148555359034204353),(372,80273342496835),(375,32039670540121858879045636),(376,572024230469156911),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(383,382851053470777349),(385,1459212463857246212),(386,1459221259950268420),(390,1031444175731146949),(392,15503622196),(397,1468220762757849094),(398,1468229558850871302),(404,69823657410009289765077124),(405,1035945575865442438),(406,66498779337645340180627590),(413,1513271053555212304),(417,15053020595190753755202),(419,923326993851793540),(421,279808000370424893023302664236),(422,932334193106534532),(424,32040297616812779986280454),(425,986377388634980484),(426,77379554490087315038904480),(427,119860593524899),(430,563017031214809165),(437,9002984002601856114836),(438,77379554490088964776173728),(447,38387453479846891496267846),(449,9445818439365111021737),(450,125908847091925),(454,9076770979996205965462),(456,633902378175100719843279036585),(458,563000534513369133),(464,563003284902903825),(468,20771337609745775615891122542405337132),(470,1071978770998018193),(485,13503584177088541343783),(493,4686036006802416959543),(501,990910679573102740),(505,34088551882774),(507,495452590235639891),(514,999917878962077846),(517,140202229817479),(523,1121520016703365301),(529,869294794445946934),(532,441397847687389234),(533,52232909922324),(534,56631426015279),(535,572007736318550042),(540,9445746396066468855963),(541,9002997515050206584980),(544,572024780225306694),(546,123314603042287727302688800),(548,4612194984565687418948),(554,62128917159968),(556,2535563671855448907461402672087084),(557,88255274419400942658158596),(574,98967388717108),(575,62128782958640),(588,1148553160883396798),(600,1004356049392238624),(609,8301904128514037088368),(613,1121517267924459668),(614,15436906723),(616,69825498669088),(617,98967388815412),(625,572024227247915055),(632,9408852905718818807991),(647,68726725287996),(652,572025878461669447),(653,572025877991931983),(654,32038895686787773938122796),(655,4362240008),(664,13429734148748914294828),(665,572019282331172911),(666,307042076661112988414421516332),(668,131957302001836),(678,906210496653181138927253831743),(679,1148541614467235975),(681,9445881516150522241214),(682,2150175607069896720337864199553028),(684,1144046262788341934),(685,1080995317645164718),(686,5192925804921273132636621099106478),(689,4169464113549619372064),(697,1157557610486235262),(698,65894242622850078675615876),(708,124807187701924),(710,262474421489161483201370275844),(734,1148554810553467073),(741,14499708363666732302394),(743,1148555906575147156),(744,119860593524860),(759,1153061708313116862),(760,123709488226454),(764,4612194980715181908021),(773,1751936540138848260),(774,53332018872340),(775,1769950938648330244),(776,1787965337157812228),(777,414377898519330836),(778,1751958533056086060),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(782,7748447747163028619411),(783,2435051291319650533380),(784,572024230469533743),(785,172883715272962920245334912622559960162348),(786,16174612582),(787,3350793),(788,11342413936),(789,47832917008403),(790,262470492037476332793191841836),(791,3350807),(792,11342413926),(793,3318043),(795,3219749),(796,3252517),(797,3350821),(799,508963389318815791),(801,9408924975959052632247),(802,1769972931565568044),(803,14352044320389790793794),(804,1783483730447679532),(805,14499618272979467206722),(806,1819512527466643500),(807,1842030525603495980),(811,972895731106373767),(813,3350847),(814,563017030409134125),(815,3689691127350883926025),(816,309519165997544756919495245870),(817,3252549),(818,3318085),(819,68726725288027),(820,3187015),(822,3252551),(823,3318087),(825,14794766178158820032578),(826,14942340130748496445506),(827,14610298737421724516418),(828,571992890830938144),(830,3318111),(831,69827377856572),(833,572025879736918108),(834,80273342496875),(837,68727664902229),(838,92368775725188),(839,1026900988382969956),(841,954843394345042004),(845,2271904730338006202848682145497134),(846,864771401797632064),(848,80273342496892),(849,1143994578694602878),(850,1080944183911415920),(852,819735405523927094),(853,1035908187637710950),(857,1008926177124515936),(860,9076811516241478312086),(865,382851049645481989),(868,563009331411722260),(871,810728206269186100),(875,4686036006804967137335),(879,14462814842529937571886),(880,8389140542),(883,100617059352726),(890,2150098844208105591415719610859524),(897,11275001941),(905,1117012568181407864),(912,4612235519711112863829),(918,5172633493308612027649046307143830),(925,3136216737647807332357),(931,32989040254996),(938,100615448461436),(944,9408663734191759048854),(946,8855473082259450224692),(948,311998672742776795077575876647),(950,65289927250955013417255044),(952,1148541614467588258),(953,54981420392501),(954,16107003984),(955,4501469469831491633191),(956,135802303979653),(958,1747442840008957956),(960,247727117905764357),(962,563009333827960868),(964,3763563672035219521540),(970,572024230267854903),(979,2555846072693576652372803670343702),(987,277331515939669825596911108140),(994,62126769537041),(1000,15369306214),(1006,1085491218207924393),(1008,382843355748802580),(1010,4685936913316762279958),(1012,508966136890007569),(1019,463924093772251215),(1020,68725181521973),(1021,68725181653069),(1022,77077323026176458423279776),(1023,46733271195701),(1024,46733271162933),(1025,9408812373322977894598),(1026,46732801212438),(1027,247607957346947703477347958790),(1028,47832447057940),(1029,572024230469492798),(1030,1153061708313116883),(1031,67624126308374),(1032,51682885394454),(1033,77078171666480789949259896),(1034,9408852906269715611798),(1035,1121500773102297223),(1036,9002984002601855647877),(1037,972894631594729605),(1038,8389058613),(1039,4362526773),(1040,495452589698629654),(1041,495452590168531014),(1042,4612109407376003186714),(1043,88519008321600),(1044,1116981226327769152),(1045,262472306053458114634320543810),(1046,1148541614803321025),(1047,12080578612),(1048,65288635762665729982890036),(1049,9445881521099733975233),(1050,463918595811434566),(1051,77380144799410672119685280),(1052,1157565307067269232),(1053,140200014921878),(1054,88255274473445787856699396),(1055,968378385771675798),(1056,12885737536),(1057,572019280922140734),(1058,1040450275608510614),(1059,69827377872990),(1060,30240126828564),(1061,9076811512942943682710),(1062,572017632124526614),(1063,968383332164452484),(1064,9003024536647971258573),(1065,14905446628856175190060),(1066,69827377872958),(1067,2150158273491163044391431430111249),(1068,6752319076777224814644),(1069,122060287959175),(1070,572010484829003831),(1071,6752310062980900307046),(1072,14831755346),(1073,1787984032748314628),(1074,869296994543542434),(1075,77380144655275140729553056),(1076,968374537145360519),(1077,1098995419684708499),(1078,1107986125593690175),(1079,1148522370866495638),(1080,1153027620096721041),(1081,270245116848013317),(1082,572019281996005438),(1083,1098981675453816980),(1084,571992890495336480),(1085,855784546259771542),(1086,118210453495989),(1087,69825498669118),(1088,76774722469722402436710526),(1089,1148518522240155798),(1090,123314603042287727034376258),(1091,1031448024491663508),(1092,69826572509251),(1093,572019281996062790),(1094,9076897063191639670932),(1095,4612122900578739322892),(1096,968374537145335958),(1098,68727664812085),(1099,563012082607030332),(1100,74357940935342691024781490),(1101,69827377725500),(1102,571992890495352870),(1103,414377898989232148),(1104,60480052453383),(1105,1098981675722252452),(1106,391843405627465735),(1107,32989040255012),(1108,631424986976139899957829845014),(1109,563012082606768164),(1110,2576145826151573220057150113767430),(1111,56628540219439),(1112,34088551882790),(1113,4612194980717128228932),(1114,1148524020133961878),(1115,314470019054515717622022332438),(1116,69827377856604),(1117,50583239802933),(1118,572010485164728385),(1119,8855464076159572877366),(1120,1148555905367113890),(1121,136903761657940),(1122,47832446869511),(1124,508960090515308561),(1125,103912238432348),(1126,6752080350259691896919),(1127,10133700628),(1128,563017029805252677),(1129,1098981675453816996),(1130,46732935602212),(1131,572019281996046430),(1132,7084360464604760604757),(1133,563009333223923732),(1134,68726725247027),(1135,16174612600),(1136,869298644079460514),(1137,563000536660934676),(1139,6510256196),(1140,1098977826827509908),(1141,46732801359908),(1142,69825297104947),(1143,53332622876704),(1144,6510329948),(1145,2576168108166656024956687278940204),(1146,869299194304995473),(1147,1040437078246555702),(1148,9999482902),(1149,10134659104),(1150,30240126844950),(1151,47833453879334),(1152,563017031214735452),(1153,53332488618049),(1154,29139205685253),(1155,9076770979996205498463),(1156,68725651243059),(1157,563000534983155732),(1158,1144031964371361887),(1159,75566940623001156706558099),(1160,53332153114644),(1161,9076811516241478590614),(1162,563017031214342189),(1163,311992929939422362203222278210),(1164,1013430876867526816),(1165,8389140528),(1166,69827377668156),(1167,454899300049461268),(1168,2576128490155799620174094575067180),(1169,20605326116852563957543899932555493420),(1170,77378373754332164943773841),(1171,8389320789),(1172,77380661164111952100982929),(1173,572024230469492830),(1174,68725181661204),(1175,8855450587906115731568),(1176,74357239914028594649227462),(1177,9076811514592278274246),(1178,972895730301067411),(1179,9408965501208202059959),(1180,127008694296791),(1181,1148555360443572417),(1182,60480052568102),(1183,6678387956154769383516),(1184,633893310382804295846721093836),(1185,314470321470415540720478142508),(1186,32038674276312695781498884),(1187,572019281996062758),(1188,9408924951217087725728),(1189,959367338091946117),(1190,9445746394417000456352),(1192,9445746394417134698656),(1193,563017031214735420),(1194,609136323133165828765366542398),(1195,1153027619626958993),(1196,508967237811183693),(1197,7584178224),(1198,1148524020133937318),(1199,103366240837765),(1200,9445881518350417797303),(1201,968371786755506323),(1202,100616589467780),(1203,418872699906048006),(1204,572019282331623472),(1205,56631627399206),(1206,959366236768223379),(1207,9408924972108614082722),(1208,77380661420837475651690679),(1209,14228299911),(1210,74357424264358147099312296),(1211,32040223973969267557703684),(1212,32040297760945562395926534),(1213,106115154362518),(1214,972891881875767367),(1215,100059920703542),(1216,77078097884006443927306402),(1217,126450682830909),(1218,279807395833728110513388732462),(1219,4161200147),(1221,10805764116),(1222,1148536666665402575),(1223,572010485097603104),(1224,222655533981702),(1225,981897982156210240),(1226,69822679752751),(1227,1144034165945630846),(1228,9408924951217557602464),(1229,869298094457880736),(1230,508960089911697440),(1231,9371972879435973804068),(1232,7584178256),(1233,563012082607079492),(1234,15301746755),(1235,563003285440167968),(1236,876604),(1237,572025879736918076),(1238,4612194980717128228900),(1239,4649142514806572949550),(1240,68726725025851),(1241,8389484636),(1242,563003834994483255),(1243,68725651284027),(1244,8389361723),(1245,9408879932813805527164),(1246,69827176046639),(1247,68725986992195),(1248,69826370822199),(1249,277330608654923736974124138512),(1250,72539681652918763341316112),(1251,53332488609824),(1252,3099395315889445421062),(1253,1108007568553975958),(1254,2292162378722577750530310229311524),(1255,77077913330981370322133154),(1256,2398355982998862823446),(1257,563000535318634528),(1258,68726255427661),(1260,572019280922157135),(1261,59380540940324),(1262,262473817100029646078455365636),(1263,463924644199129120),(1264,59380540940356),(1265,8389304373),(1266,8523702366),(1267,21103644601263457654040081686669410348),(1268,382843355815747604),(1269,1157494381789184064),(1270,134702322122836),(1271,56631627014151),(1272,572024229395554336),(1273,68726255132717),(1274,572025876515348512),(1275,563009333827764284),(1276,1026940575633997924),(1277,127008023158934),(1278,968378385771700374),(1279,7859128208856238309500),(1280,9076766462650871070886),(1281,972895727079120967),(1282,972895730300346391),(1283,9076798002144061317270),(1284,55531042119757),(1285,69826370846779),(1286,73752740119740881854677140),(1287,8043748802220791185540),(1288,2271899778577775274351287710793772),(1289,277332120402588641210264829996),(1290,571992890025566240),(1291,981902380337037398),(1292,7969952820926124441736),(1293,50583642480708),(1294,459414994439020564),(1295,122408425186410819356295234),(1296,119688342092277903713206338),(1297,1121518367436087446),(1298,140202162446517),(1299,563003286044188704),(1300,172882219932039912992374457982841551962118),(1301,123315119627687931564097602),(1303,819708464737198134),(1304,9445687834975312445456),(1305,1080983771162443888),(1306,1130507972356915350),(1307,118211795656837),(1309,563012080190726176),(1310,73752444949314404689027219),(1311,633902378359595187678180262094),(1312,7969930297429825085575),(1313,572025879736934462),(1314,999917878961954951),(1315,1040435979809603750),(1316,8389304402),(1317,3800484178484821090336),(1318,69825297096763),(1319,12027772588649064611918),(1320,1148522920622260288),(1321,463901001544548359),(1322,17614360195764928077450771906454241284),(1323,56631426162767),(1324,9076667379610442653865),(1325,10773353456489376153604),(1326,12885819456),(1327,55531511914501),(1328,7084360440965059412075),(1329,8389402718),(1330,53332622876737),(1331,860257356205662311),(1332,9445746397715736682656),(1333,1153045214162182304),(1334,508967235126427693),(1336,103912372674652),(1337,9076770979996407218326),(1338,959366237707739270),(1339,123709689569413),(1340,77380661294713593589498018),(1341,76773910812999653366964319),(1342,1031448024491663570),(1343,9445818456959444770976),(1344,47834259308599),(1345,5839020087),(1346,16644874360),(1347,9445881507353825239200),(1348,4362256404),(1349,9003002018649834406021),(1350,9187469459386929922181),(1351,6509740052),(1352,6510313552),(1353,3557031958),(1354,6509994006),(1355,9445881516150320775343),(1356,9445818456959444811991),(1357,549711876332749477534313398420),(1358,15089945617330784911409),(1359,7248584771),(1360,8302034753247350751377),(1361,67),(1362,9445881521099398504670),(1363,69825498636355),(1364,68723839320096),(1365,1031443076219551892),(1366,571992890830938160),(1367,1013430876934627488),(1368,30830043577577798159613956),(1369,68723168157716),(1370,8389042226),(1371,136348636741648),(1372,562985691710398496),(1373,131398552535110),(1374,9445881507353825247377),(1375,1121518367436087431),(1376,4686035998007800373303),(1377,62128917299217),(1378,604180029024783603212443861124),(1379,4362584124),(1380,15101255815),(1381,35738154827793),(1382,9408852908469007327386),(1383,1031443076219043987),(1384,1144014372185055295),(1385,1153061706366836926),(1386,563017031214440493),(1387,571992890495352854),(1388,571992890495377430),(1389,572004985794388021),(1390,562985691106394148),(1391,9076798003793396162710),(1393,1148555359906676919),(1394,9076798002144061407415),(1395,1144014920800567422),(1396,1819512527936528430),(1397,74355948493288903081893908),(1398,132504036884544),(1399,135252682399907),(1400,423386197419933718),(1401,9445881521098123124919),(1402,2576128490155799620174094440783916),(1403,10847149439983603335174),(1404,123709689569415),(1405,423386197889835030),(1406,4685932413567103328260),(1407,9408920465212465315952),(1408,69827377766453),(1409,47830903455763),(1410,391858251249369095),(1411,959366238378991749),(1412,125908511531156),(1413,1004372544080191591),(1414,572025879535558743),(1415,68725986951200),(1416,122603935899680),(1417,876636),(1418,9445746396616225054880),(1419,9445818456959310536897),(1420,572010484829118496),(1421,8302025743848468381841),(1422,123314344747336099095494722),(1423,968379483134885942),(1424,454892702778163205),(1425,9445746396616023343249),(1426,12886278177),(1427,47832446959624),(1428,9445818456959444811989),(1429,6308945939),(1430,9482770500696165826656),(1431,311992929976338370547801489474),(1432,76771438557433324471173196),(1433,508962289807368260),(1434,47832447107091),(1435,869299194304921649),(1436,53332488618001),(1437,981897982156111924),(1438,563012082741321764),(1439,62128917282833),(1440,62127776063527),(1441,9408879915220948369577),(1442,454917441991213061),(1443,32989308690452),(1444,69826371084375),(1445,572017629976780822),(1446,69822218338743175975985174),(1447,2576128491667288936085707345477676),(1448,53332622811168),(1449,262463238002880242658658484246),(1450,292763115857379348),(1451,152464114477142015958780054190553332850734),(1452,32038674285319895036256262),(1453,16711581748),(1454,69825095983126),(1455,68725987065921),(1456,495452587550883862),(1457,572013781216305199),(1458,999917878961954963),(1459,55531914371117),(1460,572024230469533775),(1461,119687567288493311217205314),(1462,51682885427219),(1463,8117540287063663362181),(1464,47832917008437),(1465,756683909819277361),(1466,990910679573102613),(1467,549493036447842323),(1468,563003285440184340),(1469,572025878663061566),(1470,108309143937125),(1471,9002857884217955950761),(1472,46732801130504),(1473,53332152868884),(1474,4685972946511357853718),(1475,51682885427238),(1476,10805747734),(1477,572010484829044791),(1478,9445881440274957778999),(1479,123709689569404),(1480,572024229798355023),(1481,2150170653798360943369593620054020),(1482,633902377990588238712735776942),(1483,8302025743299115614368),(1484,135802303979684),(1485,68725584339012),(1486,98966181159044),(1487,68726725238869),(1488,9445746397716005167309),(1489,46733808074805),(1490,69826370871355),(1491,9445818456959042052256),(1492,15089936610131060293671),(1493,122106193731488467680346156),(1494,981897982155554918),(1495,7969930297429825233041),(1496,2251609936497372893390938084573223),(1497,6174728277),(1498,1148544910854865062),(1499,68726725271643),(1500,66800826311576018872311944),(1501,1157565304919687264),(1502,1010196855158174857030877593632),(1503,1842020080779714564),(1504,14831853662),(1505,68726724976693),(1506,122105677222655503660146720),(1507,139649319157872),(1508,2150158270771006118243477641109550),(1509,563012080190865453),(1510,508963389520404559),(1511,53332421566496),(1512,15369306224),(1513,563009333223759925),(1514,12214632502),(1516,563000534983155748),(1518,572019281995980887),(1519,56631627382820),(1520,14905478176593689370656),(1521,2292174755704676234238833056997408),(1522,122105677222655503324528672),(1523,562985691710447648),(1524,2292162376304357176419577688883246),(1525,17593662578695),(1526,2292174757820739149429402396712992),(1527,1842008535035191302),(1528,628928854659661707696850108542),(1530,65894242622850079749456006),(1531,572024229798092847),(1532,123706333732928),(1533,32038969482772916761436166),(1534,56629077106735),(1535,4685981960860659458085),(1536,56631157776391),(1537,279806487847978711745428635654),(1538,279806489213136858440326897710),(1539,131949919002691),(1540,2576138397605860772306724088766486),(1541,4685972942114318180374),(1542,572013783363928119),(1543,69825297080375),(1544,9076811516241478590662),(1545,563017030140862524),(1546,1103503968993730758),(1547,8302021240249244057760),(1548,1108009217821393103),(1549,9076798001593970114743),(1550,1153045214095073440),(1552,572019281593229374),(1553,414377896304517125),(1554,119688268305298858082418720),(1555,32040260876468462656159764),(1556,67707815851237960280613012),(1557,968380035039117462),(1558,4949474987839121394242693149343949),(1559,864795043847954579),(1560,64382384295483154940215443),(1561,32039928803546090067722260),(1562,463926293533294599),(1563,609133602681357510002217107588),(1564,963875881494421568),(1565,37783470270965980770877486),(1566,122604070346862),(1567,73751596254952032952402068),(1568,562985691710398512),(1570,572017630178107414),(1571,127003392000132),(1573,534854477731978009061391564837),(1574,132500950139012),(1575,125903880372356),(1576,50583239294995),(1577,136898996650116),(1581,9076766447803705073727),(1582,14462535611105562427408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60e0c182510d51 0x1aca128c3bb175d 0x11ac24685e70ac6 0xbe61bd831a854f) (w 0x15dc32684e90cde 0x14fc43a880b1416 0xa9c20685b50d56 0x75c5a980bb0182)) (q (w 0x1a1414b82d303ba 0xd3417a835305d2 0xfd404682f7068e 0x60e0c186a3022a) (w 0xbdc17a846b1835 0x60c35485b9011a 0x1a4c51386a0854f 0x103424686b3044e))) (q (q (w 0xbd41a982a701ae 0x23417b8347069a 0x60c35485b9022a 0x293c2be83dc8307) (w 0x193457a866f06c6 0xa6c2b3856b0332 0x30ca113c53f053a 0xe7c25382a7814a)) (q (w 0xfd41748685044e 0x1a4c23a846f0d56 0x16d42dc86a90822 0x15ac0cc862c871f) (w 0xe3c251844d0ace 0x11bc23a84110d26 0xa7414d82e90d0a 0x1aac2dc86a90a7e)))) (q (q (q (w 0x2a430b438f8b6a 0x105435943a78136 0xd1c1a9834d071e 0xdec4c2438f811a) (w 0xe6434785671116 0xbcc17483330a0a 0x113629f808d05ea 0x18c07281130035)) (q (w 0x1136346844d00aa 0x13764808c4f13f1 0xbd420280bb0899 0x1a82226c46b011a) (w 0xe3c226842709ba 0xd1c1a9834d0bba 0x1aa414e829b011a 0xe3e2da86ab0b72))) (q (q (w 0x19142b5812118b9 0x2614293839b13be 0xba434285050d1e 0x424350444d8d1a) (w 0xe3e1c785b50d56 0x100a03bc41300ed 0x137620a86a1187a 0x5e4124816d11a5)) (q (w 0xbd426e416d841e 0x14fc1c7808d05ee 0x2bd226ecc470d56 0x109c1b284750332) (w 0x2cfc46485670ad6 0x6c1d281210a7e 0x1a140b686a912ae 0xa3c0c1899305d2))))) (q (q (q (q (w 0x1acc62386ab071e 0xd4c1a3834d09ba 0x18120b6c68d011a 0x176c2af816d18a6) (w 0x113c341416d89ba 0x169434986a10d1e 0x1374359816d0b4e 0x2341a3834d06a6)) (q (w 0x13ce3368a4e82db 0x1294113453b8cee 0x10443498805094e 0x11bc23a80d70d52) (w 0x1b3c1fa82e90d0a 0x1acc62386ab02da 0xd4c1a3834d09ba 0xbdc17a840d0176))) (q (q (w 0x89e046838f186e 0x159c40284a907bd 0x104422686930146 0x1374359853f0306) (w 0x2ec1a98347069a 0x30dc17b82f5081a 0xa340da808d071e 0x171c12f85790aee)) (q (w 0x5b436782271256 0x27e20b6cc470d56 0x113451482278a0a 0x171c27480470d1a) (w 0x24ac0da857704be 0x1acc0b6846b051a 0xd341a9868509ba 0x60c1fa808d068e)))) (q (q (q (w 0x5b662386ab0a7e 0x4e20c1c5a707d1 0x11ac52186ab0b6a 0x4e60b686a1049e) (w 0x1a8a0b6c5791201 0x1a8a12fc139093e 0x1b3a1c7c139030e 0x87404a82650452)) (q (w 0x26b446d85d9027a 0x148c2088693089e 0xd341c786b30d42 0x97c201834706a6) (w 0x16c404682f705ea 0x313c34781390d46 0x30d405f861e8273 0x97e26480e701c2))) (q (q (w 0x77c1c7c4710c59 0x15b4259844303b2 0x4841d28b3f0742 0x114c221838e83bf) (w 0x15b425a84b30366 0x26412f438f8ace 0x30d45a280810c3e 0x13fc35584c913c2)) (q (w 0x148c5e181df073e 0xba409c8a170d42 0xd1c1a683530d0a 0xe3a040c68d011a) (w 0x1a14040856d13e6 0x1a842918bc305d2 0xd1c1a68139142e 0x87a040c08d06a6)))))) (q (q (q (q (q (w 0x77e48a82810282 0x106c35981170101 0x2341a3834d06a6 0x86405b408187b2) (w 0x97e2ff8390843f 0x1a3c040821f07d5 0x1a3404682f30a0a 0x10fc14185d885d3)) (q (w 0x168c34786a10a46 0xbcc56242e985d2 0x234174821905ee 0xba4040822685d3) (w 0x2341a3834d06a6 0xae447a40818d1a 0x4e412d8a1685d3 0x2341a3834d06a6))) (q (q (w 0x20604086930d1a 0x1aa431a863f0c29 0x2d9c13288d3028e 0x176409e85c50056) (w 0x1e1448089e10992 0x13fc34786ab0a46 0x106c35984570a0a 0x96c34985a70d42)) (q (w 0xd1c1a68139142e 0x1b3c342808d06a6 0x994469438f8102 0x148c3c285d9027a) (w 0x44c40486a9044e 0x25423382510036 0xe3c1f483ef087e 0x1a8412d86930b4e)))) (q (q (q (w 0x285c17b82f505e6 0xd1c1a683530272 0x20604086cf011a 0x1a3209cc41f07d1) (w 0x28c48540818102 0x18b217bc283044f 0x112c13882850c42 0x1224029438f88be)) (q (w 0xe7e24180528723 0x193c33082850ba9 0x22d4028895c881b 0xe3c4a94051841e) (w 0x148c2e088b916d2 0x132421682d0871f 0x13242168a4a85a3 0x28cc0078080883f))) (q (q (w 0xecc57c8019089b 0x2c542638485094b 0x12a621085f70982 0x29aa26ec4530969) (w 0x15ec4a945638256 0x1de1e680768acb 0x15b606780d50d45 0x1fd43f788ab0f99)) (q (w 0x265c2b685f08bbb 0x10441e6885108c2 0xafc50280e08c43 0xa0c3fa42bf822e) (w 0xafa33dc095044a 0x1ca405986a3064a 0x4f431087bf0cf6 0xe1418484110b46))))) (q (q (q (q (w 0x1e745848035012a 0xafe0688880806b 0xc9e2da83271261 0xf3424184611535) (w 0x19ee2c2884a8c43 0x1a163e68bdf0fb1 0x1c2a347c5a71479 0x2cf43fa46938a12)) (q (w 0x13fc3ec86a78fde 0x1c2c3e6813d0d26 0x118c41b4035806a 0x6840cc82d48d5b) (w 0x21ac0b286a28d67 0x1c2c0a68ae68d9b 0x28c14182248dab 0x1ca43fa813d0db3))) (q (q (w 0x1b3236ac6d50dbb 0x31c43d824711c2 0x169c385814b029a 0x1e7437586d50dba) (w 0x44c47a86c08d9b 0x142435346c181c2 0x44401080971562 0x6b40f3824105ba)) (q (w 0x25411682110406 0x31409e87870d82 0x1b343a180350f5e 0x1a8c01d814f0f9a) (w 0x5343ce85a710d6 0xee0a586eb0556 0x2722108c6eb0555 0x1a144ed822d86c6)))) (q (q (q (w 0x25c46284fb0fb2 0x31409e80e101ca 0x1a1601a87af0f9a 0x44408b8b2d05c9) (w 0x84413285dd0d0a 0xec37588e103ce 0x1b343a1814f0296 0xf44347403b827a)) (q (w 0x9043b488a68423 0x31416387e716e2 0x1ca409e87f5040a 0x1d0c01a87af0076) (w 0xdec4bc403b8d9a 0xa1429585d885cb 0xee01d870a8bbb 0x1ca42bb814f133d))) (q (q (w 0x1a1609e88a70baa 0x392347c20515b9 0x8cc46286a7822a 0xa4412086450c7a) (w 0x8ce062823f052a 0x15ec360c27d0ba9 0x1b3601d875d0fea 0x1f3436ac523178d)) (q (w 0x1d743478729029e 0x1c2c09e87f50076 0x276c13d82328dbb 0x1f343f386dd0d0a) (w 0x1d743478729029e 0xd43d787f50076 0x1b32342c70b027a 0x53c3e686850daa))))))) (q (q (q (q (q (q (w 0x4f4385868f0e52 0x1a1601d875d0fea 0x1a3e37580b317e1 0xfc42c88ae7038d) (w 0x15fc37584db05f6 0x21dc13285d7087e 0x1fd439485a70d1e 0x1ca40a5814d0af6)) (q (w 0x2fac0f241c7827a 0x191430b86530186 0xb5416781b10c9a 0xdec2138b3087e3) (w 0x48c06d881107fe 0x2f6405383f10d9b 0x9dc1048207044a 0x1e1c3f3870b038e))) (q (q (w 0x1d743d787f5027a 0x148c297852d0b02 0xec01a879d0fea 0x1b320e3c6850e86) (w 0x6c40bf46cd8b02 0x1acc36ac2d5059e 0x8945ec83650d9a 0x53c3948277040e)) (q (w 0x1f9c0e387cd0e16 0xd43d787f5027a 0x1b04342803b0eba 0xec3ae87f50af6) (w 0x1a8c6188876806b 0x53406f868f15ce 0xb3c147870b0296 0x1ca42d3811504fa)))) (q (q (q (w 0x1a143a1803515ba 0x1fd409e803b0eba 0x1e9c11f40358f3a 0x71e13e8aca8077) (w 0xfb2342c48315bd 0x1a3e2d383d10166 0x120c045858f0879 0x18861e686210d0a)) (q (w 0x1b060cb81950449 0x2da366c27d0cf1 0xfb45458b9d0c42 0xf4c2d18461081e) (w 0x113c3fd84b48c43 0x283c18f800e8dbb 0xe241b38b3a8dcb 0xec459d43898862))) (q (q (w 0x2dcc0e343b7876e 0x26744ef853a8dd7 0x13ce27986488a77 0xca406a80cf186d) (w 0x1da600480b68653 0x2cea3d3c3bf120d 0x20c2402c3af076a 0x139445b48118176)) (q (w 0x212e165870c906f 0x149c4b4819513b5 0x21ee06b870c8a4f 0xb7a440c52313c1) (w 0x2cea0e2c5eb038a 0x224e2188463091e 0x12aa45bc2b115c9 0x1a5c3238a1f073a))))) (q (q (q (q (w 0x2cea34ac5310d2a 0x1c62463c5a3185a 0x24e459d48c99522 0xeac59d48e58756) (w 0x2cec1d5846691eb 0x1184464490786ce 0x241e21f8399120e 0xc8c21983310805)) (q (w 0x239423285b50712 0x241c38a80570e2e 0x240c387433186ce 0xae408685f28713) (w 0xe64548410d8b62 0x197c0734433887e 0x2404294834b09d2 0x15e42be83c50ba6))) (q (q (w 0x177408983df07c6 0x118438a80a51372 0xeec59d86b1084a 0x1c8c21987190756) (w 0x1c9c1b3843f0e22 0x1c62198c3310e3a 0xef41dc86b11672 0xcc621f83990662)) (q (w 0x71a1dec80d1005 0xcc4417443383c2 0x314161870c8663 0xe2c1c383bc88cb) (w 0x104c1e68402877b 0x148c23e465f8b56 0x1ac429187e888fb 0x29f43f4c3bb0e36)))) (q (q (q (w 0x5ba401c3310732 0x254544416f8a7e 0x20be05288e2901b 0x240e13e88e388ba) (w 0x294a483c5090dd9 0x127459d49318086 0x33c367494f892e 0x25de014897692f3)) (q (w 0x10124c4c4f50ec9 0xc4c27449938dca 0x267e1df857d0806 0x2af24e4c04716b1) (w 0x264432649d78776 0x27ce24f872893bf 0x1c6229dc98f0a75 0x294070498f822e))) (q (q (w 0x2816483872293f3 0x283e202885b12f1 0x12f22a6c54d0bc9 0xcc42604a17900a) (w 0x48c33c4a29898a 0x253c05b836a8cf3 0x4420484050b0a 0xf3420883250012)) (q (w 0x17fc51440b781aa 0x2d9c4a244098916 0x28e636386e4945b 0x2afc511808905e9) (w 0x11ac5e04a3d8cbe 0x294e2318b3a9497 0x10c452587190912 0x25e606a89789497)))))) (q (q (q (q (q (w 0x292e52581bb129d 0x1b9420384370125 0xc2c3678a0f12f2 0x292c1e686c7016e) (w 0x101c18589788127 0xf3404983ed0b0a 0x82c5d840939496 0x2bd442a823f0486)) (q (w 0x11d405bc8f108de 0x14b406b870d11e2 0x226c45c80bb0342 0x10fc20387270e36) (w 0xfbc1f585850b46 0x1c7c38887190126 0x1c6a049ca4b079a 0x180c39189011612))) (q (q (w 0x1c9c2e0812b12a2 0x283e21685e2886f 0x226c13e84370e1d 0x24c21f83310e4e) (w 0x10f404783528127 0xd4e1e686e50616 0x161c60a840700a6 0x24c1f683eb0b0a)) (q (w 0x24e52583cd0d8e 0x101c1f5830f12f1 0x24c1b58a4b0b0a 0x2dc43d4437879a) (w 0x226c23a828510f7 0x10fc23187191782 0x101c39380bb086e 0x24c1ac836b0b0a)))) (q (q (q (w 0xf3438f87111496 0x1c4405d887a8127 0x188c38644378e3e 0x101c2da85b90e3a) (w 0x27c4268846b086e 0x226c1388285095e 0x1c6439385c1022e 0x1c7c388843f08c6)) (q (w 0x26d221bc359079a 0x14fc4a185310992 0x16d442a815f0e3a 0x19cc57a8697017a) (w 0x11bc50f80b7080e 0x22e447881a108d6 0xf641fa871f0e22 0x2de22b889b079a))) (q (q (w 0x2934316827b053d 0x17042f28847037a 0x298a0afc6750cb2 0x16e420385e588d6) (w 0xd641e680b70e1a 0x45c4f846238e32 0x1c9c38c85c10c46 0x188c33d88508c47)) (q (w 0x180c3564623879a 0x1c8c1da8b968cb3 0x10dc38f8711071e 0xd1446387270e36) (w 0x3821dac349079a 0x2ec04a83b50222 0x1c621dac0930c46 0x188c05d83b5151e))))) (q (q (q (q (w 0x1da21dac093012a 0xd7c05b44378022 0x2a4439384751172 0x16e4386843f095e) (w 0x38405d83cd080e 0x2de08b8093012a 0xde1f480370879 0x16142c78a39016e)) (q (w 0xf343638405080e 0x45c07080bb076a 0x253c0498437012a 0x122459d40b7876a) (w 0x1a45cb44378906 0x15435883b700da 0x38407181110226 0x2ec2f84069812a))) (q (q (w 0x1c640498b3b00d2 0x2e72034c3b5016e 0x1c8a1dbc40516de 0x212a311c71d1116) (w 0x1c3c13e82cf052e 0xedc18986230c06 0x24c25f84bd0222 0x1c6c23083b5086e)) (q (w 0x1c6403489390c42 0x1c8a049c727016e 0x1c9c04983b9071e 0x188438d871f0e22) (w 0x1a605b871900d2 0xb4a049c5870879 0x2d4c33c80b7832e 0x1a21dac123052e)))) (q (q (q (w 0x115c39340698822 0x10de2e68a3e876f 0xecc47283b91676 0x17fc60884bd070e) (w 0x1ca42d8840f0916 0xedc38c438780d2 0x188e21f83870c43 0x27ca09cc59f0271)) (q (w 0x115c38c467380d2 0xfb404481868cf7 0x103c40a80531516 0x132a0c3c5b1079a) (w 0xf342098a8d147a 0x1c8c0c386208d2f 0x10fc33980690e52 0x103c2fd8a16830f))) (q (q (w 0x19cc21f80690e52 0xd240c3867b0ed3 0x20341f541878e4e 0x1c8c29189f705f6) (w 0x103c40a87690176 0xf3413e84570e32 0x10fc1a480690e52 0x1c6c311870f0e4e)) (q (w 0x3820c3c1870b46 0x1b942e6835316ea 0x4540c386c7087e 0x14c60886230e1e) (w 0x205405d86730b62 0x103c1e680690e52 0x118452941878c42 0xda41b784be8693)))))))) (q (q (q (q (q (q (q (w 0xda61ba883486a7 0x69613081a50385 0x70e48280a70f01 0x153452681bd0479) (w 0x170423b8b49049e 0xc4c0fc8a00847b 0x35c20384050b36 0x986012830283f3)) (q (w 0x1d221b7c3d71131 0x20435243d784fa 0x23604686e2881f 0x1bda339c68b0e11) (w 0x1a9637c867b80ae 0x1c5439280570e2d 0xf0c22388248dc7 0x118423180ae888f))) (q (q (w 0x6c41af862c8ed3 0x26dc16a82cf0bb2 0x268c393478193a6 0x1b4a406c71b0e46) (w 0xa3c370482580ae 0xad2365c6e90d96 0x3721e5c96b0796 0x122c5ca40dd8b62)) (q (w 0x29641598b430bfe 0x2aec2f948358b72 0x1752425c5bf0aee 0xb3613d82cd0332) (w 0x21ee12781bd108d 0x1c4e23084630e25 0xb2a435c5a710d5 0xa245bf42cb891a)))) (q (q (q (w 0x22662318ba08513 0x25c2428c41b10a1 0x35c61548c78b9a 0xe7e1e9839e91cb) (w 0xef209ac1290269 0x16d419443bd8936 0xf4e2898a128653 0x2742143c603050d)) (q (w 0x5ec0ea45b5852a 0x26cc612417b96ae 0x57e4f2815e83ab 0x1e02482c11d17d9) (w 0x26cc4bb47819366 0x29821eec3dd07be 0x1b2c15e494f8a22 0x11dc2a646cb8572))) (q (q (w 0x1536515869f0686 0xa0433f819f114d 0xd0c2e0840c92e3 0x25de142867e881b) (w 0x175a0c4c1810311 0xca2213c5c3084e 0x105412c848d14ee 0x65426c43299272)) (q (w 0x21e40ee8b52936b 0x31c12449d1852e 0x280661c874893e7 0x284e12b8255047d) (w 0x31454082e507f9 0x12341aa895085cb 0x14661bd851886ab 0x25461bc8377108d))))) (q (q (q (q (w 0x285e0da81bd09dd 0x1c221b6c48706d9 0x96c3844a2b8a16 0x1d0251cc79b04b7) (w 0x17dc4eb4a4b8596 0x10a44c349d78842 0x1854305820b0106 0x9c0cf8a5b0c6a)) (q (w 0x20e2648bdf13c2 0x10a61e7846114f9 0x1d6a529c5050e11 0x2e342ff88391806) (w 0x208420085df0fea 0x324410c1590542 0x1e0c3f1831311fe 0x23fa41cc7ad018a))) (q (q (w 0x3143c187e31042 0x7845f448218192 0x26142b341e18522 0x1fd429f829b11ff) (w 0x1e0c0f0875b105a 0x82c27388fe83c3 0x1e0c0f0823f0486 0x1fb431f8461084a)) (q (w 0xee435f81e18992 0x3141cc8b8f0776 0x1f2c02b879b0836 0x208418a8a2b0fe2) (w 0x4b4602875a91ff 0x132431f87830fc6 0x2642c64a5b8f96 0x1afc0f080830746)))) (q (q (q (w 0x1f8c3f6863f14b6 0x3243e584c90f06 0xbec0108425062a 0x444070809507d6) (w 0x15c3cd8461018a 0x1c220f0ca2b0fe2 0x12fc0f08a5b8a12 0x1e6c20d8461090e)) (q (w 0x208451587f100ae 0xbec04141e191fe 0x39454980550666 0x3024426408381c2) (w 0xeb43fa853d16c2 0x13143ad86bf0bfe 0x20c08881150226 0x1e0c3f184630ba2))) (q (q (w 0x15c3cd841b018a 0x18fc0f088ff0192 0x1f2c2648a5b0fda 0x20a0f0ca2b0fe2) (w 0x18fc0f084bf0222 0x1e0c3f18a5b0fda 0x15c3cd841b018a 0x1fc406487cb0992)) (q (w 0x2df2041c8ff1456 0x1542c683330a4a 0x2c9a0f0c0e50042 0x14942c68023004e) (w 0x121e26484db09ae 0xbec12881130d7d 0x106c3f181e1090e 0x23fc41080570f36)))))) (q (q (q (q (q (w 0x3141fe83c716da 0x1fc4041846b0e12 0x1c2431487cb1456 0x20e3d6883914a6) (w 0x18c07281210d7d 0x139c42641e180aa 0x121e0628c0d08e6 0x183c292c1170041)) (q (w 0xb1c15186550f06 0xffc2e587768c53 0x18a415183c90caa 0xb1c0ac80c5046e) (w 0x1f2c4e687ec8547 0xfcc39385050592 0x11ac236847109ca 0x1ba43c18afb0542))) (q (q (w 0x1fd415c8159018a 0x8fc12184730416 0xa8a164c0c515f6 0x2db431442a388da) (w 0x56406480c50546 0x8b45ef42a3890e 0x53c3e584c909b2 0x25c072805502e6)) (q (w 0x229c39381171706 0xa8c129825510ca 0x31402b86e902aa 0x18a2151c7090192) (w 0x90459a84730416 0xa8c5b081bd170e 0x1c2416480c9018a 0x1f5c27f87088547)))) (q (q (q (w 0x13fc15187d68593 0x21940f08173027a 0x8fc0aa82910eb6 0x1ba410582530482) (w 0x26ec3fa42538e12 0x8cc11f875b0536 0x94c3de80830fae 0x1c9c105817d02ee)) (q (w 0x2dac222417787ea 0x8ce308861b02fb 0x1874076c0ed1419 0x2242129c5a707a2) (w 0x308448243c9841e 0x1944073805903ca 0x2ba430a86171322 0x2f443c887f132a))) (q (q (w 0xed413482790182 0x2a8c14b81230cf2 0xa9e08b82a684f3 0x11b41a1888509b9) (w 0x19fa1dacbbd08e2 0x226a243c52f16ce 0x110c21784af01de 0x11cc43d442f88e6)) (q (w 0x13244a18a0e89bb 0x272c47d8b088a5f 0x18765d4869e8b97 0xad44b581a11426) (w 0x24042eb85d30796 0x35c425871b0e1a 0x188c38f82b90b96 0x100c18989cb0176))))) (q (q (q (q (w 0x1ca42d883cd0822 0xddc171871d00d2 0x188c24f84af096a 0x1c9c08b80690e52) (w 0x188e2498a288b97 0x2a82328c5fb1651 0x106c21986b10776 0x191e323877c8d3f)) (q (w 0x188a3bbc123134d 0x199c44246238222 0x214459d477d8a46 0x1654245848f0dc6) (w 0x231c4b085eb0bde 0x17ae15985b30bfe 0x18b432385c50e41 0xfaa390c5230cce))) (q (q (w 0x7344ba430f861e 0x20e61d3864c9043 0x2c5a359c6b30cfd 0x1b84387484b8c06) (w 0x224651a85f290f3 0x7e247dc4571521 0x113c39348ff851e 0x240c3934905895e)) (q (w 0x26563b28b0c92c3 0x1c9c38b847316bd 0x26ee4b0871500d2 0xa640cc8b4f11e5) (w 0x1c7c43c891b0526 0x117c2e082c70e22 0x9f444d867f0896 0x1c9c38b83110e3a)))) (q (q (q (w 0x23ce4b0871500d2 0x16cc06b849f1395 0xe2413e8780939b 0xb1c39381230e22) (w 0x273438b846d08e2 0x1c644b087150e52 0x14f423e8566941f 0x28142af86090bde)) (q (w 0x1c9c50784a30dda 0x1ca41618b5b058e 0x1c9c5af871911e6 0x11ac5af45678e32) (w 0x159e38c87270ace 0x9f4304c7810969 0x1c44238878188ae 0x283e39381230382))) (q (q (w 0x4544db89d30da9 0x8d438f843f04fa 0x2b8a36ac8f30e4e 0x14f417d83e90b0e) (w 0x1c8c26482b51346 0x1b5453e86510e36 0x159c23587270836 0x258438a88f30e52)) (q (w 0xfaa36ac3110e3a 0x200c17d84bf1712 0x1c6c39184c91346 0x284e20d8a7d0ca2) (w 0x17b461d85fb0e45 0xb54167828f0362 0x45451ac5bf0e22 0x10fc13e85d70bb2))))))) (q (q (q (q (q (q (w 0x304438b83f91426 0x1c7436a831306f6 0x159c23587270622 0x1c5447987290b66) (w 0xb2c38a46d592c2 0x2242509c56712c2 0x13a4276853d02aa 0x2ec232857d0b66)) (q (w 0xc4438e840107f6 0x25402a851e87f7 0xc2455583310666 0x21e2232c41b14fa) (w 0x10fc4db89d302fe 0x39c20f809507d6 0x1c7c1998055022a 0x1c6c20d82c7046a))) (q (q (w 0x1c5c1fd831308ca 0x1c9c47987290daa 0x159c188871d1426 0x175a28fc9610e2a) (w 0x188c21f827d146a 0x20344f085fb0ca2 0x1c6c264841b0e4e 0xee440187228c47)) (q (w 0x119431182fb0a3e 0x1c541fd8313062a 0x23cc39485b312c2 0x1c9c38b86d50ace) (w 0x124c188871d1426 0xfee2b388f30e52 0x2cec2b7804f072d 0xc2c18384bd0d9e)))) (q (q (q (w 0xf44402833307ca 0x1a7a027c41b079e 0x1b3c18583330662 0xf44027872301a6) (w 0xc4c20d83fd08d6 0x1c5c39380bb07fe 0x1c541fd83bf079a 0x154353404f92c2)) (q (w 0x21e2027c0bb009e 0x166c2c882c710da 0x13c1f2c3fb0e4e 0x22a42398728809f) (w 0x164405d824507fa 0xf3438b83bf0b2a 0x1c644b0871507f6 0x24f429e83e5009e))) (q (q (w 0x1c740aa85050e36 0x283c1fe43e58622 0xf3438b83bf0176 0x1c644b0871507f6) (w 0x220c3944465809e 0xfec2cd84651376 0x1bb41f2804f0e32 0x12ac1af85d2809f)) (q (w 0x83439443e588a6 0x2cfc502420d8dda 0x49c358872708ae 0x26621fdc04f0e1e) (w 0x2bcc0f985bf1196 0x1ca42d985fd1302 0x1c3c363846b08e6 0xedc39383fb009e))))) (q (q (q (q (w 0x175c217815e83e7 0x1c444a885c107ca 0x8342558727046a 0x13c38783b703e6) (w 0x113c47841f387f6 0x1c5c2e58715076f 0x1c9c027870f03e6 0x160c61a82ee885f)) (q (w 0x297c527894304ae 0x288434a866d0992 0x22e42eb81a11386 0x113c23784750b82) (w 0x45c10689a70ff6 0x1c5c2e58715085e 0x1c4438f872303e6 0x13c38783110e3a))) (q (q (w 0x23920f9c72707f6 0x16e4158872d0b2e 0xf742be853a841b 0x1ca423786830a7e) (w 0x269c4ce8377041a 0x1c5c2e58715089e 0x13c38787110e3e 0xc4438e872707f6)) (q (w 0x40c08281f30abe 0x1cb42cb8858841b 0xac418887290b66 0x40c082804f0e1e) (w 0x265410681088207 0xfec188871d0206 0x40e0f9855f0e4e 0x1c54085846b144d)))) (q (q (q (w 0x1c3c15885cb01ae 0x41639383fb009e 0x51c38d847d13b5 0x23040c986ed0a0a) (w 0x83600e87270d8e 0x1b3c1068a590dd9 0x2b8c06680d30b2e 0x1c3c158871d0216)) (q (w 0x157c18881cf009e 0x1ca431d8b110b66 0x41438b8995076a 0xfec388871f0206) (w 0xc440f9855f0e4e 0x41658887268207 0x83603d8399161d 0x7c40fa821512e9))) (q (q (w 0x1b1c02f820d03d6 0x16cc06680d30d9e 0x35c38b89950e52 0x1c3c1588105021e) (w 0x7cc2af83fb009e 0x2cfa02fc3110e4e 0x17c358810588ae 0x45c0f987270206)) (q (w 0x13c3ee870e80bf 0x40e02f87190dda 0x2cec1a483b30ff9 0x106c2ff8a29091e) (w 0x1d9447f8a4283d7 0x40c39187270e3a 0x1c6420a85b90622 0x262a0f8c46b00be)))))) (q (q (q (q (q (w 0x72620481c9014a 0x7c439482b30bfe 0xf64371841508d6 0x1c3c02f87190206) (w 0x7220f8cb5b009e 0x1ca415985ff0916 0x1c9c38e81f10212 0x1054391804f0e1e)) (q (w 0xc4408183d90dc6 0x72602f871916b6 0x13c42cb831f1069 0x30641a441f1926e) (w 0x16e40f9c3cd070e 0x17c38c804f0e1e 0x191a106c1c90e2a 0x17043b28b4906ba))) (q (q (w 0x2f3412f802b0e52 0x268c17d83e913b6 0x1c5c20d87110e3e 0xc4438e84c9041a) (w 0x13c38787270a46 0x1c5453e871b0dda 0x1c8c02f87190392 0xe3c38d420d8206)) (q (w 0x17ac12bc7290a0a 0x1c4438f8a590ab6 0x1c8c027870f0e4e 0x166c5ad83110206) (w 0x17c38c8349041a 0x1bb42c881c90e2a 0x17c38c8349041a 0x1c62106c1c90e2a)))) (q (q (q (w 0x13c387805f0256 0x97c0f5825684bf 0x1c6439387110e3e 0x1c8c027870f00be) (w 0xd3c0e487150206 0xf8a027c6ed041a 0xa4182405f81e6 0x204454440f38856)) (q (w 0xfd42088b09012a 0x13fc4ca410387b2 0x1c5c38c8727120e 0x111a0e4c6ed00d2) (w 0xde414e862d01de 0x303c423824f0956 0x1c4438f84af07ca 0x304c22788b90342))) (q (q (w 0x7ae027870d0b82 0x2bd436e836300bd 0x22e40d087110e3e 0x1c342e08c13089e) (w 0x7ac23a846f009e 0x1a0c4c4871a80bf 0x215426987270abe 0x72438a844f00be)) (q (w 0x17e38c86ed0e4e 0x11c4062818b0801 0x1c64376804f0e1a 0xd0c292861a8317) (w 0x11c2bc83c707ca 0x2bc45b6840107fa 0x3140c587110e3e 0x1c9c027870d0e32))))) (q (q (q (q (w 0x72631088c88317 0x8431388c500b5 0x724253888501ca 0x62c2368621167e) (w 0x1c6406287110e3e 0x62e502804f0e1a 0x1c9a0e4c11d0f01 0x1c642e58715076e)) (q (w 0x24120f5c18b0e2e 0x61c257420d8246 0x1c3c091820d0e2a 0x62c38b871903d6) (w 0x1c6c327877c83d7 0x274c50281030436 0x61c1c48727136e 0x1c34388871f0e2a))) (q (q (w 0x13c0c5871700be 0x40e38c870f0246 0x86c291886303a9 0x2e7c50d8a050246) (w 0xddc61989170152 0x1c7c22786dd0eee 0x7ac0c5805f0e22 0x1c3c38681030246)) (q (w 0x17e393804f0e32 0x1b744d38377054d 0x1c54393844f131e 0x1c6438f805f0b96) (w 0x17e0f5818b0e2e 0x7ca081c5cd05cd 0x61e394805f0b62 0xf3c1f685a30fd1)))) (q (q (q (w 0xe6448387230e4e 0x1c5c02b87150662 0x23d402f8b5b0e4a 0xcc4416805e8317) (w 0x2541d9818a83d7 0x1c5c02f811f1012 0x7ac387804f0e1a 0x62c1dd86b08317)) (q (w 0x224c3fe418b80be 0x17c2ff812d1452 0x7ce249805e83d7 0x170c294811517c5) (w 0xd242eb85d906e6 0x7cc13e869f087e 0x1c4438f81eb0e1e 0x15c38a804f0e1a))) (q (q (w 0x1c8c393805f0e2e 0x62c5ad8725120e 0x1c8c219872683d7 0x7ae0f586b1120e) (w 0x17c0f5882d0e1d 0x123c09584c483e7 0x1c3c2ff81f30692 0x15c38a818b03d6)) (q (w 0x2d6c392805f0e2e 0x1c5c02b87150836 0x1ca402f8b5b0e4a 0x7ae1dd805e8317) (w 0x17c41684330e1d 0x241c39183310e52 0x17c20a81eb0d62 0xd3c21b41eb8316))))))))) (q (q (q (q (q (q (q (q (w 0x17c20a818a83e7 0x7ac02f8729157a 0x95e0528a88841b 0x83439485ff0e1e) (w 0x74c016425f80be 0xd244bc806d1236 0x12e412f87151062 0x1c3c094818b07ea)) (q (w 0x7ac02f820d0bfe 0x24640c5402d8e52 0x7ac016805f0252 0xb421986b0805b) (w 0x382036c9070e46 0x1c5405281eb8226 0x1ac4036870f030e 0xb6393818b005a))) (q (q (w 0x1c9c20489030e1d 0x2ec06e8715082a 0x17c394818b005a 0x17c095870e80db) (w 0x37438a806d12c2 0x1ca40c5802d0176 0x2e145c3402d80be 0x294215406d818a)) (q (w 0x2d3c295897681bb 0x1c7c38a80690e2e 0xa6c2e0835d0e22 0x1c8c4238855053a) (w 0x1c3401689070eca 0x1d40704069809e 0xe9c0f1807581c6 0x56c322864d0ca6)))) (q (q (q (w 0x11fc277852b0476 0x374415851916d2 0xa74423806900ae 0x1d9442a835d0536) (w 0x1c4438f83110e3a 0x17c250804f0e1a 0x2d6c39289070e46 0x17e01687270b82)) (q (w 0x1c9c02f827d07b5 0x1c8c016804f0e1a 0xcbc25f402d920e 0x17e16c88e0809f) (w 0xb2034c44f127d 0xdec27440dd91c2 0x62e1b088d0830f 0x238461f886b13fd))) (q (q (w 0x228a106c6e90b4e 0x5cc0f3886511c2 0x1ef415181e1027a 0x169c1fa80c50106) (w 0x1d5412341e18dd2 0x83c4a58289018e 0x1ba42d381e10e82 0x20c31841e18fae)) (q (w 0xfd43fa84730f7a 0x1afc089880884bf 0x238461f82e9012a 0x2e1c12f86e90b4e) (w 0x20c31487bc84bf 0x1b40bb8243166a 0x8641fa80c916c2 0x6b406281550fae))))) (q (q (q (q (w 0x55412f84ff03c2 0x832041c4ff03c2 0x20c3a0816102ca 0x27fa041c4ff03c2) (w 0xe4400a41778166 0x11443cd41e1873e 0x97e2a88642841b 0xa263e4850b0df9)) (q (w 0xe0431682f11421 0x2842151c24f0bc6 0x24aa153c62d03ae 0x118c18742d98882) (w 0xba62e7802c85cf 0x169c3478a8b0d39 0x141c285870485df 0xc3e51c87ac860b))) (q (q (w 0x28ca188c4e71715 0x7ca197caff14d2 0x2ad43f64331892a 0xd3e564840e8693) (w 0x6fa1bcc2050691 0x6dc2a58159115e 0x70c09941b7853a 0xe1e02b8796837f)) (q (w 0xe2620a841b0f52 0xe463e385050e09 0xede2d8849515bd 0x1ee45dd894d065d) (w 0x6ee23181ba865f 0x8c4540803112f9 0x1fbc2e085d704ca 0x28cc197843f0756)))) (q (q (q (w 0x166c1df83cf07d6 0x2d440d830b05ce 0x1e5c2d387ed0942 0x2c14172403180ae) (w 0x136c11e857f0afa 0x22e409e852d17be 0x175c13282850462 0x28cc3f783730b82)) (q (w 0x118c17d87c7065e 0x844567843f08c2 0x103c05982130d1e 0x1fb43cb85a70062) (w 0x128401687db00ae 0xc618287eb06f2 0x28cc11ec0cf0be1 0x169c347885108c2))) (q (q (w 0x1a6429842e587aa 0x6dc52a864f14be 0xf8c1ef818b0b02 0x236c47181a104e2) (w 0x2943f7845d0b82 0x2c06787d3102a 0x1fc1ea82e50f2e 0x2e3f6877b0fb6)) (q (w 0x6343e981b714a9 0xf7c2c083bf078a 0x236c47181a104e2 0x103c00e877b0fb6) (w 0x11a203fc45d014a 0x20b41aa83290662 0x1fc3f78bbb0b62 0x1e5c3f684a1011a)))))) (q (q (q (q (q (w 0x1ea4005840f146e 0x2e1bc802d0062 0xcbc21c84611599 0xcca018c4a11776) (w 0x14b402487c70612 0x2d241478af5021e 0x22e429e82850bc6 0x1bc21f83970bae)) (q (w 0xdcc1908aaf0922 0x1dec3ed8a3315f2 0x1fb42e080570f2e 0x2540f586ba80df) (w 0x118460b83ed0776 0x169c062885100de 0x12fa03fc0570f2e 0x2be4037846b08c6))) (q (q (w 0x1fc1df83cf07fa 0x15c3cb80310fde 0x2c56487a9018a 0xc143f58379005a) (w 0xc143f583890256 0x9040da89ae8017 0x174c46e85d9101e 0x11c423989c506be)) (q (w 0x45c53184b50382 0x1fb406287db08ae 0x1be00587b90f52 0x231453180970aa9) (w 0xe8407280e10042 0x1dec3ed806f0242 0x1ee43d487ed018a 0x298c3f6406f8016)))) (q (q (q (w 0x103c42d846b00ff 0x94a087c02d146e 0x1ee408780b3019e 0x5c416e410f805a) (w 0x234114814b0556 0x99447187ec8243 0x4863cb812102e3 0xe7430687a70959)) (q (w 0x2f4060861f13ba 0x1de407080e70176 0x45c22880b9003a 0x12c403840b9812a) (w 0x309c045837314ae 0x1f1c3e980730172 0x9428288450c3e 0x2f406083bf0afa))) (q (q (w 0x384073860d11ce 0x25cc04a877b0fb6 0x1c140908451022e 0x1e5c3dc802d02e2) (w 0xde4005806f021e 0x25408b80e10176 0x1bc08787050242 0x2c3dc8379005a)) (q (w 0xf0c1ad8b9280e3 0x12d405e80c100b2 0x39c30688e711de 0x1e5c22880a501c2) (w 0x44409386bb021e 0xde43bd87db00e2 0x1c600587b900de 0x941ad80c11725))))) (q (q (q (q (w 0x12d407383c50786 0x183447388ef01c2 0x9608b8451014a 0x1e5a039c9c7184d) (w 0x1ee40388411004a 0x1bc3ed877b0016 0x1be1d086768017 0x64415c88c104c5)) (q (w 0xa0c22b890880e3 0x11cc53140b9956a 0x1ea4239807e821f 0x1fb203fc02d10fa) (w 0x1cf43f7807f1602 0xb4101834880ff 0x1cf403f88b51076 0x2c1c1c3407f8f72))) (q (q (w 0x1fac3828121841e 0x62e05c802c82e3 0x1ea420787ed02e2 0x1fc06b80d3019a) (w 0x41a03fc7b90e7a 0x1fa083c10b0726 0x2dda03fc00b060a 0xc8c28641718412)) (q (w 0x10541d9846316de 0x364068840e831b 0x11ac147824e83d7 0x103c10b8b650496) (w 0x7ac3f7876d064a 0x1fb40f884150b72 0xb7421f8a7083e3 0x3ac045886507da)))) (q (q (q (w 0x42a075c3d1011a 0x4ac0758107125e 0x1fbc1e888510836 0x85c125886f0b0a) (w 0x1fb41238165081e 0x1ea415880570f2e 0x33420740eb83e2 0x34e38280eb01a6)) (q (w 0xcac08982510d75 0x10fc55780e109fe 0x28c14185c10bae 0x106c18580310fde) (w 0x15c0908797005a 0x1fb405d80d70f52 0x18b2075c12b0012 0x1604103852f0a36))) (q (q (w 0x884243844b08be 0x1f1c2e084c91136 0x141405182830fde 0x1e5c016841b0062) (w 0x1dec3ed80570242 0x59c3e9812b0fda 0x2392018c0eb12f6 0x10542dc848d140e)) (q (w 0x34c07580310f52 0x1fc39e87eb0e0a 0x962005c3050016 0xc620a83b90c06) (w 0x1e2a03fc2830cfd 0x1a92069c67b13c6 0x41e01880eb8a12 0x41c085c4631095))))))) (q (q (q (q (q (q (w 0x2dbc27c832a820f 0x241dc800f08c2 0x180c20d85630836 0x48605586128013) (w 0x7c63d780570f39 0xc4083800901d5 0x209436840098016 0x1f74069830e820f)) (q (w 0x180c0958867005a 0x142405740d3820e 0x180c15988c70aa6 0xac446581fa820f) (w 0x1940968b23087e 0xbcc17a83330a12 0x17444cb80190b82 0xee43018357002a))) (q (q (w 0x29aa032c41b020e 0x91a083c41b0c06 0x41a025c04b0092 0x19606980650256) (w 0x34c03284611095 0x1b92032c0090016 0x105406889350d0a 0x17c400a40d38b72)) (q (w 0x16e420a80d9073e 0x41c0698c4c820f 0x41e28486c481a7 0x24005806501a6) (w 0x166c06c883e80cb 0x1572069c4150cae 0x31c15781ed0a6e 0x153c06980c78552)))) (q (q (q (w 0xd141dc860301b2 0x92c1a280c681a7 0x85c06883d5102a 0x180c27080d3068e) (w 0x41c2dc84150772 0x31c2848624818f 0x34e20d81ba818f 0x194063810b01d5)) (q (w 0xb2004c00b0012 0x21f4016406593c6 0x3665e1862c818f 0x19fc075c19f0449) (w 0x40445a410b8502 0x29ea080c949139e 0xb400588f10a12 0x1c220ddc4570bb6))) (q (q (w 0x20e3d6830f0106 0x6ee01681bb10fa 0x2c0dd85090df5 0x25bc0b441bb8012) (w 0x4020b4c2df0706 0x23840b0870b026e 0x25743494101826e 0x2a080c101041e)) (q (w 0x2bbc0b441378d26 0xacc2fe805112ba 0x6ec08081370b66 0x406016820f0016) (w 0x1ca017c02f0699 0xd8c130413788a2 0x1ffa0b4c9db17be 0x26440341bb84ce))))) (q (q (q (q (w 0x9ec32741ed8442 0x85e213878083f7 0xfa2128c5230891 0x94e2cf83cd0826) (w 0xa9a12cc29117cd 0x17644db85230a52 0x245406c426183ba 0x24a4156892481b3)) (q (w 0x27dc62588aa84c7 0x2be45fa42918a46 0x15d2153c3b30756 0x9f438442a9801e) (w 0x1d2a156c6f10557 0x5422642e584fa 0x261c30842e78032 0xc862c0889c85eb))) (q (q (w 0x1be2154c0150551 0x151433043298832 0x4de08b81368657 0x2a2c21e808b05e5) (w 0x1e241fe408b87d2 0xd141c5894085e7 0xcbe0f98a3f0bd2 0x15944fb828b0441)) (q (w 0xa5c55c428b8a46 0xc6618c88ac8663 0x1da2153c3d1054d 0xd1e2fb84a9150e) (w 0xee435784330e09 0x120c05743498776 0x105426384c10766 0x16c40f94355983a)))) (q (q (q (w 0xc162af830486af 0xb2138c2711285 0x2e9c0574363912a 0xb1c5fc836d0cb2) (w 0x1da418683e886f3 0xe0e20b8064861b 0x1be21c3c5030df9 0x10fc38483831766)) (q (w 0x180409584210982 0x42438443838dee 0x11ac249870b0713 0x1c1427e86ff0706) (w 0x25340574383860a 0x1084535838306da 0x7ca1c1c6010256 0x7ce27e85a9090a))) (q (q (w 0x161c4c6848b147d 0x1c0c461438b8b16 0x1a0c1c343938652 0x1921c3c70b089e) (w 0xe1c1c985bd0b42 0xe0c37d83050e0a 0x167c1c985bc80cb 0x1bea1c3c0650dee)) (q (w 0xd8a1cbc383022e 0x14c0678081146e 0x243451185ab079a 0x1bec22b84af08d6) (w 0xe1c1cb870b0b82 0x1bdc18287050706 0x196384839300ca 0x30a2040c49f0e15)))))) (q (q (q (q (q (w 0xc162d38a7506d6 0x17b4016828f07e5 0x1c221b1c5870b4e 0x10d441943838172) (w 0xb453a8a0d07da 0x14c25083630706 0xf342d884070176 0xb5e16b803886c7)) (q (w 0xb6c47085570219 0x10ec16b85f30072 0xc1450683ed086a 0x14c25086c514ea) (w 0xd8c2fe83cd0b62 0x225a01cc7090316 0x168c01686fd0506 0x17f438280390b4e))) (q (q (w 0x1c2422b808106c6 0x14b433b40398e16 0x2b45828611100e 0x17642bc85c3013a) (w 0xa0c1ca85d70e8e 0x2545c14081840a 0x284452861e813b 0x45c0728b3f012e)) (q (w 0x1bcc3828457018a 0x15e43fb40ad8e12 0x115c14180810bae 0x5445ef86fc8103) (w 0x23841188071027a 0x10ec17d8081005a 0x16442c98a0d07de 0x2a9454b85ed0dfe)))) (q (q (q (w 0x1c0437980ad0bfa 0x25438484a10d8a 0x16542e68a0c80e3 0xae4250809500e2) (w 0x2b455940719706 0x169c2f6802d0bfa 0xae403885850b0e 0xe437c85e50e12)) (q (w 0x9201cc70b0e12 0x1bdc038c7010de6 0x1bc30f40398072 0x25c46284710c22) (w 0x39453181c10042 0x1bcc06281171706 0x104437c87090e02 0xe601c80710dee))) (q (q (w 0x1a32037c4570e11 0x27f40688051146e 0x20615980b9005a 0x2ec04089f90ded) (w 0xacc05c802d13fa 0x20637781170e12 0x1c140a9893f0df9 0x22d44e78a7512ca)) (q (w 0x1bdc0168051041e 0x11ac38489270172 0x1bbc3628117095e 0xe404086f900de) (w 0x105426240398e16 0xe437d85ff0916 0x124c38540818e16 0x1312056c0390df6))))) (q (q (q (q (w 0x1c2c2ff80ad0836 0x20437c80570dee 0x19438380390df6 0x131c24787688103) (w 0x40c05740ad898a 0x17fc25b8367077a 0x1bec02b86f90102 0x1c2c03287070072)) (q (w 0x1c1c02b86f906aa 0xe437d85ff00ca 0x106c37d40d18e16 0x40e06886f70072) (w 0xae456987691059 0x20401c86fb0bfe 0x1c2c06886f70206 0xe437d82c717f2))) (q (q (w 0x2bc24284c08073 0x1ab405683af0ed2 0x5640ad88388103 0x1bdc20d8378815b) (w 0x1c1c30186f900ae 0x1bf2068c03100ca 0x1c437d41038a02 0x2c04384407181a2)) (q (w 0x157c03886ef0202 0x19438380d10df6 0x293431640718072 0x1be448684dd07ca) (w 0x6842ed87010de6 0xe42e085d30bae 0x93c57a815e821b 0x13241388a4e82a3)))) (q (q (q (w 0x54423582e30dfe 0x1bcc508864b0cd6 0x68401c855f0e02 0x54603886f707ea) (w 0x4340a8852d0205 0x34437d85d30bae 0xcea081c0390b82 0x6f432286810236)) (q (w 0x211c25784ab149a 0x157c380846f10fe 0x1bec2e985d70342 0x43601c85c101a2) (w 0x40c4a884750955 0xe406886fb021a 0x1c2406886fb08ae 0x1abc13288708207))) (q (q (w 0x17043628b3f0bae 0x1c142ed84a10c0a 0x115c03280390206 0x46e27a86fc821b) (w 0xe438086f3071e 0x2ad20a8c1030e0a 0xa9c25f41538406 0x566214841b14fa)) (q (w 0xc4c0d183ad03fd 0x285c4cd88d30ab2 0xa0c14f802d035a 0x1da42eb826504aa) (w 0x1bf42d18159087e 0xd743258655071e 0x14fc235847908ee 0x54437f892b1486)))))))) (q (q (q (q (q (q (w 0x1b1438086f317f2 0x40c38285db058e 0x43437d80390b82 0xe3c37e4151846a) (w 0x30643b4838502bf 0x54437c83cd0b72 0x40c38287010de6 0x54608686fb0072)) (q (w 0x1c1438086f302bd 0x2e742f8415f8072 0xc24584830d0422 0x1a340af84290b46) (w 0x43437d841b0206 0x2074016415f879a 0x544377815f146e 0x43456486fa82bf))) (q (q (w 0x20dc5b0410d82be 0x14fc4958c0d07ee 0xa74206415f818a 0x21544e0835d08f2) (w 0x62e2e08b49108e 0x19bc18e8c0b0541 0x151403681310c82 0x17040af818b0a8e)) (q (w 0x177c1504131818a 0x1b4000804715fa 0x1be40af818b0262 0x17040a886ef021a) (w 0x1c1401c87010de6 0x612036c7090206 0x1bcc0e4410d8d66 0x4c61cd81230382)))) (q (q (q (w 0x247208dc5230235 0x1ddc3784151855a 0x57e38486f700ca 0x21401e801f0c3d) (w 0x223c07d80e101ce 0x113c37982ad014a 0xe9437881230e12 0x194283870502be)) (q (w 0x10fc48540858dee 0xab404a830704a6 0x104c2cf83cd06d6 0x127c568415f80ca) (w 0x1bc4167828f102e 0x2d453a8a3d00ca 0xab4091815f005a 0x167c20983cd06d6))) (q (q (w 0x1bc438486c5010a 0x274377415f80ca 0x474167828f102e 0x19437882ad14ea) (w 0x223204ec02d0df2 0x2ec06286ef0b5a 0x62443b86ee830b 0x17d4382855b178a)) (q (w 0xb3c14785f30bda 0x13f438082ad0b9e 0xd142d480650de2 0x1c0437984710cea) (w 0x1bc4091859f0382 0x298c235890d00ca 0xb43848359013a 0x89a0c4c15f0df2))))) (q (q (q (q (w 0x1bc413b81a388ae 0x626384818900ca 0x6b6032811d0de1 0x2a404d858d07fd) (w 0x16840c283df0382 0x1bc4380812311b2 0x13f437f835900ca 0x1bdc384844f0782)) (q (w 0x6160af86f90312 0x2540e0c9110df1 0x57c0c486f7030a 0x616283870482bf) (w 0x6261c68497015d 0x264a0a8c06502a1 0x1b141db80af0936 0x1943788123119e))) (q (q (w 0x7fc0a8870a83ff 0x54604a815f0e12 0xf342d581891445 0x1bbc198802c8313) (w 0x62406a80d714ea 0x62603286f10246 0x10fc53a890b0059 0x1b1424f8697157e)) (q (w 0x1c2c03282ad012a 0x54437b815f0312 0x27437b41518e12 0xab40d180950382) (w 0xca40a8409d80ca 0x276384809d07ea 0x546218849d015d 0x1a34372809106dd)))) (q (q (q (w 0x1b145118abf0cbe 0x13340a8859f0b56 0x1dc2658b090616 0x2740af84fd010a) (w 0x216109802c80ef 0x12d2048c443095d 0x1bc0d681850262 0x1bc438480770df2)) (q (w 0x26f42b5406f80ca 0x26ac0f6409d8a8e 0x170448a826f040e 0x5460cf89688263) (w 0x57e08a80a316a9 0x30405e801f0c2d 0x2f1407080e701fa 0x9740bf401f822a))) (q (q (w 0x7c48d82cf03ae 0x9f408a80fb1476 0x3ee0a5802c803f 0xb207ec22b0059) (w 0x8c4016414b845e 0x68e114802c8313 0xb2059c0b30059 0x169c01640b5816a)) (q (w 0x7062d2802c835b 0xb20a6c14d0059 0x53c01641ed841e 0x7fe469802c829f) (w 0xb2107c88d0059 0x23a4016421392be 0x6ae0d5802c844f 0xb2114c5890059)))))) (q (q (q (w 0x28c4016422b93da 0x8c64ab802c845f 0xb2129ca250059 0x28dc016425d92da) (w 0xb5e196802c854f 0xb2182cb990059 0x5e40164309927e 0x3c6078802c82f3)) (q (w 0xb2170c2e10059 0x8645ce4287850e 0xc76347802c861b 0xb20c1c1830059) (w 0x21ac01642118422 0x146028802c8653 0xb210cc219129d 0xbbc016432d8792))) (q (w 0x20e041802c85df 0xb202fc05f0059 0x98c016417782ee 0xb6034802c84c7) (w 0x34c50901a1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,25994340335139282386731012),(4,1013416031312355440),(5,16107708528),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,311998673001220379237113405460),(16,2147663877),(18,477434892520013879),(22,44734867520721996592357428),(23,7637681711578803675270),(24,132506252402881),(26,139649050722388),(27,2787925302296982284059550938786404027631575174),(28,12953387134),(29,311992928795593608199726792726),(33,56631425687559),(37,104465886683271),(38,999917878961578119),(39,8302034753247350677664),(40,1148524020133584948),(41,9076798002144061571207),(43,8120885333),(47,5213094309532466412485631802409012),(50,16711688360),(51,1116993323036344440),(52,16175079617),(54,14295769256),(55,16711483489),(56,132504104534101),(57,32040260898990309553471508),(58,26939511439377),(59,136903627440225),(60,4362444817),(63,69827377856565),(64,633902378027459205563952726176),(65,963876431451856948),(66,12013690932),(67,391843405895991315),(69,340322912878049595222113151707322227269766),(70,1966243),(72,563003286044237856),(73,9039904516195934159002),(78,572024230469304367),(79,50583239565331),(86,2150190459327278751542655389589525),(87,119860593524904),(89,117107988783156),(90,117107988668468),(91,292768064733552672),(92,8389402677),(99,118210453495860),(100,56630687752199),(105,123709353992340),(108,170161456479584663999728471862468642512942),(110,869298643609600052),(111,104465886945415),(117,490925348289355796),(118,604182446987116815406836383891),(120,1031427681043161140),(121,97926681165491703145660485),(124,32987496529925),(125,95119098552372),(126,1098981675118133300),(128,869295341517537332),(129,16174817448),(130,68727060832273),(131,1974435),(132,572025879736934494),(133,572025875709927444),(134,1000293939749523462321034723360),(135,69827377766487),(141,1040423881288851565),(144,50583239565348),(151,32040223829836485148057604),(152,38388006967725949421264902),(153,1787965339640979460),(154,123709823836305),(155,477437092348731412),(156,1121517267790217412),(157,21441953300487),(161,486444291670253573),(163,1315079681447600132),(164,1315106069726666756),(165,1098976176620339252),(166,92919806599220),(167,125905424130100),(168,4685981958108189401125),(169,12013510709),(172,69219305207690767400976544),(174,869298092913451057),(175,4362510381),(180,11953954086056383250441),(181,569507430690105025280703774853),(182,563012082607030355),(183,572019281995808830),(184,549493036447866899),(187,959348643239788596),(188,74356059200793092361044020),(189,18611342099260499994968268333807779889),(190,8276203600957061104902096953032736),(191,38085074311363111413989420),(193,8117540287063797563444),(194,16711483504),(195,495452590437032015),(196,9002857882567748780084),(197,314474553079809161883411824695),(198,5030631861841544968928933786747013),(199,7181353014),(200,102266259734690),(206,100062404050998),(209,103365100077108),(210,105016045478050),(211,4686036006804967432240),(213,9002875904114023366708),(214,16443416628),(219,572013781216280623),(221,46733606740021),(223,14647012062340917231639),(224,16443547700),(225,30240126795781),(226,42540468498610616544949466179386720444),(227,68723839205393),(228,4612122917074501124161),(229,563012082606833724),(230,1108016912255041711),(231,131957436235919),(234,14610384306913283522592),(239,563012082606710829),(240,74357239914028594649202823),(245,1080982120351064196),(246,12282388532),(248,1144031967324389497),(249,9445881520549575532763),(252,609133602681357525397862727783),(253,123617277219031559224901678),(254,67627347927078),(255,1098981675453677620),(256,68725181480980),(262,116556554838109),(263,9076897063189559279668),(264,972894630654926900),(265,103363288014900),(267,309514329777703414546263670816),(268,864759856120029237),(269,508942495712141344),(271,81923415244853),(275,1098976177224319028),(276,124807187562548),(277,134698496589876),(278,4021768548371941965830),(279,9445687834968802623504),(280,1153027618351751220),(281,18777495616066588343973959022728495108),(284,1842018981268070406),(286,123709488226451),(291,104465886920854),(295,69827377741886),(296,563012082607030340),(297,140202162446388),(299,5704785942),(300,562985691509088288),(301,8322211925),(302,959351393092788276),(303,9408924972110761935031),(304,20771479608895620095996896432808755249),(305,77380661164097658315481140),(312,2576175538225075417860921794994220),(316,572015433302417463),(319,105015642783906),(323,8892344059557907267636),(324,15301804132),(325,4612194980716322717749),(326,572019281996005414),(328,65289853238766847614820412),(336,47833453936695),(337,1416267481563093019559529686223381894827294764),(338,16643981412),(339,118211795263540),(340,981900731069595794),(341,11274821693),(342,12886278205),(346,60480052568134),(347,69825297276990),(349,9408663734186053992471),(350,1148522920622260386),(351,9371914363979785339006),(352,68726725189692),(356,1015910),(357,123709488275639),(358,563017027993190445),(360,3800484178484686872608),(363,66498779337645338905329716),(364,572019281996005446),(368,77077322904553426873745460),(369,127008492937429),(370,963875881762865213),(371,131956026753228),(372,1148555906574876724),(375,544758907139085347815174963252),(376,572024230469156911),(377,252566065176379990021716885508),(378,14647012066189341933572),(379,8389361717),(380,1468225711097044998),(383,382851053470777349),(385,1459212463857246212),(386,135802303840308),(388,5460799257900634308660),(390,83023128199221),(391,14363033724),(392,38387490413872933589409831),(396,172882219891467661308025227170367893020711),(397,1468220762757849094),(398,990910679572701236),(400,572002786771132454),(403,8523409190731657134287),(404,117110606028852),(405,2576175538829833561149505236582446),(406,968374536339898420),(407,42540468498610616544949476626693554388),(408,4686035980413466746912),(417,15053020595190753755202),(419,631424684523265534922973315232),(420,1013424826398777409),(421,279808000370424893023302664236),(422,932334193106534532),(423,1080987620056645764),(424,32040297616812779986280454),(425,8302034751047588905101),(427,77380661375804228358594775),(430,563017031214809165),(436,56630687965263),(438,9445746396066469290144),(439,74357940935342691024519315),(444,77380144799408472895004840),(447,38387453479846891496267846),(450,125908847091925),(452,756674563970752606),(453,5192928282312841064356876314673367),(455,4686036006805168758850),(456,16107044964),(464,563003284902903825),(467,1824004582758588422),(468,20771337609745775615891122542405337132),(474,1010196855158174857030407831584),(485,110621361578704934185582662),(489,33854018585804027250196524),(491,954868682508107837),(493,4686036006802416959543),(498,563017030140936269),(501,990910679573102740),(504,152464114416257645017047235912217445679108),(505,34088551882774),(514,999917878962077846),(517,140202229817479),(519,131951194325124),(527,463926291318824992),(529,869294794445946934),(531,68725852823612),(534,56631426015279),(537,68727060570129),(546,123314603042287727302688800),(554,62128917159968),(556,2535563671855448907461402672087084),(557,88255274419400942658158596),(575,62128782958640),(588,1148553160883396798),(594,1080987620258488526),(609,8301904128514037088368),(614,15436906723),(616,69825498669088),(622,572025878663061551),(625,572024227247915055),(632,9408852905718818807991),(633,2231327530823468051520077376634924),(647,68726725287996),(652,69827377619015),(653,572025877991931983),(654,32038895686787773938122796),(659,572019281996062765),(665,572019282331172911),(666,307042076661112988414421516332),(668,131957302001836),(678,8275537588913694137928542201675842),(681,9445881516150522241214),(685,1080995317645164718),(694,1144032512986611838),(697,1157557610486235262),(710,262474421489161483201370275844),(730,292764215503224854),(750,68727060791341),(759,1153061708313116862),(760,123709488226454),(764,4612194980715181908021),(772,2535541388632694783153534759567392),(773,1751936540138848260),(775,1769950938648330244),(776,1787965337157812228),(778,1751958533056086060),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(782,13540410107939457957927),(783,2435051291319650533380),(787,3350793),(789,47832917008403),(790,262470492037476332793191841836),(791,3350807),(792,11342413926),(793,3318043),(795,3219749),(796,3252517),(797,3350821),(799,508963389318815791),(802,1769972931565568044),(803,262470492258846274375257702404),(804,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(808,9408924968812025708757),(812,72846082639509208333557920),(813,3350847),(814,563017030409134125),(816,309519165997544756919495245870),(817,3252549),(818,3318085),(819,68726725288027),(820,3187015),(822,3252551),(823,3318087),(825,92367164899413),(826,14942340130748496445506),(827,14610298737421724516418),(828,572010483352567863),(830,3318111),(831,69827377856572),(833,572025879736918108),(837,68727664902229),(845,2271904730338006202848682145497134),(848,80273342496892),(849,1143994578694602878),(850,117661972627577),(852,819735405523927094),(853,1035908187637710950),(860,9076811516241478312086),(864,29140346839060),(865,382851049645481989),(868,563009331411722260),(869,140200551833772),(870,572025876515315744),(875,4686036006804967137335),(876,8389042212),(879,14462814842529937571886),(880,8389140542),(882,981902929958592674),(883,100617059352726),(885,6198754595839811264529),(890,2150098844208105591415719610859524),(905,9150598491986426708088),(912,1393950400152331918235516451113486438898171908),(925,3136216737647807332357),(931,32989040254996),(938,100615448461436),(944,9408663734191759048854),(948,1013431426489106600),(952,1148541614467588258),(953,54981420392501),(954,16107003984),(955,563003285440168001),(962,563009333827960868),(970,572024230267854903),(987,277331515939669825596911108140),(994,62126769537041),(1000,15369306214),(1008,382843355748802580),(1010,4685936913316762279958),(1020,68725181521973),(1023,46733271195701),(1024,46733271162933),(1028,47832447057940),(1029,572024230469492798),(1033,77078171666480789949259896),(1034,9408852906269715611798),(1036,9002984002601855647877),(1038,8389058613),(1039,4362526773),(1040,74357756485899307592335528),(1041,495452590168531014),(1043,88519008321600),(1044,1116981226327769152),(1045,262472306053458114634320543810),(1047,68725651447868),(1054,88255274473445787856699396),(1056,12885737536),(1057,572019280922140734),(1059,69827377872990),(1060,30240126828564),(1061,1085491220020109505),(1062,572017632124526614),(1063,968383332164452484),(1064,1099002018432434381),(1065,14905446628856175190060),(1066,69827377872958),(1067,2150158273491163044391431430111249),(1069,122060287959175),(1070,572010484829003831),(1071,6752310062980900307046),(1072,14831755346),(1076,968374537145360519),(1081,270245116848013317),(1082,572019281996005438),(1085,69827377741871),(1087,69825498669118),(1088,563012082741321796),(1090,123314603042287727034376258),(1091,1031448024491663508),(1092,69826572509251),(1093,572019281996062790),(1100,1153045214564884685),(1101,69827377725500),(1103,414377898989232148),(1104,60480052453383),(1107,32989040255012),(1109,563012082606768164),(1112,34088551882790),(1113,4612194980717128228932),(1115,9076798002144061431991),(1116,69827377856604),(1117,50583239802933),(1118,572010485164728385),(1119,8855464076159572877366),(1120,1148555905367113890),(1122,47832446869511),(1126,6752080350259691896919),(1127,10133700628),(1130,46732935602212),(1131,572019281996046430),(1133,563009333223923732),(1134,68726725247027),(1135,16174612600),(1137,8389304380),(1138,118210453495986),(1141,46732801359908),(1142,69825297104947),(1143,53332622876704),(1147,1040437078246555702),(1148,9999482902),(1149,8389402704),(1150,30240126844950),(1152,563017031214735452),(1153,8389304385),(1157,563000534983155732),(1159,75566940623001156706558099),(1161,9076811516241478590614),(1162,563017031214342189),(1164,1013430876867526816),(1165,8389140528),(1166,69827377668156),(1167,454899300049461268),(1168,2576128490155799620174094575067180),(1169,20605326116852563957543899932555493420),(1171,8389320789),(1173,572024230469492830),(1174,68725181661204),(1176,463924641380319239),(1177,9076811514592278274246),(1179,9408965501208202059959),(1180,127008694296791),(1181,1148555360443572417),(1182,60480052568102),(1186,32038674276312695781498884),(1187,572019281996062758),(1190,9445746394417000456352),(1192,69827377635407),(1193,563017031214735420),(1194,609136323133165828765366542398),(1196,508967237811183693),(1197,7584178224),(1198,1148524020133937318),(1201,968371786755506323),(1203,418872699906048006),(1204,572019282331623472),(1205,56631627399206),(1208,572025875844210733),(1215,100059920703542),(1217,126450682830909),(1218,279807395833728110513388732462),(1219,4161200147),(1222,1148536666665402575),(1224,222655533981702),(1230,508960089911697440),(1231,74357129233564145680179283),(1232,7584178256),(1233,563012082607079492),(1234,15301746755),(1235,563003285440167968),(1236,876604),(1237,572025879736918076),(1238,4612194980717128228900),(1240,68726725025851),(1241,8389484636),(1242,486444291670286381),(1243,68725651284027),(1244,8389361723),(1246,69827176046639),(1247,68725986992195),(1248,69826370822199),(1249,277330608654923736974124138512),(1252,32039153918684608174850087),(1253,1108007568553975958),(1254,140202162692279),(1256,314470926043897720038213550102),(1258,68726255427661),(1259,140204444491921),(1260,572019280922157135),(1261,59380540940324),(1263,32038969451239472898416646),(1264,59380540940356),(1265,8389304373),(1266,8523702366),(1267,21103644601263457654040081686669410348),(1268,382843355815747604),(1269,1157494381789184064),(1271,56631627014151),(1272,572024229395554336),(1273,74356059173768746019111074),(1274,572025876515348512),(1276,5704515606),(1277,127008023158934),(1280,963886881375723584),(1281,972895727079120967),(1284,55531042119757),(1285,69826370846779),(1286,73752740119740881854677140),(1290,571992890025566240),(1291,56629546967087),(1292,7969952820926124441736),(1294,459414994439020564),(1295,122408425186410819356295234),(1296,119688342092277903713206338),(1299,563003286044188704),(1301,2039932),(1302,2150185511495946056326714382131204),(1303,819708464737198134),(1309,563012080190726176),(1312,7969930297429825085575),(1313,572025879736934462),(1314,999917878961954951),(1315,1040435979809603750),(1316,8389304402),(1317,1013428127953551414),(1319,12027772588649064611918),(1320,1148522920622260288),(1322,17614360195764928077450771906454241284),(1326,12885819456),(1327,55531511914501),(1330,53332622876737),(1331,860257356205662311),(1334,508967235126427693),(1337,9076770979996407218326),(1340,77380661294713593589498018),(1343,9445818456959444770976),(1344,47834259308599),(1345,5839020087),(1346,16644874360),(1348,4362256404),(1349,9003002018649834406021),(1353,3557031958),(1354,6509994006),(1356,9445818456959444811991),(1358,15089945617330784911409),(1359,7248584771),(1361,67),(1363,69825498636355),(1364,68723839320096),(1366,571992890830938160),(1368,30830043577577798159613956),(1370,8389042226),(1371,136348636741648),(1376,4686035998007800373303),(1377,62128917299217),(1379,4362584124),(1380,15101255815),(1384,1144014372185055295),(1386,563017031214440493),(1387,571992890495352854),(1388,571992890495377430),(1389,572004985794388021),(1390,562985691106394148),(1391,9076798003793396162710),(1396,1819512527936528430),(1397,74355948493288903081893908),(1398,132504036884544),(1400,423386197419933718),(1403,10847149439983603335174),(1409,47830903455763),(1412,125908511531156),(1413,1004372544080191591),(1414,572025879535558743),(1417,876636),(1420,572010484829118496),(1421,8302025743848468381841),(1422,123314344747336099095494722),(1423,968379483134885942),(1424,454892702778163205),(1426,12886278177),(1427,47832446959624),(1428,9445818456959444811989),(1429,6308945939),(1431,311992929976338370547801489474),(1433,508962289807368260),(1435,869299194304921649),(1438,563012082741321764),(1439,62128917282833),(1440,62127776063527),(1443,32989308690452),(1444,69826371084375),(1445,572017629976780822),(1446,69822218338743175975985174),(1447,2576128491667288936085707345477676),(1448,53332622811168),(1449,262463238002880242658658484246),(1450,292763115857379348),(1454,69825095983126),(1455,68725987065921),(1456,495452587550883862),(1457,572013781216305199),(1458,999917878961954963),(1460,572024230469533775),(1463,8117540287063663362181),(1464,47832917008437),(1465,756683909819277361),(1468,563003285440184340),(1469,572025878663061566),(1472,46732801130504),(1473,53332152868884),(1477,572010484829044791),(1480,572024229798355023),(1483,8302025743299115614368),(1485,68725584339012),(1489,46733808074805),(1490,69826370871355),(1493,122106193731488467680346156),(1494,981897982155554918),(1497,6174728277),(1498,1148544910854865062),(1499,68726725271643),(1500,66800826311576018872311944),(1503,1842020080779714564),(1505,68726724976693),(1508,2150158270771006118243477641109550),(1509,563012080190865453),(1510,508963389520404559),(1511,53332421566496),(1512,15369306224),(1513,563009333223759925),(1514,12214632502),(1518,572019281995980887),(1519,56631627382820),(1520,14905478176593689370656),(1522,122105677222655503324528672),(1527,1842008535035191302),(1531,572024229798092847),(1532,123706333732928),(1533,32038969482772916761436166),(1534,56629077106735),(1535,4685981960860659458085),(1536,56631157776391),(1537,279806487847978711745428635654),(1539,131949919002691),(1543,69825297080375),(1544,9076811516241478590662),(1546,1103503968993730758),(1547,8302021240249244057760),(1548,1108009217821393103),(1552,572019281593229374),(1553,414377896304517125),(1559,864795043847954579),(1561,32039928803546090067722260),(1562,463926293533294599),(1568,562985691710398512),(1570,572017630178107414),(1576,50583239294995),(1581,9076766447803705073727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3463c589e3061d 0x7040a7822909bd 0x9943d0852105f6 0x238c1c788b907c6) (w 0x7063b187a508ba 0x178c12783811055 0x7043d442298b82 0xb840f88287014a)) (q (w 0x4ac18786d301a2 0x892068c6f90f16 0x13aa058c0b10e76 0x26f45e441c18afa) (w 0x2da42b48bb704aa 0xd7442388550cfe 0x28ac3f841f18b82 0xb862818a84850f))) (q (q (w 0x106c3ac827d0521 0xa1c17087c90fd6 0x2fe2148c41b1026 0x142c38286af0dd6) (w 0x123c20d83ab098a 0x17dc06981f305ce 0x7ce143829113ae 0x156a148c3ab0949)) (q (w 0x9dc3e241cd839a 0xa2e13b828a85c3 0x29fc148893906ad 0xa3219dc48b098a) (w 0x9ac0fd434588e6 0xf34208898c83f7 0xd8e5a889e686ab 0x19421b5c0971605)))) (q (q (q (w 0x148c0f843838916 0x2dbc4998290870f 0x157c173438d882a 0xcc43a84393975a) (w 0x12fc3ec86030222 0x10541dc83831652 0xb2c49c87370906 0x5141b083028663)) (q (w 0x148c56e85f917a6 0x1f642ff8356872b 0x19941ca875100fe 0x77c5e181b50c9a) (w 0x1f4c29183f30482 0x2ec10287d70662 0x7844998adf05ae 0x1f3c1e683d9082a))) (q (q (w 0x120c36d83850f82 0xcc616589390e6e 0x163c1f68ac90115 0x120c36d83310b0a) (w 0x22e1e684151272 0xfb40448ac90d55 0x306418f8b6f0b0a 0x10542f883ab064e)) (q (w 0x4ac5cb4327879a 0x244a198cad90ea2 0xcc405d8357891a 0x60c1d982cb0e6e) (w 0x21442c28415060e 0x9f43a84331879a 0xe0c1c585ff0e8e 0x2542c283310fb2))))) (q (q (q (q (w 0x34c42887d70306 0x1cdc1e68415060e 0x22c1c943318596 0xc9e198808b864e) (w 0x2241998049081d 0x13e44fd8323071a 0x34c4288585064e 0x105404583b3060e)) (q (w 0x2904539408b879a 0x6a40b54325864a 0x6341b885390302 0xe14044840f0066) (w 0x34c04584e10596 0x21442c283250272 0x10541d98307079a 0xf34428858506ae))) (q (q (w 0xcc2b883708117 0x123444c8913061a 0x21442c2808b0306 0x10541d98307079a) (w 0x24c007403381a6 0x244c18680ff1516 0xcc1e684151832 0x5c01b80188117)) (q (w 0xc3410f85f1080a 0x10542c2858f1516 0x13a01bc033079a 0xdc608804f8116) (w 0x22e564846b082a 0x1a8c17786cd02ed 0x1aa408983831096 0xa9c18e801b081e)))) (q (q (q (w 0x105456481350116 0x2b7a045c2cb079a 0x17c400c8483006e 0x1054008831d0112) (w 0x93c0bb40118066 0x1a8c42582ef052e 0xdc545840f0d52 0xf3420a85850b62)) (q (w 0x1234564808b0596 0x316c55440378022 0x212c089856d05de 0x103c00d81770706) (w 0x2b2420a82a705ae 0x304448983cd026a 0xdc608804f091a 0x4620a8011091a))) (q (q (w 0xb2c354881d0d41 0x7840d683eb0616 0xf3400883ed0b0a 0x10f200dc4150066) (w 0x642418adf011e 0x16142c38c190036 0x1054019801107da 0x1a0c3e94011879a)) (q (w 0x6e3eb87d90f82 0x118c230823d0031 0x13401740338022 0x1d5a017c3e70666) (w 0xc2c1a740378016 0x122460a802f07de 0x23417382910dca 0x118c23083cd082a)))))) (q (q (q (q (q (w 0xd32026c0330022 0x30541e6802f1032 0x12245648107063e 0x105400880330772) (w 0x14243b4402f809a 0x46008804d005e 0xbe16383d7158d 0x2512019c1991369)) (q (w 0x1e1412889b90056 0xa5c017404d8a46 0x18445a88676805f 0x1eb2027c0a701b6) (w 0x2263cd87bd1496 0x22e39780110e61 0xd7c29a893d0c61 0x2d242b4856b13b2))) (q (q (w 0x22604487830e12 0x1ef404484c30e11 0x2392044c7410eb6 0x123406b85b90d72) (w 0xc3c3de875b0e82 0x6d40de808907b2 0x5d414c829d0362 0x23e39082508113)) (q (w 0x24e37c85090f51 0xf6422780d10f3d 0x6e40de88b081b7 0x41e28286f881ff) (w 0x21245ef80990459 0x81426488eb09b2 0x12bc23882168273 0x5ae37c86fb055a)))) (q (q (q (w 0x119a0c0c57b0ba9 0x140c383418d86ce 0xf441e782a88333 0x6d6042859c8353) (w 0x2c2415380b3081d 0xc5441141bd8a02 0x21320f0c4710a82 0x14fc426421788e6)) (q (w 0x5ac384421f88e6 0x1bec378811d0de6 0x5ae250870908ae 0x17bc2f685971041) (w 0x124c12f85b30bf6 0x176c01c816b0df6 0x56437e416b8586 0x26dc2e2843f12a6))) (q (q (w 0x2dcc09482cf02fe 0x45416a81dd03ae 0x9f411a86c50e02 0x1c142ed80390de2) (w 0xb2c0b587090926 0x43608682ce82b3 0xde20acc1590ddd 0x170c130416b8c06)) (q (w 0x1bc4156891b0bae 0x8b638486f30e02 0x8b444d85730e09 0x131421f806d055a) (w 0xec409484911636 0x154a116c70906e6 0x112c490423d8bf6 0x8f4385889b08be))))) (q (q (q (q (w 0xb3c38281db051e 0xab42198119038e 0xdcc37987010de2 0x8b4357870900da) (w 0xfc407480f88233 0xb5431981db13ea 0x4a4357836b021a 0x1bcc3808425182e)) (q (w 0x1be4156855f0e12 0x3a60b586f10022 0x16041df82210305 0x43422586750a36) (w 0xc1c04a85c10bae 0x3a4057835901a6 0x1da438486f30e02 0x4437c82ad0232))) (q (q (w 0x2be1dc816b0de2 0x2be057816b1649 0x1c2c074c4930ca1 0x2be08c8769015e) (w 0x1bf41f685f90359 0xfac44381a905f6 0x1b4378876901a6 0x444404815881a7)) (q (w 0x2bc38280d3012a 0x4437c87090232 0x34c24984be81a7 0x1bfa069c1190ed2) (w 0x12f408d846b0212 0x34c38586070cfe 0x1c1415687690b76 0x1c240368119015e)))) (q (q (q (w 0x1c2403686f10692 0xff4062829e815f 0x1a6c2a683c70cb6 0x2be20d80ae81a7) (w 0x2d7a048c46f0121 0x170c25a81c906ee 0x46622b80f98bae 0x1b43788123055a)) (q (w 0x1c2405786fb0de6 0x1dc00886fa80db 0x175203bc06d0e0e 0x2f7423c82990cc2) (w 0x1bcc4958ba50bc6 0x1dc37c80650de2 0x13f437f853f0b82 0x237a03bc06d0e0e))) (q (q (w 0xab403b870500da 0x1de036870700ca 0x1c1c03286eb0de1 0x4a40c286af00da) (w 0xd1a057c06d0e0e 0x1c2c2fb80af0102 0x1b4383841d00ee 0x1de03687071456)) (q (w 0x1bec036806f0e0d 0x99c5a3406d80ee 0x1de1c48bd080df 0x1b437b82ad11c5) (w 0x2be01c80818e12 0x15c0cc407780ee 0x5660ca88a68237 0x7f203bc0770fa1))))))) (q (q (q (q (q (q (w 0x5ae29f809d1682 0x1bda05bc0b7059d 0x31a0c2c06d08ba 0x1bc4377857d1176) (w 0x1bdc14c829d085a 0x2cdc2b5419580da 0x1bc45fc89190732 0x7e20d4c6fb051e)) (q (w 0x11ac0d48ad10b72 0x287c37d8415051e 0x290c12a81950c9a 0x1bcc380853f06ba) (w 0x175c0d082650bb6 0x11ea0cac8b90b82 0xcdc1af86870eee 0x1c043db8645066a))) (q (q (w 0x40c37889b707ea 0x2fdc03686f70e0a 0x65438281030de2 0x6142eb88b90342) (w 0x1bfc03b84cf0b82 0x19ac527407789ea 0x282c2f186450aee 0x26f40d781fc830b)) (q (w 0x68611d89f8832b 0x1a9405780770e11 0x22c203bc19900da 0x30ca057c29d02ae) (w 0x30ca0abc3e306b6 0x2942808705133a 0x10fc38088ef06ee 0x47403680770dee)))) (q (q (q (w 0x1dc21f811d096a 0x31c01286ee8333 0x66437886f30e02 0x293a0d4c06d0dee) (w 0x18d429f8b910cd2 0x15f427a81490dfe 0x227c0cd802b0af2 0x2ac09083df07c6)) (q (w 0x1dc21f84cf0352 0x1bdc01c80710e0a 0x66437886f900da 0x15e4585899e8243) (w 0x15c09041a98a7e 0x66437880650e0e 0x1bda032c06d0dee 0x20ba08dc06d0236))) (q (q (w 0x48603686f70556 0x20ac38485290ce5 0x14fc49584e906f6 0x1c0403880390e0a) (w 0xf0c2be85790de6 0x46c27a86ff07be 0x1bdc03b843f00ca 0x484384406580da)) (q (w 0x29403286f100e3 0x1b437b8077087e 0x1de493825a80cb 0x1c22040c1030101) (w 0x1c403686f708ba 0x101405d825680db 0xe41c7870880e3 0x204382806d0de2))))) (q (q (q (q (w 0x1c0437980650dfa 0x2d3a032c1e70073 0x4241ae8ba50532 0x170456a853f1486) (w 0x152423c837e80db 0x7f4405408192a2 0x3c401c41038a7e 0x46e0b3803881e3)) (q (w 0x236a090c4fb0071 0x3043054167889e 0x25c45d54199817a 0x28bc39741c7853a) (w 0x76e22b820c8393 0x79e39780570e61 0x16a0fcc50b0071 0xe20fec0cb0006))) (q (q (w 0x142401c420d89ee 0x7ec4de8a14845b 0x24433a8343021a 0x2462e081250742) (w 0xe2086c14d0071 0x53c01c40fb81f6 0x5360b98038824b 0xe20a7c1630071)) (q (w 0x5e401c41638a0a 0xb1c284803682e7 0x13fc01c41798072 0x8f6141850e83f7) (w 0x187a12ac509081d 0x38407380bd0182 0x97e1c083d284af 0x9862bd88ed0f2a)))) (q (q (q (w 0x1bd2044c08905e1 0xf4167815f0362 0x9d407380e105aa 0x2a243ad415f8146) (w 0x7b4434803884cf 0x5960b28038853f 0xe206fc0df0071 0xee4148425584aa)) (q (w 0x5e00b82548523 0x253210cc5170431 0x105419d42a98836 0xab60f689f28557) (w 0x191a165c5110f6d 0x6cc0ca42d785d6 0x6ce2a3832a832b 0x17a175c5c109c5))) (q (q (w 0xc54040405f85b6 0xb6e2648c348103 0xe20f7c1ef0071 0x7dc01c41f583ea) (w 0x7a60f4803883ef 0xe2031c0630071 0x58401c405d80ba 0xe6030803882c3)) (q (w 0xa8a030c0a5026d 0x46c12341378a22 0xbbe085851c8547 0x90c10581b904c1) (w 0x109c30441b9847e 0x75211fc4b506ee 0x98616d841f0c22 0xf94607837d01a5)))))) (q (q (q (q (q (w 0x2dec26e8b0d1716 0x34e2e084731582 0xa5c3ca865d0371 0x8c11141b98b82) (w 0x2e02053c0a701c6 0x62201fc9ef007e 0x21cc0af4189835a 0x4540afc0a304ea)) (q (w 0xc2e3c187e305f7 0x7e3ef80a5003d 0xc361d38c510c2d 0x18b218ec1fb0fa9) (w 0x114c23a84a3013a 0x46c4ae409d8b82 0x1dfc22e801e864b 0xb7425d82de803f))) (q (q (w 0x2a0427288fc864f 0x2552195c57d018a 0x91c126828f0b32 0x16dc08d8b4d0176) (w 0x10402280e28663 0x1ec40e587b88083 0x72e11687b8808b 0x1cca19ac2830f79)) (q (w 0x28c19a8747139a 0xbe606082f8866b 0x5ba0d4c1a90b05 0x64219bc8751406) (w 0xaf410a824702c2 0xa442441918ec2 0x191436f40298056 0x77e29181df1786)))) (q (q (q (w 0xff210ac26f168d 0x2152123c3ff06f6 0x3002137c2990a96 0x4c00b42bd88e6) (w 0x2ec575400d801a 0x952009ca950146 0x3e00780150032 0x25ac15a861d0795)) (q (w 0x5e0968262802b 0x16bc19285971275 0x12e025814c8033 0x4b61b68491001d) (w 0x131426084610521 0x121400742638836 0xa461548263091e 0x17bc19185970399))) (q (q (w 0x122c15984f1126e 0x4b426241cd8b62 0x2a741a143238cb2 0xad61bd82b4864b) (w 0x3e219dc2530e81 0x3e63af845707ae 0x80218bc31709d1 0x343b8420192fe)) (q (w 0xe0415a8148868f 0x2cfc5618635163a 0x2f412b81990c36 0x39c07081c3007a) (w 0x23540cd80ab1546 0x6fc07041999002 0x1fe418541bf9546 0xad44f1875a856b))))) (q (q (q (q (w 0x1e4c091815e856b 0xad43c687490ebe 0xd2c18b86608693 0x1bd4225845f0afe) (w 0xbdc55a82150d92 0xb540d881dd0146 0x95400e8115059e 0x1d7c3c98a4516ca)) (q (w 0x207c397401d882a 0x1e5c245879b003a 0xad43a487910692 0x8b415a874904ea) (w 0x15c0b187a0803b 0x774145830e83bb 0x7411680570f52 0x3e200ec01d1402))) (q (q (w 0x57a07cc749023a 0x5fa0afc75f0f26 0x77610a822117fa 0x743a4811502bd) (w 0x2f520afc33b003b 0x55c04d80a904c2 0x48c4d38a2706ee 0x63c55187330392)) (q (w 0x9f411f40a980ae 0x4544df844f095e 0x57c12980a88393 0x7243eb40a9803a) (w 0x1caa054c0a90f66 0x2a600e80a904a6 0x29920afcaa30049 0x293c33686890902)))) (q (q (q (w 0xcf41a085130a2a 0x2a8c2ed802500ae 0x920e4c7bd0152 0x7243d9823f8f9e) (w 0x2e6a0e4c0a91546 0xddc331862d01e6 0x12bc51d84b503aa 0x2c4c551821b133a)) (q (w 0x3ce091844f136e 0x268c015863f1459 0x86c0ea42758992 0x9ec0a381230c72) (w 0x148c2ec88b30056 0x3ce22780f3135a 0x26c44ed82750581 0x1ecc0b187b10a46))) (q (q (w 0x740e480f30f6a 0x8b43f640f38152 0x7563f1815e8393 0x1f4a13ac22d0721) (w 0x1cc04d8261045a 0x2c4c13a812314be 0x72c55181d5089e 0x2cca039c0a901e6)) (q (w 0x943a6409b85fa 0x2a8c03980f38ea6 0x2540b340738152 0x1e84187802d0a46) (w 0x7402b879f020e 0x15c039809300e6 0x94c052820080e7 0xefc36140a98676)))))))) (q (q (q (q (q (q (q (w 0x30405e88150c2e 0x99c0738be50176 0x2a8c08a80a50436 0x2a448184150fc6) (w 0x5b200ec01d00e6 0x1d3c054ca4908ba 0x7600e875b02c6 0x2f63ab89030fd9)) (q (w 0xefc05288cf080d 0x2a64155811110c2 0x105400e80bd0bf6 0x7603985b10916) (w 0x745008903061d 0x1f8c0128740803b 0x1e6a039caa30f7a 0x2f600e878d01f2))) (q (q (w 0xd4c0e7849908d1 0x4a409a807d00f6 0xeec20a848b0b62 0x74c35a828f00c6) (w 0x45448d8433059e 0x1e5c05e879b07ae 0x1ee116801d0e92 0xb5a03ec11d179d)) (q (w 0x2f342e180bd88be 0x22ac4a985d90056 0x148c26487931346 0x6940a640f98f1e) (w 0xa545a94107848a 0x3140648c0302ea 0x58c07c4135822a 0x1e443cb879b07ae)))) (q (q (q (w 0x8b400e807b0f16 0x1d0445f8166803b 0x1dd203dc7330156 0x6640e18257074a) (w 0x7400581170156 0x59e551823f1546 0x59c0bac9e30f79 0x1e7a03dc16300f6)) (q (w 0x233c40a416780ae 0x444052832f0b2a 0x16c424584150556 0x1ec2ff805701a2) (w 0x1843e5407b803a 0x63c0b1817513c6 0x5d603d823507ea 0x17fc278831f0399))) (q (q (w 0x1ee03d801d02ea 0x17642bc821d07bd 0x36c4808523135a 0x58c3d0830f00ae) (w 0x2c03d816700ae 0x15c0684175803a 0x7403d81750333 0x15e404a8b7880f7)) (q (w 0x22fc39a85d3005a 0x26cc012402d889e 0x2c03981db005a 0xb6551801d00f6) (w 0x18fc22e85dd0099 0x1ccc3de87b10992 0x58c01687b50f66 0x31c00e807b0016))))) (q (q (q (q (w 0x741a3801d00f6 0x16cc0b980f0805b 0x59c01281e680e7 0x15c3d287630332) (w 0x1762078c01d005a 0x26b452f808f0336 0x150404180db0a46 0x9240aa893d0a86)) (q (w 0x3c42d982b303da 0x1e8c3d084c90136 0x58c02b87630f4a 0x1ec016819902ce) (w 0x4ba016c01d0016 0x1d1c42482150502 0x23e291823c80f7 0x77c5e1898714a9))) (q (q (w 0x5143cd82050a46 0x18fc49881390282 0x1e4c16385db040a 0x58c3c784c90ebe) (w 0xb43c8801d0016 0x1e3405c879a8137 0x73406840db805a 0x51416b8373179a)) (q (w 0x278459e845f0896 0x148c04d872f05ee 0x1e3c06d85ff0f36 0xb43c8879302c6) (w 0x1e6a04dc01d0016 0x4943c789db0a46 0xb43c8800b027a 0x132068c01d0136)))) (q (q (q (w 0x5543c7893d0a86 0x7d4031814d02c6 0x76c59f85dd0d6a 0x1e343c980d10f36) (w 0x2c01687910136 0x3dc1844063803a 0x2540b1878f01f2 0x44c1a3878b1012)) (q (w 0x17fc00b879b0d6a 0x1e44046872f00c6 0xb400e809b0016 0x18e08b8454802f) (w 0x276c333802b05ae 0x15043cd85231346 0x25740aa8793127a 0x3463c784c903da))) (q (q (w 0x230453c848f0389 0x1e342ff82df03de 0x1cc4ae816101a2 0x16cc15981ed02e6) (w 0xb43c8809b002e 0x8b400e808d0016 0x46c5da401783f6 0x1ac0f481d0803b)) (q (w 0xb62ab814f058a 0xcca035c2c30e81 0x634427840f00ba 0xf3415381830422) (w 0xb9c1838411011a 0x23613e811880e7 0x272c05d8a950669 0x26e00b80110b62)))))) (q (q (q (q (q (w 0x213c2e684cd0369 0x6b41538073037a 0xd5402984030136 0xf342d880110822) (w 0x232029c00d002e 0x1540a64073823a 0x37416e405583a6 0xae40fa8127005a)) (q (w 0xb8c029402d801a 0x14e24f822d002e 0x145c2898795031d 0xa7407f85e6811b) (w 0x34622b87f08137 0x1e6206dc1d90ad5 0x18fc27940f188ba 0x2a1404787c881f3))) (q (q (w 0x1fac3dd808f8fe2 0x23c3f540ff845a 0x16e424688b6811f 0x37600680dc8233) (w 0xab2092c00d04fd 0x3402f4139801a 0x506006823080bf 0x41a0a7c00d109d)) (q (w 0x340b94107801a 0x36006819082cf 0x443cc89e30fe1 0x6ec52a40ff81fe) (w 0x3fa0b9c205130e 0xd8426b40ff83f2 0x60e18a888a82eb 0x3644a381af034d)))) (q (q (q (w 0x1f7c3bf85230b82 0x1fcc29184c902ea 0x58c3e4818317ba 0xc743f980ff0f56) (w 0x211a06cc7eb0fe2 0x14720bac54508f2 0x60e23b824f10f6 0xa920c6c02b05ad)) (q (w 0x1fcc06c87f10d06 0x20a414840d98fd6 0x16a0c8c7bb0bfe 0x3440c8405b9642) (w 0x1fc407880d90eb2 0x17fc095829081a3 0x1d6404787bb01e3 0x34445d419181b2))) (q (q (w 0x1eac0c887990782 0x2ee438940d181fe 0x2adc1dd8129097e 0x7cc20d82e10d7a) (w 0x34406c87eb0926 0x23e3f8808f0f76 0x1e6412d87f901a1 0x23e07f87ab011e)) (q (w 0x23a068c17114a9 0x106c191408f845a 0x185a06cc6030772 0x8b43f5405980b2) (w 0x4a62ff829081ff 0x5f2047c1f9011d 0x30c05f8bbf0c22 0x17412a40c388aa))))) (q (q (q (q (w 0x114c1d440398072 0x85c1888af080bb 0x67c5ff417188e6 0x884013809914aa) (w 0x9e5518205114e 0x178204cc19714d9 0x2e8a0bec54508ea 0x20aa0c8c0a313d2)) (q (w 0x147442389bd08fe 0x14a422582290366 0x28c03f82f7042a 0x544112407f8b82) (w 0x4bc11241518d82 0x2724275412f8ffe 0x2640a8419789d2 0x15840cb41518a7e))) (q (q (w 0x15fc0ee8c4103ae 0x42c50b851c8333 0x1d420cfc2151486 0x1dcc3a741a58ee6) (w 0x15ec4a981a5041a 0x8820d2c2830442 0x2240cb41818302 0x22629f857b0afe)) (q (w 0x6be3ec80530f45 0x6d639880530e85 0x6f63fa80530f59 0x147442a825f049d) (w 0x291a085c10b042a 0x13743d9811b02a6 0x2c343da41538562 0x2a9c3b341c38a26)))) (q (q (q (w 0x1d74029874a838b 0x1e7c02987be839b 0x1e9402987e6839f 0xa04075818083a3) (w 0x7562e3847a81d7 0x66e3a3819b1091 0x56613981591559 0x8820ebc0cb014d)) (q (w 0x11120ecc20704da 0x764327864d143e 0x776051811700c6 0x2a4c0efc03d01cd) (w 0x77c07041e78146 0x2c8417a8a2083bf 0x81404d829d015e 0x2be1d280da8137))) (q (q (w 0xd0c2bd862700b5 0x7f202dcc2105e2 0x15ac44286270c5e 0x39c0f3805b0362) (w 0x2bc08b8a9509a2 0x16e2a389590136 0x1e8204dc1fb035d 0x75a057c7cd00a6)) (q (w 0xc43d940db8006 0x8b401b41b18ea2 0x1ea402987ee83af 0x7a6008879683cf) (w 0x7720f9c1fb0edd 0x14fc4e080270132 0x14ca013c205036e 0x5ac0ca805b1246))))))) (q (q (q (q (q (q (w 0x1154268815103ba 0x295202dc0a3022e 0x64407a8029013e 0x19244008205037e) (w 0x66c0db80ab03b2 0x25aa014c0ab040a 0xfe0558041007e 0x6142f38577030d)) (q (w 0x26614b808d0f2a 0x65c57b85490635 0x32c053857f013f 0x19bc30c80030002) (w 0x1bc322863d0c9a 0x4ec2764003811a 0x185c021c0410086 0xc41e857f0412))) (q (q (w 0x23432686150c6a 0x187c071400380de 0x82409f8043000e 0x47c11082250afe) (w 0xe0018b5504e6 0x18f4326866f013d 0x19b434440078c8a 0x13a41bd8a4f08f6)) (q (w 0x178c2f385770b8e 0xada021c54b0532 0x19f41f083c308f6 0x264326802b0a92) (w 0xa5c0ac88d502e6 0x6ec0558043011a 0x1bc48f80068133 0x2fc02c409f8992)))) (q (q (q (w 0x16607080e703be 0x10c001803f013d 0x1d7a001c0ab0132 0x1e7201fc7630022) (w 0x10e02987bf0022 0x1f8c3c1805b0391 0x272202dc2c907ea 0x13c2e4842d02a2)) (q (w 0x24ac43a82d911ae 0x87c0f08bdd004e 0x1f8c3c18037068a 0x8b42398b2b057a) (w 0xbec164805b0f5a 0x187a013c7e30f06 0x3bc0898023010e 0x1d1c4048b270192))) (q (q (w 0x215a027c0a31092 0x15ac35f83a30226 0x99416e81d303ea 0x54423c80890442) (w 0xac429f8bdd119a 0x1e0c02787410012 0x28c0ec87bd0fc6 0x443d68827011e)) (q (w 0x4b2027c75b0f7a 0x16e20d82630552 0x1f8c3c182fb009d 0x13e01382c90f36) (w 0x1e0c01481190e81 0xf6418784150fc6 0x1e0c001875b0f7a 0x9c027825b0fc6))))) (q (q (q (q (w 0x30c4f540038592 0x7bc11182df0046 0x92c00682650406 0x39c3a085b30026) (w 0x45c5c1806b0176 0x1f8c3c180a3152a 0x1d6c04781bd0fea 0xa42006c30b0006)) (q (w 0x5c3ad85ff104e 0x3417d87bd011e 0xc3fa87e30f06 0x6cc04e88b88007) (w 0x3642a824f10fe 0xbba009c0b90005 0x5c3ce4027842a 0x13e09980e08053))) (q (q (w 0x1ae23883690965 0x16a03fc81d00fd 0x3c43d740878256 0x22602180290f3e) (w 0x26c07581f300fd 0x1fe0098003011e 0xdc09081b10f45 0x1eca03fc01300fe)) (q (w 0x28c03f409983f6 0x13bc28c831a80ff 0x4053866f0476 0x8140db807b038e) (w 0x18bc06d81488003 0x19ac33882230c6e 0x104216831b0afe 0x40cf80270a32)))) (q (q (q (w 0x7c42918a4301d6 0x222000c8890a7e 0x23c00081cd13c6 0xc00980a303ae) (w 0xa8c3e0400180fe 0x38c05d819d02c6 0xa3c31c81490046 0x8e2e081370cee)) (q (w 0x8c3b7820d1349 0x26ac2c0845f0a36 0x2ad436c889b0cfe 0x85450e81830506) (w 0x643e6402381d6 0x148c0b1819d0f82 0x2640d282830302 0x1cca00cca1d0046))) (q (q (w 0x98a011c74d02a6 0x24301872f0846 0x11ac011805715da 0x23c50e810b10f6) (w 0x362011c019006e 0x2bb4004c0090846 0x8c04c80570052 0x23c50e8019006e)) (q (w 0x400980030146 0xa6c05380d08033 0x3141958b6312e2 0x17041028a8316e2) (w 0x15fc053845a8047 0x193c0cf842d07f2 0xd0c098863917de 0xd7445085230cee)))))) (q (q (q (q (q (w 0x42448a8c0703e2 0x157c5218bdd0a7e 0x75c01180810b82 0x91c59783fc8047) (w 0x1604225845f0576 0x9e55a82f70406 0x1063b387bf0e66 0x26943e68027117d)) (q (w 0xa0c0c0852302c6 0x9e011881d0abe 0x10400480e90eb9 0xa0c014890b087e) (w 0x9c01b808f00ee 0x640518023103a 0x600980030002 0x2464004c3990ee9))) (q (q (w 0x1e4c05588db087e 0x14443d280110062 0x12fa00cc7530256 0x279421f846b0012) (w 0x16c3f386031366 0x15c3c9841b0252 0x1d4c3da812b0032 0x4c001808f0002)) (q (w 0xb1c05181a48003 0x864603806c8013 0x88200cc55f058e 0x1b2403780eb0332) (w 0x8e163821904ee 0x207c00480190146 0x1dbc090877a8013 0x24163821905f6)))) (q (q (q (w 0x1bd200cc0030002 0x9e19f84771802 0x18b42c6800515ed 0x8240a2863d004e) (w 0x89432282cb0afe 0x86403780eb0442 0x20456d826f058e 0x9dc44d867f06ca)) (q (w 0x52002c0090146 0xbec3b982ed0672 0x864051806f01d6 0x1d9c17d4015858e) (w 0x640028014804f 0x1600180010012 0x89426a82eb025d 0x3ac0c786c90fc2))) (q (q (w 0x2613b88010162 0x9dc3a3818f05f5 0x28c0028009007e 0x9a004c0030002) (w 0x400980090f6a 0x6bc3a380228013 0x9dc11687a903f6 0x4405180030002)) (q (w 0x240478013039e 0x278c3ce4001800a 0xc0478001002e 0x7ec3d140018012) (w 0x16116873c8007 0x2643a83f902dd 0x4e3f187830269 0xa5c62280bb066d))))) (q (q (q (q (w 0x2cc0a540158a7e 0x5c40694019810a 0x1ca011c0c51546 0x231411940279546) (w 0x2840728b13012e 0x45c22b80631706 0x1ea2018c0c51546 0x14fc0c5403f83d2)) (q (w 0x400c40419546 0x12840e180228033 0x16e22f88b88047 0x154073406d8a52) (w 0x9202ac1151236 0x414117406f811a 0x5c250879b0c0a 0x3f203dc0010f2e))) (q (q (w 0x40a5407f8002 0x22600081a28103 0x2d2047c0010165 0x404240998002) (w 0x2760008146810b 0x7b204fc0010359 0x40ff40a18002 0x29e000820e8147)) (q (w 0x84a055c00101b9 0x411340b18002 0x2d600081aa8167 0x8aa05cc00105d1) (w 0x412940bf8002 0x32e000825c8187 0xc12068c001054d 0x418440d38002)))) (q (q (q (w 0x36e000832881b3 0x4e2028c00100a1 0x419640dd8002 0x20e000808281d3) (w 0x17a075c0010201 0x40bb405f8002 0x31e00080c681df 0x13207ac0010281)) (q (w 0x4086404d8002 0x3ee00080fa81fb 0xa7a080c0010311 0x40b341058002) (w 0x6000802c8213 0xb642a85130451 0x2922085c32107c1 0x543eb410d8382))) (q (q (w 0x8e417f4119882a 0x11ec34386910c1e 0x171c274837b1056 0x21d406085770af2) (w 0x14fc5a585e3130e 0x2d8417c84ee823f 0x1e62090c53f051a 0x5c3d740298052)) (q (w 0xd1c3ac41298f56 0x2c6403e8362825b 0x216c12a412f88e6 0x9e2098c0d10822) (w 0x1cc3a04133811a 0x297409981379546 0xb3c13e87bc8267 0x1d3409cc115052e))))))))) (q (q (q (q (q (q (q (w 0x952099c1330e66 0x29c09dc08f0132 0x35c2dc809f020a 0x1d7c039879a820b) (w 0x3f4040413f820a 0x4ca0a0c09f0132 0x1cc3d6413f827e 0x1e7a039c13f0ec6)) (q (w 0x4cc039878d020a 0x1d24082874a80e7 0x32039c13300e6 0x362918bcb1362) (w 0x27ec16780151305 0x4dc09182970822 0x33c0688254802b 0x56039801501aa))) (q (q (w 0x543c982790e5d 0x1cc43d28278802b 0x4e43994015802a 0xe3c3ad4015802a) (w 0x540b187530e9e 0x41400ac0731546 0x46c0818790819f 0x92c126828f02aa)) (q (w 0x1cc2dc80cf01ae 0x172067c0150142 0x2b544fa817d0532 0x1eb42e0800d0d06) (w 0x1d8c3d0879f022a 0x8d40c780cf0e96 0x360b18073002a 0xb4c23a8a0902f5)))) (q (q (q (w 0x19e41348a65096a 0xa5c43f8451023a 0x234551822d0f8e 0x72c0028163001a) (w 0x1bc0308734800b 0x560b1808d1546 0x185c1a883010215 0x1ec40528be104d2)) (q (w 0x3040b18297059e 0xa5c10d89d1016e 0xa5c4c38aa3022a 0x1ccc14b811f0e66) (w 0x340468005002a 0x3cc39540059546 0x160068aa3000a 0x12bc25a847502ad))) (q (q (w 0x99404481db012a 0xa3c09282cf01f6 0x2841ec80d70496 0x3411a818f0b72) (w 0x1a00ac005022a 0x107c05b84c904d2 0x46c14787b3059e 0x2ec01e80e90496)) (q (w 0x28405280e101ce 0x45411a818f0b72 0x1400a81630f62 0x9c40864007801a) (w 0x12d43ad8a0911c6 0x23dc09287510326 0x2c7c074824b02aa 0x45c22888ef08de))))) (q (q (q (q (w 0x1c3a787450e9a 0x16e40508235001a 0x1e7a002c163000a 0x143d087a500c2) (w 0x532002c163001a 0x222003c1ef01f6 0xe6450c400d81fa 0x127424b84b3001e)) (q (w 0xe40a7813108d6 0x258a007c41101a2 0x3c042808f01da 0x561e68411022e) (w 0x3612a80990019 0x563cd80bf0029 0x226c13280db001d 0x1ea01cc457022e))) (q (q (w 0x1400a8039045a 0x3606d800c802b 0x1ed43de838f0395 0x5401cc7b10ece) (w 0x1f0c012401582c6 0x68201ec1631546 0x268449e85e3094e 0x145c28987cf13ca)) (q (w 0x8b4005803d02be 0x2e00a800503f6 0x1d04116838f0e79 0x58c06387351546) (w 0x1760fd8736807b 0x14005818f0079 0x1924088804e8017 0xb4147829d05ba)))) (q (q (q (w 0x297c3dc83c303ee 0x29244dc8265050a 0x29448e845d071e 0x1d9c3d887bd13aa) (w 0x1400a800b0f6a 0xe3c075401582c6 0x1ed400a87330f7a 0x1400587b10ece)) (q (w 0xe3c049400582c6 0x1e843d287630f5a 0x2402002c163000a 0x17043e480ff08ae) (w 0x140b187bb0fe2 0x21743ad400583f2 0x1b9a005c0050046 0x1e44e1401582c2))) (q (q (w 0x2d44259807d025e 0x1f2c091806b083e 0x58c3c184730eb6 0xb619887d68047) (w 0x11cc3f187410046 0x270a005c0050016 0x22f425980910886 0xf940e281c313e2)) (q (w 0x170400284730246 0x1fc2005c00b14ba 0x5e400540238106 0x1d6c42e80048017) (w 0x13e0b187ca807b 0x2c23988cd0059 0x2e002803d0e82 0x2c016c10f0009)))))) (q (q (q (q (q (w 0x141fa80228017 0xe401681f90016 0x2e008800582c6 0x1e6a016c52d00b5) (w 0x2ac00640398022 0xdc48181c8807b 0xfe002822d007e 0x31414b87e50371)) (q (w 0x5a202dc275007e 0x28c33280e7027a 0x4541328ae917f6 0x264402c81e480c3) (w 0xcc322864d0ca6 0xfc16782d50526 0x132402b806104ea 0xfc08a841f05b6))) (q (q (w 0x8c3ad405984ea 0x30bc065406187ea 0x3409d82550166 0xcc2035c141013e) (w 0xb43e982eb169e 0x27d432e805904fa 0x1dec02d873d022a 0x1fb42e082750fb6)) (q (w 0x1fac02b8797013e 0x8b401b822d007e 0x7ec08c402d83f2 0x1cd401bc005005a) (w 0x1234038403f82c6 0x1054016888b0626 0xdc02e80050116 0x7ec00d4037807e)))) (q (q (q (w 0xb341ed826b08b2 0x215428985470a8a 0x142ed8011005e 0xa5c2e08aa30abe) (w 0xdc0b1802d0dae 0x63c1c787348037 0x6c0b18aa3005a 0x2e940cb401b806e)) (q (w 0x14fc264841f0a4e 0x1f2c164802f805a 0x58c11a818f022a 0x240c3c740378036) (w 0x26941c78163020a 0xdc11a818f005a 0x1eb400dc1630036 0xfe1ba80f8806f))) (q (q (w 0x148c16382e50cfd 0x6c3d0802d006e 0xdec0ea401b82c6 0x1425088750bc6) (w 0x1d201bc02d0a7e 0x194c0f18039015a 0xfc2b540398c8a 0x222c29f87ad0072)) (q (w 0xb429384c90c7e 0x8ec002801b009e 0x2704326867d006e 0x1f8c29384c90c7e) (w 0x14fc027893d1116 0xb245518741005a 0x3740588006806f 0x3a40f5875b0212))))) (q (q (q (q (w 0x1e2dc802d0abe 0x1f5c01cc9470059 0xdc00381550236 0x1e00d87ad009e) (w 0x14fc3a78753070d 0x38a01bc163005a 0x56c11d830d1846 0x1e3c090845d014a)) (q (w 0x14ac326866f0016 0x1cd40f889c1053a 0xb429f8a430f86 0x2e0b180071546) (w 0xc9c06982370351 0x9940e9813d0e72 0xe44b489db03e2 0x2c29184c91356))) (q (q (w 0x14fc521828f006e 0xb42e0801b000a 0x1f02005c0071546 0x58c005803783f6) (w 0xb43e7838e8073 0x2c01c8aa303f6 0x31c3a7400b800e 0x6e0b1800b0036)) (q (w 0x6c2918a9f071d 0x8d40c7802d000e 0x14fc001400b8016 0x148c3d2876303e2) (w 0x1c016800b0f42 0xa5c004400382c6 0xb429f8003188a 0x1e2dd800300c2)))) (q (q (q (w 0x13c3f18115005d 0x16ec0018061000e 0xc421802c800f 0x2ac44c281428013) (w 0x151c2bf820b06a2 0x311456b8243008e 0x1e0c06282a116ba 0x2431580070fc6)) (q (w 0xa5c001804f005a 0x262dd800300c2 0x99403f80fb0249 0x291c08a828f059e) (w 0x15c05f811b00c2 0x243a080a10b76 0x1e00180070fae 0x1b444d844b0649))) (q (q (w 0x27d40ba827d1236 0xc016876b0f86 0x260b18115000e 0x24291827d0cfd) (w 0xda004c007005a 0xc01687c30082 0x58c39a8163000e 0xb41c780068017)) (q (w 0x178c095815c8037 0x14289875312b6 0xbe00385c1005a 0x148c33f82650036) (w 0x24003802d0016 0x33400a400b9546 0x37c00682550156 0x1d3c3c781410562))))))) (q (q (q (q (q (q (w 0x284004800300ae 0xe3a005c1630016 0x2a7c33f8265005e 0x1c016800b0a46) (w 0x58c14480078012 0x2e36b802c8013 0xa1c39f82970dc1 0x260c563401b800e)) (q (w 0x1c14382970016 0x222c18c8a428017 0x1ce439b8947034e 0xa1c00d84fd0016) (w 0x240038003005a 0x2600382868007 0xb72005c9690059 0x20a400581d314ce))) (q (q (w 0x1d6400284a104ca 0x2401687c90a46 0x26ac0b180070006 0x2400387c9005a) (w 0x7e4003831d02c6 0x1f5453380de8007 0xb1c03381fb00d6 0x5040048007005a)) (q (w 0x32002c0030142 0x5401e400b8212 0x1d64158806701be 0x2840a08007000a) (w 0x170434540038006 0x1f2401680090a46 0x58c00380030f32 0x4d43e3400383f2)))) (q (q (q (w 0x1f2439a80af045a 0xc0b18aa30f86 0x1e00181bc800b 0x1c3a080130391) (w 0x2601380078fe2 0x1341b0802b0605 0x79c291888113b6 0xcc4298665045a)) (q (w 0x45448d8ac705a2 0xb1c1ec801105ca 0x3600181d10992 0x1c00689030051) (w 0x240e781b5000a 0x2141b740098006 0x4ec12a83ed141a 0x3441e6840b013e))) (q (q (w 0x1eac2d880110822 0x1faa006c0030fe6 0x34014822d003e 0x2400384e1099a) (w 0x277a004c1630006 0x26a416882590066 0x9f408a891b1512 0x2a8c06280c90992)) (q (w 0x26c411688be801b 0x1b84168803302fe 0x1ce44bf81151236 0x1400384c9001a) (w 0x160b180030012 0x243a003c0770051 0x3ba004c2550172 0x28412680a702ca))))) (q (q (q (q (w 0xc3fa85b3013e 0x1405081410eaa 0x2609d8008801b 0x25409d816500a9) (w 0xf6405080350102 0x22008c003013e 0x2d2004c5b3013e 0x93412480bb11f2)) (q (w 0x442d9800902ca 0xb1c04f8141001a 0x45405084e1099a 0x1fd2006c163000a) (w 0x3401480171206 0x41c051400d8006 0x92402486cb01f6 0x5040048165049a))) (q (q (w 0x262d980a1013e 0x1fcc00480c30251 0xb1c27084cd000a 0x460b18003001a) (w 0x343f98009000d 0xb1c27084cd000a 0x160b180030022 0x26a003c1fb0fb1)) (q (w 0x2a02006c003000a 0x2ac4120858105e6 0x16d40108097118a 0x31408a8a8901ca) (w 0x34002805d1546 0x34002831c801b 0x1f640048016801b 0x460b18003099a)))) (q (q (q (w 0x3f404a82650111 0x1ebc15f80e1059e 0x4e00180bb022a 0xd404a82650201) (w 0x15c07082cf0052 0xa3c05d81150026 0x28408d885f148e 0x3416380050022)) (q (w 0x12409d40138006 0x3ec03f8081020e 0x4c00b86cb013e 0x4408d885f148e) (w 0x340508005058e 0x12408340118006 0x27c00c807f04aa 0x743ea40138142))) (q (q (w 0x3405080110fe6 0x160fc8003000a 0x3c3d780310105 0x27c00c822d0fde) (w 0x143ae8035022e 0x1fcc3a180290006 0x1f9c012400d8006 0x3400187870e86)) (q (w 0x14034875c801b 0x6344ed400f8006 0x1c2918881179a 0x1f343f3844b08be) (w 0xea003c1630006 0x1c2ee85d911ba 0x1f9c02187af018a 0x3c3fa87ef0a46)))))) (q (q (q (q (q (w 0xc00287cd0f7e 0x343f9874302c6 0x2a43f740078006 0x1efc3fa8007001e) (w 0x58c00187cd001a 0x194157804a800f 0x6412a80ab02ca 0xd404f81410146)) (q (w 0x284002875d0052 0x4a2006c003000e 0xf640038057018e 0x143ae87f3001a) (w 0x140eb40078006 0x1cac018875a801b 0x14c00680050e96 0x14c011400f800e))) (q (q (w 0xe6c0c64011800e 0x115c47d82510f0a 0x44291866700c6 0x3c00680af03a2) (w 0x1cd2008c1630006 0x27200ac1630062 0x17743c2863b0056 0x45c22b83b504a2)) (q (w 0x5429180310e72 0x14c00780110106 0x3e0068aa3000e 0x3d415c805f05b9) (w 0x1af455b81f5024e 0x1c47d8b3f0732 0x1fc422b80050eb2 0x132007c00d001e)))) (q (q (q (w 0x112c05e40118bba 0x18fc4ed802b0022 0x148c2648bcd1102 0x1d4c3a788410023) (w 0x1cac3ad8163000a 0x14c00680050e96 0x3dc0224015800e 0x25404b80d912ce)) (q (w 0x157c07280e1118a 0x73c3de87b1018a 0x1ada00cc00302c6 0x1ecc00c81130002) (w 0x1ccc3d887b50022 0x1c00a81cf0f7a 0xc0b1800f001a 0x1c014801501e2))) (q (q (w 0x21c01440018006 0x1d6400787bb0bfe 0xc0008007000a 0x294407d80128003) (w 0x1408d8a47049a 0x3605081410b66 0x133400480510015 0xa400085b3001a)) (q (w 0x60018163000e 0x41ec80170fe1 0x5b44964003800e 0x113c11687eb014a) (w 0x5c3dd87c90006 0x58c000800707b2 0x41ec8017025a 0x1eaa001c005000e))))) (q (w 0x1fc422e80031766 0x1c00083d9002e 0x3f2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h14 h20 h28 h44 h58 h59 h64 h76 h79 h92 h100 h116 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1232,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3309⟩,⟨(R u1 Z408 1),Z1518,(R Z2408 u15 15),Z3690⟩,⟨(R u79 Z757 79),Z1732,(R u116 (R u100 Z2685 100) 116),(R Z4028 u20 20)⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z2928 57),Z4098⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2266 100),Z3352⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1576 u15 15),Z2435,Z3854⟩,⟨(R u12 Z795 12),(R u100 Z1798 100),Z2753,Z4045⟩,⟨(R u21 Z1085 21),Z2026,(R u121 Z2976 121),Z4125⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3505⟩,⟨(R u12 Z520 12),Z1597,Z2484,Z3917⟩,⟨Z901,(R u37 Z1885 37),Z2812,(R Z4063 u126 126)⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R u57 Z3106 57),Z4141⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1475 85),Z2356,Z3633⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1655 u92 92),Z2594,Z4009⟩,⟨Z967,(R u37 Z1910 37),Z2863,Z4082⟩,⟨Z1202,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2220,(R Z3316 u126 126)⟩,⟨(R u65 Z434 65),Z1537,Z2413,Z3753⟩,⟨(R u79 Z772 79),(R u100 Z1752 100),(R u116 (R u100 Z2692 100) 116),(R (R Z4032 u20 20) u126 126)⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u121 Z2932 121),Z4102⟩⟩,⟨⟨(R u1 Z44 1),(R Z1335 u92 92),(R u37 Z2284 37),Z3375⟩,⟨(R u12 Z474 12),Z1580,Z2450,Z3870⟩,⟨(R u79 Z812 79),Z1811,Z2767,Z4049⟩,⟨(R u85 Z1106 85),(R Z2034 u36 36),(R u121 Z3026 121),Z4129⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),(R u14 Z2336 14),Z3521⟩,⟨Z532,Z1609,(R u57 Z2490 57),Z3986⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),Z2823,Z4068⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R u57 Z3118 57),Z4145⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1503 14),(R (R Z2380 u78 78) u126 126),Z3642⟩,⟨(R (R Z644 u5 5) u15 15),Z1659,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4014 u126 126)⟩,⟨Z985,(R u101 Z1935 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4086⟩,⟨Z1214,Z2164,Z3258,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R u100 Z2251 100),Z3321⟩,⟨(R u65 Z446 65),Z1554,(R u79 Z2417 79),Z3757⟩,⟨Z777,Z1758,(R u37 (R u21 Z2710 21) 37),Z4036⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u121 Z2937 121),Z4117⟩⟩,⟨⟨(R u65 Z64 65),Z1339,(R u101 Z2304 101),Z3445⟩,⟨Z479,(R u79 Z1585 79),(R (R Z2459 u64 64) u176 176),Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),(R u116 (R u100 Z1861 100) 116),Z2776,Z4055⟩,⟨(R u21 Z1131 21),Z2046,(R u121 Z3037 121),Z4133⟩⟩,⟨⟨(R u65 Z128 65),Z1393,(R u14 Z2342 14),Z3545⟩,⟨Z554,(R (R Z1630 u64 64) u160 160),Z2547,Z3996⟩,⟨Z927,(R u101 Z1896 101),Z2837,Z4072⟩,⟨Z1180,(R u121 Z2100 121),Z3166,Z4149⟩⟩,⟨⟨(R Z349 u69 69),(R u14 Z1510 14),Z2387,Z3651⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1678 1) 37),Z2639,(R Z4019 u20 20)⟩,⟨(R u116 Z1028 116),Z1957,(R u116 Z2896 116),Z4090⟩,⟨Z1222,Z2168,Z3262,(R Z4165 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,(R u100 Z2257 100),Z3326⟩,⟨(R u12 Z462 12),Z1562,(R u79 Z2424 79),Z3817⟩,⟨(R u14 Z791 14),Z1785,(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z2943 121),Z4121⟩⟩,⟨⟨(R u65 Z71 65),Z1353,(R u101 Z2317 101),Z3491⟩,⟨(R (R Z507 u76 76) u78 78),(R u79 Z1589 79),Z2473,Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1878 37),(R Z2801 u126 126),Z4059⟩,⟨(R u21 Z1142 21),(R u100 Z2054 100),(R u121 Z3041 121),Z4137⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1456 21),Z2346,Z3611⟩,⟨Z558,Z1647,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4002⟩,⟨Z954,Z1905,Z2854,Z4076⟩,⟨Z1192,Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4153⟩⟩,⟨⟨Z403,(R u14 Z1514 14),Z2399,Z3666⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2679 100) 116),(R Z4024 u20 20)⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),(R u57 Z2924 57),Z4094⟩,⟨Z1227,Z2188,Z3297,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1235,Z2217,Z3310⟩,⟨(R u1 Z415 1),(R u14 Z1519 14),Z2409,Z3696⟩,⟨(R u79 Z761 79),(R Z1734 u36 36),(R u116 (R u100 Z2687 100) 116),(R Z4029 u20 20)⟩,⟨(R u85 Z1061 85),(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4099 u126 126)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2272 u76 76),Z3353⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1577 u15 15),Z2437,Z3866⟩,⟨(R u12 Z796 12),(R u100 Z1799 100),Z2764,Z4046⟩,⟨(R u85 Z1103 85),Z2027,(R u121 Z2980 121),Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3506⟩,⟨(R u12 Z521 12),(R u79 Z1598 79),Z2485,(R Z3981 u20 20)⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),Z2813,Z4064⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u57 Z3111 57),Z4142⟩⟩,⟨⟨(R u100 Z186 100),Z1496,Z2366,Z3635⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1656,Z2606,Z4010⟩,⟨Z969,(R u37 Z1911 37),Z2869,Z4083⟩,⟨(R Z1203 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4158 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1248 57),Z2221,Z3317⟩,⟨(R u65 Z437 65),(R (R Z1550 u78 78) u126 126),Z2414,Z3754⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),(R u116 (R u100 Z2693 100) 116),(R Z4033 u20 20)⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),(R u121 Z2933 121),Z4114⟩⟩,⟨⟨(R u1 Z45 1),(R Z1336 u92 92),(R u37 Z2287 37),Z3427⟩,⟨(R u12 Z475 12),(R u79 Z1582 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3872⟩,⟨(R u79 Z813 79),Z1817,Z2768,Z4050⟩,⟨(R u85 Z1107 85),(R u100 Z2042 100),(R u121 Z3028 121),Z4130⟩⟩,⟨⟨(R u65 Z117 65),(R Z1390 u92 92),(R u14 Z2339 14),Z3522⟩,⟨(R Z538 u15 15),Z1614,Z2511,Z3988⟩,⟨Z920,(R u101 Z1892 101),Z2824,Z4069⟩,⟨(R u85 Z1169 85),Z2086,Z3129,(R Z4146 u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z1504,Z2382,Z3644⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4016⟩,⟨Z988,(R u101 Z1936 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4087⟩,⟨Z1216,Z2165,Z3259,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),Z2252,Z3322⟩,⟨Z455,Z1557,(R u79 Z2418 79),Z3773⟩,⟨(R u14 (R u12 Z788 12) 14),Z1765,(R u37 (R u21 Z2716 21) 37),Z4037⟩,⟨Z1076,(R u101 Z1999 101),(R u121 Z2938 121),Z4118⟩⟩,⟨⟨(R u65 Z66 65),(R Z1340 u92 92),(R u101 Z2307 101),Z3447⟩,⟨Z495,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1866 100),Z2777,Z4056⟩,⟨(R u21 Z1133 21),(R u100 Z2048 100),(R u121 Z3038 121),Z4134⟩⟩,⟨⟨(R u65 Z129 65),Z1447,Z2343,Z3546⟩,⟨(R u79 Z555 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3998⟩,⟨Z929,(R u101 Z1898 101),Z2840,Z4073⟩,⟨Z1182,(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4150⟩⟩,⟨⟨Z353,Z1511,Z2388,Z3661⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1692 65) 101),Z2646,(R Z4020 u20 20)⟩,⟨(R Z1036 u92 92),Z1958,(R u116 Z2903 116),Z4091⟩,⟨Z1223,Z2169,Z3263,Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1293,(R u100 Z2260 100),Z3327⟩,⟨(R u12 Z463 12),Z1566,Z2425,Z3820⟩,⟨(R u14 Z792 14),(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨(R u21 Z1081 21),Z2019,(R u121 Z2944 121),(R Z4122 u126 126)⟩⟩,⟨⟨Z88,Z1358,(R u101 Z2320 101),Z3496⟩,⟨Z512,(R u79 Z1591 79),Z2480,Z3914⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),(R Z2803 u126 126),Z4060⟩,⟨(R u21 Z1143 21),(R u100 Z2055 100),Z3052,Z4138⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u21 Z1458 21),(R u14 Z2347 14),Z3612⟩,⟨(R u12 Z566 12),Z1648,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4004⟩,⟨Z956,(R u37 Z1906 37),Z2855,(R Z4077 u126 126)⟩,⟨Z1196,Z2135,Z3211,Z4154⟩⟩,⟨⟨Z404,Z1515,(R Z2404 u15 15),Z3668⟩,⟨(R (R u14 Z694 14) u142 142),Z1712,(R u116 Z2680 116),(R Z4025 u20 20)⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),(R u57 Z2925 57),Z4095⟩,⟨Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1239 57),Z2218,(R Z3311 u126 126)⟩,⟨(R u1 Z417 1),(R u14 Z1520 14),Z2411,Z3703⟩,⟨(R u79 Z765 79),(R Z1735 u36 36),(R u116 (R u100 Z2689 100) 116),(R Z4030 u20 20)⟩,⟨(R u85 Z1064 85),(R Z1983 u167 167),(R u121 Z2930 121),(R Z4100 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3355⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1578 u15 15),Z2439,Z3867⟩,⟨Z797,(R u100 Z1800 100),Z2765,Z4047⟩,⟨(R u85 Z1104 85),Z2031,(R u121 Z2981 121),Z4127⟩⟩,⟨⟨(R u1 Z103 1),Z1384,(R u14 Z2333 14),Z3517⟩,⟨(R u12 Z522 12),(R u79 Z1599 79),Z2486,(R Z3982 u20 20)⟩,⟨Z903,(R u101 Z1889 101),Z2814,Z4065⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R u57 Z3112 57),Z4143⟩⟩,⟨⟨(R Z188 u76 76),Z1500,(R Z2376 u126 126),Z3639⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1657 u92 92),Z2610,Z4012⟩,⟨Z970,(R u37 Z1913 37),Z2875,Z4084⟩,⟨(R Z1205 u20 20),Z2148,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4159 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1251 57),Z2222,Z3318⟩,⟨(R u65 Z441 65),(R (R Z1551 u78 78) u126 126),(R u79 Z2415 79),Z3755⟩,⟨(R u79 Z774 79),Z1755,(R u116 Z2695 116),Z4034⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),(R u121 Z2934 121),Z4115⟩⟩,⟨⟨(R u65 Z62 65),(R Z1337 u92 92),(R u37 Z2290 37),Z3428⟩,⟨(R u14 Z476 14),Z1583,(R (R Z2457 u44 44) u176 176),Z3899⟩,⟨Z823,(R u100 Z1846 100),Z2770,Z4052⟩,⟨Z1129,(R u100 Z2044 100),(R u121 Z3029 121),(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1391 u92 92),Z2340,Z3524⟩,⟨(R u79 Z550 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2537,Z3991⟩,⟨Z923,(R u101 Z1894 101),Z2829,Z4070⟩,⟨(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z3143 121),Z4147⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1506 14),Z2383,Z3645⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4017 u20 20)⟩,⟨Z1016,(R u101 Z1939 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4088⟩,⟨Z1217,Z2166,Z3260,(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),(R u100 Z2254 100),Z3323⟩,⟨Z459,Z1558,Z2420,Z3810⟩,⟨(R u14 (R u12 Z789 12) 14),Z1782,(R u37 (R u21 Z2719 21) 37),Z4039⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z2940 121),Z4119⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R u101 Z2310 101),Z3488⟩,⟨Z505,(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),Z2778,Z4057⟩,⟨(R u21 Z1140 21),Z2051,(R u121 Z3039 121),Z4135⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u14 Z2344 14),Z3608⟩,⟨(R u79 Z556 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z4000⟩,⟨Z936,(R u101 Z1901 101),Z2841,Z4074⟩,⟨Z1190,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4151⟩⟩,⟨⟨Z370,(R u14 Z1512 14),Z2390,Z3663⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1698 65) 101),(R u116 (R u100 Z2676 100) 116),(R Z4021 u20 20)⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2909,Z4092⟩,⟨Z1225,Z2170,Z3295,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z1305,Z2261,Z3328⟩,⟨(R u14 Z465 14),Z1571,(R u79 Z2426 79),Z3823⟩,⟨(R u14 Z793 14),(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),Z4043⟩,⟨(R u21 Z1082 21),Z2020,(R u121 Z2945 121),Z4123⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3500⟩,⟨(R u12 Z515 12),Z1592,Z2482,Z3915⟩,⟨Z883,(R u37 Z1880 37),Z2806,Z4061⟩,⟨(R u21 Z1144 21),(R u100 Z2056 100),(R Z3101 u92 92),(R Z4139 u126 126)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1461 21),(R u14 Z2348 14),Z3613⟩,⟨(R u12 Z570 12),(R Z1653 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4007⟩,⟨(R Z957 u20 20),(R u37 Z1907 37),Z2858,Z4078⟩,⟨Z1197,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3227,Z4155⟩⟩,⟨⟨Z405,(R u14 Z1516 14),(R Z2405 u15 15),Z3670⟩,⟨(R (R u14 Z697 14) u142 142),Z1729,(R u116 (R u100 Z2681 100) 116),(R Z4026 u20 20)⟩,⟨(R u21 Z1057 21),(R u37 Z1970 37),(R u57 Z2926 57),Z4096⟩,⟨Z1230,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2219,(R Z3312 u126 126)⟩,⟨(R Z429 u137 137),Z1527,(R u79 Z2412 79),Z3752⟩,⟨(R u79 Z771 79),(R u100 Z1749 100),(R u116 (R u100 Z2690 100) 116),(R Z4031 u20 20)⟩,⟨(R u85 Z1065 85),(R u101 Z1985 101),(R u121 Z2931 121),Z4101⟩⟩,⟨⟨(R u1 Z43 1),Z1333,(R u37 Z2278 37),Z3359⟩,⟨(R u12 Z473 12),(R Z1579 u15 15),Z2444,Z3868⟩,⟨(R u79 Z811 79),Z1808,Z2766,(R Z4048 u126 126)⟩,⟨(R u85 Z1105 85),(R Z2033 u36 36),(R u121 Z2982 121),Z4128⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u92 92),Z2335,Z3519⟩,⟨Z528,Z1606,Z2487,Z3984⟩,⟨(R Z904 u20 20),(R u101 Z1890 101),Z2815,Z4066⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),(R u57 Z3117 57),Z4144⟩⟩,⟨⟨(R Z270 u5 5),Z1501,(R (R Z2379 u78 78) u126 126),Z3641⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1658 u92 92),Z2613,(R Z4013 u126 126)⟩,⟨Z971,(R u101 Z1933 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4085⟩,⟨Z1213,Z2161,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),Z2250,Z3319⟩,⟨(R u65 Z443 65),Z1553,Z2416,Z3756⟩,⟨(R u79 Z775 79),Z1756,Z2700,Z4035⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),(R u121 Z2935 121),Z4116⟩⟩,⟨⟨(R u65 Z63 65),(R Z1338 u92 92),(R Z2299 u173 173),Z3430⟩,⟨(R u14 Z478 14),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u116 (R u100 Z1850 100) 116),Z2771,Z4054⟩,⟨(R u21 Z1130 21),Z2045,(R u121 Z3036 121),Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R Z1392 u92 92),Z2341,Z3525⟩,⟨(R u79 Z551 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3992⟩,⟨Z924,(R u101 Z1895 101),Z2830,Z4071⟩,⟨(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z3144 121),Z4148⟩⟩,⟨⟨(R u79 Z344 79),Z1507,Z2385,Z3649⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4018 u20 20)⟩,⟨(R u116 Z1022 116),(R u101 Z1940 101),(R u116 Z2890 116),Z4089⟩,⟨Z1219,Z2167,Z3261,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2255,Z3325⟩,⟨(R u14 (R u12 Z460 12) 14),Z1560,(R u79 Z2421 79),Z3816⟩,⟨(R u14 (R u12 Z790 12) 14),Z1784,(R u37 (R u21 Z2720 21) 37),Z4040⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z2941 121),Z4120⟩⟩,⟨⟨(R u65 Z70 65),Z1352,(R u101 Z2311 101),Z3489⟩,⟨(R (R Z506 u76 76) u78 78),Z1588,Z2472,Z3909⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),Z2795,Z4058⟩,⟨(R u21 Z1141 21),Z2052,(R u121 Z3040 121),Z4136⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1452 21),(R u14 Z2345 14),Z3610⟩,⟨(R u79 Z557 79),Z1636,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4001⟩,⟨Z953,(R u101 (R Z1904 u69 69) 101),Z2850,Z4075⟩,⟨Z1191,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4152 u126 126)⟩⟩,⟨⟨Z401,Z1513,Z2394,Z3665⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1703 65) 101),(R u116 Z2677 116),(R Z4023 u20 20)⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u57 Z2923 57),Z4093⟩,⟨Z1226,Z2181,Z3296,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2263 100),Z3351⟩,⟨Z469,(R Z1574 u15 15),(R u79 Z2427 79),Z3825⟩,⟨(R u12 Z794 12),(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨(R u21 Z1083 21),Z2025,(R u121 Z2975 121),Z4124⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3501⟩,⟨(R u12 Z516 12),(R u79 Z1596 79),Z2483,(R Z3916 u126 126)⟩,⟨Z900,(R u37 Z1882 37),Z2811,Z4062⟩,⟨(R Z1154 u151 151),Z2064,Z3105,Z4140⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1462 21),(R u14 Z2349 14),Z3632⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R Z1654 u92 92),Z2592,Z4008⟩,⟨(R Z959 u20 20),(R u37 Z1908 37),Z2859,Z4081⟩,⟨Z1198,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3231,Z4156⟩⟩,⟨⟨Z406,(R u14 Z1517 14),(R Z2406 u15 15),Z3689⟩,⟨(R u79 Z751 79),Z1730,(R u116 (R u100 Z2683 100) 116),(R Z4027 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u57 Z2927 57),Z4097⟩,⟨Z1231,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
