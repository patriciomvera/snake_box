import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 123709890928845) (lf 3178845)) (node (lf 147339658526733) (lf 136901614280873) (lf 59380406452260) (lf 16107044899)) (node (lf 10256777044238822162438) (lf 745551) (lf 8855513644349823500462) (lf 125359358771296)) (node (lf 1315073083908046852) (lf 132506252353741) (lf 141304291852512) (lf 1315073083908046852))) (node (node (lf 2483101701) (lf 11879702671) (lf 140202833862875) (lf 3309935)) (node (lf 11745222791) (lf 140200551833775) (lf 132506789404901) (lf 1597620)) (node (lf 18925436955) (lf 6241755205) (lf 132506789224625) (lf 136354877866086)) (node (lf 56627600613383) (lf 46734747664404) (lf 3293461) (lf 56627600613383))) (node (node (lf 2617319431) (lf 132503030849705) (lf 1843297) (lf 15771762704)) (node (lf 7674638256168252850316) (lf 5704818693) (lf 1958123) (lf 126456051843126)) (node (lf 990878240020267148) (lf 5302181903) (lf 2039989) (lf 990878240020267148)) (node (lf 8486285992611741450374) (lf 122609976533143) (lf 3162411) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 34638307581975) (lf 9445746397716005191888) (lf 16644276344)) (node (lf 1243039678052057092) (lf 12027736550504854511622) (lf 69826572574799) (lf 123159530176596)) (node (lf 270353) (lf 7583965263) (lf 69827243532351) (lf 270353)) (node (lf 101716705222793) (lf 4501428942933745877018) (lf 3293509) (lf 101716705222793)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 1826911) (lf 3293535)) (node (lf 95118293082253) (lf 12819325083) (lf 61029808136231) (lf 12080971816)) (node (lf 12282159239) (lf 1679555) (lf 62129856946257) (lf 131956428636256)) (node (lf 95119098552453) (lf 1080987069898670284) (lf 3195139) (lf 95119098552453))) (node (node (lf 4630814725) (lf 12819226767) (lf 15101321431) (lf 3219847)) (node (lf 1187857) (lf 516145) (lf 136904835915945) (lf 15302295652)) (node (lf 102814874558611) (lf 14832771277) (lf 9445818464107209818288) (lf 16643981419)) (node (lf 88859811084653856798556166) (lf 14564368533) (lf 3293463) (lf 88859811084653856798556166))) (node (node (lf 4764917767) (lf 132503030833297) (lf 53332555735073) (lf 1335452)) (node (lf 1543675923) (lf 55531042021381) (lf 7584194637) (lf 139650191573046)) (node (lf 14966595727) (lf 14027448519) (lf 2039929) (lf 14966595727)) (node (lf 26940786647049) (lf 118761685827734) (lf 3309867) (lf 26940786647049))) (node (node (lf 2751537157) (lf 34088551759894) (lf 9445746397715736690848) (lf 1474723)) (node (lf 99516339626117) (lf 963883583311200390) (lf 110621361578709332567834702) (lf 15772319828)) (node (lf 10805813393) (lf 6510223437) (lf 69827176415294) (lf 10805813393)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3293511) (lf 8560118009301034123428)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 69825498701911) (lf 3342691)) (node (lf 112710479093893) (lf 8523341879) (lf 60480052314150) (lf 125355600674856)) (node (lf 2214780949) (lf 1794255) (lf 62129789829168) (lf 15301697636)) (node (lf 99517413499013) (lf 5704933395) (lf 3293443) (lf 99517413499013))) (node (node (lf 11074084997) (lf 1450033) (lf 140202699612375) (lf 100065222246416)) (node (lf 97316511015053) (lf 4161142816) (lf 1117020816129425576) (lf 16107602032)) (node (lf 86322065875085) (lf 15906480269) (lf 1007699) (lf 136355548954736)) (node (lf 127005338443943) (lf 47834326425623) (lf 3227941) (lf 127005338443943))) (node (node (lf 13355786375) (lf 1080961229026328720) (lf 53332488618016) (lf 14228357204)) (node (lf 3025491222364862709779) (lf 1630279) (lf 132507057627309) (lf 15302418532)) (node (lf 12819062927) (lf 16040714439) (lf 1040507) (lf 12819062927)) (node (lf 26391030824968) (lf 136904298930391) (lf 3227955) (lf 26391030824968))) (node (node (lf 139273) (lf 855785096552431766) (lf 1876069) (lf 14228414548)) (node (lf 1237015) (lf 5436399625) (lf 140203907735783) (lf 123159664394326)) (node (lf 303139) (lf 7584096337) (lf 140754602934462) (lf 303139)) (node (lf 8560118009301034107016) (lf 53332555767885) (lf 3244363) (lf 8560118009301034107016)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 12913153249393756520526) (lf 3342701)) (node (lf 96216999387271) (lf 12819325111) (lf 130857454854310) (lf 131952670539816)) (node (lf 1476558856) (lf 1679437) (lf 141303419347177) (lf 139653278580836)) (node (lf 25841275035655) (lf 46734814781461) (lf 3178765) (lf 25841275035655))) (node (node (lf 13221666949) (lf 7583703081) (lf 14967038159) (lf 123154966773776)) (node (lf 114910844559501) (lf 5704884293) (lf 909419) (lf 116560447045686)) (node (lf 720662262378037388) (lf 6376005711) (lf 679987) (lf 720662262378037388)) (node (lf 100617059360903) (lf 47834259308566) (lf 3211559) (lf 100617059360903))) (node (node (lf 11208417415) (lf 101167217803412) (lf 141302345474257) (lf 15436316774)) (node (lf 84672462880915) (lf 5839052807) (lf 1957999) (lf 16107724912)) (node (lf 999903581619568790) (lf 16040714383) (lf 1007709) (lf 999903581619568790)) (node (lf 97318121824393) (lf 1794139) (lf 3277119) (lf 97318121824393))) (node (node (lf 92918464454789) (lf 104465886920854) (lf 59930162274341) (lf 15302156388)) (node (lf 5838659591) (lf 5369282568) (lf 140203907735727) (lf 15772336214)) (node (lf 1351843) (lf 101553901350691461298487312) (lf 141304358969569) (lf 1351843)) (node (lf 1532079) (lf 12839366271999406669900) (lf 3211601) (lf 1532079))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 123709890928797) (lf 3211615)) (node (lf 86321394720901) (lf 136351858475188) (lf 1062977070777794724) (lf 16107462768)) (node (lf 12282159251) (lf 876635) (lf 9372026984762365821102) (lf 126458870415456)) (node (lf 1315106069458231330) (lf 123709085556881) (lf 141303889133792) (lf 1315106069458231330))) (node (node (lf 4630585349) (lf 16040468655) (lf 15101321435) (lf 3342703)) (node (lf 13892706439) (lf 17114325175) (lf 128108608659625) (lf 14228553812)) (node (lf 10537361555) (lf 7315497029) (lf 9445818464107210014928) (lf 139653412798566)) (node (lf 56628540203047) (lf 50583239688212) (lf 3211543) (lf 56628540203047))) (node (node (lf 4764803079) (lf 132503030849681) (lf 53332690051153) (lf 131951059927056)) (node (lf 7674638256168252850312) (lf 6778560517) (lf 1941613) (lf 15772074038)) (node (lf 990879889489035404) (lf 7449862223) (lf 1876181) (lf 990879889489035404)) (node (lf 8486322024707295297670) (lf 122060287959238) (lf 3195179) (lf 8486322024707295297670))) (node (node (lf 2751537159) (lf 34088551858214) (lf 8302034753247350751392) (lf 17046929534)) (node (lf 99516339626131) (lf 127008023109831) (lf 69826572574767) (lf 125358553464916)) (node (lf 6509830161) (lf 5436465169) (lf 69826438225983) (lf 6509830161)) (node (lf 128105521225897) (lf 14967087323) (lf 3342661) (lf 128105521225897)))) (node (node (node (lf 1204357) (lf 1062946280693858444) (lf 53332690034775) (lf 3318163)) (node (lf 112710479126669) (lf 12752216218) (lf 60480052543558) (lf 13087604776)) (node (lf 14429642887) (lf 1794253) (lf 62129856716849) (lf 136354475212896)) (node (lf 125905692598437) (lf 1008921229322190992) (lf 3227907) (lf 125905692598437))) (node (node (lf 2508919334607006007301) (lf 16040583343) (lf 140202833862863) (lf 10470162448)) (node (lf 44533509398537) (lf 516129) (lf 132506789388457) (lf 15436513382)) (node (lf 120407060603027) (lf 15906513101) (lf 9445818464106941382832) (lf 16644923512)) (node (lf 88859811120685952352403462) (lf 990910679573102740) (lf 3244315) (lf 88859811120685952352403462))) (node (node (lf 4765048839) (lf 132503030800529) (lf 53332622934096) (lf 1474716)) (node (lf 3422724115) (lf 11953940565911115702276) (lf 7315693645) (lf 14228676692)) (node (lf 10403111055) (lf 14966989007) (lf 17249018073) (lf 10403111055)) (node (lf 26391030841380) (lf 122060220711062) (lf 3326251) (lf 26391030841380))) (node (node (lf 73733) (lf 105015777091735) (lf 9445746396616225063072) (lf 12215148598)) (node (lf 117108525670533) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 131955623329876)) (node (lf 15100813469) (lf 7583965261) (lf 69826371108926) (lf 15100813469)) (node (lf 8560081976655523119240) (lf 53332555817045) (lf 3342663) (lf 8560081976655523119240)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 69825498701903) (lf 3178861)) (node (lf 112711552966797) (lf 8523341871) (lf 128108608413863) (lf 126455112319016)) (node (lf 1543675913) (lf 1925327) (lf 62129789599792) (lf 15772450916)) (node (lf 125905692565637) (lf 6107619411) (lf 3318163) (lf 125905692565637))) (node (node (lf 13221568645) (lf 3288719401) (lf 14967070935) (lf 13087408144)) (node (lf 114908697059469) (lf 1614019) (lf 1117024664621449384) (lf 16644472952)) (node (lf 121506572230805) (lf 8707854109071898083468) (lf 1007667) (lf 139654083887216)) (node (lf 100616656707719) (lf 52232641372183) (lf 3260709) (lf 100616656707719))) (node (node (lf 10134610055) (lf 3691405331) (lf 141302345490641) (lf 14362574934)) (node (lf 10134659219) (lf 5839118407) (lf 130307497500845) (lf 15436636262)) (node (lf 12819030159) (lf 13893165199) (lf 1007707) (lf 12819030159)) (node (lf 97318121824421) (lf 123159866687700) (lf 3277107) (lf 97318121824421))) (node (node (lf 2751602697) (lf 104465954168998) (lf 59930162520133) (lf 14362632278)) (node (lf 3691175955) (lf 5436383241) (lf 132507192058063) (lf 125358687682646)) (node (lf 319523) (lf 6510223377) (lf 1153061708313116862) (lf 319523)) (node (lf 163834346455074) (lf 6510321749) (lf 3293515) (lf 163834346455074)))) (node (node (node (lf 873787397950718084) (lf 4058562945784431820814) (lf 12913288357932669026382) (lf 3211631)) (node (lf 113809185431687) (lf 140200551866551) (lf 1071984270166769830) (lf 136350717116456)) (node (lf 2147663880) (lf 5436448837) (lf 141303419347153) (lf 15435915366)) (node (lf 56628003282983) (lf 51132995510293) (lf 3178773) (lf 56628003282983))) (node (node (lf 7231862348606289805445) (lf 7583703057) (lf 17114587351) (lf 125353990062096)) (node (lf 6493974569610265067656) (lf 6778626117) (lf 876643) (lf 117659958689846)) (node (lf 8117288054694580748428) (lf 7449747535) (lf 67076786634802) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 51682885550102) (lf 3227943) (lf 127005875364007))) (node (node (lf 13355901063) (lf 1499191) (lf 123709890896033) (lf 1278059)) (node (lf 1220629) (lf 6912794631) (lf 69826572574823) (lf 16644595832)) (node (lf 999903581619568782) (lf 8781650092566125265038) (lf 893021) (lf 999903581619568782)) (node (lf 128104984289447) (lf 6376104027) (lf 3350935) (lf 128104984289447))) (node (node (lf 79174032212100) (lf 101717107974313) (lf 59380406698052) (lf 15436374118)) (node (lf 5838921751) (lf 5369266184) (lf 140203773452495) (lf 131955757547606)) (node (lf 1368227) (lf 132506252353743) (lf 141304358904033) (lf 1368227)) (node (lf 1925295) (lf 123709890978005) (lf 3244369) (lf 1925295))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 123709890863261) (lf 3244383)) (node (lf 95117487743109) (lf 136351858475176) (lf 1892455) (lf 16644333688)) (node (lf 14429642899) (lf 1486246157188972620) (lf 9372022478413690945710) (lf 15033262176)) (node (lf 1315106069256880132) (lf 132505178579089) (lf 3162371) (lf 1315106069256880132))) (node (node (lf 2483200005) (lf 12819226791) (lf 123710025162959) (lf 3252619)) (node (lf 13892968591) (lf 17114325167) (lf 136905372803303) (lf 14362771542)) (node (lf 12550643867) (lf 7315628109) (lf 9445818464107210014896) (lf 16107044971)) (node (lf 56628540137479) (lf 121510599237829) (lf 3227927) (lf 56628540137479))) (node (node (lf 4764852231) (lf 97318390276241) (lf 53332690051105) (lf 136349106503696)) (node (lf 7674638256168252833928) (lf 55531042086981) (lf 7584194661) (lf 131953610063926)) (node (lf 12819112087) (lf 7449731087) (lf 1876149) (lf 12819112087)) (node (lf 1384489) (lf 999917878962077846) (lf 3244331) (lf 1384489))) (node (node (lf 73735) (lf 34088551858198) (lf 9445746397716005191840) (lf 11275624488)) (node (lf 117108525670547) (lf 118211393151111) (lf 69826438291535) (lf 126458065109076)) (node (lf 794657) (lf 62128917192783) (lf 69827176546398) (lf 794657)) (node (lf 128105521160329) (lf 14967070875) (lf 3211591) (lf 128105521160329)))) (node (node (node (lf 1335429) (lf 1433647) (lf 69825498701915) (lf 3342687)) (node (lf 112711552868493) (lf 1564735) (lf 60480052543526) (lf 116559507521576)) (node (lf 14429905047) (lf 1925325) (lf 62129722499121) (lf 139653010145376)) (node (lf 99517145063557) (lf 5839167571) (lf 3252619) (lf 99517145063557))) (node (node (lf 9463472261) (lf 16040452239) (lf 15101321423) (lf 10939924496)) (node (lf 44533509529617) (lf 4228259873) (lf 136905372803241) (lf 1474667)) (node (lf 12550627475) (lf 13758931085) (lf 9445818463007429755056) (lf 17046683755)) (node (lf 100617059377319) (lf 1761367) (lf 3326235) (lf 100617059377319))) (node (node (lf 10134560903) (lf 797232803100295312) (lf 53332622934048) (lf 12215091254)) (node (lf 3422740499) (lf 117111747289221) (lf 13429734148749317144652) (lf 14362894422)) (node (lf 12819062935) (lf 16040730831) (lf 16712016089) (lf 12819062935)) (node (lf 22542538801160) (lf 123709622509781) (lf 3178801) (lf 22542538801160))) (node (node (lf 2751537157) (lf 101717107859607) (lf 6913040483) (lf 1597603)) (node (lf 117110136348821) (lf 5436399685) (lf 110621361578709332567638062) (lf 136353669906516)) (node (lf 15100813457) (lf 62128917192781) (lf 140754603065566) (lf 15100813457)) (node (lf 8560118005452542083208) (lf 6510321755) (lf 3162443) (lf 8560118005452542083208)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 69825364451415) (lf 3244397)) (node (lf 918828892453707908) (lf 69823216672815) (lf 131407143297191) (lf 11275165736)) (node (lf 2214780937) (lf 1794243) (lf 62129655382064) (lf 131956697071716)) (node (lf 1368103) (lf 5839151123) (lf 3326211) (lf 1368103))) (node (node (lf 13221601413) (lf 7583703087) (lf 17114587355) (lf 116557896908816)) (node (lf 97316510998665) (lf 1630403) (lf 1925227) (lf 17047126142)) (node (lf 121506572230797) (lf 1695823) (lf 811091) (lf 139654620758136)) (node (lf 127005875314855) (lf 51682885648454) (lf 3309861) (lf 127005875314855))) (node (node (lf 11208351879) (lf 1378131176212152338) (lf 123709890961617) (lf 15033663584)) (node (lf 10403094675) (lf 6912860231) (lf 1080994218402152652) (lf 1597547)) (node (lf 855771900466610318) (lf 16040845519) (lf 8523833435) (lf 855771900466610318)) (node (lf 101716168335525) (lf 136354006221012) (lf 3309875) (lf 101716168335525))) (node (node (lf 335881) (lf 104465954168982) (lf 59930162520101) (lf 15033720928)) (node (lf 5838659603) (lf 5369282628) (lf 132507192058031) (lf 126458199326806)) (node (lf 417827) (lf 7583965201) (lf 140203706269886) (lf 417827)) (node (lf 1433773) (lf 6510321741) (lf 3342667) (lf 1433773)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 12913288357382577635406) (lf 3244399)) (node (lf 11745239183) (lf 17114325179) (lf 127558852591782) (lf 139649252048936)) (node (lf 2147647496) (lf 6241787981) (lf 141303419314385) (lf 15772467302)) (node (lf 30239321546759) (lf 50583239802948) (lf 3227925) (lf 30239321546759))) (node (node (lf 1105927) (lf 11216124826914795094032) (lf 17114587343) (lf 126453501706256)) (node (lf 7674566190327676371080) (lf 5167947781) (lf 1007723) (lf 123157516910646)) (node (lf 990879889489084564) (lf 6375989319) (lf 2040037) (lf 990879889489084564)) (node (lf 127005875298439) (lf 122610110881991) (lf 3309863) (lf 127005875298439))) (node (node (lf 13356032135) (lf 34638307680295) (lf 141302345441489) (lf 1925276)) (node (lf 5704425491) (lf 56630687948871) (lf 62129856897103) (lf 17047249022)) (node (lf 999903581619536014) (lf 1712209) (lf 8188166236) (lf 999903581619536014)) (node (lf 97318121808009) (lf 6376087635) (lf 3178821) (lf 97318121808009))) (node (node (lf 92368171745412) (lf 136901614297269) (lf 59380406698020) (lf 1335403)) (node (lf 47832446984211) (lf 647245) (lf 140203773452463) (lf 136353804124246)) (node (lf 1351717) (lf 123709085573265) (lf 141303956250849) (lf 1351717)) (node (lf 1925307) (lf 123709890977949) (lf 3293521) (lf 1925307))))) (node (node (node (node (lf 1161947396767268868) (lf 11611185293) (lf 121510330736797) (lf 3277151)) (node (lf 112709673787525) (lf 136351858458792) (lf 56631493189671) (lf 17046986878)) (node (lf 118209782145171) (lf 1695949) (lf 1974385) (lf 15772418144)) (node (lf 99517413531813) (lf 132506252353681) (lf 3187075) (lf 99517413531813))) (node (node (lf 4630683653) (lf 11745419407) (lf 140202833862871) (lf 3187075)) (node (lf 927837190414786694) (lf 1144019321196298414) (lf 132506789404841) (lf 15033860192)) (node (lf 14698127515) (lf 14027432133) (lf 8892402629997261095088) (lf 16108052592)) (node (lf 88858040197222780681601030) (lf 14564368581) (lf 3277079) (lf 88858040197222780681601030))) (node (node (lf 2617434119) (lf 132503030833321) (lf 53332689952801) (lf 139647641436176)) (node (lf 1204243) (lf 46734412128261) (lf 62129722662989) (lf 136351656640566)) (node (lf 14966595735) (lf 4058707078566841466894) (lf 1745077) (lf 14966595735)) (node (lf 26940786663433) (lf 122060287959190) (lf 3260715) (lf 26940786663433))) (node (node (lf 2751537159) (lf 30239925518358) (lf 9445746397716005126304) (lf 1474595)) (node (lf 117110136283283) (lf 127008023044231) (lf 69826438291503) (lf 14227955796)) (node (lf 6509830161) (lf 53331750412305) (lf 69827176546366) (lf 6509830161)) (node (lf 6789194545579406164104) (lf 122060556427418) (lf 3227975) (lf 6789194545579406164104)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 53332690001999) (lf 3309923)) (node (lf 95118293049477) (lf 4228309039) (lf 56631426072614) (lf 117659019165736)) (node (lf 118209782145159) (lf 1695939) (lf 62129789829200) (lf 126459138850916)) (node (lf 125906229469349) (lf 6107603027) (lf 3260675) (lf 125906229469349))) (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 17114603743) (lf 12080775184)) (node (lf 2951695242168969035784) (lf 401441) (lf 1117024664621465828) (lf 1925300)) (node (lf 981886983818403986) (lf 15906611405) (lf 1007715) (lf 17047576702)) (node (lf 96218610196615) (lf 52232641470535) (lf 3178789) (lf 96218610196615))) (node (node (lf 11208302727) (lf 1080961229026328744) (lf 53332622835744) (lf 1597596)) (node (lf 5570224147) (lf 1026932878448541828) (lf 132507057823917) (lf 15033983072)) (node (lf 14966546583) (lf 14966972615) (lf 16711884985) (lf 14966546583)) (node (lf 26391030841352) (lf 136903762043093) (lf 3309873) (lf 26391030841352))) (node (node (lf 2751602697) (lf 105015642742935) (lf 13060772241828668530722) (lf 14227767331)) (node (lf 117110136283269) (lf 4765294601) (lf 110621361574202983892762670) (lf 139652204838996)) (node (lf 123705863938193) (lf 53331750395921) (lf 140754603065534) (lf 123705863938193)) (node (lf 8560118009301034123400) (lf 6241869909) (lf 3195211) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 69825364418639) (lf 3309933)) (node (lf 9731956871) (lf 1432213954964668462) (lf 130857454854342) (lf 15771959336)) (node (lf 2147663892) (lf 1053962173398220994) (lf 141303419363537) (lf 136354743648356)) (node (lf 30239724216359) (lf 1744981) (lf 3350935) (lf 30239724216359))) (node (node (lf 11074183301) (lf 3288670225) (lf 140202699579599) (lf 117657408552976)) (node (lf 114908697043081) (lf 1613893) (lf 893035) (lf 13087719478)) (node (lf 121506572181645) (lf 5436465223) (lf 811059) (lf 121506572181645)) (node (lf 127004935774343) (lf 51682885648406) (lf 3326245) (lf 127004935774343))) (node (node (lf 13355835527) (lf 101716973625493) (lf 141302345474265) (lf 15302099044)) (node (lf 10403111059) (lf 6912925767) (lf 1067481769849749676) (lf 1925315)) (node (lf 999887088542466190) (lf 14966972559) (lf 1007725) (lf 999887088542466190)) (node (lf 101716705222823) (lf 136354476007636) (lf 3211583) (lf 101716705222823))) (node (node (lf 92918464454791) (lf 101167352037526) (lf 55531981545509) (lf 15301640227)) (node (lf 3691175943) (lf 4698177544) (lf 140203907735759) (lf 14362173526)) (node (lf 811043) (lf 62128917192721) (lf 141304358969585) (lf 811043)) (node (lf 1925293) (lf 6241820749) (lf 3178833) (lf 1925293)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 123710025195735) (lf 3285391)) (node (lf 13892722831) (lf 12819292335) (lf 130857387475110) (lf 12215287862)) (node (lf 18924920850) (lf 7315529805) (lf 141303419314353) (lf 131956831289446)) (node (lf 56628540153895) (lf 50583239802900) (lf 3277077) (lf 56628540153895))) (node (node (lf 1543577607) (lf 97318524493969) (lf 9371954918371161194702) (lf 9664552976)) (node (lf 7674638247921714299016) (lf 6778691653) (lf 1941739) (lf 125356540198966)) (node (lf 990879889489084556) (lf 7449731143) (lf 2040021) (lf 990879889489084556)) (node (lf 6715398561535624495238) (lf 119311441649815) (lf 3326247) (lf 6715398561535624495238))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 141302345375905) (lf 16107405424)) (node (lf 5704425477) (lf 56630687883271) (lf 62129856897071) (lf 117661971955796)) (node (lf 1318945) (lf 6510223439) (lf 2089087) (lf 1318945)) (node (lf 128104984289445) (lf 8255168603) (lf 3227973) (lf 128104984289445))) (node (node (lf 1155085) (lf 136901614297257) (lf 55531914428452) (lf 1925283)) (node (lf 47832446984199) (lf 745549) (lf 140203773255855) (lf 139652339056726)) (node (lf 55528088969221) (lf 132505178595473) (lf 141304291852528) (lf 55528088969221)) (node (lf 1053944579064430754) (lf 121510733455517) (lf 3342673) (lf 1053944579064430754))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96239bc2d70769 0x96239cc0e90322 0x15a239dc0e9031a 0xe341db473d8aa2) (w 0x81e10381388e7f 0x1d062ae85310739 0x1d0e26282bf0901 0xd6a3a2c5310ad1)) (q (w 0x88c216815d00b6 0x10dc1e14747843e 0x123c29b82668e93 0x1d361fa844c8e97) (w 0x1d3e0318069000d 0x159a3a8c0fb022d 0x14cc132475389b6 0xc5a3abc5690eab))) (q (q (w 0xeda3acc42d0846 0xe341cf475b8a72 0x48c07181388ebb 0x1d86236848a8ebf) (w 0x9c23b1c6290bdd 0x14d423f47658546 0x1da615182748ecf 0x15923b5c429078d)) (q (w 0x1dbe1da876d8a62 0x17a3b8c2910ad1 0x164c2d44773836e 0x172430585f28b27) (w 0x9da2d4c1f3060a 0xd143b747758366 0x61c12c43418682 0x7cc2cb85ca868b)))) (q (q (q (w 0x169631285a48b97 0x6a3b7c20103fd 0x7fa36dc6850db6 0xe341d047778536) (w 0x1dee2aa85688ef3 0x15aa2e4c5c903e5 0xd44282477d89b6 0x4ae09583e68a0b)) (q (w 0x19aa3bfc745076d 0x9a23c0c17b04ee 0xa4413147838522 0xf961f2843e8f0b) (w 0x10fe0ae8155069e 0x1e1e3c285330ee1 0x17143c4c6250b15 0x1e242f8478b800e))) (q (q (w 0xe723c4c305000e 0x1e3e1f9878d857e 0x98a3c8c2910561 0xa2415347938a6e) (w 0x16523cac15d02ae 0x14d423d45958b2e 0xbd23cbc39d0b2f 0xe341da4799857e)) (q (w 0x1e762a8855c8f37 0x113a3cfc5350741 0x10ec2b647a186e2 0xb443cd86a48f47) (w 0x1e962a0843b0812 0x1b123d3c1650899 0x11423d4c6bf098a 0x1eb60b287ab86e2))))) (q (q (q (q (w 0x1e9624a87a50ad9 0x1ebe29582050a45 0x1e8e3d1853f0dbd 0x1ec629187af09ad) (w 0x15b43d9c34f05d1 0x12541d6805d056a 0x1e8e24a87a50f46 0xbe23d2c239039d)) (q (w 0xbe23dac07506e2 0x3c408d47b780ea 0x14fc2a086a28f73 0x1ef615f83a28f77) (w 0x1ac23dfc1650f21 0x1f0626184c50a4a 0x15743e082310f7d 0x150434f86b50aa2))) (q (q (w 0x6d41f984950926 0x1f0e29e86a88f83 0x162c00347c18f82 0x15043e047c58b1a) (w 0x1f1e0b2811c8f83 0xbda3e4c12502b1 0x1f3603a87cb857e 0x150429e86890d52)) (q (w 0x1e8c3dd87c105a2 0x1e6e208879a8f77 0x1aa23e0c07505ed 0xb443e047cf857e) (w 0x1f4e2e586228fa3 0x1afa3eac0f1022d 0xc8c2ae47d7857e 0x14f42a087ce8fb3)))) (q (q (q (w 0x1f6c3e886888fb7 0x98c29c839c8fbb 0x1f740da869f0522 0x15041f987db032a) (w 0x1e2e3c581f28fb7 0x15722e2c5c503e5 0x11ea3eec39f0a62 0x17c418247df8a5e)) (q (w 0x15dc3d686b08be3 0xfcc3ed85410d6a 0x49c1f347bb8f76 0xf1a3f0c4350fb7) (w 0x5a406247e381e2 0x1f9e04181428fcb 0x1d3a3f4c1250515 0x9d22c5c58d0b16))) (q (q (w 0x14cc2b4458d84fa 0xe723f5c7850e9f 0x161400347ed87e2 0x59408d45858b0e) (w 0x1fbe03a811c8b0f 0xeea3f8c0fb0771 0xa8c2ba47f381e2 0x11323fbc4090feb)) (q (w 0x3dc08d47f987e6 0x1ff609383168ff7 0xba23ffc28d04d1 0x1f4c27542e9856a) (w 0x1f4e2b285690432 0x99a400c50b089d 0x46a401c3b90a72 0x3ec401480580ea)))))) (q (q (q (q (q (w 0x15043dd86a2900f 0x2026091813c8f77 0x302405c0890181 0x48c06c480d8492) (w 0x15d2408c0e5101f 0x14fc3dd4813853a 0x2056093813c8f77 0x157206ac0d502ad)) (q (w 0xf043d94817898a 0x1d8c30143c1856a 0x107620e8763860a 0x1a8a3d9c37308a1) (w 0x15443b848198a7e 0x1aa240ec4111037 0xe343f8481f902e 0x208e217856c9043))) (q (q (w 0x1ad2412c4270ad9 0x1e8e3d188278a82 0x5740ac83530ff9 0xee23acc2b50eb2) (w 0xd2423147fd871a 0x20ae03a81189053 0x15e4416c5410d4d 0x1e8e3dd87a3104e)) (q (w 0xcae295832b0a49 0x1a92413c075039d 0x14d4245482f8786 0x2940ad48318772) (w 0x20d604e80c29067 0x50a41bc4db0ac9 0x13f40ff48398112 0x20f621283c29077)))) (q (q (q (w 0x15c241fc41f0785 0x11b42464841885e 0x16c02e82769087 0x211e0be8258908b) (w 0x16a2281c3510a05 0x123a424c4e509ce 0x14bc245484b8a6a 0x213e2a88564909b)) (q (w 0x21461c687cf0741 0x214e1bd842508d1 0x120242ac4d90ad9 0x124c13b4857898a) (w 0xdd417d48598792 0x274117485b80e6 0x217e168849c90bb 0xeea425c84b0771))) (q (q (w 0xb44247486185ae 0x21961e683c690c7 0x219e017803104b1 0x6fa434c0db108d) (w 0x21ae112826f00b2 0x21b637584db0dc9 0x1dba437c2d70771 0x14424e476f843e)) (q (w 0x16562ca800690e3 0x9da439c4270789 0x6f413b4875809e 0x21e604e815c90ef) (w 0x144a150c2a10eed 0xf1a3bbc37509b6 0x136c288487b884e 0x21fe26c857490fb))))) (q (q (q (q (w 0x220611c82370c85 0x312441c3750a29 0x11b42474885870e 0x93a444c2d7110f) (w 0x27c1ad42018402 0x13c02a80ba9117 0x223e15b803a911b 0x15c2448c5510acd)) (q (w 0x224e2998265051a 0x22560ff829d0ae1 0x1402435c17b10d5 0xad417545018982) (w 0xace15982ce85d7 0x70a0dfc17b037d 0x5ec0e041c382f6 0xb3e25f84d48383))) (q (q (w 0x141226ac4bf09ad 0x5e43b744d78982 0x140e26085028a0b 0x69a266c4b70999) (w 0x5cc0d541a782e6 0x6a60b981a88357 0x6020bac17504a9 0x12e4276418182e2)) (q (w 0x13b625c84ee84ab 0x13aa274c4b909d1 0x12ec23744eb8972 0x6160b8818488df) (w 0x1d620c1c1710305 0x105c1a044ef82d6 0x1d6625c88488683 0x1a3a3c2210e8d)))) (q (q (q (w 0x162400345918b22 0x1e2c780068b13 0x7ca2c7c5c103e5 0x171c0f945c18b86) (w 0x170e2e8817483e7 0x5d22e3c5d302e9 0x17b418241758baa 0x174e2f783048ba3)) (q (w 0xc122eac5f30609 0x184423743058bea 0x11be307846e8bdb 0x17422c7c6270b1d) (w 0x18a42c445d18c4e 0x170631485c08b13 0x16722e9c6290ba5 0x18942d8459d8c4a))) (q (q (w 0x16ee31285ba8b63 0x179a2efc6250bbd 0x18942e145e78c4a 0x16ce30f85b28b87) (w 0x7ca003c61f000d 0x182c2d041f38c3e 0x178630585e08b43 0x17f22f4c60b0bd1)) (q (w 0x182c30445ef8c16 0x164630585908be7 0x16da2eac60b0ba9 0x176c2d645b78bb6) (w 0x16fe2ed85be8b5b 0x6a2edc6d70035 0x1b5400d430f861e 0xad615a801a8beb))))))) (q (q (q (q (q (q (w 0x6a184c3090035 0x1a2c00d4315862a 0x1826368801a8bfb 0x6a305c6cb0035) (w 0x1b6400d460f8dba 0x187e366801a8c23 0x6a312c6b70035 0x1b3c00d46278da6)) (q (w 0x1a2e350801a8c53 0x6a319c6330035 0x6418b401b8c9e 0x193e33683168033) (w 0xc5a007c00f062d 0x19fc3274015802a 0x176e33f85da862f 0x17b22fac67d0be9))) (q (q (w 0x5dc23745ed82ee 0x17f633285fc88df 0x182a304c6790c11 0x1a1c307460b8ce2) (w 0x184634186108c1f 0x189230fc6730c3d 0x19ec31346258cd6 0x18a633a86288c4f)) (q (w 0x18ca327c6690d15 0x192400d462d8c5a 0x5400c86da8037 0x1272319c72b001e) (w 0x10ac00a4665836a 0x1314441466b8842 0x16a233dc23b0cdb 0x11f423f84b70646)))) (q (q (q (w 0x1a8616b86aa8d17 0xeec1ca82d90f89 0x136c35546b7876e 0xafc38c46cb8d62) (w 0x1b3e11d82b08d9b 0x7b4139829b0a09 0x1b460da84a703de 0x13c4369c1b50931)) (q (w 0x43c44682768dab 0x1b661ae80c48daf 0x1b7623e852f0ab9 0x1dbe1c8838f0f11) (w 0x11fa3c4c36d08a1 0x36c29a825902fa 0x1e2a424c3a3073a 0x9d2441c19b0342))) (q (q (w 0x3cc3e2488d821a 0x1dee206877a912f 0x22661b2836d0609 0x210a44dc0e30c15) (w 0x169c080489d833e 0x9840e745a7800e 0x12e428842618236 0x5c40e5489f896e)) (q (w 0x41406c48a182e6 0x229607181231147 0x169a453c0830c12 0x73c06f80dd008e) (w 0x22a6450811d0236 0x45a455c11104c9 0x992456c0f301ba 0x22c607988af84a6))))) (q (q (q (q (w 0xe72459c0db0741 0x103422648b587d6 0x10ec2b848b787d6 0x22ee23b853a9173) (w 0x11fa45ec53904c9 0x15d245fc3a110d2 0x1d413048c18876 0x1e261f887889187)) (q (w 0x17122cfc0070b3d 0x162e14782610b16 0x1452462c19f091d 0xdc417d81d108f2) (w 0x20c06248c780ea 0x232e29982629193 0x233603a82bf05f5 0x233e04b80890175))) (q (q (w 0x225a468c3430a1d 0x43c307489781ee 0x2356262847a91a7 0x226246bc3f308a1) (w 0x157422885530b96 0x644197820a91b3 0x7fc00780e90286 0x49c0928609114e)) (q (w 0x56404b809f013a 0x2294389867902ba 0x144c1a1844e8323 0x229e44f8899060a) (w 0x1444158821911b1 0x236e1f9889f098a 0x80430480db111d 0x88404b839f073a)))) (q (q (q (w 0x6440ae876f0162 0x5a4030806900c6 0x1afc45488a5021a 0x11342048507038a) (w 0xd9432b83770c76 0xa34228836d1142 0x22b42c540b18562 0x59446d82b10162)) (q (w 0x2c644f88a107e6 0x172c46c83ed114d 0x1454288836d0432 0x1b8c26281650562) (w 0x8e4450889f0162 0x64625e855c8163 0x8060c285910b69 0x231a058c5470161))) (q (q (w 0x2c605886f30472 0x1b6a110c197039d 0x159a1b2c1050216 0x7321b6c2110426) (w 0xdde031811b008e 0x1e5a2c5c38f0f19 0x232c1b6488f857e 0x1202453c211041e)) (q (w 0x17442fb48a9804e 0x217614f885c915b 0xa8c2b848c78376 0x2366013811c9197) (w 0x123a46dc4bb08f9 0x83c13448dd8a6e 0x5fc0e648df8422 0x64625b819091c3)))))) (q (q (q (q (q (w 0x136429486810b51 0x8c415485810ace 0x1a062a8836d0abe 0x5ce0b981710399) (w 0x157426184cb0d01 0x2c42208551081a 0x114419c835d0322 0x132c16287968d03)) (q (w 0x6442c5841c91c7 0x5ca2c5c4510672 0x238c2c5417380ea 0x1f0444e82e08b17) (w 0x239600082c30202 0x132c18d87df0ab9 0x32447280e091cf 0x95403a811d0236))) (q (q (w 0x16842c985e90c46 0xce40c885c90b96 0x594119817308a2 0x167e2cf80e082e7) (w 0x594340858b02e5 0x123a058c7a70162 0x83c42141738092 0x37c08e458b8426)) (q (w 0x11b423e468180d2 0xe8c162876e91cb 0xd0c24548e9873e 0x167c3f748eb867a) (w 0x236603488d891db 0x22e20b9c04702e5 0x14dc13248b98546 0x14ae278852a91df)))) (q (q (q (w 0x22a2478c46d08f5 0xc9424048a982fe 0x12e42b243258642 0x11b40b948f3897a) (w 0x113c19d856491eb 0x12dc46d48f78826 0x23e62a3866e91b7 0x1b9a47dc35f05f1)) (q (w 0xd7c2e888fd8a8e 0x167c2cd804905f2 0x46c08e80c901c2 0xfd40e4817f02ca) (w 0x166e1f988f907da 0x120247fc0c90b3d 0x164c08049018ab6 0x11fc23681ab0b7a))) (q (q (w 0xc03488d9039a 0xc47f87ee8007 0x5941bb83f311f2 0x23b2001c165100a) (w 0x2364480459381e6 0xddc00188050b26 0xfcc47c81650466 0xbea001c0b10b36)) (q (w 0x151c37140b186e6 0x166e00183f30b27 0x73246cc0630ff5 0x33c1cf48ed804a) (w 0x6141bb40cf81ba 0x17242e285910b62 0x1a0433b8711019e 0x594119880502ca))))) (q (q (q (q (w 0x5430440cf8b26 0x15721bbc00f0032 0x166c0674593899a 0x23dc14b40038006) (w 0x22842d485c10bae 0x13c42c140cf8562 0x15d22cdc5710aea 0x85441348f989e2)) (q (w 0x156447e82b1019e 0x742067c3f507da 0x33a481c17f00d2 0xc1f982b11186) (w 0x47402388fe819f 0x228645081cf0236 0x9e2067c165019d 0xc7c3cb4905821a))) (q (q (w 0x11c3b749078636 0x46c0e7839d096e 0xbec483835f0f2e 0x7440b8811d01be) (w 0x13aa484c075057e 0x104c2b4490b8c3a 0x240c03a88a0921b 0x12ec23d48a18006)) (q (w 0x13dc2b6490f896e 0x33c00189089223 0xdfc06040cf9142 0x59406748a1813e) (w 0x24260858608819f 0x3c4489c19504f1 0x98408d81cf0d7e 0x5941588075051a)))) (q (q (q (w 0x1d02001c0cf0006 0x1332067c31b063e 0x13aa48ac5d50c2e 0x21ac1e549178c46) (w 0x2466261852c90d7 0xac248dc2330b91 0x5430f491d8526 0x247e37c8019001e)) (q (w 0x15c22ecc5d9052d 0xe3c1ce49218542 0x249616182f69247 0xf12493c19f0399) (w 0x24ae078892985a2 0xbda496c3390899 0x1d9c1ce492f856e 0xe2a080028ecf))) (q (q (w 0x1752498c4f10ad9 0x17c2499c413081a 0x22d249ac413081a 0x10ec37748b5871e) (w 0x24e60868768926f 0xe22130c2610561 0xdbc22843898692 0x24f61b9844e9277)) (q (w 0x24fe260856d0e5d 0x3c44a0c2d10795 0x251617383c89287 0x251e1f984c50f2d) (w 0x6e07680ef0035 0x6a077c5530ab9 0xa443ab401b81ce 0x15b4115850081cf)))))))) (q (q (q (q (q (q (q (w 0x13dc3d847578ae2 0x252e04581429293 0x2536121809d0181 0xb824a7c0970175) (w 0x1c405849518bd6 0xbd419e844e92a7 0x162c158495586be 0x255e265847a8b17)) (q (w 0x16c40c049598576 0x91c12081fe92b7 0x113a4aec5271026 0x13c44ae495f91d6) (w 0x17862f0861692bb 0x98a30bc92d08a1 0x99a496c28f0346 0x17142c88897034a))) (q (q (w 0xcdc24549618b92 0x257e4af89638676 0xbd24aec4a712b9 0xb4060496585a2) (w 0x13c4293402d8186 0x10c41e14967894e 0x25ae082860892d3 0xe8a36ac4a70da9)) (q (w 0x12624b6c2c901be 0x1e8e2af84970f46 0x24f21e0c05b0781 0x8a4053493d82c6) (w 0xc44211815902ae 0x25be26d884e8453 0x21224b8c4c50a21 0x130c2414973857e)))) (q (q (q (w 0x21c6027887092eb 0xf241e3834f05d5 0x137416a848a92ef 0x25ee04480c492f3) (w 0x1eee24b87bb0931 0x16524bec1951111 0xc1435b80f501f2 0xd041a3497f8be2)) (q (w 0xd1e27082d30683 0x17c24c0c46d11a9 0x11fa4c1c1810b62 0x165c1d04985857e) (w 0x51c0a7813a8b2f 0x53e205844c828f 0xf741cf498787da 0x59408b498987b6))) (q (q (w 0x26360b684629317 0x5724c7c38708cd 0x109441440a5814a 0x26460e984989053) (w 0x264e27b842b0ae5 0x15ca052c42d0149 0x15ec4204995885e 0x26661be8468932f)) (q (w 0xd3e1e3834f0791 0x11424cdc3d10ed5 0x8dc158499d82ca 0x26861488566933f) (w 0x268e1ae83e908c5 0xf1a4d2c16d08d1 0x11ea4d3c3c300b6 0xa443a949a98aae))))) (q (q (q (q (w 0x26b608583ca9357 0x26aa4d7c16b08c9 0x1c408d49ab8aa2 0x1d1e3a380c29363) (w 0x4724d9c42f08cd 0xd342b949b580de 0x5ac231434d8696 0x10bc4d249b7880a)) (q (w 0x8ec1ba8512934b 0x26ee11c85129373 0x26f61c2808b0189 0x12c24dfc0750b0d) (w 0xbac1e149c1838a 0x27160ca81ce9387 0x9e24e3c1b503d9 0xd7423349c98546))) (q (q (w 0x273610b82549397 0xbaa4e7c4d90fe9 0x6d413b49d180ba 0x27562dd81aa93a7) (w 0x25222f7c5ef0b79 0x25262bd830706f6 0x182a4ebc75b04cd 0x1ba400a800f0032)) (q (w 0x276e14e87e893b3 0x2776124824303fe 0x1dce17380970ee5 0x69a4efc2950b51) (w 0x2786245848f042e 0x278e17c8115089d 0x4ba069c0d301a9 0x1d6c13240d58512)))) (q (q (q (w 0xd5c1e5412f81f6 0x112a1abc0a705c6 0x9140f5475b85da 0x19924f2c0790312) (w 0xd6428049e78946 0x12c1dc422d845a 0x1dfa280c0ff04ce 0x21ba3bfc2910822)) (q (w 0xafc33749e9871a 0x151433b847f0a8e 0x1dd20b8c17702e2 0x43413b4177821e) (w 0x19de3b683b68cdf 0x15ba3b6c1c50509 0x1dc3b9477589e2 0x27ae19182f48ee7))) (q (q (w 0x20da4f6c3710a25 0x10442b249ef8812 0x15ec2b849f18aa2 0x12641a882e893e7) (w 0x5c60b8866693eb 0x1992333c4d90a1d 0x13c43d149f793ea 0x27ee2aa853a93f3)) (q (w 0x27e24fec4110f4d 0x8c429249f9894a 0x1dce085877293ff 0x2522471c3f711c5) (w 0x5844cf49498626 0xd1e20b83469403 0x239a483c31d120d 0xfdc06748e7863a)))))) (q (q (q (q (q (w 0xd1e1b08346819f 0x280e1f583f10609 0x281627d842b0ad9 0x732503c38d0f19) (w 0x263a504c1a100c6 0x3d41dc498f8af6 0x283616b8a0b872a 0x1232507c3d508c9)) (q (w 0x84c10887938f26 0x284616b848a8423 0x3ec08c4a1388da 0xdde3898376942b) (w 0x69a50bc535073d 0x3d41db4a198082 0x174c301841a9437 0x11ea50fc72d143b))) (q (q (w 0x131e29a82bb098e 0x288607e825304cd 0x288e1fb87d90739 0xe7c1ce80270f15) (w 0xce417c478b82e2 0x289e2d78184944b 0x46406f80dd0401 0x8060b88075039a)) (q (w 0x8ba514c4fd0ae9 0x130441d4a2b89b2 0xb043b7483b893e 0x156c264839f0746) (w 0x109c1e54a2d82e2 0xe042028466945f 0x83c10b85129463 0x20ce15288329467)))) (q (q (q (w 0x28d602c805d0789 0x28de02680510789 0x28e62aa84150ac9 0x159a51dc16d02ad) (w 0x105c2d44a3d8eaa 0x3a51fc171082a 0x1f4a520c38306fa 0x5c43ac47d382e2)) (q (w 0x220e0b888828eb3 0x1612345c1710d15 0x5c4003458582e2 0x16260b88588800f) (w 0x16523b7c1710edd 0x5c43e2459582e2 0x16460b885908f8b 0x172a2e4c1710b91))) (q (q (w 0x5c42e245cb82e2 0x163e0b8858e8b8b 0x7ca2e0c1710b81 0x5c435b41f382e2) (w 0x23a60b888e88d6f 0x16a22d3c1710b4d 0x5c448d45a982e2 0x167e0b8859e9237)) (q (w 0x225a47fc17111fd 0x5c44b0489782e2 0x25fe0b8897e92c3 0x16a20b8c17113bd) (w 0xaec23d49df86be 0x16442e44a438b52 0x6d42518498948b 0x17142dd81a6948f))))) (q (q (q (q (w 0x2926208844c834f 0x6400780150c51 0x16541824a4b8e0e 0x99c29b848c949b) (w 0x7bc01881e8949f 0x294e104814294a3 0x29562e8860107f1 0x143a0c9c1930905)) (q (w 0x295e27085650672 0x296620b82d30769 0x12722ecc1f30bb1 0x17c252dc1b705ce) (w 0x13aa52ec40f0816 0x9fc13a4a5f8426 0x298e150857494c3 0x127a532c2b91499))) (q (q (w 0x65424f4a67836a 0x29ae241871294d3 0x2642536c4a10931 0x125a0efc4c103be) (w 0x2646260849900ba 0x13040de8845093d 0x29c62a8875294df 0x1c4c539c5450d5d)) (q (w 0x29de0cf81ce94eb 0x29e62f8804b0f89 0x126a53dc2d705e9 0x209c34b4a7d85a2) (w 0x12640ca81b514ff 0xb443f94a818982 0xeda3f9c49f04f2 0x151c3744a8381fa)))) (q (q (q (w 0x2a02543c38d150b 0x7ec4c881bf0462 0x1e524c8c4c10932 0x29aa544c05b00ae) (w 0x29ae25f82b7057e 0x209a3fbc4c10fed 0x2a143574a8b832a 0x2a3e03a8696951b)) (q (w 0x2a3c548ca69039d 0x1f4434b82310982 0x26442508713057e 0x1a5c0fd81f7049e) (w 0x2a3e2a386ae9323 0x119a4c8c9911519 0x8c41584a938806 0x145254bc28d152b))) (q (q (w 0xb443cc4a99898a 0x2a6e26086d28f33 0x197407480e30bb5 0x74c0eb81b704b2) (w 0x22f43f84a9d9322 0x1262550c0fb153f 0x1cba54ec4c1153a 0x130414682910aea)) (q (w 0x2a7654e86ae9547 0xad41738aa10df1 0xb4433f873b01c6 0x127c35782590cba) (w 0x78c0ed84c103be 0x77e5518991153a 0x274c0ef810d0d85 0x77c3618a9b03c6))))))) (q (q (q (q (q (q (w 0x29bc1744a9d9322 0x2a6c24f81e3153a 0x13040ef86c3036a 0x26420efc9910626) (w 0x3ec3614a6f93a6 0x26440f183bb14de 0x77c1e082d10812 0x17424c82e70df2)) (q (w 0x17042dc4a6f8982 0x11c2718a9d8352 0xa443f580e70ad6 0x10240e28485096a) (w 0x2644253872703be 0x39c21d872e81cf 0x10ec0ef4aa383be 0x2a943c3872e954b))) (q (q (w 0x12640ca81df0812 0x21623c3caa30982 0x1e1c3618a9b03c6 0xf0453782e9077a) (w 0x77e0ef89910626 0x1cba1dec4c114cd 0x7dc24d883b01ce 0x1b0c0fe867f0982)) (q (w 0x125a073c991077a 0x264426080e703b6 0x24b42d440e783be 0x14bc2aa831f12c6) (w 0x1d4c43e85130a66 0x1c7411884b509b6 0x28420edc29101ce 0x77e26d87530a5e)))) (q (q (q (w 0x1c74320824b0e4e 0x258c17a41fd81ce 0x230439743c185aa 0x109c2ba467f8522) (w 0x25c17547878982 0x216621785749077 0x9ca460c18d0bb5 0x1514389499184f6)) (q (w 0x40c08485da94cf 0x29be13d82770e76 0x1dc444884e7147d 0x154453786c30522) (w 0x2a8e073871d096a 0x221c552c3b304d1 0xfcc1f7841a954f 0x97c1dc878b05ba))) (q (q (w 0x68c25a853b04a6 0x2aa6073871d034a 0x1e5c23e82c90301 0x180c55485570ab2) (w 0x68c2e285c10b62 0x1c7423684b5154e 0x1c740e2873701ce 0x1fe4383455981ce)) (q (w 0xaac2ba8409085e 0x1cbc2608559051a 0x19745518a6f0d86 0x151c54386e911c6) (w 0x3c443745598d5e 0x2a8e012818094df 0x1abc53385590df1 0x1304146867e954f))))) (q (q (q (q (w 0xb0c0c0847c8cff 0x5841bc88d5098a 0x16c40e288e702ca 0x12d42e085f90b8a) (w 0x144428a84df09ba 0x1c1c2bd8727098a 0x8c421d893f02ca 0x1cbc073871d08da)) (q (w 0x8c433f82b1127f 0x2aae0b086409553 0x76e0ed87270496 0x8c433f82b11552) (w 0x5dc46081ec9553 0x9ec13b810704f6 0x1abc5338aa90d86 0x1dc5554177954e))) (q (q (w 0x96432e80e30bb6 0x1b0c33f82b110ce 0x5dc0f081dd0cde 0x5de11886af154e) (w 0x9c20eec4c11049 0x150435741e1821a 0xde4236896283db 0x1f1424185fb0e26)) (q (w 0x5f401482b70636 0x73c0e882f70342 0x12fc03a8a0d0f6e 0x39c38e82d70462) (w 0xde42e085f88bf7 0xbdc17d82d5019e 0x7440cd817d14d6 0xf343748075039e)))) (q (q (q (w 0x8c425a85fb0df2 0x66e073871d0e0e 0x10a4460c9a71385 0x1be24e1c0e70626) (w 0x1c1c0cd89c30bf6 0x934054824f0a0e 0x5dc34b81fb03ee 0x67c46e87848337)) (q (w 0x32401285a68bf7 0x74408d811d0342 0x59403a8a77039e 0x39c38e8697075a) (w 0x686118819b02ee 0x4740e8802512fd 0x13940b280750e9a 0x1cdc29883930aca))) (q (q (w 0x66c0d086f90822 0x39c38e8231096a 0x9e20cdc1770d2e 0xac408d828d01e2) (w 0x1a5c118816500ea 0x15ec29141a182ee 0x237625f84c1070e 0x684361819f104d)) (q (w 0x39c38e86970462 0x66c39788dd0e0e 0x7dc0bb824d049e 0x3fc425417783f6) (w 0x13042b7419b85be 0x9360b282b08343 0x68611881a1051a 0x15d446ec4090f41)))))) (q (q (q (q (q (w 0x2a5414687270982 0x5dc0d0851f02ca 0x270e2d885c48343 0x29ae2a983ef0ab9) (w 0x2a9e14684c110b1 0x15e428f8a73095d 0x684383817701ce 0x21061518840895f)) (q (w 0x1304554c28d1329 0x1c1c25788229557 0x1b0a0d0c4c10342 0x786146829103c2) (w 0xac2257c10d0795 0x7ec1758a8902be 0x96c07382310626 0xf2c0d0872f0522))) (q (q (w 0x1cbc1488a94955b 0x1df43934a958342 0x2a540b386410496 0x1c7420484290e0e) (w 0x684397829101ce 0x10243f5477d955a 0x1df434b819f155a 0x1cbc14880e70e3a)) (q (w 0x67c134477d8342 0x1a5c0ed82b0952b 0x8c43be80f1152a 0x1cbc14880e70e3a) (w 0x1d40e841db8342 0x2a5653984b08efb 0x2ab60f6817701ce 0x19ba557c28d1209)))) (q (q (q (w 0x1b0c0bb8aad03c6 0x2a1c43741db83b6 0x39c38e827701e2 0x1ba2337c1db0df2) (w 0x10543ac8a931446 0x154439e88910812 0x57c0b2865d0e0e 0x29bc13c828d0562)) (q (w 0x39c38e8231150e 0x78c12785210a3e 0x1be433781fb03ee 0x684397817703b6) (w 0x7f437c45218d5e 0x944054824f03b6 0x68439781f703f6 0x1cbc29086c30522))) (q (q (w 0x156438940a98342 0x76c37c81770956 0x2a943f540a98152 0x1a5c0cf82910bf6) (w 0x1c7429086c30152 0x1be40d0872f01ce 0x7640e040a983b6 0x9bc0e14177809e)) (q (w 0x172c31141a1946a 0x76e16b86f883b3 0x1b0c06d87d504e9 0xa3414886af04b2) (w 0x74c0eb82310562 0x1c9c125864102c2 0x65453a884309b6 0x7f6073871d0152))))) (q (q (q (q (w 0x8c4054819514fd 0x24fc53341fd83fa 0xa3412782b10d5e 0xf540ee87870af6) (w 0x15240fd823103ee 0x1c1c0fe872f151e 0x1e1c0d0887284a3 0x274416b86f9084e)) (q (w 0x65418981fb110e 0x1cbc073871d0152 0x29d4128870703fa 0x7f626f85a88343) (w 0x96406d83f30f79 0x29cc3898a8f0dd2 0x74c0eb86af0342 0x158c22641d38152))) (q (q (w 0x172c3118a0304aa 0x141c0b282b10432 0x7ec0fb81d3049e 0x2a3c3748231096a) (w 0x6844438843067e 0x39c38e8a730e26 0x281a054c0a9032a 0x7b439540e787e6)) (q (w 0xbb428940a98152 0x74e15f87788343 0x75e20882910ad5 0x7de4f085910b79) (w 0x29c2127c3ed0eb1 0xe341ce4251851a 0x148648187c484df 0x5742acc05705d5)))) (q (q (q (w 0x1cae013859e8cdf 0xbe23dec2bf0741 0xe2c03881dd03b6 0xd74189830d0c82) (w 0x776035889683b7 0x45a186c3c50df1 0xfcc4b9438b81e6 0x21ce0c0847e8fab)) (q (w 0x24fe20984e50ac9 0x11444b9c3f31519 0x23fa537c165146b 0x2a1e16d8a7f804e) (w 0x1304293835d14dd 0x29be39380a9097e 0x22d44b6898308fd 0x256425a83f3057e))) (q (q (w 0x1c4c236895f150a 0x59439381c50956 0xfcc5434aa58d5e 0x1d422887b705f6) (w 0x154c30c8592950f 0xac411985a90b96 0x11342048575051a 0xd7c25a84c112e6)) (q (w 0x46c08e8a8706d2 0x1a5c258807508e2 0x5942428a6f154a 0x25ce0f684410b02) (w 0x12fc4b3835d1469 0x1eda537c1650152 0x149c24b835d05a2 0x2a1e05484bf0982))))))))) (q (q (q (q (q (q (q (q (w 0x1fe40ca88e10b3d 0x1b0c15187f70fe6 0x1abc00180fb01f2 0x32454384a10e26) (w 0x1a5c03a811b023a 0x16044b9871d14de 0x1c9c260844102ca 0xb5c18647f383da)) (q (w 0x1e52186c2f905a2 0x3ec37c8a5b014e 0xc3438e8a9b0d86 0x1c40b0811b01e2) (w 0x117c22e83870c82 0x1304293835d08a6 0x2a425f831303f6 0xf3423140a78af6))) (q (q (w 0xafc54241fb8852 0x2912189c2fb061b 0xa4444888b109ce 0xb544c14453896a) (w 0x21241f782f508fe 0x9ec2a386e9057e 0x1ac03284530d86 0x25640e284b50626)) (q (w 0x7ea189c6af08da 0x16d40c0445f8806 0x37c23f85910fef 0x23d42a386e9057e) (w 0x11b408d811d0192 0x2782424c6af0e26 0xbc422983790bde 0x2564035807100ca)))) (q (q (q (w 0x1c4c424846d12c6 0x17be1f7892288a7 0x10541da4849857e 0x117c37c82d70726) (w 0x17e42e988490dd2 0x57c0b0865d06f2 0x2564189896308a6 0x12ac38e871308da)) (q (w 0x714053851d094e 0x1c1c2bd872f096a 0x32452240a78e4e 0x4740258293004a) (w 0x209c15881d10236 0x1edc320823702c2 0x1d425a835d070e 0x14762c7861288a7))) (q (q (w 0x149c0f684851529 0x1c1c397869708a6 0x12fc26087270152 0x124161859e8bf3) (w 0x1d43db82fb119a 0x246c41348e18192 0xb8424f85e9032a 0x1c7425a84c1075a)) (q (w 0xecc37c45e985a2 0x12419b85e90fa6 0xc343e045e9896a 0x47435788e10bd2) (w 0x128438985510236 0x2a422985270e3a 0x1d425f84c10e4e 0x1abc4668a84861b))))) (q (q (q (q (w 0x149c38e84a10e26 0x114c25f84c10152 0xde22f4c7070e4e 0x1f0419b88e1915a) (w 0x248e25a82bf1092 0x1f4c1bc84151159 0xce42b248ad896a 0x117c37c88ad0676)) (q (w 0x17a447389230dd2 0xc340af81610cba 0x17e438e84a10e26 0x29c34b84530a4e) (w 0x1c1c2bd872f0aa2 0x2a425f84c10fe6 0x40c40840a78e4e 0x117e06e8118861b))) (q (q (w 0xb260bf82c908fd 0x19022f4c2df110d 0x5940b08707070e 0x8dc55582b08bf3) (w 0xe1c22986410e5e 0x12fc26085290bf2 0xcf42f844538152 0x114422783ed07ea)) (q (w 0x9c3e284530e0e 0x46c08e80490192 0x12d43db807505f6 0x130429485f906ba) (w 0x1cba229c0a9097e 0xd741c381db0626 0x12ac38984a70e3a 0x149429484530d2e)))) (q (q (q (w 0x1c9c25f84c10152 0x76c51a870683b7 0x29c294835d0bf2 0x1c9c05484bf0982) (w 0xbec1908450814f 0x85c2e540a986d2 0xc4e1ed873c83b7 0xaac27188e70b52)) (q (w 0x144428a8a570aba 0x114e2a884b5098a 0x224225fc2ab0e79 0x114c53a45f98a12) (w 0x114e05386970472 0x21f438e84b31501 0x29c2838471098a 0x1abc3618a6703da))) (q (q (w 0x8e422982b10522 0xbea229c0a70d2e 0x6743e2472780ea 0x8e428a47f38b8a) (w 0x2166151885890fb 0x22b605384c514e9 0x16a2491caa70e5d 0x73c3618849032e)) (q (w 0x1c4c2ba80750546 0x12d42608a73019e 0x22b428a85110676 0x1cbc34b80a7085e) (w 0x1abc2a386e908a6 0x29c34b82390e0e 0x154c1ed855c915b 0x13042c1856e92e7)))))) (q (q (q (q (q (w 0x1104229872f0a0e 0xa3405381ed115a 0x113c1f6889888a7 0x3e42ca4a35889a) (w 0x114c1264a5b81ea 0xfd42d44453915a 0x1a5c11c8452915b 0xb441de4453814e)) (q (w 0xe4c41b83b50e3a 0x1a5e22980a70aaa 0x14bc07c81a70919 0x29be26d88370cee) (w 0xed41a384c70b51 0xef452382d10e26 0x130434b8a6f0e3a 0x114c0e280a7096a))) (q (q (w 0x9ec13a469784b6 0xa4c34b86c294df 0x1a5e38389231036 0x1b0c42cc4c110b1) (w 0x1a5c39e812f0e5e 0x9ec35746978e0e 0x20dc38e81b503c2 0x1cbc2a880a708a6)) (q (w 0x1be4383828d0f0e 0x216439741e18d2e 0x784383873d0f0f 0x248e33f86f883c3) (w 0x29ce0f086c30d2e 0xe842ed80db0fcd 0x19041f485350ee6 0xafc33d855d11aa)))) (q (q (q (w 0x299c0538453098a 0x1abc32e816b114a 0x190615f88d48bb7 0x65424c84a30e26) (w 0x176c299852f04c6 0x176e22980a70982 0x299c320c46d0c81 0x1ba42ed871d0d5e)) (q (w 0x176e36180a7151e 0x78434b86f90e0e 0x5943d041e194e6 0x1fe20f0c0a703c2) (w 0x104401465d82ca 0x1c7234bc0fb0086 0x165416882df077a 0x44406e80df0ffa))) (q (q (w 0xfa450743bd88a6 0x288c18283bd0eba 0x15fc2a88417082a 0x141c25a88590e5e) (w 0x7b405381e10812 0x57c37c838d072e 0x288c53c8268877b 0x12d42a88291082a)) (q (w 0x78419e80fb071a 0x2872374c0df01ba 0x131453347e7896a 0x299e05381e112e6) (w 0x288c2c485330a01 0x1ba420d87e70c06 0x7841c687f1067a 0x140653380df01ba))))) (q (q (q (q (w 0x1654129812101a1 0x1a5c01183050b5a 0x1de43ae8a1507ee 0x3ec3f8833d0a02) (w 0x78425a83bd0d86 0x1be4533838d0e0e 0x4860c0848081a3 0x1574182839b0b6e)) (q (w 0x71425a8551082e 0x131406f81e108a6 0x238c5338787014e 0xef635785450e26) (w 0x143c3aa82190b91 0x17c406784c91446 0xcf434b85910f8a 0x1b0c07d87f10236))) (q (q (w 0x12d406e80df077a 0x1abc533838d03c2 0x105c39743bd814e 0x8c3e285f110b2) (w 0xfdc36180f501f2 0x1d743a88117023a 0x299c06883bd0ef2 0x1be438381e1096a)) (q (w 0x143a068ca8d0d5e 0xef6264855d063a 0x1cbc128c2510e39 0x43442c89d314de) (w 0x140622980a704f6 0x1404361867f0bb5 0x143a068c0d10e0e 0x4344324501898a)))) (q (q (q (w 0x34606886ae8b5b 0x4344e9825114dd 0x946053845304f6 0x114e0f084111245) (w 0x29c25a88ad0f59 0x3440f08413081a 0x1b0c229856709c6 0x154420886f904a2)) (q (w 0x94605380d103c2 0x94439785830ad9 0x78420485070982 0x7b405380d10882) (w 0x34614985c8814f 0x1d4a053c0a70d5d 0xe3451141e1909a 0x9460ca826883db))) (q (q (w 0x277a229c52f0919 0xda422844b587da 0xfd449d44c187ea 0x66e0d2819a8bb7) (w 0x19fe10a82190919 0x1abe0ca817d03cd 0xe72361c2c10745 0x59c4cf46e985de)) (q (w 0x1c1e02b81568df3 0x1c4e03180f90231 0x144a38ec04b039d 0x1822397c3430672) (w 0x1b3a3bcc0e901c6 0x8542e4478782c2 0x3e415881cf0b22 0xee23f3c1110226))))))) (q (q (q (q (q (q (w 0x213652d859505be 0x216606784c90a29 0x57402a82270381 0x89e0b589c90546) (w 0x22b632689c90cc5 0x171e25e85c70a75 0x248e06e80df1489 0x213a113c42f044d)) (q (w 0x10bc4c7493b867e 0xee4031871c93bf 0xc1238eca5b0b2a 0x243c3e082d307de) (w 0x233415f878d120e 0x37406f838d0e3a 0xa8c2bd857294cf 0x171e25d85c694e7))) (q (q (w 0xe3407c80071246 0x29d611980dd01be 0xb4c2ca85ff06f1 0xafc48387c105b2) (w 0x141c06e80df119a 0x1f9a2ffca67046e 0x3e400385c714ea 0x37c1c6873f14cf)) (q (w 0xe345334a7581ba 0xc12533c0dd01be 0x1c7415f8849121e 0x238c06e80df071a) (w 0x18c157811a94f3 0x8cc39285c50f8a 0xee419e8a790472 0x37406f838d14ce)))) (q (q (q (w 0x17fe0e985ff14ea 0x113419b83eb0be1 0xe3422783b50e9a 0x29d6483845087d7) (w 0xfac2078a5d1406 0x296c3e280070b8e 0x20140b2838d01f2 0x37406f85ff02ca)) (q (w 0x212418245ff83a6 0xe341da82d314f3 0x1a5453c4a818d2a 0x238c54083b3144a) (w 0x74c06f811314b6 0x165453c4a258bfe 0xcf447182d914f3 0xe34512873f0772))) (q (q (w 0x74c34a80dd01be 0x243c53c45ff8bfe 0xcf446682bf120e 0x73a512c0dd01be) (w 0x6740318269055a 0x1fc40e98a2511b2 0x67607d873f071a 0x1e341ed88e30609)) (q (w 0xe343f8833d0b2a 0x37406f80fb0e7e 0x17fc0ce869503a6 0xe342ff87f105b2) (w 0x74410781aa8bff 0x296c50141ab839a 0xe7c222840f022e 0x12c0e64a25871a))))) (q (q (q (q (w 0x2a0607c80630772 0x16d4542c1850355 0x164403a8a878b72 0x3e407a80fb0b12) (w 0xe8416b82c1151b 0x2a3e39f838d076a 0x2a1254ac91b0fcd 0x16442dc85b505ae)) (q (w 0x2a3c06f81130b12 0x3e407a80fb0bfe 0x2a161c683b50e7e 0x2a361da82d71519) (w 0x171c3db83390609 0x3d407d8a5b000e 0xabc0e84a8f8766 0x2a3c34080230052))) (q (q (w 0xe844c487130642 0x2a3e542838d073e 0xa40e882af0d01 0x2a9628787249537) (w 0x2a52415ca8f1055 0x3e42c880070b8e 0x37406f838d01f6 0x6145404a8f9056)) (q (w 0x2a9e2db8595152b 0x171c2d98a95000d 0x16ce18e8726800f 0x3745538007060a) (w 0xee419e85ff01be 0x2a141ed838d151e 0x16ca003c82b0736 0x26822d9c82b0736)))) (q (q (q (w 0x16cc18284bd0972 0x18341dc833d0836 0x37c06e8a8f154e 0xf6c1c685ff1056) (w 0x1c9a003c007150a 0x20ac1cd80070886 0x16445434007950a 0x1d416b82d90b12)) (q (w 0x171e15c83048b67 0x37c06e85b30771 0x12e42e345b3871a 0xcf420a8291147a) (w 0x17222e3c38d0772 0xb642c88201032e 0x16cc2e3841b0606 0x183454283b9067a))) (q (q (w 0x37c06e8a8f154e 0x1c1ce85ff1056 0x1e54789bf071a 0x1a42181c4630e09) (w 0x1e00385ff0a8a 0x171e1dc82ef0231 0x289422280230239 0x11161c683a1073e)) (q (w 0xe342e3c5c70741 0x28f424482688bff 0xc1416c85949057 0x2a1e3b486b4944b) (w 0x74c5464a8f8d3e 0xc120e9c38d0e7e 0xd7419c815f0606 0x1d43db83d5023a)))))) (q (q (q (q (q (w 0x10241d683b314b6 0xfa44c483970bfe 0xe341cf83a10642 0x299a181ca850a92) (w 0x16440ba45ff833a 0x11e429d8a8102eb 0xf7c4b9839d08e6 0x1c72533c38d07b6)) (q (w 0x299c18285d51236 0x238c2ff83b9067a 0x1ab406e838d033a 0x17fe0b58a0e833b) (w 0x105c2a881ed0609 0x8e43f3471d882a 0xbfc4b984cd0b66 0xe3406e8aa70c32))) (q (q (w 0xcf419c87b68b67 0x1c7430685b30836 0xe3406e819d154e 0xc0c0038a850d5a) (w 0x1e2c0cb82008b67 0xcf420d83db05b2 0x1c742d980fb0fe2 0x674553860d0d5a)) (q (w 0xc0c06e8007150a 0x2a6c1d0419d871a 0x674034838d01be 0x74c0b28680833b) (w 0x80616287ec83a7 0x1f14356811107d5 0x3d407c81d301be 0x18c2c341d38e7e)))) (q (q (q (w 0x297418287c514b6 0x37406f840b081e 0x8040e986ad088a 0xc6c4ce4201871a) (w 0x2a9c1828a03073a 0x111406f80dd0402 0x102c207838d0d5a 0x6760ce800703a6)) (q (w 0x283a003c0070d12 0x6140e541d38af6 0xb041698a4c8403 0xfae11c889e8607) (w 0x1712222c5450e21 0x6f424e45b393aa 0x1fb600f88ec8fcf 0x23b600f802503a1))) (q (q (w 0x14ea4eac8e105f5 0x143a25ec4bd0976 0xc12501c337067e 0x25c02f4a4d8aaa) (w 0x1284278849694cf 0xfdc1f785f09503 0x2a36299855c950b 0xed41f9875b0739)) (q (w 0x1540e0475b871a 0xae416c830280ab 0x5741ac8574952b 0x2a6e2bd88ca86b3) (w 0x1242536c4f114d9 0xfac3924aa7833e 0x22be07e88ae9557 0x1ad43558a6d0d61))))) (q (q (q (q (w 0x7c17d4aad8d52 0x2ace19c82f49563 0x13ba0ffc0a703fd 0x29c3d844ef814e) (w 0x141605385048f63 0x2252150c0a70541 0x29c3684895814e 0x3e053800e8da3)) (q (w 0x6200ac0a70029 0x29c3354019814e 0x2576053895c8cd7 0x2772490c0a71241) (w 0x29c52049dd814e 0x29e0538a629483 0x193a12ec25d0a75 0x4241384a63801e))) (q (q (w 0x2ade14785c8956b 0x1b720cec1c50339 0xafc48746dd908e 0xa3c0f98606908f) (w 0xa9444a4ab98836 0xb7c0ba4abb8ae2 0x17a40ba42df8ec2 0x188c16f8255042e)) (q (w 0x25b41cf80cb109a 0xb7e236838d0a76 0x1b722f4c2d10771 0xce446846dd898a) (w 0x23462628973143a 0x298a559c33d1565 0x2afe00c8abd802a 0x120a560c5450cf1)))) (q (q (q (w 0x2b0e255818b099e 0x2b1617e82ff0835 0x2132563c2a503fd 0x21361c686ab01ba) (w 0xac43e280ff11bd 0x2b262e4828f115e 0xea4f0c17313c1 0xaac3aa4acb8106)) (q (w 0x10c1dc4acd83da 0x37452d811b0b2a 0x1afa567c38d02ca 0x9ec0034ad18a8a) (w 0x2b3c18d830495a7 0xe341ce8027133a 0x151438c4acf8eba 0x103c2058ace95ab))) (q (q (w 0xe7415f8ad0959f 0x1ba41dc4ad7871a 0x172c2f646e9871a 0x14ec1478473090e) (w 0x2b6606588af1442 0x2b3430285f31591 0xbf401380fb0836 0xbf61c6839d05fe)) (q (w 0xce41dc811305f1 0xcf43f84605867a 0x1332566c38d1593 0x185410b8a790342) (w 0x9a402587c50f16 0x1ba408d82ab055e 0x25cc07d83b915b2 0x6865668a1d07be)))))))) (q (q (q (q (q (q (q (w 0xe740138acf15ae 0xe7415c875d071a 0x1ba634f8615871a 0xe7c1ce80270341) (w 0x68656786e9071a 0x2b3c0d082fd0d3d 0x6861c68615073e 0xe3456786051439)) (q (w 0x143c38a42fd8eba 0x2484053857b09b2 0x1c643808259030e 0xb1418d83231582) (w 0x1024003854505fa 0xe743ae80db159e 0x29e0d08ad3071a 0x46c15582af0435))) (q (q (w 0x13a40258043008a 0x3e430e85c50772 0x11cc29d81750b86 0x9c06d86dd05be) (w 0x1d7406e838d073a 0x4240818608808b 0x63402287190ed2 0x151412c825b000e)) (q (w 0x25cc3ae80db15a6 0x684053830107be 0x29e0da8278808b 0x3c4355821b8546) (w 0xcf41a183b90ec2 0xe7456782c5143a 0xe3402286b5000e 0x183456242df8342)))) (q (q (q (w 0xb444f3884d0603 0xee452d830089d3 0xb7c17e86a909d2 0xe7401381a1159e) (w 0x1c022875d071a 0xe7423887ce85bf 0x1aaa17ec045071a 0xecc4f384e990de)) (q (w 0x1816354838d05a2 0x11bc15882150921 0xbe429d82350a12 0x16440ba878b099a) (w 0x44408980f90c32 0xbf430283b914b6 0xbfc1ef897301ba 0x68412d800705be))) (q (q (w 0x1d741c6839d004e 0x5843154045808a 0x3fc16c83b88343 0xb7e236847e81ff) (w 0x15ca17ec2a51451 0xfcc02243df89b2 0x18163f8864c88df 0x74c36288d115a1)) (q (w 0x10242a486bd02d6 0x287419e86050fe2 0xfa41c683ad072e 0x11bc02283f707b6) (w 0x18561fb8a1c8c0b 0x3c450e833d0ff9 0x1141fb83db0ed2 0xd14150462b95a6))))) (q (q (q (q (w 0x1814237862a868b 0xf6c1f986148c0b 0x1856410833d008a 0x2ea315c16b0c95) (w 0xf6c50e46e9813a 0x23223fec0450f17 0x25c32780791482 0x5640ae8123024e)) (q (w 0x8ec07882a30c5e 0xcf439783b90462 0x5ac0e986b10ffa 0x15241c683ad072e) (w 0x67434483e90812 0x11bc35386150d3e 0x1814022864b07ee 0xb444f386a088df))) (q (q (w 0x1ff609281fe8c0b 0xa6614f829903fd 0x274c391876115a9 0xcf41a183b901e2) (w 0xe3435a8ad3143e 0xfdc0ce869d07b6 0x11bc364804507e6 0x3ec39f40458c2a)) (q (w 0x1856022875a88df 0xe823adc3510ad9 0x1da435e484d952a 0x1b7436248d181e2) (w 0x36c2bd876915a2 0x1cfc07888d10eba 0x9640c388948dbb 0x1c2e4820d085e)))) (q (q (q (w 0xed4024859101b6 0x3241c6839d004e 0x1cfc07887810eba 0x1cfc30a88d10dba) (w 0x234439f46dd808a 0x144c11a89228ebb 0x296c1828337067e 0xe341da804901be)) (q (w 0x3d442687818e7e 0xe341da873f0d8a 0x213639f80f10ed2 0xeb4326842f0bfd) (w 0x21343b488d18af6 0x15241cb83f707de 0x1d7439f80f107d2 0x1b7630a80450dba))) (q (q (w 0xed43b281b50d41 0x1b7434f873f01e2 0x1e0038045071a 0x1e021f0c55307c1) (w 0xf842e2823510b2 0x37c3e285ab023e 0x3d41cf83b50092 0x2a5236ec38d0e7e)) (q (w 0x1f142d5811f07c2 0x1241cf839d01be 0x1cfc07a838d076a 0x1e0418183a0823f) (w 0xfbc46886c50607 0xe5c08f83e907ee 0xe341da80490a92 0x2b4c35e873f01ea)))))) (q (q (q (q (q (w 0x1b744f986b0823f 0xc0c35843e1885e 0xfbc325816b03a6 0xa8c1f083e907ee) (w 0xa0c35380f5085e 0x1cfc1da8049023e 0xe341d68397000e 0x11bc30a80450a92)) (q (w 0x154c29d4007808a 0x74e542839c823f 0x2b4c4e982d70e45 0x67434e80f10d6a) (w 0xe341da846f0d92 0x1e00380450e7e 0xac2022c4df0a25 0x6a2181c28f046a))) (q (q (w 0x288445783e1842a 0x16ae1608a6488df 0x13ac1d0836b1561 0x174c2c48623058e) (w 0x85c0d485b90b7e 0x1fac2aa833f0912 0xa443b880fd0ad6 0xe341da8049033a)) (q (w 0x18a207ec0070e7e 0x16520cec1030212 0x171c0d4c0dd01be 0xe341dc871d05b2) (w 0x16ac1d042c7800e 0xe3438e81a90b7f 0x3d40038417082a 0xbd2163c2c701f2)))) (q (q (q (w 0x138c2b345c7863a 0xc1406f8a5a8c2b 0xe742a881ed07de 0x1c39f838d0742) (w 0x7b6003838d14b2 0x296c0ba85ed13f5 0x3d416082bf152a 0xed402482d703da)) (q (w 0x1c163873f071a 0x291a003c2c701fa 0x119a07ec9e70a06 0x1f240ff41ed86f6) (w 0x138c28842c78532 0x17b63ac856a8a07 0x1a7600382bf0889 0x1ab434e890f0889))) (q (q (w 0x15043424007800e 0x20b4385469d8cd2 0x42408186da8dbb 0x1d7614c82748e3b) (w 0x150438e8259030e 0x23c09c47818e76 0x9cc14c87eb829a 0x20b608481030c9e)) (q (w 0x3c441681b509d1 0x1c0b5869d071a 0x44c2d582f6905b 0xe3416b84e901f2) (w 0x1aac06e8417082a 0x1a743c0882d13a6 0x1272426c00701b6 0x198242cc4a913ea))))) (q (q (q (q (w 0x27d632588d18a82 0x1c36e8007109a 0x15e4465484d8822 0x1a743c086b30d6a) (w 0x7fc06b828a93f7 0x96439d81870db6 0x29bc13981ad0366 0x1d8206bc735068a)) (q (w 0x12720d6c6ab0d42 0xa2e2548859108a 0x35a1a2c00713f5 0x27a435540d78a82) (w 0x2a1c13980f1036a 0x1a7406b86b50546 0x1c46849fb800e 0x36c42689fb0c96))) (q (q (w 0x1e0634e8780909b 0x1c330800701b6 0xa3453049fb8a82 0x213406d882d0e7a) (w 0x20b600389fb0d66 0x199250fc6a10f35 0x1e6c1688a1f0952 0x27ec359882d0d4e)) (q (w 0x1e6e4fd864b000e 0x1c468800701ad 0x10bc1a240d781b6 0x1a9a1a2c6b501b6) (w 0x35c1a2882d8cba 0x1c34e884d0f36 0x1a743cd80d70c96 0xfcc52440d7800e)))) (q (q (q (w 0x1c3c0434582ca 0x6cc38e82768d3b 0x1a7407180e90db6 0x1c330469d800e) (w 0x1a762a0869d0f03 0x56a3cdc4110e7d 0x14f4428484d845a 0x1a7406b80070d66)) (q (w 0x9fc13d86b281af 0x191206bc00701ae 0xfa4503469d80e2 0x27ee0be874291a3) (w 0x18ca27ac4f50931 0x28c41bd8a1f87fa 0x962514c46908ca 0xe3445f48b39166))) (q (q (w 0xfa43c648bf857e 0x99429b88be9493 0x1c363829101f6 0x296607d879a917f) (w 0x28a245fc0d7117d 0x5f44594a658af6 0xf5453287310e86 0xe341cb816b085e)) (q (w 0x1c15f8735075a 0x22ce4ed81fe8e87 0x7fa3a1c8bf0e85 0x2b2450e41298252) (w 0x1ece0b387b2917f 0x276e00387d50e15 0x276a407c0e3101d 0x18ca3a1c7810e86))))))) (q (q (q (q (q (q (w 0x151438b4781885a 0xc7c17a49db800e 0x1d0e3a189da94cb 0x205a467c077119d) (w 0x15043a147df8fbe 0x276e1b685028e87 0x46253cc1a90609 0xa4c39e4a9580c2)) (q (w 0x233e12288ce9563 0x13a2560c4c90b51 0x3ec3c144a98952 0x7bc1118a888f07) (w 0x5ac42c849d0932 0x206c32581950812 0x1a7c35a83ad0f06 0x1a7c07d89e90d56))) (q (q (w 0x68c1fb8a3e8447 0x2162564c6ab140e 0x206c0ca8ac910e2 0x3ec25483ad0f06) (w 0x1c35980d70d3e 0x12a435a8223071a 0x1aa406b869f01f6 0xe343a180070d66)) (q (w 0x8c44fd81f08447 0x3ec25484c50a22 0x1c35980d70d3e 0x1ac426c8743071a) (w 0x27a435589f90f46 0x35c34f80fb0952 0x1a9c111838d0d52 0x216600387430d66)))) (q (q (q (w 0x27ee1fe84050031 0x1e41ae864f1366 0x192c317850f02de 0x1acc35385790cf6) (w 0x136426280070e86 0x1e8c4388a050d62 0x15e442c84e913f2 0x1a7c07d84a90446)) (q (w 0x1c35986a901ae 0x1e3c3a186a7071a 0x14f43a1838d0d52 0x88e3a180070d66) (w 0xafc50389a314f5 0x5ac1d6839707aa 0x3ec39f84090cc2 0x1c06b86c7000e))) (q (q (w 0x1c1a254c2230502 0x126c09382e900b6 0xdec28b83810c66 0x292423142e982d6) (w 0x28a43c1819505d2 0xe5c1ea866102d6 0x1cfc204838d075a 0x1c84253800701f6)) (q (w 0x1c06b86c70952 0x17fa174c2230502 0xeb41cb86610afe 0x102417483e9000e) (w 0x1c5c385855f0e7e 0xa0406b86c701f6 0x1c5c50380070446 0xba600382230502))))) (q (q (q (q (w 0x3ec1c688bf0e7d 0x1b1c50383ef07ee 0x1c111828101ae 0x145419d85108953) (w 0x1c5c17484a889d3 0x39c1118281000e 0x1c11182810e2e 0xa0627f85748447)) (q (w 0xbda111c5450445 0x3fc0d4830505a6 0x2acc09740ff871a 0x3fc03281a9060a) (w 0x1a7c1cd83ef07ee 0x88c428822301ae 0x3fe11186a9140e 0x6b427885010d61))) (q (q (w 0x192c0b5846706ba 0x1c359857907d2 0x136435a86a7085e 0x15e42178573140e) (w 0x3fc14682910d6a 0x1acc06b869f0d52 0x35e11186a7000e 0x35a07fc1611361)) (q (w 0x88c00386b30a7a 0x1e343e140d787e6 0x88c35980d7071a 0xd744b240d7800e) (w 0xba62028a1e8447 0x12a61fe89fb1579 0x1c43174501880a 0x57c0b7811b0a2f)))) (q (q (q (w 0x1c1e11a85028bff 0x126a39fc0650231 0x6d4145474389b2 0x57411685748517) (w 0x1e3e3978a1c8f07 0x29823d1c1230db5 0x211415a48518532 0x22fe25189c690b3)) (q (w 0x25961fb83ef0b51 0x1f2228ec51d0999 0xa7c13c47c9853a 0x26ce0da80fd1347) (w 0xa2a4e3c38108d5 0x10bc4d7428b84fe 0x2816093813a935f 0x1d0a50fc5bb14b9))) (q (q (w 0x59c367474385a2 0x91411f81fe8d9f 0x292614c82789453 0x1dda530c37305f1) (w 0xabc28a47778476 0x2af605081fe94f7 0x18ca41ac2431069 0x4f40a181270126)) (q (w 0x1d0e0ca87429593 0x572563c29d158d 0x17540684acd8532 0x2b46031811a959f) (w 0x268a569c1650fdd 0x13740fe4ad58376 0x19e03381ce83fb 0x274a0bbc21d02ed)))))) (q (q (q (q (q (w 0x10f44194ad784f6 0x277e0b689de9067 0x7f2560c4b71581 0x68c10841fd8972) (w 0x11be002846e8423 0x233a3e9c8f30fa5 0x12dc51648cf82d2 0x2b6603a8a14945b)) (q (w 0x2b6e0b080710239 0x19923c0c4230f01 0x21e416345e98bd2 0x136453448798532) (w 0x13b60ec84ec95bb 0x46a56fc12702b1 0xa02037c06f02c2 0x119a140c43d054a))) (q (q (w 0x114c3a94ae186fa 0x19ac00c8a6288a7 0x1262335c42b0842 0x1d4e0bd868709e2) (w 0x298e0da82a104e5 0x9da571c1030c9d 0x8cc48e4ae582f6 0x1d76572875c95cf)) (q (w 0x2ba604180eb0285 0x49c0a58a410179 0x2bae04f815c8297 0xd2c0614aed885a) (w 0x262a577c09f02ba 0x6d44fb498b81e2 0x20c0b5814a93ef 0xe4c26385f08297)))) (q (q (q (w 0x299a263c3b70d6e 0x29f45504af180ee 0x94407d8a3d09b2 0x19da53ec0fb04a3) (w 0x39432747438e86 0x396072880895e7 0x1e823fec7fd02b5 0x2892404c1650822)) (q (w 0x289617d82f90576 0x19dc35b833f1215 0x19408d46b78776 0x2bd60af811a9217) (w 0x2b4257bc31b05ed 0x3e44854ad181f2 0xedc10c87449217 0x29f233bc6b70cee))) (q (q (w 0x6235bc291094e 0xcc05e412b8256 0xe545414745806a 0x2be604b80bc9507) (w 0x57248bc5cb122d 0x274577815507ca 0x25f64be827287cb 0x11fa577c4211261)) (q (w 0x201a57dc17f0586 0xf7a403c19f05ae 0x3ec5508831051a 0x2bfe440877c95fb) (w 0x572580c0db0231 0x10241dd4b0380ae 0x16a257ec0fb15fa 0x90c0ff4b05842e))))) (q (q (q (q (w 0x2c1e01081848487 0x1d82584c4b30931 0x113a585c4dd05ba 0x8642754b0d86be) (w 0x16142ee44eb8aca 0x1ffe0ca87fe8acb 0x131a587c3690609 0x12e455244c785a6)) (q (w 0x8c1654aa5896e 0x50a588c2f905ea 0xb5c57e407f80fe 0x14d41d7848a9627) (w 0xebc4e6848e875f 0x2c5e43f848a962b 0x2c6601080230901 0x9e258dc2d70f81))) (q (q (w 0x158412e4b1d8212 0x22f4437425d947a 0x20ae4158aa08ac3 0x286a45ec06b1249) (w 0x28340fb4a1b872a 0x158c1dd41f785ae 0x2c7e07d8aa11062 0x162415e806b05ed)) (q (w 0xd0c20d8a1d0c06 0x20c41dd83930972 0xb5c07d819b0fe2 0x131c1dd441b941a) (w 0x6f60de8b1c898f 0x1732301c1b51321 0x7422e6c23d0b1e 0xafc4a3483188f2)))) (q (q (q (w 0x243c15f88fc928f 0x119a222c6ad088a 0xdc455248fd82de 0xb44517490f8e4a) (w 0x2a961e683c29323 0x123625d84b90919 0x12ba25dc28d1119 0x65c3f9488d8812)) (q (w 0xc8e19184cc8fe7 0x258c19c85350769 0x125c02e81be92c7 0x269c1754b1d8932) (w 0x46c4a182f89643 0x1f3c2cb86a89647 0xa9e11582a68b2f 0x119a592c2bf11e1))) (q (q (w 0x541754b278852 0x10944cc4b298692 0x26661ff87e0884b 0x2cae08d801f022d) (w 0x45c08e803f11d1 0x17453648e992da 0xfb4182405d9502 0x23dc20889fd0e9a)) (q (w 0x17042eb82970aa2 0x1dba14bc1650b96 0xe8c1cf803f0046 0x123a01fc117023a) (w 0x23d408d80410086 0x237e46f82b08baf 0x2cac08d80411489 0x10645888df04d2)))))))))) (q (q (q (w 0x182a46fc2b50785 0x14b24fec3f30a8e 0x259e25389670b02 0x2cb63dd84d913e1) (w 0x1a8c3e787270d11 0x10dc2188abe965f 0xc5e1fe8316886f 0x26da598c3f50ab9)) (q (w 0x101418b49b78706 0x171e19085c6862f 0x1436262850d1621 0x21243b1c7630831) (w 0x2cd619e85a89667 0x2cde0d282db0921 0x2a9259cc391073d 0xd241754b3b85d6))) (w 0xa444828624967b 0x5ec009800d002e 0xb3f851a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,8120885333),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,117110136283270),(22,7674638256168252850309),(31,32039928803546090067722260),(32,477415649052983318),(34,508963388110798895),(42,1035923583082487951),(46,1148550411634647175),(51,26391030841351),(55,2751643665),(63,990879889489035277),(82,8301967182757513920662),(83,1040435979809530006),(84,53331481591816),(88,53330877489160),(103,5704917069),(104,222109872504895),(105,999887088206897294),(106,981889732597473426),(107,92915846799445),(114,990909026748571795),(115,55531847475285),(119,7248511067),(126,76775645023141753464930473),(127,180241),(143,53882177339442),(144,10773384983336035090436),(148,6420241645857810899091),(149,8191345273908451582099),(151,51682885484599),(163,8228238735114278961292),(165,68007870329103000978653317),(167,436899747497435168),(184,38387305887874955239481399),(185,56631425687559),(186,243222418632523780),(187,126455716831369),(192,160531382312964),(193,160535408869413),(194,160535408844804),(200,876636),(201,8707908163811694452869),(205,56630687752199),(206,1008906931979452512),(208,10470162465),(211,3910952963297755062278),(212,224855832305670),(213,88859811120683203371794438),(214,1035926877724516439),(222,127006345191559),(223,819750800968704134),(224,1035923583082487942),(225,1035927981531652230),(233,14610298734673213898820),(235,572017632325853239),(236,24629821486),(237,224857577832487),(238,218256749289481),(239,572019281995948094),(240,4685981961960171290686),(246,77380144799411771899764896),(249,26911522862),(251,31133455808758005400387588),(253,8302025743299115614368),(254,508967787701157964),(255,102266259734690),(256,10773348925400146034692),(259,6383316631413488566420),(264,56628540219439),(269,1148544910854791318),(272,247724370938896392),(273,14027382852),(275,77077507516117049029140630),(276,68010157747887788702957702),(278,131957436235919),(289,8892168410377017901201),(294,6510067760),(295,4685972950912223387724),(296,70126220505415531538866198),(298,13503584177088541343790),(302,314470019054515717622022332438),(304,247724370536169480),(311,50583374045252),(320,17114456239),(325,1121523315171057833),(331,3911146640623263989806),(332,105015642783906),(336,1148522920622260386),(339,1144045709810942134),(345,125358017388676),(346,896305396087570564),(355,549700692219197857197966205078),(356,454917444138770437),(359,131957302001868),(367,56631627382820),(372,9150598491985956544632),(373,126457663250566),(382,140203236507823),(384,1837537923642941517),(385,62126098341920),(386,1837526928123871308),(388,923326993851793540),(390,117110270566547),(391,932334193106534532),(393,69825230233662),(394,986377388634980484),(395,1013431426018992285),(401,1639371844329701445),(402,55531578957860),(405,9445818464106941358256),(416,38387453479846891496267846),(418,69825498636373),(419,69826572378191),(422,1153061706366836926),(423,118761685901462),(427,69823398966405338145874054),(428,9408839390521353044118),(434,1117010915222388856),(438,69827176046639),(443,1026940575633997924),(452,1080987069898653895),(453,30238717411347),(471,495452590235639891),(478,67077793497165),(480,56631426146372),(495,1153061707239112815),(496,10847144917140509089798),(498,42207532655818064223487422742362464392),(501,7584178217),(525,567510184340676663),(526,38085074455495893823635532),(530,77379554463065167384281233),(539,1148540514956050612),(543,628941247698974383220416757902),(546,107),(553,4685981961960171225126),(559,46730720731144),(567,10847144930335655264275),(582,7181492262),(596,8302030241950336450717),(599,122060220711095),(602,3911146643923007012910),(605,118209849516095),(606,7181320242),(607,8523595809),(608,6510190624),(611,34156065568772145859969028),(614,1639371844329701452),(618,130307430383788),(619,1144045712428294318),(628,62129655373872),(629,906210496653181138927253831743),(630,4649079464414407147566),(631,8301953676907440742550),(634,1085495069048692902),(640,1013431426019131549),(641,572019282331172911),(642,105015844151461),(646,97927160843884165482463281),(651,12080775177),(654,4132561623151150727214),(656,14647169684478779080710),(661,77380661380308928101482672),(684,126457663250575),(688,463918594536169494),(690,178671847522308),(706,213856219611140),(707,6509740040),(708,216055242866692),(709,463926291117498400),(710,1121500773102297238),(711,26106216494),(712,222652312633348),(713,13429779186394455572556),(714,224851335888900),(715,1026919678335426580),(717,9408956497308086419646),(718,3252501),(719,378313914779222020),(720,3318037),(722,3252503),(723,3173083187703512612868),(724,477431043759636526),(725,32039855016569794759639046),(726,1013431976379195575),(728,3252517),(729,3911169140478318010374),(731,3350821),(733,3252519),(735,262470492295757778017409187846),(736,26374651950),(737,218256682410002),(738,26575978542),(739,6241755206),(740,27112849454),(741,27448393774),(742,4132548081012563050512),(744,1751958535203831884),(745,1769972933713313868),(746,1824016129241759820),(747,463926293533294599),(748,567511831393255470),(749,53331481591825),(751,3252549),(752,2990405),(755,3252551),(756,70126220757662192326295574),(758,4685936917166932197438),(759,6107603012),(760,1783483732595425356),(761,3318111),(762,80273342496875),(764,572019282398552126),(765,572013782222954537),(766,756685010740740136),(767,1013408883010674710),(769,1040435979809628329),(770,8449433043458172051527),(772,1026900988382969956),(773,954843394345042004),(775,1143994578694602878),(776,1080944183911415920),(778,572024230469156911),(779,53332488609824),(783,963850593599782998),(786,819735405523927094),(787,1035908187637710950),(788,1008886589873487968),(789,15100969121),(790,657604719426961424),(793,1117012568181407864),(800,62129320009813),(807,98965845491844),(814,6510329941),(818,1044962120432017577),(819,131399223705680),(821,1148541615004549300),(822,62129185357841),(823,69521425910060841983803542),(827,38387527302855832113430532),(829,7584129041),(831,56631426015279),(832,46731995906053),(837,3726683705136069853220),(843,47832446869511),(846,136349106503689),(848,126455917502535),(855,6789194545577391874085),(859,8892371067959182549047),(865,50583239294981),(869,1080990366486749295),(870,1144039658134085701),(871,62128917037073),(872,77077913371508819166044296),(873,1071984270166646953),(874,1148550411634270377),(875,532369834232716843631435153543),(876,6493974569610130817105),(877,1116972980930379896),(878,15033368672),(884,6494042131851214160008),(892,53330475032593),(899,69826572550191),(905,47831507435527),(910,1116993323036344440),(915,5369266217),(917,378340303259713542),(919,62128782958640),(923,56631157776466),(924,828761848849604741),(925,828761848581169285),(926,8523595838),(927,1476558855),(928,59379802611780),(929,574473998380395573308752715798),(930,7674732831760427630725),(931,4564057206446336809721012212007047),(932,1148536666665377990),(933,463909248217432086),(934,53332622811168),(935,69825297104947),(936,47832447057940),(937,1085495069048594558),(938,67624126308374),(939,9445881515601102094542),(940,572018182484344908),(941,1153061707239252167),(942,101167352086678),(943,815239504021577868),(944,60480052568134),(945,32040076422541273759072332),(946,1148519072331514006),(947,454914145604108324),(948,140200082071702),(949,123709555400854),(950,136351858475049),(951,32039670540121858879045636),(952,69827176415287),(953,1040449722765156487),(954,1153061708514517182),(955,69826572509201),(956,8412530535465772695652),(957,69825498669118),(958,3221561380),(959,572010484828921878),(960,1117016417612955768),(961,77077876473537963310186646),(962,69822679760934),(963,7583809553),(964,508960089911697440),(965,38085074460002242699837516),(966,55531511914578),(967,311995045965462083972260003888),(968,69822679744544),(969,495452588020785190),(970,76774980719648480066453646),(971,486444291267928132),(972,109408185655376),(973,572010484829167638),(974,8523710556),(975,54431530385428),(976,62128917299232),(977,9150292210922579591288),(978,62125158744072),(979,6510329948),(980,1080989267109191734),(981,62128917282848),(982,7584096348),(983,9445818464106941382829),(984,77380144857964065150599372),(985,6510313489),(986,62128917102633),(987,5369282601),(988,10133700616),(989,1121527164670107745),(990,55531042127892),(991,69825498374192),(992,4698177577),(993,16711581796),(994,218254266122244),(995,6509723656),(996,9408839379524223475862),(997,55531042029576),(998,55531042029609),(999,125356405858373),(1000,13355221033),(1001,4686022495456262340686),(1002,828761844017274965),(1003,1026920776303419446),(1004,67076383940677),(1005,122060556427421),(1006,59379802611732),(1007,508966138299514948),(1008,140202498285725),(1009,122060287959063),(1010,7674638254518985392264),(1011,1044962120432017543),(1012,12752216221),(1013,57732591180710308773789829),(1014,22542538678277),(1015,2751725588),(1016,47834259308599),(1017,3910957464148536082436),(1018,140203706269879),(1019,222104033468420),(1020,53332622876704),(1021,30238717313031),(1022,549702807839382182799021940878),(1023,105014568083478),(1024,4169464113549619372064),(1025,391851654179504150),(1026,2751725590),(1027,56630687752233),(1028,69826572460119),(1029,62870636653085369849487502),(1030,72845455256526777146785932),(1031,99516339634323),(1032,117108525678739),(1033,140203706269883),(1034,990912325283455124),(1035,67077793423452),(1036,16711581780),(1037,8523595831),(1038,69825498636343),(1039,1026919679275180124),(1040,47834460635191),(1041,140754603065569),(1042,1153061708313141463),(1043,3221561382),(1044,68010194893611054185111712),(1045,4685936913316762279958),(1046,123157382676565),(1047,999917877821079638),(1048,4021845109567419392008),(1049,1148531716178313370),(1050,8892267488468502978696),(1051,572024230469492830),(1052,8117346603139205333137),(1053,1035941177348726927),(1054,1013428677844263110),(1055,1013430327178879174),(1056,140754602959031),(1057,60480052568102),(1058,109413756493959),(1059,7181475925),(1060,6778740821),(1061,463918595072901142),(1062,72544367756494956485935258),(1063,8523726942),(1064,9187302802008508219542),(1065,77380144799408473029337248),(1066,140754602934383),(1067,62129185521700),(1068,7342632904284024488068),(1069,62126970707985),(1070,8781474434586324025489),(1071,127558852329543),(1072,56631157776406),(1073,109408319979558),(1074,1013431976379195542),(1075,101167217582213),(1076,101167216762901),(1077,8191322751511395893415),(1078,8855473099851636269140),(1079,56630687973398),(1080,127558852092039),(1081,10773353456489376055300),(1082,828762946817564807),(1083,1040432681274491015),(1084,549700692145365843807141281937),(1085,1148541614534877334),(1086,62129655382057),(1087,140202632265839),(1088,131951059410985),(1089,3911173636930649866244),(1090,72846082459336082153635976),(1091,56631627399206),(1092,56631627538470),(1093,8781650092566125265041),(1094,118210789040223),(1095,59380406648917),(1096,8523726910),(1097,9445881505698315427862),(1098,9445881505701738938530),(1099,218256749289476),(1100,15053052129185513554001),(1101,64079746868077093224218708),(1102,495452590638030889),(1103,7584178224),(1104,8892262985418631422092),(1105,118207835963539),(1106,118209647976595),(1107,69822679752751),(1108,486444287844851717),(1109,279253416822448149),(1110,747683310117830710),(1111,47832917008403),(1112,4161200147),(1113,1148513574035144861),(1114,53332421550148),(1115,572010485097603104),(1116,140754602877111),(1117,4501460462632102674469),(1118,6778568709),(1119,69823915520293541906776200),(1120,1035949974583173326),(1121,283757016315666464),(1122,463924642386993193),(1123,8781690611216795689105),(1124,62870636594536924620849285),(1125,140754602934455),(1126,55531042111529),(1127,779215654804922503),(1128,121502813577301),(1129,76774722469722402436710526),(1130,62129185767492),(1131,53332018855968),(1132,30239321489415),(1133,7181475876),(1134,122603130593312),(1135,67103352950414751847989380),(1136,277330608876325199904686833680),(1137,6778691661),(1138,59380540940324),(1139,6778658893),(1140,32040260876468462656159764),(1141,56631426277455),(1142,26391030702085),(1143,54429986775062),(1144,59380540940356),(1145,8523702366),(1146,56631627014151),(1147,572024229395554336),(1148,1148550411634589886),(1149,53331616120840),(1150,77379554490089513994657937),(1151,378315014492176388),(1152,55531578884132),(1153,55528558764037),(1154,118210252169382),(1155,55531042119757),(1156,8412683654554367066212),(1157,5838733319),(1158,572024229395554366),(1159,16107004001),(1160,1153061708514443471),(1161,104465886789671),(1162,33853944816854227697123404),(1163,4132570630350539702318),(1164,9445818460806795624557),(1165,222108462751785),(1166,69822209974304),(1167,981902380337037398),(1168,9445881505702342918306),(1169,477428292832632838),(1170,55530034888709),(1171,463901000940683272),(1172,999917878961684551),(1173,999917878961037335),(1174,56628540227631),(1175,13221019656),(1176,1153061708514517214),(1177,14942434715138039472204),(1178,14610393321811267543116),(1179,1004420928631717972),(1180,140202162454711),(1181,69825297244231),(1182,6510329873),(1183,572024229798355023),(1184,122060220317767),(1185,122060219670551),(1186,1040450275608019079),(1187,62129185759317),(1188,9408924972660719100111),(1189,8117490718327281189009),(1190,8892267488468502978700),(1191,6493974569610130817159),(1192,15053002578593220976646),(1193,6510116881),(1194,53331616104480),(1195,55531914502212),(1196,6778798157),(1197,218255742771204),(1198,631422266524079377970911060130),(1199,463924644199129120),(1200,32040334496792327680573444),(1201,463918595811434566),(1202,477432693496856622),(1203,614091105974084055221835006121),(1204,1148538315999994054),(1205,8412683654553561759844),(1206,55531511914501),(1207,69826572509278),(1208,62129789771824),(1209,7248535643),(1210,1044961020786016365),(1211,1035946675980648582),(1212,62129319985231),(1213,62870636653085369849487496),(1214,7010591510953292767319),(1215,32040002613045330979684356),(1216,62129320009796),(1217,32039854985043495910416388),(1218,55531914567716),(1219,53332421566496),(1220,52232909922324),(1221,10134233108),(1222,8302034753247350751377),(1223,77077913344508114605703313),(1224,1148541614467235911),(1225,9445881516150522241214),(1226,1153061708313141438),(1227,140203907621054),(1228,140202431127709),(1229,136904298913942),(1230,6510313552),(1231,34087612186641),(1232,69827176546359),(1233,100617059352726),(1234,9445881507353825247377),(1235,122060287959175),(1236,67626743906372),(1237,69826572509239),(1238,122060220711047),(1239,9445881507354093748381),(1240,2147663889),(1241,76775645023141753464889494),(1242,22542136016913),(1243,8302034751047588880529),(1244,7584202769),(1245,62129789599785),(1246,72845344589573134576918664),(1247,6509895702),(1248,1117020816129425449),(1249,19663765550),(1250,91812442480648),(1251,77380144799410672119685280),(1252,140200014823574),(1253,9445746397716004733009),(1254,13503584177088541343783),(1255,140202632208495),(1256,126457663250599),(1257,1040432681274646678),(1258,2271892347914856024107295610896392),(1259,423386197419933718),(1260,981901280825409620),(1261,572024230469533743),(1262,9408924942419719594129),(1263,1148550411231920273),(1264,88859848212345678522023959),(1265,436900846270726167),(1266,8560068465856640852101),(1267,1040457421293019305),(1268,56630687997974),(1269,59928753053766),(1270,62129789739056),(1271,1004372544080191591),(1272,69826371133527),(1273,1148550411231936702),(1274,1278072),(1275,8560329699375181013126),(1276,140204444623079),(1277,1013431426018943123),(1278,6678378953904592003165),(1279,9445818464107210014769),(1280,4161085457),(1281,62129655373895),(1282,8117553768722064375948),(1283,55531511930965),(1284,56627600588807),(1285,5839044627),(1286,6912925715),(1287,633900261816965561004399952032),(1288,60480052543575),(1289,60480052568151),(1290,47832446959624),(1291,54432000286740),(1292,10846928735012546469897),(1293,6308945939),(1294,38085074460002242498510924),(1295,10884056438381826728012),(1296,47832447107091),(1297,67075914219597),(1298,2150185509079053746882772503429124),(1299,213311966978052),(1300,837766848812695697),(1301,7010555477762455486575),(1302,4169455099752220884998),(1303,1148541614467629206),(1304,77380144799411770892746909),(1305,62127776063527),(1306,15053052129185513586720),(1307,999917878961578119),(1308,69826371084375),(1309,8302034716959037333646),(1310,572017629976780822),(1311,4685950428515368796206),(1312,1013429776952729733),(1313,32644908294256058616627246),(1314,477406850476720132),(1315,1071983720276615337),(1316,824253300950188182),(1317,1008926177124515936),(1318,15053115188926749458508),(1319,495452587550883862),(1320,8560118009301034123397),(1321,8744747577974843482260),(1322,32040076413534074370113612),(1323,572024230469533775),(1324,572010484829167671),(1325,224855966539780),(1326,14610298741271156154444),(1327,13503521126143398363185),(1328,53331011706888),(1329,77077544224957611994587298),(1330,59928551669828),(1331,7305658333200229924999),(1332,130857387474983),(1333,7248502869),(1334,1148550411634647206),(1335,855784546662424726),(1336,69826572509246),(1337,9408924975959052632247),(1338,3726679202636424126496),(1339,463901001410486280),(1340,32039855016569795229425670),(1341,62129655382049),(1342,8560329651539981877303),(1343,378340303393955846),(1344,1148550411634647238),(1345,51682885427219),(1346,1783483732796809294),(1347,828762948830937214),(1348,76774980796214072717869191),(1349,11207573545),(1350,7248511027),(1351,828761297550032950),(1352,8781690619454541864968),(1353,77379554490085665703985309),(1354,9194094612),(1355,12819243040),(1356,62129185620016),(1357,1148550411231936695),(1358,3911169136079868846086),(1359,391851654649405462),(1360,47833453936695),(1361,160531382312981),(1362,1013431976379195590),(1363,495452588557656105),(1364,1153061708313141311),(1365,16107003945),(1366,6641575533350331662436),(1367,118209782267967),(1368,8523595823),(1369,6375989316),(1370,855785096552431751),(1371,222108462866487),(1372,311992929976338370547801382967),(1373,1153061707238965410),(1374,837764099563708551),(1375,119860593524916),(1376,508966687317016622),(1377,1085493417432424617),(1378,1576329145255452749),(1379,140200551743650),(1380,614084758006465190029912342648),(1381,59243416400319521383055493),(1382,67102135271651103980306574),(1383,4685950425765985747007),(1384,47831507533831),(1385,6509895700),(1386,127005875363990),(1387,1040432131384615062),(1388,47832447131668),(1389,163857),(1390,127006881472551),(1391,8191340761509778399382),(1392,77379554490089513927573649),(1393,824257697989836932),(1394,101167352012950),(1395,69822142816288),(1396,8117526747124300128389),(1397,8191286718314249896081),(1398,8301967182756507205777),(1399,9445881516150925041883),(1400,7305671852795540676743),(1401,7859123709654858776708),(1402,10804707336),(1403,44535388880904),(1404,7674566190327542120583),(1405,55531914207237),(1406,9445881440274957778999),(1407,131951059345444),(1408,9999400968),(1409,8191250689517230932103),(1410,4095654615407280095271),(1411,160535408844809),(1412,74962256325246109625942182),(1413,508963389520404559),(1414,53332622827552),(1415,15053020599039849799758),(1416,11953940565911384195142),(1417,1153061699252314167),(1418,60814736668099663551592576886139109446),(1419,9408839381169665228870),(1420,59380405968901),(1421,56630687858729),(1422,8781695141205104771240),(1423,572013783363928119),(1424,8486502191785355886791),(1425,999917320145207304),(1426,59380540940373),(1427,9445746396616157954208),(1428,1035947775090065607),(1429,2147663877),(1430,9187523510823023288407),(1431,1026937275353989200),(1432,67077457846349),(1433,262473817247648639066814660684),(1434,3911137635074149244974),(1435,60480052191239),(1436,50583239294995),(1437,69521536662591675915944070),(1438,126457864577158),(1439,118208439771199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0615c84c90e81 0x2192077c3ed01dd 0x15043274b41884e 0x4c00680171687) (w 0xc4420f8b3a968b 0x2d1e08689c89677 0x23524dac1611369 0x2d2615f87bd0a6a)) (q (w 0x14dc546839b11a9 0x280c3e54a8d898a 0x16bc2c285d100ca 0x1e5c42b83ef0302) (w 0x19f414281c5057e 0x37c5a288e3098a 0x5ec584467d81ba 0x2a341cc811e9407))) (q (q (w 0x189c478846d03fa 0x8e44b884d91406 0x2d2433e827b0bfa 0x182447184c50a0e) (w 0x4c0068017168a 0x96406d8b48823f 0x343048179023e 0x19c42a28013002e)) (q (w 0x5c006864f0a8e 0x43443c411f8026 0x65424f862682f3 0x28f413484d909b6) (w 0xf2c078810d0c4a 0x17f21ccc11f056a 0x1d433ec3770946 0x19f2501c1190f7a)))) (q (q (q (w 0x280c06f8a8d0fe6 0xad418a85f5093a 0x65408f8309061e 0x37c015449d8a72) (w 0x2040c182c100d6 0x17242cc85af0b22 0x6940d1819f0b1e 0x288c24e86270c82)) (q (w 0x22c413482650a72 0x3c408686250eaa 0x47c15a85f5145e 0xac1cc860e8057) (w 0xf0c1e6860b02c2 0xae214811f056a 0xc5401581651495 0xaac08f8309061e))) (q (q (w 0x182432086268057 0x2adc31285450c06 0x17f432785f5051a 0x46c032859100ea) (w 0x3c408b80dd01be 0x2a94305802b145e 0x20608f82b5084e 0x20415882350b89)) (q (w 0x37c08d80650f8a 0x3c4305811701ba 0x17d42138a2f154a 0x206015811f056a) (w 0x47c15a88dd0795 0x292c4fe87ac8307 0xc54184830f0102 0x292a040c64f023e))))) (q (q (q (q (w 0x1024214856b1002 0xac402080f10796 0xad418a85f50522 0xac08f8309061e) (w 0x1d02040c0810c1e 0x60c525439987ee 0xc5408683cb0852 0x47c184830f056a)) (q (w 0xae04086250056 0x20606e80df0b21 0x12ca0c1c0890271 0x127624f8497036a) (w 0x16661c989730769 0x17f630585470c9d 0xac48f867d800e 0x47c18a8309061e))) (q (q (w 0x24c2400cb430db6 0x29fc08e48dd8af6 0x13844274a038236 0x2adc1584a3d8e5e) (w 0x11b433f858a94ff 0x11bc50f8a828b17 0x1ac03281f6943f 0x2a361fa845083ef)) (q (w 0x72a584c23913d9 0x103c1dd4b438472 0x2d2e0b08646968b 0x234a493c075124d) (w 0xffc00748d3820e 0xb8c41e4b4d880e 0x2fc0a480c4907b 0x271e20089c68293)))) (q (q (q (w 0x3823fdc0650ff5 0x434b8a1508de 0x17042d085b907c2 0x9941478267156e) (w 0xc6c16543e181f6 0x168629789a88597 0x10fc1f2821d14cd 0x10144a543e5812e)) (q (w 0x14ae2bd852a887f 0x17061f980cf08a1 0x26a657389330b91 0xf8c1a58329157d) (w 0x2d3e262879c87c7 0x2d461c1837d157d 0x1aa25a9c23912e1 0x199c24f4b55969e))) (q (q (w 0x2d66151869e96af 0x274a5adc1a915b5 0x41446f49d3821a 0x2c2246fc3c70216) (w 0x1a2428386b10d96 0xdec1c08abe9613 0x1dde3bb862e96bb 0x1194235841f16a1)) (q (w 0x10942028abe96bf 0x192c0b78b5f07fa 0x14f4354867b0c5e 0x28c42548464884b) (w 0x10a40b584a990a6 0x214e32584250d62 0x2d7e33d89a50c5d 0x1ac45af835d165d)))))) (q (q (q (q (q (w 0x15e429e86a913f2 0x1a92597c1c50a7e 0x2cbc34480d710a6 0x14fc35185790d5a) (w 0x272e1f489ca965f 0x1e5a5afc2db05ed 0x20ba296c52d0986 0x2afa417c4090822)) (q (w 0x150c3514b61824e 0x2c844b44b63800e 0x2d96082864e9643 0x2d9e03580650f89) (w 0xfa45b4c7ad0d4d 0xff43254b6b8d62 0x115441e8abf16db 0x192a41ec32916d6))) (q (q (w 0x1c3518b6b8806 0xfa45b4883d0d4a 0x2db45ae483d8d62 0x2674353483d907a) (w 0x20f41ae83e916df 0xfa41ae899c907b 0x2136426857496e3 0x115422d84a90c95)) (q (w 0xf8c5b886a708b2 0x1ad436589b888b7 0x2d44594862f0e92 0x1ac41948b6d157e) (w 0xf0a254c83d08b6 0xca41f184a90712 0x11545b7438988b6 0xe261f4835d0712)))) (q (q (q (w 0x1a8c5b88b6b0d4d 0xe261c486a5000e 0x2d74358853d103d 0xe24359855107d2) (w 0x2db4353445b96da 0x20f607d8b588953 0x2d441a6862f01fe 0x116419484a9157e)) (q (w 0xd36353845b0d6a 0x2cf222cc3490e91 0x2afc4d38969165e 0x1ad41a686a508b2) (w 0xf8c353845508b6 0xca61c486b30652 0x1a8c1a6c16511ad 0x1acc194835d0a7e))) (q (q (w 0x131443e43298712 0xf8e2a186a88713 0x260a22ac53f0d65 0x25644bc83890052) (w 0x11b426288e511e2 0xd7435686a90713 0x1166351854307b2 0x192a0f0c4db03c1)) (q (w 0x10dc498445b95d2 0x10cc21c8abe8953 0x2ca6257869e8e93 0xcca597c43b0d69) (w 0x941d04b598122 0x15a25b6c1850582 0x2d7423044eb89d6 0xbec02182e088c3))))) (q (q (q (q (w 0x5a40bc4b5d85ea 0x2dbe1af844a82f3 0x1e44644b718826 0x11a419484649193) (w 0x37c3b7839c96e7 0xf4501895296eb 0x14c1e54b7780e2 0x41c13b405380ae)) (q (w 0x10de21b89a696f3 0xbda5bdc4070c95 0xeac15b83c905a2 0x3ae0758af296fb) (w 0x1d22579c4ab0a4d 0x100455f4b7f96f6 0x2d960858b648803 0x1ac2096c12d1145))) (q (q (w 0x52434483710496 0xb44030807505ea 0x18bc5b283c916fa 0xc9c19682cd12a6) (w 0x1d2435383ab056e 0x192a0a4cb7f0852 0x26a4226432d82d2 0x314125868902ca)) (q (w 0x18bc0198035065a 0xadc35689530566 0x205c3ce86b10996 0x206a01ac6a90aa2) (w 0xbd41ae80350886 0xf1c168810d0d3e 0x1a9c15b85430786 0x2c1413440358292)))) (q (q (q (w 0x206c20681711122 0x1a7c40d8413065b 0x1e7407884cb021a 0x150c1f483c70d52) (w 0x1ab435380350756 0x110e5b580358292 0x1c41ae898d0c5d 0xadc16882f705ea)) (q (w 0xd422183ab0786 0xb345b240358292 0xd40a483c70756 0x16a201ac03516f6) (w 0x15442b4884f0432 0x10243d383ed0293 0x1a9c18c86ad078e 0x192c4a280ea8887))) (q (q (w 0x1544221893f0d56 0x110e3b586a7006a 0x110c325810b01d5 0xffc3ed4443806a) (w 0xf141728569957e 0xd407587490216 0xf2a01ac64b0886 0xd41e686a71316)) (q (w 0x1dae0c4803a8887 0x233c04480eb0c9e 0x19a40bc810d1022 0x20461ff8a048fb7) (w 0x27c05e83490885 0x5a40308811157e 0x204632580710c5e 0x48c32782e50885))))))) (q (q (q (q (q (q (w 0x2d940b4809f02ae 0x15a4038862f0106 0x55a2b4c64b1022 0x42c04b82e516c2) (w 0x5a42b480eb0886 0x1f1c32580710c5e 0x15a601a83cd0d4e 0x6d425389e51491)) (q (w 0x25c04f864f05d6 0xa4402047c78cd2 0x58c4d8481182ca 0x12bc408869e9147) (w 0x1a9c35680f1077e 0x2d82408c035079a 0x24fe0ae8159013e 0x1f6c0bc83a51071))) (q (q (w 0x24fc14688b10d3e 0x18440286890cd2 0x1941cb859f0c96 0x18bc0b28b2b0236) (w 0x1a9c06d88111146 0x5a42b48035079a 0x1a9c451862f0c96 0x280a1d2c035079a)) (q (w 0xdcc4a982f90092 0xa343bd85f08fb7 0x16740b4893f06be 0x402480e105f2) (w 0x192c06481130d5a 0x280c4a082f6928b 0x1f6c31789451283 0xe9408981110152)))) (q (q (q (w 0x1a9c1cb85691022 0x25021d2c035079a 0x44408980f1072e 0xadc52983328ad3) (w 0xbdc0b4817906ba 0x3dc024869f05f2 0x36c33481130ad2 0xe94325808b080e)) (q (w 0x1a9c03285868ad3 0x1f6e2b48035079a 0x274327876b03fd 0x31405d8327012e) (w 0x5a409d81251452 0x1a24063808b0cd2 0x18400f80750b3e 0x101c2b487db0b0e))) (q (q (w 0x36c1d283970c96 0x7e01a83cd0d4e 0x50a193cb670239 0x22c203856982d2) (w 0xe9432582e701d6 0x1ac45148b088b0f 0x2ec0ab8385024a 0x15c028816915f2)) (q (w 0x19a41df858705d6 0xc1c01a83cd0d4e 0xe961d2864b0116 0xefe3558a710d61) (w 0x7e1d2801f0885 0x58c03883731645 0xf34353801f0c5e 0x25c060401f806a))))) (q (q (q (q (w 0xc641af814882c7 0x1a9c00f84090e92 0xfb43568035079a 0x1e9c01a83cd0d4e) (w 0x102401a83cd0d4e 0x59422743a5803e 0x7c20483a50887 0x7e01a83cd0d4e)) (q (w 0x10201ac6670ae9 0x2cba1d2c1650d5a 0x15ec2304587803e 0xfa400f86b5079a) (w 0x92c34444618b0e 0x14402b87c1017e 0x254c31789ad05a2 0x89424c47498b0e))) (q (q (w 0x134428c828903fe 0x1a220a0c3330282 0xcc431789670df2 0xac411881410116) (w 0x13c4498859b051a 0xf1c1e583a705d6 0x3ac183801f0d6a 0x19a41f485870a7e)) (q (w 0xc2c23086a702ca 0x22c12587e48283 0x46c317868900c2 0x50407888a3100a) (w 0xc2c23086a702ca 0xe1428b8b228283 0x1a9c0b2814106ba 0x5062c3830b08c2)))) (q (q (q (w 0xe0c287858310a9 0x199c2b643a786ba 0x1ac4353858306e2 0x14660b784628a2f) (w 0x18bc1d38517079a 0x50435884c50cf6 0x161c29f801f0d6a 0x5062a186a907d2)) (q (w 0xe9e35884c50a2d 0x1a241258053017d 0x1d24501806100ea 0x18bc04583a7070a) (w 0xf34353816516ee 0x192c0a0803d134e 0x1ad41cb85430d52 0x14e2c3853f003e))) (q (q (w 0x1ad41728999157d 0x161c4d68053003e 0x193c0418568817f 0x18bc032859f018e) (w 0x45c4518b2b0236 0x31e353816501e2 0xa8413a81d504f1 0x1a7c44b83a48283)) (q (w 0x17c42ba87f5051a 0x266455f833506a2 0x31c1e582d1117a 0x1ad41cb86ad0752) (w 0xfa42c38053003e 0x1a9c05f83ed07ea 0x92c0b488c8818f 0xbd4344835d03ab)))))) (q (q (q (q (q (w 0x1a221d2c2d10f82 0xe9431743a99452 0xf0c15b82b312a6 0x2fc07580c70756) (w 0xfa42c386a700a6 0x2cea05fc3e308e2 0x11842bd89a70952 0x7c35a80bf079a)) (q (w 0x1ad205fc58700a6 0x1aa2063c01f1332 0x1ad405f8543074e 0x2fe2c3853f003e) (w 0x2a9441480f10bfd 0x2afc05f83cd10f6 0x14c00f86b5018e 0x14e32583e90b0e))) (q (q (w 0x11fa05fc3fb0801 0x1aac23688870d5e 0x1a2425584a70d52 0x201403082f3018f) (w 0x1d406342b38236 0x2912063c2f700c2 0x1aa435588f50b16 0xe9635684ab094e)) (q (w 0x3c444b87650d3d 0x25cc1198830874f 0x124c1d385f10b8a 0x1a2435686a90962) (w 0x32401383a50a86 0xacc06382f3023a 0xd7c1b4854905a2 0x59428f844d08a2)))) (q (q (q (w 0x1ad402987ad0d62 0xbc415940c7803e 0x31c1e580f10236 0x1ac40b284510a3e) (w 0x31e22a80530f5a 0xace35484c50b2d 0x2a421d2c33712c5 0x1c9c17b850b05a2)) (q (w 0x2b740e743a780ea 0x16a21fdc2391376 0x178416544018b32 0x118601484790646) (w 0xeec1da853513c1 0xb34043833288ff 0xb3600386e0810f 0x1f9a249c8010c21))) (q (q (w 0x47c34144a985ce 0xee074803a823f 0x174452d83930771 0xdac1b085dd0bc6) (w 0x1df43db80290596 0x28ea165c2390f82 0x1bea285c1270846 0x21da28bc68f0f4a)) (q (w 0x3a4249451f821e 0x22040e7456981c6 0x1864191458780ea 0x1acc00386a48b2f) (w 0x25cc2d445dd8d46 0x178e178899c8bc3 0x184635488d50d61 0x10c13481c71539))))) (q (q (q (q (w 0xc8417d85c70766 0xbb45ab4043863a 0x11f429a83b905a2 0x27343b041c78902) (w 0xe1c47e4667910e 0x1abe2a286688d07 0x113a37cc16f131d 0x113e3a6844d096a)) (q (w 0x161404083910f79 0x19403585af0b6a 0x12241fd86aa896b 0x1d417c89bb05a2) (w 0x1aaa3a4c239104e 0x1d3626c83a70912 0x2023b5ca771651 0xfbc1cf85c50332))) (q (q (w 0x16d42d885d1071e 0x66635681850b5e 0x209a3d2c9c30309 0x1f2c11c877d0332) (w 0xd8417b82c10572 0x1d320ccc07505f2 0x1d36288851505da 0xe823a4c5090e91)) (q (w 0x17ac2e981a9071e 0x10a43b547db8bca 0xd8417687db05c2 0x27b428986a706d6) (w 0xb44025874d0e92 0x1ab411c88270332 0x15241cb85dd000e 0x2dd41d1419980ea)))) (q (q (q (w 0x4341518aec8e93 0x1a7c35a843f157e 0x171410a892d0c2a 0x1244245816f0a6e) (w 0xdd428486a70c5e 0xe5c2ee86ad06e2 0x29ac2a983d90a92 0x11611a8044887f)) (q (w 0x1ab421f86158b8a 0x37c06e87c501b6 0xc141b08614887f 0x6a43a086ad087e) (w 0x10fe06f80dd0f8a 0x145230ac52f162d 0x2b041b5879d0086 0x105414884e3147e))) (q (q (w 0x10e2a887710686 0x76652f88a703b1 0x245c10b80fb04d1 0xd0c14886ad0086) (w 0x1a9434f85510ee2 0x1e7415e8a648087 0x1d642e485c70b22 0x22bc20a82bd89ce)) (q (w 0x66c16b84b90e7a 0x1cdc1c982bc8e83 0x66c3a085631506 0x27aa15ec4b905ae) (w 0x1d062e3879d063e 0x47a3a6c12502b5 0x10a42d647538ea6 0x3ae07680ea8b5b)))))))) (q (q (q (q (q (q (q (w 0xd623b5c16d15d9 0x12e448b4359887a 0x1f6e0b488788ee3 0x1d9a3f3c2d31689) (w 0x1d40fb4767857e 0x20460c885c483ef 0x2c720a4c8f30291 0x20a62938499043a)) (q (w 0xc12418c57b15dd 0x3ec52d8175097a 0x237225ec0f901ea 0xdec1ad4879885e) (w 0x15cc3ff8498915f 0x23ce00784928fff 0x188c182841509d5 0xfe43ce48fd949a))) (q (q (w 0xfe62e886011582 0x47408d80f70351 0x24d41828b670c03 0x6a41c549178826) (w 0x180403580650b2a 0x24c26883328717 0x1c7c262888e89a3 0x1c6249ac6e50e1e)) (q (w 0x250653886ef0c82 0x1bac34c87cd0e29 0x1ec414689351282 0x15b40bb84b104f2) (w 0xf2c168835105c6 0x109c4d341778a8a 0x1f3612987f28d33 0x1d8a49ac9cb0a29)))) (q (q (q (w 0x2d9c2e249419312 0x24ee19e893a928b 0x1f3613287cd04d1 0xce442749538522) (w 0x48c09c49638676 0x2b1c3fe40d381a6 0x1ff6060894d0492 0x253610a82190921)) (q (w 0x17c43b78b6716bd 0x259e1c783910782 0xb7c01289c310e5 0xff41f3498b88da) (w 0x67c5a1498f824e 0x59407d8804934f 0x2136093884c935b 0x16aa4d8c4350ae1))) (q (q (w 0xe8c1cf838f0722 0x16a45608b308b57 0x1544448890d03b2 0x1e44148877b114e) (w 0xfdc470490d82ca 0x1240d449c387de 0x23840b089b50236 0x21244668337060a)) (q (w 0x1d415f87c111c6 0x246c3f988269397 0x85c4b889ca939b 0x1f1448d85c5104e) (w 0x1a9400186f70102 0x278606f80dd08e2 0x1f04283804b0a2d 0xafc0e286f71396))))) (q (q (q (q (w 0x11c4352800300ea 0x2d244e5451793c2 0x1a9400186f70a2e 0x6a44a8451788e2) (w 0x17044d48a8692a3 0x71414386ad0ff2 0x11842f049a982ca 0x209c05481cd0466)) (q (w 0xb443da87c100ea 0x113420483390796 0x26a43518053133a 0x1d940b286ad032a) (w 0x1ad407881c5050e 0x2732054c6a3003e 0x2a434f80f70b22 0x1f043f780270192))) (q (q (w 0x113420483cb05a2 0x14c07881650d5a 0x2a6351853f0d46 0x102c18288991519) (w 0x1352230ca35081e 0x2ac2104c2090662 0x76c31143318822 0x178629a8b1483b7)) (q (w 0x3c426c89130921 0x1fc434f82a310de 0x1fd420886b505ae 0x102416b87f10d3e) (w 0xbe23dac4110d6a 0x18742e98b6706d2 0x102c3da85e10c36 0xb5c3568411081e)))) (q (q (q (w 0x11243d3440b941a 0x16ec013847f0fde 0x7dc2f8897f05ee 0x278c07d83a506d2) (w 0x1cdc1dd85350726 0x7de16b86ad0816 0xe4c3a084e50291 0x52629a82d70916)) (q (w 0x174c5b38af705f1 0x95612a861b0c3a 0x16242dc8afd1431 0xbe43db802300ca) (w 0x15ec12a833b0782 0x1ac435681490d6a 0x85c1ca83930d4e 0x14d416b848f0916))) (q (q (w 0x271c3358b728293 0xadc3e042558af6 0x2a9407582d10756 0xf3421384030d32) (w 0x3ae029864b16d2 0xb4417889c50935 0x168417981ce8757 0x29542d48817042e)) (q (w 0xdc425983ab0b32 0x21f426c833b11ce 0x1a8c07586a512e2 0x141c0e284710d5a) (w 0x152411c86ab098a 0x12cc1d540eb8332 0x1a8c00f86a50b32 0x136447385a912ca)))))) (q (q (q (q (q (w 0x2d3c4b8887d0a06 0x3ac35a855114ae 0x71423886ad0a92 0x8e435584c50a0e) (w 0x1aca075c6a308aa 0x4a432742f39032 0xf40418089041a 0x1f1409e81430b96)) (q (w 0x3741f48a85060a 0x1e5c42480db1152 0x131435686691692 0x1a9c317864b02de) (w 0xdc41b5836106ea 0x8e423887cf1532 0x12f41db40eb81d6 0xed2094c5310aa6))) (q (q (w 0x14c351433b85da 0x3d443043ab87e6 0x205c35180530d4a 0x209c4418a6b12e6) (w 0x25640fe85530d5a 0x3ac11c846d1206 0x102e11c8971098a 0x11262be83d110a5)) (q (w 0x110420586ad1395 0x9540788af488ab 0x7c1e686b510f6 0x136427881ac84ab) (w 0x6b42bd8822835b 0x1ac403a82550d4a 0x220a0d6c6b50816 0x1a845068889117a)))) (q (q (q (w 0x289223fc6ad0d56 0x165447e82ff11ce 0xaec47382fa8937 0x14ec239879c897b) (w 0x46420a80cb14aa 0x126c52d8a1b072a 0x1edc39382d90586 0x1d425e88fd0aa2)) (q (w 0x10540b088e08197 0x23f452d811b0cee 0x172a1cac6ad097a 0x32c1ca890306da) (w 0x154423f848511fa 0x12f422086ad035a 0x115435182550d4a 0xe5603a840b0d62))) (q (q (w 0x258c31789df0d69 0xb4c05f82f906c6 0x9543528395066a 0x102c35884550d46) (w 0xb4c47d439580ea 0x3bc23a81aa88ab 0x25fc09485bd0a76 0x7dc356859102ea)) (q (w 0x1a9c22a84bd0816 0x732077c075072a 0x3ba094c17f14d2 0x3d407d83b30762) (w 0xb4416c8129137e 0x1aac35884f100ea 0x102c1ca86a703ee 0x1ad405f89de81df))))) (q (q (q (q (w 0xd8c4b186a70c5e 0xe4c2f8833506be 0x6b205fc6ad076a 0x29742f886a7082a) (w 0x1ac435680bf0672 0xbe42a485dd0816 0xeb43e082bb00ea 0x1f140708712817f)) (q (w 0x282c45e80bf0b3a 0x8d412640bf800e 0x5942e584608357 0x1a820d5c6ad0356) (w 0x35c40c41ad890a 0x92412140d78d5a 0x1a241ca87c28487 0x112435240d781ae))) (q (q (w 0xf44212436381ae 0xd8c35880d70d4a 0xec64b2855c872b 0xd745a88799107d) (w 0x1aa4214816d08c6 0x19ec3178b5507d2 0x1ac41e8853d0d52 0x1ad400f86a306c6)) (q (w 0x35c35283950af2 0xd8e5b283c681af 0x25a21cac4090899 0xed618889f905d6) (w 0xd741b981d50c5d 0x1a8c1f9864b08a2 0x241da86b5003e 0x75606b86a702ca)))) (q (q (q (w 0x1a8c1e383f30729 0x1a9c0b2801f16ca 0x10dc1da439581ae 0xc2c0ea83950d6a) (w 0x1aa44a382f283ab 0x35c35385490a7a 0x1e9a0eac1d50d62 0xfcc18382eb105e)) (q (w 0x7c35180d70d4e 0x3742e0891685e7 0x5943d3877b022e 0xfcc356834f01e2) (w 0x1a9c148801f0d46 0x7541798abf01ae 0xb8c41742f38012 0xc121cac0d70d4e))) (q (q (w 0xc6435683b58716 0x11342098395001e 0x1a8c1f981d50ef6 0x35c3538291003e) (w 0x35c353816505e6 0xbce0b286a683ab 0x13dc3d8439581ae 0xbac59e853d060e)) (q (w 0x27e42bb80090786 0x10ec3d586b1095a 0x75435a80d70d4e 0xeac35341d5872a) (w 0x4344bb439581ae 0x1a7c004827f13a6 0x7561b1839503aa 0x35c35383950f4d))))))) (q (q (q (q (q (q (w 0x7560ea83638812 0xf1a1d5c0d71059 0x1a240b280750f72 0x35c353836303aa) (w 0x1eb41fa85d483ab 0x3ec3f38987156e 0x39c35141ab8356 0x1a9406b86a70a7e)) (q (w 0x39e29e86a903aa 0x23120eac3f304dd 0xa2c34f426f8a6e 0x59435681aa8517) (w 0x1aa20d5c0d70d4e 0xa2c344853d01d6 0x12144fc86b10356 0x202435341ab8d4a))) (q (q (w 0x1294596428b81ae 0x6ac35a828b0d62 0x6ae06b86a70d4a 0x1a8a145c5cb0b2d) (w 0x294432743638756 0x6d44288b79048e 0x1294334810d04fe 0x15444d0869e8757)) (q (w 0x24cc0688566884b 0x1a2403a82fb06d2 0x136421284a90756 0xafc35884a50f76) (w 0x1a8c0b286ad0f56 0xf3c1ca83630aa2 0x1f0c06b86a701ce 0x1ac21b1c1ab0d6a)))) (q (q (q (w 0xe541b189f90f56 0x35c35381650356 0x5941ca87aa8357 0x1a7a1b1c0d70d4e) (w 0x35c35381650716 0x135c59e87ae8757 0x12bc2a6854b108a 0x43413a8299053e)) (q (w 0x103418283ab0abe 0x238c22684090826 0xfcc1e987ab0d62 0x39c3568669072e) (w 0x1aa406b86a702ca 0xa344be43ab8356 0x2074208869f0e7a 0xeac351801f0d4a))) (q (q (w 0x6ac35580d70d4e 0xeae073854f0d52 0xf4e16d81a90745 0x1a7c13f87c10d11) (w 0x212418283d30716 0x1a8c3e788e30c2e 0x39c35683cf072a 0x1aa406b86a702ca)) (q (w 0x21ca13fc1ab0d56 0x16dc2368b1b117a 0x1ab430b8957060a 0x1a9c0b2814f08da) (w 0x103c22643d381ae 0x28345b3811a884b 0x109418285f114b6 0x53c1e982bb0586))))) (q (q (q (q (w 0x35c35381650d5a 0x28344858594829f 0x1ab41fa830502ca 0x35c353814f07da) (w 0x103c586414f917a 0x9fc35286a1029e 0x1aa406b86a702ca 0x2a3a13fc1ab0d56)) (q (w 0x53a15dc0f101f6 0x1a9c35082bb0fce 0x53e0d586ab01ae 0x6ae256824b0a59) (w 0x1a7c40280f70e91 0x18bc0d586891272 0x185c1a6835d06e6 0x1ac43e788e30aee))) (q (q (w 0xf3c1ca83630d46 0x1ad413f814f0d4a 0x59407386ad0756 0x14f435480d70d4e) (w 0xc142668a6a81af 0xa5c39e40e78c32 0x96c35684110662 0x1a220d5c6b5029f)) (q (w 0xeec07880a70f6e 0x1cf449d8963051a 0x6f44fb40a7882e 0x126426c8567051a) (w 0x15440da84a7075a 0x32c1f1427f8d62 0x1a8c24286ad06ba 0x1a2406b86b3000e)))) (q (q (q (w 0xa5e24287d28197 0xecc47f80270f81 0x1d43f78ad10236 0xd8e044880c8577) (w 0xe5608480970eba 0x18bc1ca845b0c9d 0x192c18682bb02c2 0x154406582970c56)) (q (w 0xa1c34480070d46 0x1a9c35880a704fe 0x1a8c5b580d70d66 0x35c35986a7000e) (w 0xb443a08400814f 0x2ba4327810915e2 0x1c1c317816b061a 0x131433d83e90c96))) (q (q (w 0x1c35186ad169e 0x35c35983470d4e 0x1d0451c85a88197 0x3f430284d9041a) (w 0x6d406586a9148e 0x29c1a385070d5a 0x2a4a065c6b50356 0x13641ae884f0812)) (q (w 0xb440ca849f07f6 0xb2c2bf816b104e 0x1a8c356864b0472 0x1acc35a8507000e) (w 0x1214075807501ae 0x29c35380cb0d12 0x2a12053c6b50356 0x215c06f8a5712b6)))))) (q (q (q (q (q (w 0x15445a484c5169e 0x26ca065c2bf0d5a 0x10a425740eb821a 0x32e06586a881fb) (w 0x1ac400f86a3038a 0x1ad405386a501d6 0x6ae25386d281d7 0x9fe351885f0f95)) (q (w 0x159c3de808101a1 0x21ca143c52f0a6a 0x19425a82870f9e 0x6ac26c827f00d6) (w 0x7c35186ad08e2 0x6ae25381b5038a 0x136413fcaaf1121 0x3ac0d586a9148e))) (q (q (w 0x1ad405386a5036a 0x1254446884e81d7 0x1a220d5c4d904fe 0x1a8c07586b10332) (w 0x1ad405386a5003e 0x1ac213fc0d70d66 0x6ac35242878332 0x39a0d5c6b5014e)) (q (w 0xb040c285b712c6 0x7343db82f70572 0x126424b819505a2 0x1d413f85070942) (w 0x1a8c35686a90356 0x1ad405386a5003e 0xde20d5c0eb0d12 0x46c0e78447015a)))) (q (q (q (w 0x13ac17080490096 0x174431085e70bee 0x1f0419b85d50be2 0xafc03a88cd1092) (w 0x1ab4056c8e30aa2 0x7c351840b090a 0x3ac34481ab0d4a 0x1aca053c6b5014e)) (q (w 0x3ae35280d716c6 0x6ae0da8765014d 0x81403d80330325 0x62c0f488bf048a) (w 0x279c251805b14c6 0x3fc317407b836a 0x6ac07880790327 0x914336862e839b))) (q (q (w 0x1b440f386b10462 0x6ac03d86a9036a 0x2b8a0f3c669014e 0x6ac0f3804d039a) (w 0x79e0268ae2839b 0x71e35284c5038d 0x71c5bc810f0055 0x79c36886b101e2)) (q (w 0x6d40e6817d0312 0x29c0d5807b0d52 0x29c3348a630cd2 0xac410c85d88057) (w 0x1ee11d81611372 0x626086821b014d 0xbec2f5833705c1 0x44e08981a905ee))))) (q (q (q (q (w 0x1ac25a853510e5 0x17720d5c11d0f7a 0x73606b81890a86 0x7ac41e817d038d) (w 0x199402d887104f2 0x18bc12286a513ee 0x1aa4356855f00f6 0x6d40c4825b039a)) (q (w 0xd8450e41e7814e 0x25cc2cd80350882 0x184416184c70812 0x35c2af86ad12b2) (w 0xd635486b1098a 0x3c401a85350bd1 0x19a40f382a104f2 0x29c0da81890d4a))) (q (q (w 0x29520f3c6b1039a 0x13642cd83bd0882 0x102455982d1093a 0x205c1db83b907b6) (w 0xa84297853508ee 0x9e407881c7006a 0x6d40c486a5000e 0x1acc0e686a90d62)) (q (w 0x19a415086ad01ae 0x2343f24035814e 0x16a41ec8abf0c96 0xd741b0836b046a) (w 0x136427d850f0a22 0x10bc2c1408d8d5a 0xd404685750ade 0x18bc0f381e303ca)))) (q (q (q (w 0x1314356855f00f6 0x35c35881cd0d52 0xa8c12d80a70056 0xae05386d5014e) (w 0x35c35980ef017d 0x1a2405380358d4a 0x1b4492407b8056 0x1b41688128811b)) (q (w 0x3ac354406d811a 0x2a4402407b80f6 0xe5c12a86a702ca 0x102c358808d80ea) (w 0x2a634485430d52 0x29ac28783610ba1 0x35c0cc86b2817f 0x1ec05486a301d7))) (q (q (w 0x23e401586890d62 0x1ec053843b014e 0x18ba015c0a70546 0x25c327407b9372) (w 0x120c5618140814f 0x5d429d40a98956 0x1aac12d846d0bae 0x61450440ef8056)) (q (w 0x2a42db81a90d12 0xadc07786a901ce 0xe3c53588b50986 0x107406f80dd0aa6) (w 0xfcc2e08339007e 0x19a40b287f9069a 0x141c01586ab0d5a 0x1ad408686b3000e))))))))) (q (q (q (q (q (q (q (q (w 0x2a606b83970bba 0xa8c05489970d4d 0x13bc32540a98d6a 0x18ac0ae40ef860e) (w 0xf2c07782eb00ae 0x1774214810d0056 0x1a22077c0d7072e 0x8dc15b87cf1586)) (q (w 0x58403882b105ee 0x5062678af28253 0x22f43e584b510e5 0x50435487cf08da) (w 0x172c0734175838a 0x22444b184e70313 0x1edc3e087cb0636 0x9240ba868900ea))) (q (q (w 0x135c094862f070e 0x1aac35683cb05a2 0x35c1cb85dd0a0e 0xa6414686a70abe) (w 0x1a9c21480ef053e 0x1774086802b0cd2 0x3be05480d7072e 0x17041e384090bd9)) (q (w 0x22dc220839707ae 0x43414680d702ca 0x1aac07783970bba 0x2a605480d70056) (w 0xf241a789d104f1 0x17741eb810d0056 0x3bc22080d7072e 0x1dac41d40a98152)))) (q (q (q (w 0xb440f0828d02ba 0xc1c33740ef82da 0xf2c2c184ef02d6 0x434151843b0ae2) (w 0x1a9c077807a8253 0xef406883cb1266 0x25bc2a88a710812 0x192c09486b50d96)) (q (w 0x2a435885dd021a 0xac35586ad072e 0x2d443bb407b81ae 0x100c0b5846708b2) (w 0x1aac4f7864b0d46 0x35c2bf86b10aa2 0x1b2c4f840a98abe 0x3bc05486a681df))) (q (q (w 0x2a6351801f0d4a 0xa4c3508741147d 0x1a94356884f0ace 0x1ec351801f0aa2) (w 0x52439b40ef8056 0x1ab43508741147e 0x7c35284410a0e 0x1aac273807b0d46)) (q (w 0x1ec05480ef0056 0x53c35240a98056 0x3be03d86a3003e 0x2a607780a90d4d) (w 0x1e8402981f70d49 0x1f1c0ae40ef889a 0x192c344830d02d2 0xa8c08684af011a))))) (q (q (q (q (w 0x3bc20480a90d6a 0x1ecc31787ad0d62 0x1ec35186a500a6 0x1a9c0b2802b0d56) (w 0xbe45b38a5c8253 0x28343d6837107ea 0x3bc09482d703ee 0x1aac35686a702ca)) (q (w 0x3be03d86a30056 0x1ac03285651621 0x1ae35682f90712 0x1c435889df0c5d) (w 0x1e2c1d282f900d6 0x2a435a86ad141a 0xf6c1f480ef0882 0x14c35282d70b8e))) (q (q (w 0xac355807b0d46 0x42446787da80d7 0x116c165864f0d12 0x1a9416b8615102e) (w 0x16b4151830d0d62 0x584317864b13be 0x1ec35186ad0cd2 0x1aac07780a90d6a)) (q (w 0x1ac204815f0056 0x3bc03d86a316d6 0x16a42e583008253 0xdac0fe4149846a) (w 0x25e40a485150a22 0x52629785530aae 0x1a920a7c6ad0bb1 0x53c4a686a10b5a)))) (q (q (q (w 0x1a8c05480ef04b6 0x53e01586ab00f6 0xb443508aa50d49 0x14342ef881082eb) (w 0x13240a782b1046a 0x110435681490aba 0x5d403586ab0252 0x1a8c05480ef0812)) (q (w 0x12420a4c02b00f6 0x199a0a7c20f0426 0x28720e3c46d11d6 0x133458889730672) (w 0x172c31181c70c32 0x183456288110bbe 0x71e22086ad0b96 0x53e4a6814f0561))) (q (q (w 0x1aac0948149038e 0x3bc204817500d6 0xac03d86a30152 0x1ec2d686a280d7) (w 0x273c508407b81de 0xac35587370a6a 0x1a9403580a90d6a 0x2a435a842f00f6)) (q (w 0xc7c2ae402b81de 0x1c9a035c3f50896 0x24bc199407b8572 0x17c444b832c8153) (w 0x1e9c206802b0d3e 0xda403d40ef8d5a 0x24544b680ee8253 0x2dc43d3840d0252)))))) (q (q (q (q (q (w 0xfcc2a8855d0d5a 0x1772077c6890d46 0x250c247412981ae 0x52629c853504ce) (w 0x15720e3c2ed0699 0x14dc297892d0516 0x1e341ce81c7091e 0xfcc356819f0292)) (q (w 0x526015869f0d46 0x128458e82250ae9 0x1a8c3c686a9155a 0x1aac278802b0a0e) (w 0xa3c2c741c78d6a 0x1fcc3098263039b 0x78e16082bf0646 0x128454082231051))) (q (q (w 0x25542d441e589e2 0x1fcc131828f0556 0x79435488e300da 0xe442ae84c303c6) (w 0x71c29c8531071e 0x10ec0a486ab09e2 0x4a428386ad0d6a 0x1a2434f86a307e6)) (q (w 0x1a9c28380ef0056 0x1a8c07586b080db 0x742036c68900da 0x1ad2011c0230052) (w 0x1a24036808d006a 0xf8a014c06d07c6 0x1a2401486b10816 0x13840b8402980da)))) (q (q (q (w 0x23640e86a4806b 0x1a9c34f8029003e 0x1d62014c06d0056 0x12ac35586a911c6) (w 0x18bc1258525094e 0x157c01487b30b02 0x1e7426186a30d4e 0x1b600f84d901ae)) (q (w 0x1b435884e31581 0x1dec5b8879d1122 0xac34f82910d4e 0x1a9c00f86a307e6) (w 0x1a9c015869f011a 0xeec19b844280db 0xac34f840f01f6 0x178c505408d8d4e))) (q (q (w 0x46c34b8b2b0b2a 0x2343568b0f01f6 0xac34f86a7130e 0x1a9c4ce86a702ca) (w 0x287c0d68a0a811b 0x45c59586970b3e 0xfcc1fa82f30236 0x1a7c35680fb011a)) (q (w 0x1a9c01481c50056 0x1a8c029844c811b 0x1a9435381650cba 0x2dec55f40eb811a) (w 0x39405340ef87b2 0x2afc04580870ffa 0x1b435a866901de 0x25cc26183d90812))))) (q (q (q (q (w 0x21e075864b02d2 0x13dc29480c70a4d 0x10744b984c3010e 0xdcc358862f0496) (w 0xa435687ad06d2 0xa0c204806d0d6a 0x3ac4ce833906ba 0x1a9c04686a500a6)) (q (w 0x14e35180d70056 0x1f1407385370bad 0x37c40885cb12c2 0xac2043c03f01ba) (w 0x1aac043828f0422 0x130c3d686b112ba 0xd7419c841d14d6 0x19a41f985c1069a))) (q (q (w 0x1b435a80290d5a 0x5940758409011a 0xac353869f00a6 0x268415e80428053) (w 0x1a7c00f86a50aa2 0x83458e40538056 0x13641a184a10ee2 0x272c448873d0d52)) (q (w 0xa4428384410d5a 0x1a8c355802b0d3e 0x1b6014868900a6 0x16bc44b82c916d9) (w 0x14dc29c858f0b8a 0x29dc3c282690466 0x1d4036819f124e 0x1a8c34f82910d5a)))) (q (q (q (w 0x14e015868900a6 0x67c2fd892b04d1 0x4bc352406d8522 0xac34f8409084e) (w 0x1ad401488dd0052 0x2aa4014408780a6 0x15ec2788087011b 0x21e01480530d6a)) (q (w 0x2314053c9910d49 0x9a429b80f101f6 0x1a7c0cf808d04c6 0x29a046c0290056) (w 0x293c24880f101f6 0x67c014808d09b2 0x21c355802b0d3e 0x1a2402986b50af6))) (q (q (w 0x1be431740538052 0x1d243258adb07d2 0x5d435187cf1316 0x25643b081a305aa) (w 0x1ab4238846d1086 0xa42138053038a 0x1aac015869f166e 0x15ec3348894810f)) (q (w 0x70a046c029084e 0x62c0f481f1009e 0x1aa2053c2470956 0xa0c04680a7010e) (w 0x1364029802b01ae 0x110420d408789f2 0x1a9434f86ab0052 0x157c043808d8056))))))) (q (q (q (q (q (q (w 0x20942af808c810f 0x21e014857b010e 0xbfc046c84901cd 0x13942e5860d0832) (w 0x1ab4448873d09ce 0x1aac28380290882 0x1a7c35183ad0522 0x21c35a802b003e)) (q (w 0x1a9407d882a814f 0xa44053802b0d3e 0x1a7c35580870d6a 0x26242df40878056) (w 0x9a4088853901ee 0x76410b87910f0a 0xd0c14888b10ee2 0x7c35188910e7a))) (q (q (w 0x1ab41488a7d0d4a 0x121401585070d3e 0x14e0298087094e 0x21c02988790d69) (w 0x3dc39f40538052 0x29e2018518810f 0x31e01485ff0c95 0x1d42cf825307c1)) (q (w 0x45c08d8b2b0ff6 0x35c35980070d5a 0x3ae015869f01f6 0x3be2a98ab90ea9) (w 0x4a61b584c914f5 0x28741ed881707c5 0x3ac16980ef0252 0x1c35180fb0836)))) (q (q (q (w 0x110402986b10d4a 0x1acc015869f0052 0x1e3a077c6ad01ae 0xee415681290726) (w 0x1ab407d80ef1542 0x1a7c220841b01d6 0x14c35880290056 0xaac09740ef8d4a)) (q (w 0x110420d80eb01de 0xac34f86a50052 0x1acc029828681d7 0x1f8432540ef81ae) (w 0xca407f862f16a2 0x1d5a094c0290d6a 0xbbc21f41498622 0x1ab403285ab0e92))) (q (q (w 0x35c35980530d62 0x20402285c880cb 0x1ac435682db05da 0x69421f404580a6) (w 0x1ac4015869f0e96 0x5c606b86b300a6 0x5c416d80450e91 0x2afc19a80650232)) (q (w 0x119c1f4864b080a 0xf3435180c70732 0x1ac435581290d5a 0xa407584270292) (w 0x1ad44d280530d6a 0x21aa022c1290052 0x1ffc24f85730946 0x192a032c4fb05c6))))) (q (q (q (q (w 0xfa440f80650a02 0x1a7c44980c708ce 0x3ac01484270056 0x4a402986b10d6a) (w 0x204c1d44045808a 0x27c1a88199005a 0x19a420283fd157e 0x14c35880d70d66)) (q (w 0x5b435a80eb084e 0xf0c5b2864b0052 0x4a4075842710f6 0xa402284570d6a) (w 0x1a8c053864a80cb 0x3ac213845700ca 0x1ad40948029008a 0x14442518974808b))) (q (q (w 0xdc26c822d0566 0x50c40980db0072 0x232405e82311452 0x109c334808300f2) (w 0x1acc0cc86890d6a 0x1a8c02986b101ae 0xa40b680eb03f6 0x31406d8a94806f)) (q (w 0x7fc09180890276 0x19a404b809d0c9e 0x2b1a032c02902da 0x28a4032815d1016) (w 0x1a2401b8b650f92 0x7ec351864b0332 0x109c334816d008a 0x1ac401486b501d6)))) (q (q (q (w 0x4a406b86b300a6 0x3dc08940458326 0x1aa43e782b30c82 0x1a7c1d680530d62) (w 0x3c45a086a30056 0xa435a80eb008a 0x20418185c880cb 0x472053c0f70222)) (q (w 0x1f72063c303128a 0xabc10584c3126a 0x2240c580a7018e 0x6643178689048a) (w 0x22c40b58ac70f0e 0x1ac4356866900ca 0xac34f842700a6 0x2d0435180d70d66))) (q (q (w 0x1ad4075804501e2 0xa421385710052 0x193a032c6b501d6 0xe0c04b8123006e) (w 0x24fc0ae8159080a 0x11407880eb084e 0x44e014816b0d6a 0xf2c26982d10151)) (q (w 0x304327809f0256 0x1140788427006e 0x224014816b01d6 0x19a435a8113158e) (w 0x109c22e83c6806f 0x3c435a80eb0052 0x27c4fd40a9808a 0x232406080370c9e)))))) (q (q (q (q (q (w 0x2b1c04488cf0152 0x1f2408a8a290226 0xacc063868902d6 0x1e1c05381990c5e) (w 0x109c35686691162 0x1a7c03280530d62 0x1a8c06b86b30056 0x3ac02280f11682)) (q (w 0x26e201bc0290d6a 0x109c089862f10fe 0xa40758037051a 0x192c02986b10d6a) (w 0x11621483ca806f 0x1ac40e284a30195 0x1a8a032c03700a6 0x29e01b801f01de))) (q (q (w 0x29c3448065092d 0xdc00f86a309b2 0xa4402983be80cb 0x29e01b802b0d3e) (w 0x121444880650085 0xac34f8291014e 0xac0214065806e 0x2512021c485006e)) (q (w 0x29ac28482f91162 0xa422086ad0ec6 0xac34f84e109c6 0xeb439e80530d62) (w 0xdc00f86a30e82 0xa44021806505a2 0x7e01b802b0d3e 0x1a7c00f82911121)))) (q (q (q (w 0x268200fc0370056 0x1aac365848b0a5e 0xdc03282d1003e 0x7e015869f00a6) (w 0x7b2014c3530ab1 0xc843ec402b8856 0x10e28b86de806f 0x29ca029c7ed0b3d)) (q (w 0x1fc057406589e2 0x584038811d01b6 0x424304407f8476 0x10f41bb40a7861a) (w 0x3c43bf40a99332 0x1c64057c0a70d7e 0x108c2168376818f 0x35e085896a8197))) (q (q (w 0x3ae21c843306ed 0x17c05bc0b706b5 0x57417282250456 0x1824093810b002a) (w 0x20c0b480e5027a 0x3be04580eb013a 0x3bc09a80d702ad 0x20c045816901d6)) (q (w 0x207435f40d7813a 0x55c41980c681df 0x100c09a83770e02 0x8c451540c787fe) (w 0x1d1a089c7bf03ae 0x2e41ad412986fa 0x2e638c84ff045e 0x1afc09487010226))))) (q (q (q (q (w 0x29c026805b00b2 0x3943048015029a 0x20c0b4809d018e 0x2da095c1270116) (w 0xd24061405180a2 0x8ac10f805100be 0x54095815d044a 0x39409e8609024e)) (q (w 0x20c0458169018e 0x2de06b86f3013a 0xf9405381130d7d 0x20c0b4821f043a) (w 0x1c0438c86f3013a 0x31e1ff8814814f 0x2d4027885d01dd 0x2d405380c2816b))) (q (q (w 0x1c6406b86f3013a 0xd5406587010152 0x5a406383770696 0x3ba053c0b70116) (w 0x1c040538609061a 0x2dc05480cb0e32 0x20c04580d70de6 0x2b1c21e815a814f)) (q (w 0x1bcc09689088153 0x55c14c86bf103a 0x2d609286790e9a 0x2de33c829901dd) (w 0x1bcc05b80af02a9 0x2a438c80b501d6 0x49409e84030e02 0x22433c80a703fe)))) (q (q (q (w 0x31c1bb809f0106 0x7a053c08b02d2 0x29e05380a981da 0x32c38084090cb9) (w 0x2be05386e30116 0x19e404e87e903fd 0x1e6c05c40b58112 0x16437981290e02)) (q (w 0x1824085804d00b6 0x48c0ff80f106ee 0x56c3a6815d024e 0x2240b48679016a) (w 0x29c37180830116 0x29643794059815e 0xdf402f87010216 0x87c02880c30692))) (q (q (w 0x1afc0ff82a7044a 0x19e456387190532 0x16e26c856680a3 0x1c042a8837d06b6) (w 0x1e5408586f314b2 0xa3402881f91512 0x2b1c38c82990d7e 0x2bc1f340518cf2)) (q (w 0x296438083fd024e 0xa6435f80a70dc6 0x22402c8ac70e32 0x1bcc04583770cf2) (w 0xddc09381570216 0x1b8c045816900a2 0x22402c80af014e 0x1c5c2a086a880a3)))))))) (q (q (q (q (q (w 0x1bcc05ac00700bf 0x18240918157020a 0x29c371816900a2 0xf9a028c0af0106) (w 0xddc30480d9026e 0x54c04f809702a2 0x20c057805900a2 0x38c00f40518116)) (q (w 0x1440b4813900b3 0x1d7c00f40a78246 0xf440bb8284815f 0x1341f48a3708ae) (w 0x150438b40b784b2 0x7c05b86f3000e 0x55c09981250a0a 0xe5c026807702ba))) (q (q (w 0xdf406080bd0196 0xff42028377013e 0x150400f40b782d6 0x219c2a082848173) (w 0x182403c876b021a 0xdf405e80cb01a6 0x10141bb809f02d6 0x15fa06bc05107fa)) (q (w 0x266c14281770546 0x219c092814d0486 0x1bcc00f80d70272 0x18240178079016a) (w 0x34c05e83e9072e 0x27c028837d0182 0x101406583fd06ee 0x14405b867902d6)))) (q (q (q (w 0x58432b863b016b 0x32e2188148816f 0x23a2069c423131d 0x41c24940d78c2e) (w 0xcbc26a40d9821e 0x1bfc00386ee81cb 0x194c003865081d7 0x247c00389d881df)) (q (w 0x13c0268270820b 0x1bd400386e4809b 0x44e1f98650820f 0x93a094c2cd0de1) (w 0x10d456f412b87ea 0x4ce1c1846a825b 0x4de17184390795 0x3a001c003003d))) (q (q (w 0x226a0a4c40507fa 0x29e20a6c65101d2 0x233417b836105b2 0x5c606785a882a7) (w 0x237a0bac4c50fbd 0xa3c27641778876 0x151c00f418b8522 0x66605384928327)) (q (w 0x56a0d6c2bf0d19 0x22ca0e1c09d054a 0x48c0c1c1c30306 0x80c04a40e381c6) (w 0x23ca04ac0c3017a 0x27ec1fe81c7802a 0x10c37941d7880a 0x71e00c81c68087))))) (q (q (q (q (w 0x1eb2099c16f0265 0x15543b141d987e6 0x7961a1876283c7 0x215a0f3c8e31665) (w 0x7ae15f8b4910d2 0x7b61e1875b1181 0x144428a831d03f9 0x7de1498a3e83e3)) (q (w 0x7a0fcc27d003d 0x90c01640e981d2 0x7ee21e8aea805b 0x68e0d181a51245) (w 0x9720feca55169d 0x2c7c1d78a4f090e 0x80e07d84db106e 0xef420b829507f1))) (q (q (w 0x154451c884f1122 0x4740ee8116840b 0x83621d8aba83bb 0x2c82107c58d003d) (w 0x1132109c3110862 0x3b40a1421b87da 0x19dc57d86e281db 0x87624285070942)) (q (w 0x142a10fc2d7163d 0x4fc0a680b30216 0x2764093801f027a 0x15fc233838306fa) (w 0x1944214854902da 0x151400f40b38abe 0x290c115c6e30447 0x1b9c29a83931582)))) (q (q (q (w 0xbea116c4e3068e 0x16a2127c03706d6 0x94e20a834709c6 0x7a0c3c187003d) (w 0x96400f42558e72 0x97639d801e84b3 0x7a12bc257003d 0x9ec00f418d831a)) (q (w 0x63e0c7801e84cf 0x7a138c867003d 0x6c00f427b914a 0x9f63ea801e8037) (w 0x7a13fca6f003d 0x2b5c00f42838ef2 0xa2e407801e850f 0x7a14ac603003d))) (q (q (w 0xec00f429793fa 0xa9e2b4801e8077 0x7a0a6c14d003d 0x7ac00f40e381c6) (w 0x7e076801e83d7 0x1cf2076c0b90dd9 0x7962a8856703ca 0xace4b1893b05f1)) (q (w 0xae608481030c3d 0x131452b897303f9 0xdb42d441fd8aa2 0x213c52b851112e6) (w 0x5d215dc551077a 0x29ac4b285a9058a 0x20e44594175898a 0xb062598b1c857b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,125350835830825),(3,8120885333),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,14295408774),(15,990909026748571788),(17,37936372719621),(20,15436669071),(21,77380661380305079072579744),(22,596749969941091719748711989381),(26,314470926228545318505708773431),(27,8187912261),(29,7231862353554092130437),(31,32039928803546090067722260),(32,477415649052983318),(33,1026938377012428841),(34,123709488152726),(38,855785096552194183),(40,1026907036435193956),(41,3099237672860057223174),(42,1035923583082487951),(44,10537312403),(45,131400163344446),(46,1148550411634647175),(47,15301804132),(50,9408924972110761935031),(51,26391030841351),(53,67076719624269),(54,67103352950395507508174889),(55,2751643665),(61,46734613520425),(63,8117288054691828727825),(64,222656809050118),(67,3691151367),(70,123314566148796280744820812),(74,515044717463179285298995593348),(82,8301967182757513920662),(83,1026907036569444452),(84,14295474325),(86,314470623812604965760795320361),(87,87971467518092),(88,53330877489160),(89,4868335444392932456470188749955156),(90,68917073748248871299743829),(91,8412728729030460350497),(92,249),(95,117572205417138685351731276),(99,986405427121201300),(101,9445881515601102069975),(103,5704917069),(104,222109872504895),(105,15101288605),(106,981889732597473426),(107,32040260898990309553471508),(108,1080982120351064196),(113,77077212084472448029974673),(114,130307430523052),(115,123314566148801228547145804),(116,10537312389),(117,1144031967324389497),(118,14228062292),(119,117661972529273),(126,123709488152759),(127,180241),(130,8043744303019680432249),(131,1035945576267456614),(137,116558702321757),(143,1966243),(144,10773384983336035090436),(148,1008923978503233632),(149,572018182484402269),(150,9408825870374608806038),(151,51682885484599),(153,77379554481080115515334801),(155,127008023109782),(160,72846562313399169212326057),(163,8228238735114278961292),(164,1013431426018943109),(165,68007870329103000978653317),(166,116558232862804),(167,56629546836000),(169,153825244167954561093924244692535169163272),(177,7674638256168252833927),(184,3911115114327568924718),(185,56631425687559),(186,4169441597749902032942),(187,1148536666665009284),(188,67103315912816914985099409),(192,160531382312964),(193,631416521395998294262022307985),(194,160535408844804),(195,11611218085),(196,33853834109359940533059630),(197,4095654622004349755447),(198,11342749829),(199,15369314469),(200,876636),(201,213),(204,72543961599320227121758308),(205,56630687752199),(206,1008906931979452512),(208,10470162465),(209,3911173661120979591189),(211,3910952963297755062278),(212,224855832305670),(213,3726625146243735879700),(214,954855486757838888),(222,127006345191559),(223,819750800968704134),(224,1035923583082487942),(225,9408839372927153684625),(227,131956026753228),(230,213862125658167),(233,14610298734673213898820),(234,53332153114692),(235,1080987620459790493),(236,7584096341),(237,201767833649191),(238,218256749363220),(239,572019281995948094),(240,572019281995808830),(241,314473948358581881094726598732),(242,38387305914903150744666174),(243,32040260894488359261085774),(245,101162653884501),(246,9445881510103007035607),(248,4169450606049205370928),(249,26911522862),(251,4685950428515368796223),(252,16711622839),(253,9408771827179080302737),(254,314470926044055363070286528588),(255,102266259734690),(256,10773348925400146034692),(257,4686022496006085206071),(258,314470926191651833657562923063),(259,6383316631413488566420),(260,15906668685),(262,1153061706769203362),(263,136901949841558),(264,56628540219439),(265,1148544363515281623),(269,53332622925856),(270,328070920162923457860695072102350231773206),(271,69825901289527),(272,247724370938896392),(273,229),(275,77077507516117049029140630),(276,68010157747887788702957702),(277,14227898452),(278,64077754421537855112904787),(289,1085469776657268881),(294,6510067760),(295,67077793226760),(296,70126220505415531538866198),(297,38387564236882973786038348),(298,101166680875141),(299,12416491669),(300,12349374612),(302,101166412439685),(304,247724370536169480),(307,12416639145),(311,463909248217538601),(312,12349153413),(317,14429692051),(318,101161848545365),(319,104465886945430),(320,17114456239),(321,1026907036703572068),(323,127005875314838),(325,10537320595),(330,127006345191593),(331,657599221734318173),(332,105015642783906),(336,1148522920622260386),(339,131951932645510),(345,8523472904),(346,896305396087570564),(348,963870935705747542),(349,572019282465882218),(350,631415917375819353565187702929),(352,614090803816416130056657944744),(355,549700692219197857197966205078),(356,454917444138770437),(359,131957302001868),(367,56631627382820),(372,9150598491985956544632),(382,140203236507823),(385,62126098341920),(386,1837526928123871308),(388,923326993851793540),(391,932334193106534532),(393,69825230233662),(394,986377388634980484),(395,1013431426018992285),(402,55531578957860),(403,218255205761042),(405,9445818464106941358256),(408,69825498636335),(413,423386199232225349),(416,38387453479846891496267846),(418,69825498636373),(422,6510256208),(427,69823398966405338145874054),(428,1148531717184946326),(433,72845455256526777952116878),(434,1117010915222388856),(438,69827176046639),(453,224855832584224),(460,7583998029),(467,8781690572729525764137),(472,4501492001024707772462),(474,32039855016569795229704224),(478,67077793497165),(480,56631426146372),(495,1153061707239112815),(501,7584178217),(526,38085074455495893823635532),(546,107),(551,477434893123829792),(553,4685981961960171225126),(559,46730720731144),(567,10847144930335655264275),(582,7181492262),(585,131951194325124),(599,122060220711095),(602,161085232160777),(605,118209849516095),(606,6778626056),(607,8523595809),(608,6510190624),(614,1639371844329701452),(616,72845898136035275568423069),(628,62129655373872),(630,4649079464414407147566),(634,1085495069048692902),(651,963825851366547497),(654,4132561623151150727214),(655,1040449723772100743),(656,14647169684478779080710),(661,77077913376038260135559344),(688,463918594536169494),(706,213856219611140),(707,131951059345446),(708,216055242866692),(709,56631627210784),(711,26106216494),(712,222652312633348),(713,13429779186394455572556),(716,59379735519302),(717,9408956497308086419646),(718,3252501),(719,378313914779222020),(722,3252503),(723,3173083187703512612868),(724,477431043759636526),(725,3911124121526621863942),(726,123709488275639),(728,3252517),(729,3911169140478318010374),(731,3350821),(733,3252519),(736,53332018831392),(737,218256682410002),(738,26575978542),(740,27112849454),(741,27448393774),(742,4132548081012563050512),(744,1751958535203831884),(745,1769972933713313868),(746,1824016129241759820),(747,463926293533294599),(748,567511831393255470),(749,53331481591825),(759,6107603012),(760,1783483732595425356),(761,3318111),(762,80273342496875),(764,572019282398552126),(766,80273342496852),(768,1842018980529963016),(772,1026900988382969956),(773,954843394345042004),(775,1143994578694602878),(783,963850593599782998),(786,819735405523927094),(787,1035908187637710950),(788,1008886589873487968),(790,657604719426961424),(793,1117012568181407864),(800,62129320009813),(819,110621361578704934185582662),(829,7584129041),(830,657599221734514775),(831,56631426015279),(832,46731995906053),(833,77380144799411771899355281),(837,3726683705136069853220),(846,136349106503689),(855,1876131),(859,8892371067959182549047),(865,50583239294981),(870,1144039658134085701),(871,62128917037073),(875,532369834232716843631435153543),(876,6493974569610130817105),(877,1116972980930379896),(878,15033368672),(884,6494042131851214160008),(892,77077913344508114605678737),(899,69826572550191),(910,1116993323036344440),(915,5369266217),(917,378340303259713542),(919,62128782958640),(926,8523595838),(928,8523456582),(929,574473998380395573308752715798),(930,7674732831760427630725),(932,32039928803546090068017158),(934,8191210155471317213326),(935,69825297104947),(936,47832447057940),(937,127558852305022),(940,572018182484344908),(942,101167352086678),(944,60480052568134),(947,55531511914532),(948,140200082071702),(949,1013423728363749521),(950,136351858475049),(951,32039670540121858879045636),(952,504464188006580270),(953,1040449722765156487),(954,1153061708514517182),(958,3221561380),(960,1117016417612955768),(961,77077876473537963310186646),(962,69822679760934),(963,7583809553),(964,508960089911697440),(966,55531511914578),(968,69822679744544),(969,495452588020785190),(974,8523710556),(975,54431530385428),(976,62128917299232),(977,9150292210922579591288),(978,477436539169972228),(980,1080989267109191734),(981,62128917282848),(982,7584096348),(983,9445818464106941382829),(988,10133700616),(990,55531042127892),(992,4698177577),(994,218254266122244),(997,55531042029576),(998,3910988997042643320836),(1000,13355221033),(1003,1026920776303419446),(1005,67102135271651103778979985),(1009,122060287959063),(1013,57732591180710308773789829),(1014,22542538678277),(1015,2751725588),(1017,3910957464148536082436),(1018,140203706269879),(1019,222104033468420),(1020,53332622876704),(1021,3691249671),(1024,80273342496881),(1025,391851654179504150),(1026,2751725590),(1027,56630687752233),(1029,62870636653085369849487502),(1032,26575863854),(1033,140203706269883),(1037,8523595831),(1038,69825498636343),(1040,47834460635191),(1043,3221561382),(1045,4685936913316762279958),(1048,1148550411634614491),(1050,8892267488468502978696),(1056,140754602959031),(1059,7181475925),(1060,6778740821),(1061,463918595072901142),(1062,631421964071223011381980954781),(1063,8523726942),(1066,140754602934383),(1067,62129185521700),(1068,7342632904284024488068),(1069,62126970707985),(1073,109408319979558),(1074,1013431976379195542),(1078,8855473099851636269140),(1081,10773353456489376055300),(1082,828762946817564807),(1083,1040432681274491015),(1084,140203907670241),(1086,62129655382057),(1087,140202632265839),(1088,131951059410985),(1090,72846082459336082153635976),(1091,56631627399206),(1093,8781650092566125265041),(1095,59380406648917),(1096,8523726910),(1099,218256749289476),(1100,15053052129185513554001),(1102,495452590638030889),(1103,7584178224),(1104,8892262985418631422092),(1105,6509740049),(1107,69822679752751),(1109,279253416822448149),(1110,747683310117830710),(1111,72846562295392469364818062),(1112,4161200147),(1113,1148513574035144861),(1114,53332421550148),(1115,572010485097603104),(1116,140754602877111),(1117,4501460462632102674469),(1118,6778568709),(1120,1035949974583173326),(1121,283757016315666464),(1123,8781690611216795689105),(1124,62870636635070971340005509),(1125,140754602934455),(1126,55531042111529),(1128,121502813577301),(1129,9371914363979785339006),(1130,62129185767492),(1131,53332018855968),(1132,30239321489415),(1133,7181475876),(1135,999917878961782916),(1136,277330608876325199904686833680),(1137,6778691661),(1138,59380540940324),(1139,6778658893),(1142,26391030702085),(1143,54429986775062),(1144,59380540940356),(1146,56631627014151),(1147,572024229395554336),(1152,55531578884132),(1153,55528558764037),(1154,118210252169382),(1155,55531042119757),(1158,572015433638223927),(1159,16107004001),(1160,1153061708514443471),(1162,33853944816854227697123404),(1164,9445818460806795624557),(1165,222108462751785),(1166,69822209974304),(1168,9445881505702342918306),(1172,999917878961684551),(1176,1153061708514517214),(1177,14942434715138039472204),(1179,1004420928631717972),(1180,140202162454711),(1181,8523472967),(1182,6510329873),(1184,262472306053440099686055247892),(1185,122060219670551),(1188,9408924972660719100111),(1189,8117490718327281189009),(1191,6493974569610130817159),(1192,30830781623002576042762246),(1193,4685950406522048790532),(1194,53331616104480),(1196,6778798157),(1199,463924644199129120),(1201,8523489359),(1202,477432693496856622),(1203,262474421784300385030095011844),(1206,55531511914501),(1207,69826572509278),(1208,62129789771824),(1209,7248535643),(1212,62129319985231),(1213,62870636653085369849487496),(1214,7010591510953292767319),(1216,62129320009796),(1217,32039854985043495910416388),(1218,55531914567716),(1220,52232909922324),(1221,32040334703967806144446485),(1222,8302034753247350751377),(1225,9445881516150522241214),(1226,1153061708313141438),(1227,140203907621054),(1230,6510313552),(1231,34087612186641),(1232,69827176546359),(1233,100617059352726),(1234,9445881507353825247377),(1235,508963386433019940),(1237,69826572509239),(1238,53332152868905),(1239,9445881507354093748381),(1240,140754602909886),(1242,2751627281),(1243,8302034751047588880529),(1245,62129789599785),(1246,72845344589573134576918664),(1248,1117020816129425449),(1249,277330608876338712902793543696),(1252,140200014823574),(1254,14905446623357140353028),(1258,2271892347914856024107295610896392),(1259,423386197419933718),(1261,572024230469533743),(1262,9408924942419719594129),(1263,1148550411231920273),(1268,56630687997974),(1270,62129789739056),(1272,69826371133527),(1273,1148550411231936702),(1274,1278072),(1279,9445818464107210014769),(1280,4161085457),(1283,55531511930965),(1286,6912925715),(1287,633900261816965561004399952032),(1289,60480052568151),(1290,47832446959624),(1291,54432000286740),(1293,6308945939),(1296,47832447107091),(1297,67075914219597),(1299,213311966978052),(1302,4169455099752220884998),(1303,1148541614467629206),(1304,77380144799411770892746909),(1305,62127776063527),(1310,69826572312624),(1311,4685950428515368796206),(1312,1013429776952729733),(1313,32644908294256058616627246),(1317,1008926177124515936),(1321,8744747577974843482260),(1323,572024230469533775),(1326,14610298741271156154444),(1328,53331011706888),(1331,7305658333200229924999),(1333,7248502869),(1334,1148550411634647206),(1336,69826572509246),(1338,3726679202636424126496),(1339,463901001410486280),(1342,8560329651539981877303),(1343,1819512527265333280),(1349,11207573545),(1355,12819243040),(1357,1148550411231936695),(1358,3911169136079868846086),(1359,391851654649405462),(1361,160531382312981),(1363,495452588557656105),(1365,16107003945),(1369,6375989316),(1370,855785096552431751),(1371,222108462866487),(1374,837764099563708551),(1376,508966687317016622),(1379,140200551743650),(1380,614084758006465190029912342648),(1381,59243416400319521383055493),(1382,67102135271651103980306574),(1383,4685950425765985747007),(1384,47831507533831),(1385,6509895700),(1386,127005875363990),(1388,47832447131668),(1389,163857),(1392,77379554490089513927573649),(1394,101167352012950),(1395,69822142816288),(1404,7674566190327542120583),(1405,55531914207237),(1406,9445881440274957778999),(1407,131951059345444),(1408,9999400968),(1409,8191250689517230932103),(1411,160535408844809),(1413,508963389520404559),(1417,1153061699252314167),(1420,59380405968901),(1421,56630687858729),(1426,59380540940373),(1427,9445746396616157954208),(1429,2147663877),(1434,3911137635074149244974),(1435,60480052191239),(1436,50583239294995),(1439,118208439771199),(1443,140202162446502),(1444,62129185660948),(1445,139647641436193),(1446,995412629462950021),(1447,69826572492892),(1449,62129789771817),(1452,71334740861516989099909253),(1453,224855832272902),(1454,12027736550504988786756),(1459,26642366473),(1463,53332622934095),(1468,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd4162c4d912e1 0x1a6c38b82cb8472 0xb1416042cd8e62 0x5f4472872105fa) (w 0x8e4166828504b2 0x1cc438b84c50d36 0x1fcc0338590850b 0xb0626287a480cf)) (q (w 0xb1621083fd0df1 0x1c8c3878b4f0e3d 0x164445e84cc859b 0x163c2e489730c26) (w 0x12240d287410eb2 0x22c444884e704d2 0x2b6c1bc41a58e7a 0x133416182fb1316))) (q (q (w 0x2d9c20c82ff12e6 0x17dc30986070b22 0x163c0f985c90b8a 0x139410f81a501ee) (w 0x1cf4458889109ce 0x71422086e703e7 0x2bec44b42c38522 0x133423681f3034a)) (q (w 0x186420c82ff12e6 0x139c2e585c50c1a 0x224439e84db09ca 0xa441d684410dce) (w 0xb4e0b58a3083e7 0xeea175c81d0dbd 0x1e72177c9d70e86 0x118c47083e9063e)))) (q (q (q (w 0xbce1ae8409082a 0xedc17785350439 0x1c9c0138952843b 0x57c28386e705e6) (w 0x105c56c80750236 0x1b8440386e5043a 0xf5408d816101f6 0x152436f80fb00ea)) (q (w 0x158c177402785d6 0x290a10ec0fb14fa 0xbae20a856311de 0x1314175822d076d) (w 0x138410e84a30dc6 0x87607d86e709c6 0xd2102c9f10409 0x94c09783b70726))) (q (q (w 0x3ec2a88075049e 0x81410e868d040a 0x154410186e50dce 0x1adc37240358dbe) (w 0x1bac013868d043e 0x98a013c6df006a 0x27fc126403584de 0x2684370858109b2)) (q (w 0x141c2a482910586 0x4be2a8855f0956 0xb0c4d0812b0dc1 0x130c095c79d0aa2) (w 0x1b2097c507025e 0x7cc39e840907ae 0x1b614880270a92 0x1dc403a88a70441))))) (q (q (q (q (w 0x1b439e88910686 0x80e14885070d1a 0x92c3b988c90c15 0xac40b08635070e) (w 0x1b942838771114e 0x9c13d86e102d6 0x243444883430ca2 0x81637382910e7a)) (q (w 0x63403c87451595 0x182c0a6809f06fa 0x18d4059877303ae 0x9ec10286eb0f0e) (w 0x2434370865102d6 0x1b9414880270dce 0xe9c01187f28167 0x80c3758239104e))) (q (q (w 0x224426c86e70d1a 0x1b9405982911162 0x2244097886c8167 0x1214148806d0d1a) (w 0x21b4448406d8166 0x132c095412f890a 0x224439e840d0eb2 0x1b410186e10dc6)) (q (w 0x2cc097850703e6 0xa013c0270522 0x67c01a406d8446 0xa341ef8aa6806b) (w 0x3bc33040b3806a 0xafc48087668257 0x7ce499844e825f 0x2612101c23b13d9)))) (q (q (q (w 0x1eac37d420582fa 0x8862178a9a843b 0x2192116c41f1181 0x15ec4c9424f81e2) (w 0x98e217846284a7 0x252a10dc40d0435 0x2e434d426f880e 0x1fe1ba807e8587)) (q (w 0xbae04180e90285 0x143a177c33901cd 0x17945ae42f386c2 0x139c149889085f3) (w 0x172427388908603 0xc6c01f430781a2 0x295c0ba430d8746 0xc6e26285510e0e))) (q (q (w 0x14d40c080250f79 0x1f2a18ec47b0902 0xc7425a849705a2 0xbe62e982f8863b) (w 0xc8611184c50d21 0xc742d784d9017d 0x12cc34a83990242 0x2c9434985070a92)) (q (w 0x11ec29a87bd004a 0x1a340d683210902 0xb0c11186910326 0x4865598b6e817f) (w 0x940c085af0ba2 0xfcc47183a30ece 0x1a440d68695116a 0xc760c9868d0446)))))) (q (q (q (q (q (w 0x1a440c988e30d19 0x2043fb43218446 0x2b6c47a832381be 0xe3c4ea432981fe) (w 0xc8c0d583a1022a 0x11b41e082df11ea 0x46401089668357 0x16c40e943238742)) (q (w 0xc8c06f818112ce 0x2fc34a83290356 0x11b41e08321063a 0x64c0d6868d05be) (w 0x1f2a05fc2230d22 0x21cc000802105c2 0xc142e985b70bca 0x74e29a8985071e))) (q (q (w 0xb7e17d83370f95 0x84170c4b50301 0x14d44c281d305be 0x6b41d6868d0d2a) (w 0xc8411186910326 0x9417040bf817e 0x88c34880bf0f7a 0x260a170c1930d1a)) (q (w 0x942f782e105be 0x1ef419081ad0d2a 0x1a341118691017e 0x64c346812f0326) (w 0xb0a05fc2230d22 0x1a3c0c9868d000e 0x10b457040bf817e 0xb0e4238710835b)))) (q (q (q (w 0x19e14780670b91 0x1b6a170c1c905bd 0xbee05f807900ee 0x2ee11882390176) (w 0x29c44b783bd03ed 0xd020fbc55109b6 0xc764b184e5082e 0x6e608781b91345)) (q (w 0x82a190c4db08a5 0x3dc2c242cf859e 0xfcc35c432d81e6 0x1ae400386ba865f) (w 0xcde00386f08667 0x4721a0c0490b4d 0x16c294434780d2 0x172c1b6891c80b7))) (q (q (w 0x59c2ed821b060a 0x63c05f41678aa2 0x170420e844c831f 0x27744bd88b28693) (w 0x654401434b906a 0x3ec24b849905a2 0x2a5c195434f89e2 0x25c3d143518ade)) (q (w 0x1dc21a9c15d02b2 0x1d3c4d083558686 0xc7c0f1435b8a66 0x1c1c5198567049a) (w 0x12c0d38215046a 0x25c0e0404b867a 0x10ec0bc815d03ea 0x101c00f41a78546))))) (q (q (q (q (w 0x10f45a6814683c7 0x9fc04e8054828f 0x22b421782a302ba 0x157c0af825b0342) (w 0x50c37c82a680ab 0x1561138054846b 0x15602a82670ed1 0x22c00381e30dc1)) (q (w 0x69c3858a4b0de2 0x4b410781fb04fe 0x19d431c82a31392 0x5840af80550caa) (w 0x25f4380405582ca 0xa8c381826d0446 0x1b820d3c10d0de2 0x83e00381e38326))) (q (q (w 0x69c13981f90e16 0x69e08686f10546 0x99c12e89970925 0x1f41a542278546) (w 0x94c4ef8387062e 0x89c151862d0926 0xb4c4d8800e84bb 0x9b6217857b04a6)) (q (w 0x2fc05b8a070a2d 0x284c371427f87d2 0x88c13f86df0dca 0x136404781430806) (w 0x3414085751166 0x9fe0af842f01d2 0x18dc32280070c69 0x24604881428503)))) (q (q (q (w 0x89c13f800f0292 0x974136884d01d2 0x10bc08681090206 0x5840b28055034e) (w 0x4aa0d3c2a302be 0x69c08681930172 0x85c413405580aa 0x2d4c27484ed034f)) (q (w 0x195c32f84c50472 0x88c242855f0cb6 0xa5405f842f00ca 0x2fa113c0550546) (w 0x100c00f425d8596 0x18ec3718083003f 0xa54111800704ba 0x88c14282a3085e))) (q (q (w 0x19415382950172 0x97615181bd085e 0x1c041801f0dd5 0x97405c87310c86) (w 0x10a12ec42f00ca 0x97431b8083003e 0x124c05f822702c2 0x4340818065052a)) (q (w 0x57c21782a3037a 0x166a00fc0550446 0x3a400386e1028e 0x1c2c378819d0106) (w 0x2e40b081650c72 0x15400f82a3021a 0x51e0b286548087 0x51a00fc01f0086))))))) (q (q (q (q (q (q (w 0xd640a44043844e 0x48c249808f0286 0x1940ac82c7054e 0x2b544e4842f02f6) (w 0x57c032c2a3037a 0x6760218055003e 0x1c2cd843b0a2d 0x18a4074826f0dc2)) (q (w 0x7ec0448a4b015e 0x59431c870b0e02 0x4b40bd88b302c2 0xa8c0de8ad51392) (w 0x2e40af8043033a 0x7c14380bf0446 0x1c0a6401f80aa 0x187a021c1090572))) (q (q (w 0x2be2096c14d000e 0x2bc305810910ea 0x4e2057c2550112 0x4e604182710296) (w 0x424081814d0c16 0x19c4057829904ea 0xa6409c8274815f 0x5ee33980e904aa)) (q (w 0x187c027c04f15f1 0x9dc14c80890516 0x19cc0bd82b904ea 0x1192057c0af000e) (w 0x75c1ea84230afe 0xdf41c18387038e 0x15240af8281015e 0x2be0c9801f02c2)))) (q (q (q (w 0xa6412a8859095d 0x10a413d8ae504ea 0x18e2057c0af021a 0xc84384417b82ca) (w 0x147c36b87030492 0x2240b2870d0c52 0x654146829904aa 0x9ec572827704ea)) (q (w 0x5ec00f815f021a 0x1bc20cec0af02c2 0x6740b281fb841e 0x59436e40af815e) (w 0x3a409c419d815e 0x4e405c871c8273 0x4e60ce80af02be 0x89e0b080b90c89))) (q (q (w 0x89a09cc0af0272 0x22c57c4227815e 0xa643ed804d0f02 0xe1c342809706c6) (w 0x95414586da809b 0x13413a825d8532 0x1a1412e404d8d0a 0x2ec4b8425d84ea)) (q (w 0xa6411180890e2e 0x25c39084db04ea 0x1cc412e801110ee 0x2e43428735009a) (w 0x2bc0ce8139044e 0x3ba026c01f02be 0x55c21480af8326 0x25c084801101aa))))) (q (q (q (q (w 0xc2c43a80948023 0x25c08480090022 0x15ac4dd804a8023 0x136c0ef81e10642) (w 0x196c1ae83870cbe 0x198c32c80110097 0x51c0af825b0342 0x42443b801f051a)) (q (w 0x9d402689f5009a 0x43405740118212 0x2b204ac04d04ea 0x121411186570636) (w 0xeb432d80bf0382 0x5040f386568177 0x19640258a710cbe 0xd0c05d8287048a))) (q (q (w 0x1944448873d09b2 0x96c1d685ad04ee 0xa6414f828d0cb6 0x254057810d0c92) (w 0x59400f81a10cc6 0x27d4008804d028e 0x88c32b4011809a 0x194432d831b0097)) (q (w 0x1062026c01f0cc6 0xec428e809585fe 0x1cf42f984e709ca 0x196c15583070ace) (w 0x170a057c3ad0aa2 0x26242e2853b01ba 0x1cf40f284e7071e 0x238c2a882ab0ace)))) (q (q (q (w 0xeb432d80af08da 0x88c0568656815f 0x16b4328804d015e 0x99c05f825b075a) (w 0x7c331814702ca 0x159a026c0110cb6 0xaac1578a3f034e 0x196c03a84bd097e)) (q (w 0x88c32b8267017e 0x1544008804d0ca6 0x23c2026c01f0cc6 0x792056c4cb006e) (w 0x2be3ce8a6b07ee 0x19e203dc31f00f5 0x1ec0f288490d5e 0x1a1c59f8671015e))) (q (q (w 0xad4257407b875a 0x3a404840af801e 0x4ea048c4050612 0x8a407481790112) (w 0x4341fe8127062a 0xb1a05dc42904f6 0x148a052c299014a 0xb8c22b84c30962)) (q (w 0xfa425783c70f3a 0x29404781430446 0x2bc187837b01d2 0x9ec21480910176) (w 0x24644884d9021a 0x10a405182e5115d 0xadc2f781e48147 0xc64202838109a2)))))) (q (q (q (q (q (w 0x15c0ab8127002a 0x6e416380a301fa 0x43444884d90122 0x15e1d684450852) (w 0x25c03e814905d5 0x9241b180c51142 0x10a40bc8089070e 0x28e54589048123)) (q (w 0x1ec02b828d055a 0x7e40b28193088a 0x2fc0af804d003e 0x191c31a801104ce) (w 0x64c222807b0122 0x99c05f801f02be 0x5940b0804d0022 0x1ee175835280af))) (q (q (w 0x22c175804f0db5 0x1dac174807b0f02 0x4fa027c38704f2 0xd8c450815105d2) (w 0xe1c14c80890492 0xbac38e804e80f7 0x1d34016404f80f6 0x1e043b5809f0e3a)) (q (w 0x2461c3840505d2 0x29609180590279 0x191403d8091009e 0x10c04b8154809f) (w 0xbac09e80a9025a 0x4c40b14043814a 0x5203dc0a9025a 0x187a048c1090ed6)))) (q (q (q (w 0x50c04580910cfa 0x49c092824300f6 0x29417583870086 0x50c03d813e8087) (w 0x10c14c80890492 0x10e1c382eb014a 0x1ee0ad826b02ad 0x494048802d0569)) (q (w 0xd8c03d82990246 0x1024082809f115e 0xaac448873d09b2 0xff4202840301d6) (w 0x58402783870086 0x57c00881f9009a 0xa02016c01f00ae 0x440fc802d0326))) (q (q (w 0x19c2016c05702c2 0x1a1433980070326 0x440fc8057005a 0x1c644c08722805b) (w 0x25c05d40438e66 0x49c2118a0f00f6 0x2c9c1ea404f83f2 0x13c0e381330706)) (q (w 0x13e08f81f903ae 0x1e744368479016d 0x2fc3e083e91122 0x1bbc366804280af) (w 0xb8c05f81d100ae 0xa3411184af05a2 0x43411880610ed6 0x4d41ea80c1017a))))) (q (q (q (q (w 0x6b41be807b08d2 0x57c027842d013e 0x7c2bf804d04ce 0x64c00881f9005a) (w 0x13e111863a8087 0x15e393887d08f2 0xd742338409097d 0x57c0eb8aff00ae)) (q (w 0x99c05f857f009a 0x7c323802d0c86 0x440fc81610086 0xaac2fc879c80af) (w 0x57c1ae846707d2 0x21f4262804e80f7 0x191c02b842d00f6 0xb42bf80430c86))) (q (q (w 0x99c05f81f9003e 0x1c02016c1610022 0xb43848223098a 0x7f439e404382ca) (w 0x1c0418d88e70556 0x8e402185150446 0x1c1413380bf0e12 0x44016801f0e1a)) (q (w 0xa34051404382ca 0x1c378873d009f 0x7c3868267017e 0x440fc802d0e16) (w 0x59401681e302ca 0x15c156873c80af 0x594016801f0e1a 0xe140938a4a80af)))) (q (q (q (w 0x82c02d8257040e 0x15443ce82ab0986 0x57c12480891142 0x541c2836280b7) (w 0x4fc3148127012e 0x228402d83e905d6 0x9ec0bc80890492 0x15c20485810cea)) (q (w 0x1340b0817b0086 0xb400f870d02be 0x7ec0b2801103f2 0x440fc802d0e16) (w 0xcbc3d6401182ca 0x270c5ad8304803f 0x16a2016c7490bde 0x532021c8f70436))) (q (q (w 0x15ec015401b8036 0x1360b681ac8057 0x166a02bc4b70a39 0x12dc48a405b8172) (w 0x28e25c818a8123 0xb02052c01701c5 0x5a40c140af896e 0x2f60b482bc8177)) (q (w 0x175a060c2dd0639 0x91405f40d588da 0x3ae12380be81c7 0x2fa07ec187017d) (w 0x129c05f412d8956 0x4ce12580be8263 0x2fa09ac241017d 0x1e405f4139847e)))))))) (q (q (q (q (q (q (q (w 0x1de03b80be80f3 0x2fa09ec18d017d 0x6bc05f414184ce 0x5360d880be828f) (w 0x2fa0a8c1b7017d 0x6cc05f4155836a 0x5ee0f480be82b7 0x6fa05fc1ef017d)) (q (w 0x71403e4183838a 0x16dc001818080fb 0xfcc182812f12da 0x61e23885ef11c6) (w 0x60a0c5c9310c4d 0x9f43044183844a 0x67605c86da831b 0x13c43a982b5092d))) (q (q (w 0x124c098860f0926 0x1f2c35786088343 0x219416882b50c16 0x46c0788429008a) (w 0x69e1b685cc808b 0x15440d384bb0561 0x6b60a088010bea 0x5040d689390c1d)) (q (w 0x6b6022807500e2 0x256442482d50ba9 0x162c30587610b92 0x189c1e684d908da) (w 0x15ec0d089a50a52 0x82430485f50abe 0xe1c030816d018a 0x88c038862d0266)))) (q (q (q (w 0x6be249804500ea 0x183c2a881a70f21 0x17d40d68625035e 0x11403a80711002) (w 0x25041fb85aa808b 0xd6a0d6c0f70222 0x6be1328269042e 0x22441a181ad034a)) (q (w 0x62a0d6c2911036 0x18940d6860f0af6 0x20041d684410022 0x11421484930bea) (w 0xf0459b876e8317 0x11b43c6896d09b2 0x18242b682bf11c6 0x277c1f4818b0446))) (q (q (w 0x10a40d6860f0af6 0x440b086250c5a 0xeb424988010bea 0x1162fe80450882) (w 0x11431482230319 0x1b40a0418b8bfa 0x11431483ad0316 0x62c2a4876c8317)) (q (w 0x1f1440841ad833a 0x6ce06a858b0363 0x6cc313890d0341 0x25b40b280d701ba) (w 0x17d40d682230c12 0x62c31285fd052e 0x17f20c5c0450c52 0x62c0228629031a))))) (q (q (q (q (w 0x1c0ce418b8446 0x17f40c5c18b0c3e 0xa440d789a0831b 0x29c31d41ad8aa2) (w 0x5bc44240a78cae 0x6d60418133035f 0x21407180790189 0x5143f58ac6810b)) (q (w 0x2ce42c8414581d2 0x4d40ff41b78102 0x137417940eb81d6 0xbe017807c8373) (w 0x2a720dfc28d00b5 0x2af40ce41c1842e 0x5640ae8123024a 0x55409880be8247))) (q (q (w 0x67c5368702817f 0x1dc4a74125832a 0x213c33f8b3482b3 0x11b43ac85670ec2) (w 0x3f40bd419d8aa2 0x4c40a684f482f7 0x7460cf8792838b 0xe7c2d5853502e5)) (q (w 0x120a08cc0750232 0x199a096c12d031e 0x5ce443876103b6 0xb440c7c0f1145d) (w 0x109c0cf80b304d2 0x54007818c83b7 0x7c362400f8032 0xa8c3c140158d7a)))) (q (q (q (w 0x9da00cc10d0876 0x7e0a0815b021e 0x872087c5490b05 0x22e20efc00707e6) (w 0x24e2087c015021e 0x65442541e18282 0x1b7c13980f105ae 0x77c15187690dca)) (q (w 0x50408780110252 0xafc073410f802a 0xd342e083390e92 0x5941c587fb0ff2) (w 0x43c48783f303b2 0x10742ad81b88253 0xf6c1fa85831626 0x1bac3d681650f42))) (q (q (w 0x157c48781290dca 0x7b2087c549021e 0x1bc42a4843b0b06 0xf5c08786e1000e) (w 0xadc096410f8a92 0x17bc53586bf0986 0x1c222841d1092 0x114422683390b82)) (q (w 0x5942af81e107e6 0xe2c04683488253 0x17040c880070a0e 0xfcc228844d0672) (w 0x2362af812902ca 0xd2411188490de5 0x1fe41a683f30672 0x1c04686f702ca)))))) (q (q (q (q (q (w 0x2982046c10f0abe 0x1c420480f11252 0x472094c93d1146 0x5cc17882ed1316) (w 0x257c2d483ed08a2 0x88c371846d0b16 0x43c283855f0982 0x23437281650dce)) (q (w 0x16dc5518322811b 0xf0419483050356 0x238c424846d130a 0x1c0c1118701057e) (w 0x141c04687050dc2 0x156c50b408d821e 0x71a087c9790372 0x58c061808b0136))) (q (q (w 0xe0c1be81c68117 0x109c3c1408b8116 0x22404c81fe8137 0x8b422e81630186) (w 0x1dc04583110196 0x1e40a5408b823e 0x109c08580450176 0x42c04d409984f6)) (q (w 0x32e153816b0177 0x1c3a096c0990135 0x26432141638446 0x2ec07882a701fe) (w 0x2660b5811f0136 0x2ee1fe8a410109 0x18f411186410c75 0x88c0f5870e8357)))) (q (q (q (w 0xe720dcc6c10282 0x144429a82ed0ab6 0x137c33f814f0a26 0x53e15582a90bb2) (w 0x5ac08f80cb0259 0x75c1be80848197 0x2242138235008a 0x114071808a808b)) (q (w 0x9ec0658ac7053a 0x1934042c11f02d6 0x53c3c381ab03c2 0x22e222855f0372) (w 0x1c5412c846d0409 0x7c0a08223054e 0x22c38f86c50cbe 0x171404081dc8117))) (q (q (w 0xaa43fd889f156e 0xc9a096c28f0556 0x53e2e485c50102 0x7c20d5c3030ff6) (w 0x43c51685ab14d6 0x68c1344087810e 0x21e043810f8222 0x68e32c80850c79)) (q (w 0x22c40d582af010d 0x21431f4087825a 0x1e1c0d180870cb6 0x53a043c08b025a) (w 0x22c43fd82b10422 0x5840428642829f 0x197c04c828d029e 0x22c04387250e3e))))) (q (q (q (q (w 0x88c3794087811a 0x1c37d86410117 0x1942043c087020e 0x26631a828d0196) (w 0x26404d80f101fd 0x21431a4099851a 0x19440b580990f0e 0x21604386eb011a)) (q (w 0x131426f85991485 0xb5c5098b0b08da 0x1bac04286df0456 0x21604386e70dca) (w 0x15ec12989b1001d 0x26604f800e810f 0x1d22065c42713e5 0xf042ad817305b6))) (q (q (w 0x53e471846d164a 0x34c0b9c911001d 0x109c2bd82d30347 0x195c15f814e8373) (w 0x88c16181b90cb2 0x23404285070abe 0xff41bd8104829f 0x5ac16989af08d2)) (q (w 0xf54095842f0af6 0x2140468549029e 0x2140dc8650820b 0x1ae20a7c105011a) (w 0x1b7c16b8afd1082 0x15ec08286e5029e 0xfa042c08d010a 0x248407e825901b6)))) (q (q (q (w 0x113422884090672 0x141c08f83f30f12 0x6c2046c0110282 0x162c06a896d01ba) (w 0x13a40b88514820b 0x4c0c5411f94d6 0x8ba0a7c017001a 0x13e409a81470142)) (q (w 0x4f44598ac7031a 0x53c33840a181fa 0x51e39780a2826b 0x24c20a7c1550931) (w 0x197a0b8c57b084e 0xa8412a8655011a 0x2de400f82730342 0x157c00a814102aa))) (q (q (w 0x160c2228085026a 0xd7c0c3408d8a92 0x88c3eb86bf133a 0x53c22286bd065e) (w 0x21404684f10262 0x2ac158408d875a 0xc142ea8601156e 0x312055c16506ce)) (q (w 0x53e0b4808901c6 0x74a055c36f0155 0x238c3c682bf0242 0x6441d681d90e2a) (w 0x214242822307e6 0x16bc19682648243 0x2a8c29b8025025a 0xafc5a4847b0902))))))) (q (q (q (q (q (q (w 0x88c3808187898a 0x23604681210e12 0x149c11881bf0499 0xce420e8a6b0986) (w 0x11342e0835d0812 0x13c42af8165069a 0x4861f981910262 0x236042808d075a)) (q (w 0x5dc02d8145078d 0x15241eb86550876 0x2360468135010a 0xfcc00387ad0df5) (w 0x55415182728363 0x6c20eec141037f 0x6c60468337011a 0x2140d880070241))) (q (q (w 0x7741a786bc8243 0x6c409881210de2 0x299a046c085011a 0xb9c0a880770216) (w 0x54617e88b28243 0x16bc25a82df0ba1 0x4bc5a480250302 0x1afc535888f07ee)) (q (w 0x111436287d70f52 0x195c0f5865e804b 0x9cc0d082a104aa 0x5040aa8b79003e) (w 0x214111855f004a 0x48431d4025826a 0x6c606d828315b6 0xa9c56d81210c85)))) (q (q (q (w 0x2f431d41df81b6 0x37401f407f80fe 0x75c05b83350356 0xe640fa807f07d2) (w 0x6c40a8865702d6 0xfe16184270cae 0x37429b88ab0355 0xafc5a488d5025a)) (q (w 0xc1201fc2c3007e 0x1c40b083350c02 0x2f40498643038e 0x74a03fc1f50286) (w 0xfa40eb878d066a 0x542049c2bf000e 0x34c0ef809300fe 0x238c424865f02d6))) (q (q (w 0x109c242803f0e2a 0x4d401282230586 0x212012c08d010a 0x61c199403f83ba) (w 0x1bec11186f3007e 0x3ba012c007004a 0x15ec1a8815f027e 0x3943ba82090512)) (q (w 0xcac3d7852301d6 0x88c4a4800f0702 0x4c4418857b02e2 0x21409a802509e2) (w 0x51c1014025811a 0x1fe11d86cf127a 0x2362dd846f0f89 0x24e2608a5d0f41))))) (q (q (q (q (w 0xa8406c82550ca1 0x5040aa827304ee 0x2de0128085026a 0x144428782310db1) (w 0xec01c80bc81b3 0xfa431a80790106 0xf5c3d6807f11be 0x1b8404284850a92)) (q (w 0x4d445980fd004a 0x1ae4328893705fa 0x1bac042855f016e 0x2340494039804a) (w 0x3ec0b28b2b0ff6 0x1b8436f86eb0dce 0x27409c822e80ff 0x23627e814d054a))) (q (q (w 0xe4042848500fd 0xe6012803f0d72 0x5b413d80451165 0x18d4090808d0ca2) (w 0x88c37186eb0cf6 0x940428039026a 0x8d405d81a0808b 0x22cc071808902b2)) (q (w 0x5b4217855f014a 0x3fc31a812b011a 0x21409a854901f6 0x1ae402286df0072) (w 0x53a01cc025007e 0x82c31a851b00f2 0x28404781291262 0x5dc0e280eb03fe)))) (q (q (q (w 0xf5c49b881304f6 0x1b842af86510a92 0x21401c84f102e2 0x5ea01fc025026a) (w 0x9cc14d82a101d6 0x116098814102aa 0xfc36f8131069d 0x21401c80450d72)) (q (w 0x1bea012c025026a 0x5ac00c4039800e 0x11642a89ec807f 0x2bc08f407f8472) (w 0x269c53b84df0042 0x1fa042c23903a2 0x10ec01285490b06 0x1c0426c8b5280ff))) (q (q (w 0x15242c182230ada 0x6da03fc02500fe 0xac455b811f0ab6 0x1a0446c82390606) (w 0x1fe21d807e811f 0x1904049c2230d7d 0x24a00cc0190d82 0x942a4876d03d6)) (q (w 0x24c08680648127 0x66326807f0032 0x1964138195168d 0x9400c80938472) (w 0x7ac53b81628033 0x96c11c876d00ea 0x27601285490032 0xa9c58082e7031d)))))) (q (q (q (q (q (w 0x5f403a80a184b2 0x27403f82390efa 0x9540a8409d804a 0x1db404e40b78926) (w 0x1524012801904b6 0x2740f5804a813b 0x9400c825b0eda 0xeb408040198a92)) (q (w 0x11c2c485a304c2 0x1d408d811d0192 0x1a040b785871102 0x24c326404782be) (w 0x57c555808e8097 0x1fc00c80470096 0x1b40124019804a 0x6438483ad008f))) (q (q (w 0xb7c024802c8097 0xafc466811b0f96 0x88c38a88e300ea 0x9422087250022) (w 0x1fba016c0190096 0x462024c8d90102 0x9a419f811112ca 0x12415681d1006a)) (q (w 0x67c41382331236 0x24e392871f00ff 0x1a0402480dd1399 0x42c51740498fde) (w 0x27613d818b05ce 0x20c52080310189 0x5f43be8231013a 0x1240b086430142)))) (q (q (q (w 0x34c2a4876d00ea 0x1b14049865f02d6 0x1c94012804b005a 0xe6c39340198032) (w 0x1bc41b887ad15a6 0xb600c8025000e 0x18c0c281b70b69 0x14440e781cb0ab6)) (q (w 0x176410c821516a6 0x157c15886810472 0x1aec00882390dee 0xc600c8025000e) (w 0x72a024c8ed0d85 0x65c2d881cf160e 0x29ac274811f0be2 0x13a406785f10a42))) (q (q (w 0x12e11c8a6b10fa 0x12641380490fe5 0x2dc01e804b0ab6 0xaac04288b10dea) (w 0x5840778281014a 0x1db4217808f02be 0xb411c803104b6 0x4d42a480070dee)) (q (w 0x6401c8019004a 0x4402782b08033 0x9437586b90472 0x114375402d8032) (w 0x1bac2af8239126e 0x15242c180250032 0x1b92018c0190dc2 0x29dc328817d0142))))) (q (q (q (q (w 0x152411c876d0efa 0x1bac016803104b6 0xb600c802500ea 0x176410c8b530455) (w 0x157c11c80110562 0x1ae401286eb0dce 0x23b450a40318032 0xaac461403980d2)) (q (w 0x8e401c87cd0472 0x1b7c373803101f6 0x9400c86eb005a 0xb600882b08033) (w 0x39c10a85b70401 0x11c42e083390bb2 0x59434088d70ff2 0x157c00384450006))) (q (q (w 0xc601280190a0e 0x1af400380650de1 0x289a018c0250062 0xbbc2284039839a) (w 0xaac022c5c1089a 0xfcc0c8828f0b96 0xa025c00308e2 0x1c025404f88e2)) (q (w 0x9400c85070062 0x72c01080388097 0x1c0409281cf0043 0xe638280250032) (w 0x141c880810741 0x1c1455b8067057e 0xc4012804b0072 0xb24476879e800b)))) (q (q (q (w 0x9401c80050046 0x62002c04b0062 0xc614680238196 0x88400c4039800a) (w 0x1c01c86bb000a 0x67c44e80208073 0x1364278810714ee 0xa3401186f7132a)) (q (w 0xe401280190af6 0x1af2002c005000e 0x14158801102ca 0x8e002824c8043) (w 0x1c0a01cc87f03a1 0x94011803900b6 0xe621d8021000a 0x12e536805d0305))) (q (q (w 0x67c01a894304d1 0x1f3408a81ce806b 0x1c0445889030fe6 0xe401a87030096) (w 0x6438282b104b6 0x8c0108005004a 0x93437840218876 0x8600380050042)) (q (w 0x443268a310345 0x642bd82b102be 0x8e0028021084e 0x14011802d0665) (w 0xac1f480488047 0x28c4069800f1162 0x15ec213871b0cb2 0x642bd81db02e2))))))))) (q (q (q (q (q (q (q (q (w 0x8401182b102be 0x41a01ac005004a 0x6426c84f103a2 0x15ec2b64039804a) (w 0x8c01a80390032 0x8421780050042 0x172c1578044800b 0x1c119804f07e6)) (q (w 0x141c00283f30322 0x16a2010c0250032 0xafc3b3884905c2 0x1752011c8e30466) (w 0xafc0e4891b05be 0xfbc4718705025e 0x941118701000a 0x88c38080230042))) (q (q (w 0x1401280210e0a 0x2c944e089188043 0x6e432c402388e2 0xb142028172806b) (w 0x15ec318864d0d06 0x109c4654039884e 0x142bd82370072 0xe601280210032)) (q (w 0xd40cf848d00fd 0x8401280390032 0xd6010801902e2 0x8c42a480230115) (w 0xa041c3857b000e 0x1401282370a92 0x8401a81070032 0x16a403082de8047)))) (q (q (q (w 0x29ac0d788e3057e 0x130c10486f301de 0x13c429585290942 0x8cc2bd82310046) (w 0xa041c380070dee 0x9411b8549006a 0x1600c8021000a 0x152440283d70fc5)) (q (w 0x143708165004a 0x86002855f126e 0x2c6c506872b0fdd 0x1b7c372805515a2) (w 0x1435c80250042 0x67c3f687508047 0xe648d8a7e806b 0x1b9c01c80350b21))) (q (q (w 0x940cd819f1442 0x8c3728165000a 0x1401086df0dc2 0x8427887f48043) (w 0x240c2cf40238032 0x231a01ac237136a 0xd431a80bd13ba 0x6f400d8ad11436)) (q (w 0x11341f480470546 0x102411180110dc6 0x9409a86510046 0x6401084f10dc2) (w 0x1b82010c0050d72 0x26b4002802500da 0x8400286e1004a 0x1ae400c82210043))))) (q (q (q (q (w 0xc40ed4023800a 0x8c00c80210af6 0xb5c36f4031804a 0x1421780b30062) (w 0x9400c80210af6 0x21e437240238046 0x6401080050046 0x1dc03c8492800b)) (q (w 0x34009818c8033 0x64c002400d802e 0x26f404c80c28027 0xdfc007401782d2) (w 0x5e09989bd002e 0x27c1b184391599 0x340b4810d06fe 0x22456381228043))) (q (q (w 0x5a011c00d0106 0xe0c007401782d2 0x1dc0c6402586fa 0x15ec169800e8063) (w 0x1ba2015c16b0056 0x225c08d40358272 0x2c0c257403996ce 0x11e0ad8276808b)) (q (w 0xd5a014c029095d 0xa62022c15d008a 0x344594049801a 0x13e00682c68097) (w 0x5da02ac00d02f1 0x34106405d801a 0x19e00680bc80cb 0x572006c00d0289)))) (q (q (q (w 0x1c02014c10d0052 0x1e044c640698b5a 0x18400b869c80db 0x21617d801680ff) (w 0x15ec15182d3010d 0x49c5ac8632810f 0x1f4529813b0066 0x27c0d782e9005e)) (q (w 0x5ac124880b0112 0x75c564402f870e 0x1f63c687168067 0x1cc11b8a770e41) (w 0x277c01586451062 0x10bc043402b885e 0x1da4081818c80e7 0xc2043c7690212))) (q (q (w 0x4c364403180f2 0x46c1a082f68117 0x12e44f88704811f 0x266009870c8127) (w 0x1cca04ec0130e59 0x4c331409f8026 0x29600286ee8143 0x2ce49d896305e9)) (q (w 0x2de063826f001d 0x9a425c82d90381 0x87c14889a1153e 0x1c9a05dc0fb0aa2) (w 0x1e74048831f006e 0x2b0443e40378aa2 0x38400081008123 0x1714064859d0b4a)))))) (q (q (q (q (q (w 0x443f78ae70236 0x8f2000c075088a 0x6a404088990b9e 0x1144209830d0156) (w 0x229c07b83f3089a 0x11143c888b70082 0x2242020c1650522 0x252055c73d06aa)) (q (w 0x15742e480570be6 0x256074818c80af 0x14e40888a231281 0x222a05ec78504d2) (w 0x26dc03682e909e6 0x1c843228409070e 0x201c037881b05a2 0xf54330882101f6))) (q (q (w 0x15a036c6ed0dfa 0x1e40da405787ee 0xbfc1fb803680df 0xc141f78592806f) (w 0x3cc22f40798c32 0xa041be81d68187 0x5ac204846908ca 0x198440d857f01fe)) (q (w 0x3ec1ea855f0a0e 0x29437640c58dfa 0x31e04c870a814b 0x32637e80050dfd) (w 0x8c0a780350095 0x8e0b58019004a 0xd94025814b0385 0x640128023029e)))) (q (q (q (w 0x34c0b5827b084e 0x8c3c386448047 0x1ee404d40358a0e 0x19140b08035051a) (w 0x141c0b580230d3a 0x26e15480aa806b 0x1dc0ab8127002d 0x5e0b4810b012e)) (q (w 0x34203bc1930dbd 0x69c158829303e6 0x154426088f702ce 0x1bb401386b8812f) (w 0x6c12c40cb8326 0x50400f875d01fa 0x32c111810d0006 0x79200dc1e300ee))) (q (q (w 0xa44065c84911c6 0x3861f88a74819f 0x11140018165012d 0x33c35e40978446) (w 0x111404b80cf8e02 0x5204bc2230036 0x141c1cb80030082 0x111404b80cf0446)) (q (w 0x191200ac2230036 0x1fe03f80b1010a 0x9d40c682550091 0x7c0a0810d04f6) (w 0x1144209830c803f 0x96408980db089a 0x7c13a804901fa 0xe5c0018141021a))))) (q (q (q (q (w 0x54008801b088a 0x7c32a40858446 0x33445d83a0812f 0x2043e281170722) (w 0xaa40e781cb00c6 0xa3413c80b1832a 0x17242e285510e7a 0x2b9c3408701021a)) (q (w 0x1f42066c2230022 0x88c38084af057e 0x25c22280cd0812 0x5600d8015010a) (w 0x6c37880030081 0x9f2020c223002a 0x10435d80030282 0x6c00a86f30de2))) (q (q (w 0x16404a40158446 0x10600f86be8037 0xe601c80df15b5 0x2ad200ac0b90029) (w 0x10a02cc14102b6 0x10442a8806b0662 0xcca021c0150126 0xeb440e80430022)) (q (w 0xd143764043802a 0x2e400a81930086 0x14ec1c9868a8087 0x1ae2c885c302fe) (w 0x52042c0f51009 0x10c36e8043041e 0x10e2208068802b 0xc041a180570311)))) (q (q (q (w 0x1c44220881b1342 0x64c37180150aa2 0x2f415840578446 0x5422088a7042e) (w 0x268440d83430522 0x15c3b880938aa2 0x268440d83430e22 0x1b8a02bc2230aa2)) (q (w 0x88c02b80958326 0x25e111809480af 0x15c32b80410de5 0xdc03c40418446) (w 0x10403a85cb0566 0x15443888301012e 0x10c00a40378446 0x26c3be40438446))) (q (q (w 0x2b9c2e285b1030a 0x10c37180410d02 0x15c35f87110022 0xde11186f3006e) (w 0xdc020c0070129 0xde111805f0446 0x1cc2021c28d0195 0x5c0c640578172)) (q (w 0x43c0d9401780de 0x2ac4a0831301be 0x110404988e30b52 0x12e439e8343002a) (w 0xa4401b88b11122 0xf1412f886280bf 0x6941ee80f10a76 0x11b418080ad0b52))))))) (q (q (q (q (q (q (w 0x12e439e83430812 0xdc14885511122 0x5402f8027079a 0x1bc12781ac80df) (w 0x1cf4204805f004e 0x23a037c291002a 0x1d43f782bf01ba 0x1ae203cc0110d02)) (q (w 0x7c328408f8326 0x25604781930127 0x212404bc0b3159d 0x5422087d70196) (w 0x26e11188e3088a 0x504086804304e9 0x5422080950136 0x10e0378445006e))) (q (q (w 0x3540ce83ef036d 0x4047409591c6 0xa340588904811f 0x17242e280950156) (w 0x26c0088ae70d02 0x111401b8043011e 0x1da021c55100de 0x2fa02fc04300be)) (q (w 0x46c15880610462 0xa3413b80f10022 0x1860a0815504e6 0x2b40ce884900ed) (w 0x154437b80610dea 0x23c28b8000811f 0x10c02f86bb006e 0xafc47180968087)))) (q (q (q (w 0x16b437580cb1092 0x54220806f0d8a 0xdc02187250df6 0x9ec21480168087) (w 0x110406586ec802f 0x64c1488729002a 0x2e4021803700bf 0x1541748ac880df)) (q (w 0x10a44cf86450042 0x1b1c00f816b0022 0xbc0224021802a 0xa40de81bb009e) (w 0x36c010828d120a 0x5ac00f8075023a 0x4400a810d0852 0x1bc05c86610d8e))) (q (q (w 0x2e437e40218086 0x15a010c0210086 0x6b2010c0210086 0x8407d82911056) (w 0x286c2e1853a8053 0x67451f85c50726 0x41c23680ad0602 0x64c373833300c2)) (q (w 0x1c1d685510052 0x1582017c0370042 0x10e148802101f6 0x10c390813104a1) (w 0x84021c29101f6 0x11601781410d8e 0x10e010802f0085 0x96413a813d0e39))))) (q (q (q (q (w 0x6a027c0590036 0x95412c871d008e 0x1b1c027804901fa 0xbc02286610086) (w 0x28fc50d806a805f 0xdc23680ad0182 0x17242e280210aa2 0x1f1402983468087)) (q (w 0x2b442e285b3010a 0x2b445738043008b 0x64c37383330022 0xbc00383ad0052) (w 0x64c03640298042 0x1b1c01783ad002a 0x1642021c0210052 0x11e07c80f50d02))) (q (q (w 0x46c08b80630101 0x84023c0d1008e 0xe1c46884628093 0x1cf4322840907aa) (w 0x19840b580491402 0x10c00881930dda 0x5401780290e52 0x2e401083ad006e)) (q (w 0x1c0c986ea8053 0x2e401480210e62 0x66409e803a8043 0x4840288019056e) (w 0x18ec32b80a716ba 0xc4c2628509059a 0x17ac306841912e6 0x12e427184e10b96)))) (q (q (q (w 0x26ac39e88910f0e 0x54220855f0522 0x6611180210a0e 0x138c0c981750d71) (w 0x1afc3d482bb14ae 0x15440108507088a 0x2d401340298446 0x195c012819308ce)) (q (w 0x106426283d90c76 0x57c03d860d10fa 0x12e427187910b96 0x22443c38a3d0812) (w 0xa4400c82390e7a 0x15fc00a84410052 0x88c2af80210a0e 0x1c5c02f86c68033))) (q (q (w 0x195a00cc2230032 0x24a012c223003e 0x2d3c52b870712ca 0x840c98025098a) (w 0x962a88019088a 0x47c34080af0ef9 0x5422080690dc6 0x2013c2230042)) (q (w 0x28f4573802702ea 0x4401080250472 0x2e400c825b088a 0x138c0ba80768003) (w 0x154437b82bb14ae 0x43798021098a 0x16bc0c040018446 0x2ec00040198b1e)))))) (q (q (q (q (q (w 0xac403d8090804b 0x28f42718409082a 0x9411c88910e7a 0x15fc00080150522) (w 0x157c2a480210a0e 0x18c402680b6804b 0x1934054816b0cf6 0x1ea4199879d07d2)) (q (w 0xeb400a80250d7e 0x84283857f0002 0x96111855f0a92 0x9e11180410001) (w 0x1cf4154833b0a29 0x11f41928535147e 0x15444ed885711b6 0xa60108001098a))) (q (q (w 0x1b9c08e8b190031 0x5f412c819301b6 0x13143ce89db0052 0x1c0108141004e) (w 0x9400885510002 0xfac0fb80448033 0x96c008801915ce 0x40038021004a)) (q (w 0x5406286c68033 0x8400c8001075a 0x1bb200ac0b90326 0x540a0819303d6) (w 0x88c01080190e2e 0x8e40168014804b 0x440238021004a 0x1bb40128729002a)))) (q (q (q (w 0x2e400c80010326 0x1c5c00987188003 0xed200ac0010446 0x660b280e1116a) (w 0x35a010c1930149 0x840b283f3020a 0x960008015013a 0xc1400b8b4b0715)) (q (w 0xafc424809f0782 0x29400280c90c82 0x2644ac80a10326 0x11b4045809d004a) (w 0x1fa00bc001002a 0xf5c15f821304f6 0x12143988193014a 0x5400b86fd0e6a))) (q (q (w 0x8200ac0010882 0x1984000801503b2 0x6e43984015802e 0x1cd424286fd006a) (w 0x400a80c7002e 0x8200ac0170cc2 0x400a8017800e 0x3ec4f48020804b)) (q (w 0x400a80250d8e 0x1bfc00f80a0802b 0x64c0528005000e 0x96200fc001002a) (w 0x504043401b8036 0x400a801f0e6a 0x4f400d8660804b 0x50400f80250012))))) (q (q (q (q (w 0x25443e54009802a 0x191c0388adb05be 0x9ec0c6803d0242 0x2439186cd0142) (w 0x64c05287190dfe 0x6200ac2230002 0x191a00cc16512aa 0xb7c0a4807105d6)) (q (w 0x40b58719066a 0x28c06c401b8446 0x9940418031098a 0x3fc29b864711c2) (w 0xbe42d8889710e6 0x2640b5801b0be2 0x1b3442480a10032 0x238c00a800b003a))) (q (q (w 0x1cb40048193014a 0x2e11180010e32 0x1b2200ac0010041 0x52005c0010016) (w 0x19a005c00b000e 0x4c0054015811a 0x16c00683c68017 0x64c1eb843b00ba)) (q (w 0x1bf4004872102e2 0x1984000800b0e6a 0x764398400d8016 0x2c0c980ed001a) (w 0x19ec01186448033 0x1cd438b8019018e 0x2c00687310dfa 0x2c33080010446)))) (q (q (q (w 0xe341f9807c801b 0x2c006819301da 0x21e439040198446 0x6438587350012) (w 0x12a00dc0010016 0x40b587350066 0x191406d8014803b 0x1e3433d875107d2)) (q (w 0x19841c687210e6a 0x240c980ed0d8e 0x6c398800d0e2e 0x5600082230016) (w 0x3f40718089059d 0x2341ea804b136e 0x10bc00a81610c8a 0x1c2c39087350036))) (q (q (w 0x64c33083ad0032 0x88c005800d0012 0x4c391400b8002 0x36c12c400d8002) (w 0x1bfc4698117027a 0x407880110282 0x5040aa8277002e 0x40058009001a)) (q (w 0x6fc390400d8026 0x2c0a0800d0e6a 0x2605c80010012 0x64c00080b90149) (w 0x400180c68017 0x1c001c0090446 0x36000800b0e6a 0x2c15f82df13a9)))))))) (q (q (q (q (w 0x17c40b080388023 0x1cb428388490022 0x30c46689070882 0x1c6415f807505be) (w 0x88c00480010016 0x440f587328023 0x1c64006808b0eda 0x2400580010e6a)) (q (w 0x96c03c400d8446 0x1c6439a8007001a 0x88c000800b0012 0xafc0ea8002800f) (w 0x1c002870b0e2e 0xe11181930016 0x25241b281371381 0x194169800f04aa))) (q (q (w 0x15ec213876d01a6 0x2400380050006 0x1433081930446 0x1982006c193000e) (w 0xc002800d00e6 0x7aa006c193000e 0x1c5c00687310eda 0x240058007000a)) (q (w 0x72007c1930446 0x43401f835915aa 0x191406d816f0546 0xc007867b1692) (w 0x1400687310e2e 0x88c0c9800b000e 0x64c00380050cc2 0xac48882e8801b)))) (q (q (q (w 0x15ec00286c7085e 0x64c0048003000e 0x1d40a98ad8801f 0x1cc43c683f707de) (w 0xafc39486c7001e 0xe3400380050e2e 0x24005800d0192 0x3e00081930446)) (q (w 0xf54466835d04c5 0x216c1f4828102de 0x3c03987310f1a 0x1438b82bf0006) (w 0x34064838d000e 0x40c9800b0012 0x64c006812b0446 0x172))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h30 h32 h33 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2366,Z3742⟩,⟨(R (R (R Z271 u5 5) u14 14) u22 22),Z1435,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4009⟩,⟨(R Z538 u15 15),(R u37 Z1879 37),Z2855,Z4133⟩,⟨(R (R Z904 u22 22) u26 26),Z2051,(R (R Z3313 u96 96) u126 126),(R (R Z904 u22 22) u26 26)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1158 85),Z2411,Z3824⟩,⟨(R u79 Z343 79),Z1597,Z2674,(R Z4037 u26 26)⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u37 Z1910 37),Z2904,Z4151⟩,⟨Z946,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3418,Z946⟩⟩,⟨⟨(R u1 Z91 1),Z1215,Z2435,Z3913⟩,⟨Z403,(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨(R Z722 u94 94),(R u37 Z1971 37),(R u122 (R u121 Z2976 121) 122),(R Z722 u94 94)⟩,⟨Z985,Z2214,Z3517,Z985⟩⟩,⟨⟨Z141,Z1358,Z2482,(R Z3958 u14 14)⟩,⟨(R (R Z484 u14 14) u26 26),(R Z1791 u33 33),Z2814,Z4115⟩,⟨(R u32 (R u12 Z794 12) 32),(R u36 Z2017 36),Z3227,(R u32 (R u12 Z794 12) 32)⟩,⟨Z1032,(R Z2299 u173 173),Z3639,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2382,Z3755⟩,⟨Z287,(R u85 Z1487 85),Z2613,(R Z4017 u26 26)⟩,⟨(R u79 Z555 79),(R u101 Z1890 101),Z2862,Z4137⟩,⟨Z921,(R Z2058 u100 100),Z3319,Z921⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1169 85),(R u79 Z2415 79),Z3868⟩,⟨Z353,(R u32 (R u30 Z1608 30) 32),Z2682,(R Z4042 u26 26)⟩,⟨Z650,(R u101 Z1933 101),Z2909,Z4156⟩,⟨Z959,(R u122 Z2159 122),Z3428,Z959⟩⟩,⟨⟨(R u1 Z103 1),Z1224,Z2450,(R Z3942 u14 14)⟩,⟨(R u1 Z408 1),Z1732,(R u62 Z2767 62),Z4064⟩,⟨(R u79 Z759 79),(R u101 Z1985 101),Z3052,(R u79 Z759 79)⟩,⟨Z1001,(R (R Z2220 u105 105) u123 123),Z3524,Z1001⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,(R Z3984 u26 26)⟩,⟨Z502,(R Z1813 u100 100),Z2827,Z4119⟩,⟨(R u79 Z805 79),(R u36 Z2022 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z805 79)⟩,⟨Z1037,Z2329,Z3649,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),Z2388,Z3774⟩,⟨Z291,(R u32 Z1560 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩,⟨(R u12 Z566 12),(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4142⟩,⟨Z926,(R u57 Z2074 57),Z3325,Z926⟩⟩,⟨⟨(R u65 Z64 65),Z1182,Z2420,Z3902⟩,⟨Z382,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2697 u100 100),(R Z4046 u26 26)⟩,⟨Z702,(R u101 Z1941 101),(R u57 Z2924 57),Z4162⟩,⟨Z969,Z2185,Z3491,Z969⟩⟩,⟨⟨(R u65 Z118 65),(R Z1232 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3950 u14 14)⟩,⟨(R Z429 u137 137),Z1765,Z2795,Z4088⟩,⟨(R u79 Z764 79),(R u101 Z1996 101),(R u62 (R u57 Z3106 57) 62),(R u79 Z764 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2255,Z3557,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1388 u89 89),Z2541,Z3996⟩,⟨Z512,(R u36 Z1825 36),Z2837,Z4124⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2028 36),(R (R Z3260 u123 123) u125 125),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1041,Z2340,Z3665,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),(R Z2404 u15 15),Z3817⟩,⟨Z332,(R u79 Z1591 79),(R (R Z2642 u113 113) u123 123),Z4030⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1905,Z2896,Z4147⟩,⟨Z942,Z2126,Z3372,Z942⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1200 32),(R u79 Z2426 79),Z3909⟩,⟨Z395,(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z4054⟩,⟨(R Z718 u94 94),(R u37 Z1960 37),(R u57 Z2928 57),(R Z718 u94 94)⟩,⟨Z979,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,Z979⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1335 u89 89) u94 94),Z2475,(R Z3954 u14 14)⟩,⟨(R (R Z455 u89 89) u105 105),(R u36 Z1774 36),Z2806,Z4096⟩,⟨(R u79 Z773 79),(R u101 Z2000 101),(R u62 (R u30 Z3168 30) 62),(R u79 Z773 79)⟩,⟨Z1021,Z2276,Z3610,Z1021⟩⟩,⟨⟨Z179,(R (R Z1393 u89 89) u123 123),Z2560,Z4002⟩,⟨(R u12 Z521 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2841,Z4128⟩,⟨(R u85 (R u65 Z862 65) 85),Z2035,Z3296,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1066 85),(R Z2351 u14 14),Z3690,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),Z2368,Z3752⟩,⟨Z284,(R (R Z1443 u76 76) u96 96),(R Z2590 u113 113),Z4010⟩,⟨(R u79 Z550 79),(R u37 Z1885 37),Z2856,Z4134⟩,⟨(R (R Z905 u22 22) u26 26),Z2052,(R (R Z3316 u96 96) u126 126),(R (R Z905 u22 22) u26 26)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R u79 Z2412 79),Z3825⟩,⟨(R u79 Z344 79),(R u79 Z1598 79),Z2677,(R Z4039 u26 26)⟩,⟨(R u79 Z645 79),(R u37 Z1911 37),Z2906,Z4153⟩,⟨Z954,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424,Z954⟩⟩,⟨⟨(R u1 Z92 1),Z1218,Z2437,Z3914⟩,⟨Z404,(R u36 Z1728 36),Z2753,Z4060⟩,⟨(R Z723 u94 94),(R u37 Z1972 37),(R u122 (R u121 Z2980 121) 122),(R Z723 u94 94)⟩,⟨Z988,(R (R Z2217 u105 105) u123 123),Z3519,Z988⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2483,(R Z3960 u14 14)⟩,⟨Z491,Z1808,Z2815,Z4116⟩,⟨(R u12 Z795 12),(R u36 Z2018 36),Z3231,(R u12 Z795 12)⟩,⟨Z1033,(R u101 Z2304 101),Z3641,Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1128 u94 94),Z2383,Z3756⟩,⟨Z288,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4021⟩,⟨(R u79 Z556 79),(R u101 Z1891 101),Z2869,Z4138⟩,⟨Z922,(R Z2059 u100 100),Z3321,Z922⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1170 85),Z2416,(R Z3896 u14 14)⟩,⟨Z372,(R u32 (R u30 Z1609 30) 32),Z2686,(R Z4043 u26 26)⟩,⟨Z651,(R u101 Z1934 101),Z2910,Z4157⟩,⟨Z962,(R Z2165 u105 105),Z3445,Z962⟩⟩,⟨⟨(R u1 Z104 1),Z1227,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3944 u14 14) u26 26)⟩,⟨(R u1 Z414 1),(R Z1737 u33 33),(R u62 Z2770 62),Z4082⟩,⟨(R u79 Z761 79),(R u101 Z1986 101),(R u122 Z3090 122),(R u79 Z761 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2222 u105 105) u123 123),Z3525,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1373,Z2487,Z3986⟩,⟨Z503,(R Z1814 u100 100),Z2829,Z4120⟩,⟨(R u79 Z807 79),(R u36 Z2023 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z807 79)⟩,⟨Z1038,Z2330,Z3651,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1133 21),Z2390,Z3810⟩,⟨Z293,(R u32 Z1562 32),Z2630,Z4027⟩,⟨(R u12 Z567 12),(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4143⟩,⟨Z928,(R u57 Z2076 57),Z3326,Z928⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1187 32),(R u79 Z2421 79),Z3905⟩,⟨Z383,(R u101 (R u65 Z1692 65) 101),(R Z2699 u100 100),(R Z4047 u26 26)⟩,⟨Z704,Z1957,(R u57 Z2925 57),Z4164⟩,⟨Z970,Z2188,Z3493,Z970⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),Z2469,(R Z3951 u14 14)⟩,⟨(R u65 Z434 65),(R u36 Z1770 36),Z2798,Z4090⟩,⟨(R u79 Z767 79),(R u101 Z1997 101),(R u62 (R u57 Z3111 57) 62),(R u79 Z767 79)⟩,⟨Z1016,(R (R Z2271 u76 76) u100 100),Z3559,Z1016⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1389 u89 89) u123 123),Z2547,Z3998⟩,⟨(R u12 Z515 12),(R u36 Z1831 36),Z2838,Z4125⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2029 36),(R Z3261 u125 125),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u62 Z2341 62),Z3668,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1154 u151 151),(R Z2406 u15 15),Z3820⟩,⟨Z333,Z1592,(R Z2643 u113 113),Z4031⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1906 37),Z2899,Z4148⟩,⟨Z943,Z2135,Z3412,Z943⟩⟩,⟨⟨Z87,(R u32 Z1202 32),(R u79 Z2427 79),Z3910⟩,⟨Z400,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z4055⟩,⟨Z719,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z719⟩,⟨Z980,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,Z980⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2476,(R Z3955 u14 14)⟩,⟨Z459,(R u36 Z1775 36),Z2811,Z4098⟩,⟨(R u79 Z774 79),Z2009,(R u62 (R u30 Z3178 30) 62),(R u79 Z774 79)⟩,⟨Z1022,(R u37 Z2278 37),Z3613,Z1022⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1422,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4004⟩,⟨(R u12 Z522 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2849,Z4129⟩,⟨(R u85 (R u65 Z868 65) 85),Z2045,Z3298,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1068 85),Z2356,Z3691,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),Z2370,Z3753⟩,⟨Z285,(R (R Z1445 u76 76) u96 96),Z2594,Z4012⟩,⟨(R u79 Z551 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2858,Z4135⟩,⟨(R (R Z908 u22 22) u26 26),Z2053,Z3317,(R (R Z908 u22 22) u26 26)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2413,Z3854⟩,⟨(R u79 Z346 79),(R u79 Z1599 79),Z2678,(R Z4040 u26 26)⟩,⟨(R u79 Z647 79),(R u37 Z1913 37),Z2907,Z4154⟩,⟨Z956,Z2154,Z3425,Z956⟩⟩,⟨⟨(R u1 Z101 1),Z1220,Z2439,Z3915⟩,⟨Z405,Z1729,(R u62 Z2764 62),Z4061⟩,⟨(R u79 Z756 79),(R u37 Z1974 37),(R u122 (R u121 Z2981 121) 122),(R u79 Z756 79)⟩,⟨Z989,(R Z2218 u105 105),Z3521,Z989⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2484,Z3982⟩,⟨Z492,Z1809,Z2823,Z4117⟩,⟨(R u32 (R u12 Z796 12) 32),Z2019,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u32 (R u12 Z796 12) 32)⟩,⟨Z1035,(R u101 Z2317 101),Z3644,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1129,Z2385,Z3757⟩,⟨Z289,Z1553,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4023⟩,⟨(R u79 Z557 79),(R u101 Z1892 101),Z2875,Z4140⟩,⟨Z923,(R u57 Z2067 57),Z3322,Z923⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1171 85),(R u79 Z2417 79),Z3899⟩,⟨Z373,(R u32 Z1614 32),Z2691,(R Z4044 u26 26)⟩,⟨(R u79 Z656 79),(R u101 Z1938 101),Z2911,Z4160⟩,⟨Z967,Z2170,Z3449,Z967⟩⟩,⟨⟨(R u65 Z116 65),(R Z1229 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3945 u14 14)⟩,⟨(R u1 Z420 1),Z1756,(R Z2776 u22 22),Z4084⟩,⟨(R u79 Z762 79),(R u101 Z1987 101),(R u122 Z3092 122),(R u79 Z762 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2250,Z3545,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),Z1375,(R u57 Z2490 57),Z3992⟩,⟨Z504,(R u36 Z1819 36),Z2830,Z4121⟩,⟨(R u79 Z812 79),Z2025,(R (R Z3258 u123 123) u125 125),(R u79 Z812 79)⟩,⟨Z1039,(R u62 Z2332 62),Z3661,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),Z2394,Z3813⟩,⟨(R Z298 u69 69),Z1571,Z2639,Z4028⟩,⟨(R u12 Z570 12),(R u101 Z1898 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4144⟩,⟨Z936,(R u57 Z2080 57),Z3327,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1191 32),(R u79 Z2424 79),Z3907⟩,⟨Z391,(R u101 (R u65 Z1698 65) 101),Z2700,(R Z4049 u26 26)⟩,⟨Z706,Z1958,(R u57 Z2926 57),Z4166⟩,⟨Z971,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495,Z971⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1256 u26 26) u29 29),Z2472,(R Z3952 u14 14)⟩,⟨(R u65 Z437 65),(R u36 Z1771 36),(R Z2800 u126 126),Z4093⟩,⟨(R u79 Z771 79),(R u101 Z1998 101),(R u57 Z3117 57),(R u79 Z771 79)⟩,⟨Z1017,(R (R Z2273 u76 76) u100 100),Z3560,Z1017⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1390 u89 89) u123 123),Z2548,Z4000⟩,⟨(R u12 Z516 12),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2839,Z4126⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2030 36),(R (R Z3263 u123 123) u125 125),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1060 85),(R u62 Z2343 62),Z3670,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),(R Z2408 u15 15),Z3821⟩,⟨(R u79 Z334 79),(R u79 Z1595 79),(R (R Z2644 u113 113) u123 123),Z4033⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1907 37),Z2902,Z4149⟩,⟨Z944,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415,Z944⟩⟩,⟨⟨Z88,(R Z1205 u22 22),(R u79 Z2428 79),Z3911⟩,⟨Z401,(R u36 Z1725 36),(R u37 (R u21 Z2720 21) 37),Z4056⟩,⟨(R Z720 u94 94),(R u37 Z1969 37),(R u122 (R u121 Z2974 121) 122),(R Z720 u94 94)⟩,⟨Z982,Z2201,Z3505,Z982⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2478,(R Z3956 u14 14)⟩,⟨(R u12 Z463 12),Z1782,Z2812,Z4102⟩,⟨(R u79 Z775 79),Z2011,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u79 Z775 79)⟩,⟨Z1027,(R u37 Z2287 37),Z3632,Z1027⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1424,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4007⟩,⟨Z528,(R u37 Z1873 37),Z2850,Z4130⟩,⟨Z883,Z2046,Z3307,Z883⟩,⟨(R u85 Z1073 85),Z2359,Z3694,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1108 85),Z2373,Z3754⟩,⟨Z286,(R (R Z1446 u76 76) u96 96),Z2610,Z4016⟩,⟨Z554,(R u101 Z1889 101),Z2859,Z4136⟩,⟨Z920,Z2057,Z3318,Z920⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1167 85),Z2414,Z3866⟩,⟨(R Z349 u69 69),(R Z1601 u96 96),Z2680,(R Z4041 u26 26)⟩,⟨(R u79 Z648 79),(R u101 Z1932 101),Z2908,Z4155⟩,⟨Z957,(R u122 Z2157 122),Z3427,Z957⟩⟩,⟨⟨(R u1 Z102 1),Z1221,Z2444,Z3917⟩,⟨Z406,Z1730,Z2765,Z4062⟩,⟨(R u79 Z757 79),(R Z1983 u167 167),(R u122 (R u121 Z2982 121) 122),(R u79 Z757 79)⟩,⟨Z995,(R (R Z2219 u105 105) u123 123),Z3522,Z995⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2485,(R Z3983 u26 26)⟩,⟨Z495,Z1811,Z2824,Z4118⟩,⟨(R u32 Z797 32),Z2020,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z797 32)⟩,⟨Z1036,(R (R Z2325 u105 105) u125 125),Z3645,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1130 21),Z2387,Z3773⟩,⟨Z290,(R u32 Z1558 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4024⟩,⟨Z558,(R u101 Z1894 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4141⟩,⟨Z924,(R u57 Z2070 57),Z3323,Z924⟩⟩,⟨⟨(R u65 Z63 65),Z1180,(R u79 Z2418 79),(R Z3901 u26 26)⟩,⟨(R Z379 u136 136),(R u32 (R u30 Z1620 30) 32),(R Z2694 u100 100),(R Z4045 u26 26)⟩,⟨(R Z669 u69 69),(R u101 Z1939 101),(R u57 Z2923 57),Z4161⟩,⟨Z968,Z2181,Z3488,Z968⟩⟩,⟨⟨(R u65 Z117 65),(R Z1230 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3948 u14 14)⟩,⟨(R u1 Z421 1),(R Z1761 u100 100),Z2792,Z4086⟩,⟨(R u79 Z763 79),(R u101 Z1995 101),(R u122 Z3094 122),(R u79 Z763 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2252,Z3550,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u12 Z158 12),Z1384,(R Z2511 u33 33),Z3995⟩,⟨Z505,(R u36 Z1822 36),Z2832,Z4123⟩,⟨Z818,Z2026,(R (R Z3259 u123 123) u125 125),Z818⟩,⟨Z1040,(R u62 Z2335 62),Z3663,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),Z2399,Z3816⟩,⟨(R u79 Z331 79),(R (R Z1579 u15 15) u29 29),(R (R Z2641 u113 113) u123 123),Z4029⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),Z2893,Z4145⟩,⟨Z941,Z2117,Z3328,Z941⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1199 32),Z2425,Z3908⟩,⟨Z392,Z1712,(R u37 (R u21 Z2710 21) 37),Z4052⟩,⟨Z715,(R u37 Z1959 37),(R u57 Z2927 57),Z715⟩,⟨Z972,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496,Z972⟩⟩,⟨⟨(R u65 Z127 65),Z1328,Z2473,(R Z3953 u14 14)⟩,⟨(R u65 Z443 65),(R u36 Z1773 36),(R Z2804 u126 126),Z4094⟩,⟨(R u79 Z772 79),(R u101 Z1999 101),(R u62 (R u30 Z3167 30) 62),(R u79 Z772 79)⟩,⟨Z1020,(R (R Z2275 u76 76) u100 100),Z3608,Z1020⟩⟩,⟨⟨Z173,(R (R Z1391 u89 89) u123 123),Z2551,Z4001⟩,⟨(R u12 Z520 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2840,Z4127⟩,⟨(R u21 (R u1 Z849 1) 21),Z2031,Z3295,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1064 85),(R u62 Z2346 62),Z3689,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),Z2409,Z3823⟩,⟨(R u79 Z335 79),(R u79 Z1596 79),(R (R Z2646 u113 113) u123 123),(R Z4034 u26 26)⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u37 Z1908 37),Z2903,Z4150⟩,⟨Z945,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417,Z945⟩⟩,⟨⟨(R u1 Z90 1),Z1214,Z2429,Z3912⟩,⟨Z402,(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101),Z4057⟩,⟨(R Z721 u94 94),(R u37 Z1970 37),(R u122 (R u121 Z2975 121) 122),(R Z721 u94 94)⟩,⟨Z983,Z2205,Z3506,Z983⟩⟩,⟨⟨Z139,Z1355,Z2481,(R Z3957 u14 14)⟩,⟨(R u12 Z474 12),Z1785,Z2813,Z4114⟩,⟨Z777,(R u36 Z2016 36),Z3211,Z777⟩,⟨Z1028,(R u37 Z2290 37),Z3635,Z1028⟩⟩,⟨⟨Z247,Z1429,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4008⟩,⟨Z532,(R u37 Z1875 37),Z2852,Z4132⟩,⟨Z899,Z2047,(R (R Z3312 u96 96) u126 126),Z899⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2362,Z3696,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
