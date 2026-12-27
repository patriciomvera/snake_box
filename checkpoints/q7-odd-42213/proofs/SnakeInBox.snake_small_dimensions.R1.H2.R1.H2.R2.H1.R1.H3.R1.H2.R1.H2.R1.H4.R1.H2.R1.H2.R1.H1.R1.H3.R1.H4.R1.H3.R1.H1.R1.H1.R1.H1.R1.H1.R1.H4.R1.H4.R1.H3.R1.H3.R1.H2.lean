import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925307) (lf 1744981) (lf 3318163)) (node (lf 1140957189) (lf 103916265447589) (lf 53332690001999) (lf 10939924496)) (node (lf 118209782145171) (lf 507936) (lf 468430992672604198) (lf 15772057652)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 2056437) (lf 17047576702))) (node (node (lf 1089541) (lf 7449485359) (lf 52232641470535) (lf 3195173)) (node (lf 7674638256168252850316) (lf 101717107859607) (lf 17114603743) (lf 12080021539)) (node (lf 1270064576834265106) (lf 11953868503918561476612) (lf 893035) (lf 14362001475)) (node (lf 30239321546759) (lf 1695823) (lf 16443416757) (lf 30239321546759))) (node (node (lf 1105927) (lf 3288703017) (lf 8255168603) (lf 3293509)) (node (lf 3556941843) (lf 16711622825) (lf 141302345490653) (lf 15435874339)) (node (lf 999887088542466190) (lf 12027664488512300269574) (lf 1957999) (lf 123159530176596)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 1144052309766652090) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 6510321749) (lf 3318163)) (node (lf 1237015) (lf 8523341883) (lf 59930430971973) (lf 123156577386536)) (node (lf 319523) (lf 13960265864) (lf 17248936113) (lf 15033262176)) (node (lf 828759099802173604) (lf 15101206673) (lf 1153061709118423230) (lf 828759099802173604)))) (node (node (node (lf 286727) (lf 7315267629) (lf 46734747664404) (lf 3326217)) (node (lf 112709673787525) (lf 9002857885867424759956) (lf 69825364418639) (lf 9664225296)) (node (lf 118209782145159) (lf 1597507) (lf 131407143297191) (lf 13087719478)) (node (lf 99517145063557) (lf 6241755205) (lf 2056419) (lf 99517145063557))) (node (node (lf 4630683653) (lf 11879702695) (lf 51682885648406) (lf 3326247)) (node (lf 3422724115) (lf 828762948696850582) (lf 14967038159) (lf 548899)) (node (lf 119859250946194) (lf 13758931077) (lf 1941739) (lf 15301640259)) (node (lf 56628540137479) (lf 6375989319) (lf 140754200461496) (lf 56628540137479))) (node (node (lf 2617434119) (lf 97318524493969) (lf 16846151899) (lf 3293511)) (node (lf 5704425477) (lf 12685107355) (lf 9445746397716005126304) (lf 1335403)) (node (lf 999903581216882830) (lf 15503909063) (lf 13503584176538449985582) (lf 15772319828)) (node (lf 57727649128485) (lf 1513254010252525584) (lf 999516) (lf 57727649128485))) (node (node (lf 9731907719) (lf 12550840499) (lf 6241820749) (lf 3211625)) (node (lf 1252047976952643590) (lf 11732696719070832541742) (lf 468429893160960036) (lf 15771959336)) (node (lf 1368227) (lf 745549) (lf 140753462198448) (lf 126459138850916)) (node (lf 828759099802157192) (lf 5839167571) (lf 141304358969569) (lf 828759099802157192)))) (node (node (node (lf 1335429) (lf 15906250925) (lf 121510330671253) (lf 3293461)) (node (lf 11745239183) (lf 1499191) (lf 123710025195735) (lf 123154966773776)) (node (lf 12416458889) (lf 811075) (lf 130857387475110) (lf 125356540198966)) (node (lf 125906229436549) (lf 14027432133) (lf 1859763) (lf 125906229436549))) (node (node (lf 11074084997) (lf 16040452263) (lf 122609976533143) (lf 3260715)) (node (lf 10403094675) (lf 12416639157) (lf 1843297) (lf 14227767331)) (node (lf 12819112091) (lf 125908377247941) (lf 1941613) (lf 876611)) (node (lf 127005338443943) (lf 7449731087) (lf 2056315) (lf 127005338443943))) (node (node (lf 10134560903) (lf 11879686313) (lf 9224371956933029675162) (lf 3244363)) (node (lf 12147925139) (lf 12550824091) (lf 6913040483) (lf 17046683683)) (node (lf 794657) (lf 118211393151111) (lf 17114718415) (lf 125358687682646)) (node (lf 468400752277356552) (lf 123709085573265) (lf 69826438225983) (lf 468400752277356552))) (node (node (lf 9731907717) (lf 12550824083) (lf 123709890978005) (lf 3211631)) (node (lf 1237127) (lf 12819292335) (lf 1099004218327990436) (lf 12080144436)) (node (lf 29140078370853) (lf 1679555) (lf 140753327751344) (lf 139653278580836)) (node (lf 10994736881380318609442) (lf 102157552558725185994768402) (lf 3162371) (lf 10994736881380318609442)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 1098995421161226388) (lf 3293463)) (node (lf 44533509398541) (lf 30239925518358) (lf 140202833862871) (lf 136349106503696)) (node (lf 101165137297544) (lf 1859779) (lf 66527500754985) (lf 136351656640566)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 16712114389) (lf 8412526040113556504708))) (node (node (lf 11074183301) (lf 1450033) (lf 122060220711062) (lf 3277119)) (node (lf 12013756563) (lf 16711622839) (lf 53332622934048) (lf 15033172003)) (node (lf 10403111055) (lf 1630279) (lf 15906676941) (lf 16644595832)) (node (lf 127005875364007) (lf 16040730831) (lf 8523833403) (lf 127005875364007))) (node (node (lf 13355835527) (lf 1466419) (lf 6241869909) (lf 3178833)) (node (lf 14295408773) (lf 12685099180) (lf 1876069) (lf 11274838056)) (node (lf 15100813457) (lf 13960265924) (lf 9372022478413690945710) (lf 136353804124246)) (node (lf 97318121824393) (lf 15101206733) (lf 69826371108926) (lf 97318121824393))) (node (node (lf 11342520453) (lf 3557179428) (lf 121510666338508) (lf 3252619)) (node (lf 14429642887) (lf 1144019321196298414) (lf 61029942616103) (lf 123157382692916)) (node (lf 55528088969221) (lf 1925327) (lf 811091) (lf 139653412798566)) (node (lf 1925293) (lf 14698602707) (lf 3227907) (lf 1925293))))) (node (node (node (node (lf 155653) (lf 1053944579064430754) (lf 51132995510293) (lf 3326211)) (node (lf 3020038157) (lf 101716973625493) (lf 69825498701911) (lf 92368640737296)) (node (lf 12282159239) (lf 4161142816) (lf 495453140528185382) (lf 136351522422836)) (node (lf 99517413531813) (lf 5436448837) (lf 2007267) (lf 139654620758136))) (node (node (lf 1409359877) (lf 4228243495) (lf 52232641470487) (lf 3227941)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 140202699612375) (lf 12080930868)) (node (lf 12550627475) (lf 11953940561512599404548) (lf 909419) (lf 14362894422)) (node (lf 56628540153895) (lf 5436465223) (lf 2039929) (lf 56628540153895))) (node (node (lf 1543577607) (lf 26941055115281) (lf 14967087323) (lf 3342661)) (node (lf 5704425491) (lf 1116994424628740264) (lf 1153045214564942032) (lf 15436374118)) (node (lf 999903581619568790) (lf 12027736546106338197510) (lf 69826438291535) (lf 125358553464916)) (node (lf 8486322024707295297670) (lf 8781650092566125265038) (lf 8255283293) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 3691405331) (lf 6510321749) (lf 3195235)) (node (lf 47832446984211) (lf 4228309039) (lf 59930162274341) (lf 125355600674856)) (node (lf 417827) (lf 13960249480) (lf 16040730801) (lf 15772418144)) (node (lf 792726454291169416) (lf 1712273) (lf 1153061708313116862) (lf 792726454291169416)))) (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 414377900465750036) (lf 3178765)) (node (lf 112161729937549) (lf 9002839869819446395028) (lf 12913153249393756520526) (lf 13087408144)) (node (lf 10805764245) (lf 565315) (lf 130857387704518) (lf 116560447045686)) (node (lf 125906229469349) (lf 7315497029) (lf 2056403) (lf 125906229469349))) (node (node (lf 4630814725) (lf 12819243183) (lf 47834259308566) (lf 3162411)) (node (lf 5570207763) (lf 855785096552431766) (lf 17114587351) (lf 1597475)) (node (lf 6241394709) (lf 15369674949) (lf 1958123) (lf 15302418532)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 140754200461496) (lf 88858040197222780681601030))) (node (node (lf 4764917767) (lf 11879702697) (lf 14967070875) (lf 3342663)) (node (lf 5704687637) (lf 16845873339) (lf 1153045214564843680) (lf 1925283)) (node (lf 1318945) (lf 14430036103) (lf 17114718439) (lf 136353669906516)) (node (lf 468400752277372964) (lf 15101206735) (lf 884828) (lf 468400752277372964))) (node (node (lf 11342520455) (lf 12148170899) (lf 6241820749) (lf 3178861)) (node (lf 1237139) (lf 12819325111) (lf 1099008066820260036) (lf 136350717116456)) (node (lf 1466531) (lf 647235) (lf 130857723101360) (lf 15301697636)) (node (lf 385059) (lf 6107603027) (lf 17249067233) (lf 385059)))) (node (node (node (lf 1597573) (lf 12684992677) (lf 1098999269653364932) (lf 3211543)) (node (lf 13892722831) (lf 34638307581975) (lf 140202833862875) (lf 125353990062096)) (node (lf 828750302433935496) (lf 1614019) (lf 1071983720075411622) (lf 126456051843126)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 1728691) (lf 6641602578041397330052))) (node (node (lf 13221568645) (lf 12819226767) (lf 122060220809414) (lf 3309867)) (node (lf 14161191059) (lf 136901614297269) (lf 53332690051105) (lf 14228414548)) (node (lf 10805764239) (lf 125907840311429) (lf 7315693645) (lf 1925187)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 1040507) (lf 100616656707719))) (node (node (lf 11208302727) (lf 11879686289) (lf 1810525) (lf 3260747)) (node (lf 14295408787) (lf 16845856923) (lf 106993846205060452603936802) (lf 17046986878)) (node (lf 6509830161) (lf 127008023044231) (lf 17114718383) (lf 126458199326806)) (node (lf 97318121824421) (lf 14027448465) (lf 69827176546398) (lf 97318121824421))) (node (node (lf 9731907717) (lf 6863008549520194945170) (lf 123709890928845) (lf 3244399)) (node (lf 1499287) (lf 140200551833775) (lf 9003074083391570215076) (lf 13087703092)) (node (lf 55528357437477) (lf 1794253) (lf 1007715) (lf 15435915366)) (node (lf 1433773) (lf 14430150867) (lf 3187075) (lf 1433773)))) (node (node (node (lf 1335443) (lf 8707709976289488437388) (lf 9003002017000365523092) (lf 3326231)) (node (lf 6493974569610265067656) (lf 34088551759894) (lf 15101321431) (lf 139647641436176)) (node (lf 101165808402568) (lf 1613893) (lf 66527500738601) (lf 139650191573046)) (node (lf 1368103) (lf 15906611405) (lf 16712114357) (lf 1368103))) (node (node (lf 13221666949) (lf 3288719401) (lf 999917328870719638) (lf 3350935)) (node (lf 14161240211) (lf 12416622761) (lf 436900847076114464) (lf 15033720928)) (node (lf 12819062927) (lf 56630687948871) (lf 15906676909) (lf 17046683715)) (node (lf 127005875298439) (lf 14027448463) (lf 17114816731) (lf 127005875298439))) (node (node (lf 11208417415) (lf 3691421747) (lf 6241869909) (lf 3293521)) (node (lf 14295670933) (lf 12685050028) (lf 57731139264549) (lf 13087604776)) (node (lf 15100813457) (lf 114362498449544) (lf 17248936173) (lf 139652339056726)) (node (lf 101716168335497) (lf 123709085556881) (lf 141304358985951) (lf 101716168335497))) (node (node (lf 11342585993) (lf 3557179412) (lf 123160135106764) (lf 3187075)) (node (lf 14429905047) (lf 4228259873) (lf 61029808136231) (lf 125356405981236)) (node (lf 55528894341157) (lf 1794243) (lf 811059) (lf 16643981419)) (node (lf 1532079) (lf 14430134419) (lf 3252619) (lf 1532079))))) (node (node (node (node (lf 286725) (lf 1417261) (lf 50583239802948) (lf 3350935)) (node (lf 9887797121270329483268) (lf 6936804533563976614036) (lf 69825498701903) (lf 98965710602256)) (node (lf 14429642887) (lf 4161142816) (lf 495452590436827174) (lf 139650057355316)) (node (lf 95119098552453) (lf 6241787981) (lf 2007251) (lf 95119098552453))) (node (node (lf 2483101701) (lf 7449468967) (lf 52232641372183) (lf 3309861)) (node (lf 7674638256168252833928) (lf 855785096552530086) (lf 14967070935) (lf 12214255651)) (node (lf 14698111123) (lf 14295867589) (lf 876643) (lf 15033172035)) (node (lf 56627600613383) (lf 6376005711) (lf 141303956283577) (lf 56627600613383))) (node (node (lf 2617319431) (lf 3288702993) (lf 14832853147) (lf 3211591)) (node (lf 46732801122323) (lf 8254906427) (lf 1013431976714698912) (lf 876579)) (node (lf 999903581619568782) (lf 14430101703) (lf 69826438291503) (lf 126458065109076)) (node (lf 1384489) (lf 1712209) (lf 8188166236) (lf 1384489))) (node (node (lf 1188959098322862084) (lf 92484965266054652776169490) (lf 6510321741) (lf 3228003)) (node (lf 47832446984199) (lf 8523341879) (lf 486445941139456068) (lf 126455112319016)) (node (lf 811043) (lf 647245) (lf 17248690353) (lf 136354475212896)) (node (lf 828755251310133384) (lf 15101206673) (lf 1148555359906676926) (lf 828755251310133384)))) (node (node (node (lf 1106053) (lf 11879686309) (lf 50583239688212) (lf 3178773)) (node (lf 112161729912964) (lf 9002857884217955877012) (lf 12913288357932669026382) (lf 116557896908816)) (node (lf 10134659209) (lf 581699) (lf 130857387704486) (lf 117659958689846)) (node (lf 125905424130181) (lf 5167947789) (lf 2056371) (lf 125905424130181))) (node (node (lf 9463472261) (lf 12819226791) (lf 51682885550102) (lf 3195179)) (node (lf 3422740499) (lf 855784546461073558) (lf 17114587343) (lf 1335363)) (node (lf 50579682574348) (lf 14295801989) (lf 1925347) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 16712106168) (lf 88859811084653856798556166))) (node (node (lf 4765048839) (lf 11879702673) (lf 14698569883) (lf 3162443)) (node (lf 46732801122309) (lf 12819325083) (lf 1153045214430625952) (lf 16643981347)) (node (lf 270353) (lf 15503777927) (lf 16040911055) (lf 139652204838996)) (node (lf 468396903785332744) (lf 1712335) (lf 2089087) (lf 468396903785332744))) (node (node (lf 1122439) (lf 12550856883) (lf 761941) (lf 3244397)) (node (lf 12282159251) (lf 140200551866551) (lf 1099008066820260004) (lf 139649252048936)) (node (lf 1859747) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 15772450916)) (node (lf 483375) (lf 5704933395) (lf 17249018081) (lf 483375)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 990909030104334484) (lf 3227927)) (node (lf 927837190414786694) (lf 34088551858214) (lf 15101321435) (lf 126453501706256)) (node (lf 87970997764232) (lf 1630403) (lf 66527500755045) (lf 12214689846)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 1126034062429536434) (lf 8412490009117514285188))) (node (node (lf 11074117765) (lf 16040583343) (lf 122060220809366) (lf 3326251)) (node (lf 10403111059) (lf 12416639145) (lf 53332689952801) (lf 14362001443)) (node (lf 12819112079) (lf 125908377182341) (lf 7315693613) (lf 1925315)) (node (lf 127005875314855) (lf 14027448519) (lf 1007707) (lf 127005875314855))) (node (node (lf 13355786375) (lf 11879653521) (lf 53332555817045) (lf 3293515)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 15504023779) (lf 98967321215016)) (node (lf 1319057) (lf 8486466157489704943750) (lf 140203773452495) (lf 14362173526)) (node (lf 101716168335525) (lf 15101206733) (lf 69827176546366) (lf 101716168335525))) (node (node (lf 11342520453) (lf 1482805) (lf 123160135155924) (lf 3285391)) (node (lf 1761431) (lf 17114325175) (lf 1099008066820014244) (lf 116560312827956)) (node (lf 29139809902597) (lf 1695939) (lf 1007699) (lf 15772467302)) (node (lf 1417379) (lf 14698586323) (lf 3195139) (lf 1417379)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 1098999269653250196) (lf 3244315)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 140202833862863) (lf 11274616867)) (node (lf 101165808386184) (lf 55531042086981) (lf 13282196222757368004648) (lf 14227767363)) (node (lf 30239724216359) (lf 14832738445) (lf 16443547861) (lf 30239724216359))) (node (node (lf 13221798021) (lf 26941189333009) (lf 6376104027) (lf 3178821)) (node (lf 7748434236364146507923) (lf 136901614280873) (lf 53332622835744) (lf 15301640227)) (node (lf 14966841487) (lf 56630151012359) (lf 15906480301) (lf 17047249022)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 17114816699) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 3959857203) (lf 761947) (lf 3277139)) (node (lf 117110136283269) (lf 1564735) (lf 59930162520133) (lf 116559507521576)) (node (lf 1335331) (lf 114362498449544) (lf 16040960209) (lf 125359358771296)) (node (lf 101716705222821) (lf 14027432081) (lf 1153061709118554334) (lf 101716705222821))) (node (node (lf 1187977) (lf 29140413874196) (lf 1826911) (lf 3219847)) (node (lf 12282159251) (lf 4161142816) (lf 495453140528414790) (lf 126455917625396)) (node (lf 55528894275589) (lf 1925339) (lf 679987) (lf 16644923512)) (node (lf 1925295) (lf 14698569875) (lf 3260675) (lf 1925295))))) (node (node (node (node (lf 548869) (lf 3288703013) (lf 50583239802900) (lf 3178761)) (node (lf 95117487743109) (lf 9002857885867424759972) (lf 69825364451415) (lf 100065222246416)) (node (lf 14429905047) (lf 393248) (lf 127008828350631) (lf 12214362166)) (node (lf 125905692598437) (lf 7315529805) (lf 2007219) (lf 125905692598437))) (node (node (lf 2483200005) (lf 7449600047) (lf 51682885648454) (lf 3309863)) (node (lf 1543675923) (lf 855785096552530070) (lf 17114587355) (lf 12215148598)) (node (lf 14698373275) (lf 15369609413) (lf 1007723) (lf 15033983072)) (node (lf 56628540203047) (lf 7449747535) (lf 17181909236) (lf 56628540203047))) (node (node (lf 4764803079) (lf 3288670225) (lf 14967070931) (lf 3227975)) (node (lf 3556941829) (lf 12819341499) (lf 1153045214564941984) (lf 1925155)) (node (lf 999903581619536014) (lf 15503843527) (lf 13503516619794991923246) (lf 14227955796)) (node (lf 26940786663461) (lf 53331750412305) (lf 999532) (lf 26940786663461))) (node (node (lf 9731907719) (lf 12282405043) (lf 794717) (lf 3309923)) (node (lf 1252030384766599174) (lf 8523341871) (lf 486445941139456036) (lf 11275165736)) (node (lf 1351843) (lf 630851) (lf 140753462198480) (lf 139653010145376)) (node (lf 828759099802173576) (lf 1728595) (lf 17249067257) (lf 828759099802173576)))) (node (node (node (lf 1204357) (lf 12685025453) (lf 117112149942421) (lf 3277077)) (node (lf 9731956871) (lf 9002857885867424645268) (lf 12913288357382577635406) (lf 117657408552976)) (node (lf 12416458903) (lf 680003) (lf 127008761233574) (lf 123157516910646)) (node (lf 125906229502117) (lf 7315628109) (lf 1859795) (lf 125906229502117))) (node (node (lf 10000343173) (lf 11745419407) (lf 122609976631495) (lf 3244331)) (node (lf 10134659219) (lf 101717107974313) (lf 9371954918371161194702) (lf 1597603)) (node (lf 50579682525196) (lf 15369543813) (lf 2056427) (lf 15436636262)) (node (lf 100617059377319) (lf 7449862223) (lf 17181909176) (lf 100617059377319))) (node (node (lf 9597689991) (lf 97318390276241) (lf 16846119067) (lf 3195211)) (node (lf 10182981059645083369476) (lf 16845889723) (lf 1859683) (lf 16644333688)) (node (lf 6509830161) (lf 127008023109831) (lf 16040911023) (lf 123159664394326)) (node (lf 468400752277372936) (lf 15101206735) (lf 69827243663423) (lf 468400752277372936))) (node (node (lf 11342520455) (lf 12282388627) (lf 761933) (lf 3309933)) (node (lf 14429642899) (lf 17114325179) (lf 1062975421309026468) (lf 100067638165556)) (node (lf 1351717) (lf 1695949) (lf 140753461969072) (lf 136354743648356)) (node (lf 876603) (lf 5839151123) (lf 141304291852512) (lf 876603)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 1098999269653364884) (lf 3277079)) (node (lf 1187857) (lf 34088551858198) (lf 123710025162959) (lf 15771762704)) (node (lf 101165808402580) (lf 1728707) (lf 57731273498665) (lf 15772074038)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 16712114405) (lf 8412526037914533249156))) (node (node (lf 13221601413) (lf 16040452239) (lf 118211594469526) (lf 3309875)) (node (lf 14161207443) (lf 136901614297257) (lf 53332622934096) (lf 14362632278)) (node (lf 14966841505) (lf 8412670172895966150788) (lf 13429720636300764741676) (lf 16643981379)) (node (lf 127004935774343) (lf 14966989007) (lf 1007675) (lf 127004935774343))) (node (node (lf 11208351879) (lf 797232803100295312) (lf 6510321755) (lf 3342667)) (node (lf 12147925125) (lf 12685099188) (lf 8634112179769926238370) (lf 100066832859176)) (node (lf 1843361) (lf 14027382981) (lf 140203773452463) (lf 15772336214)) (node (lf 101716705222823) (lf 1712333) (lf 69827176415294) (lf 101716705222823))) (node (node (lf 1122437) (lf 29140480991253) (lf 123160135155916) (lf 3342703)) (node (lf 12282159239) (lf 17114325167) (lf 1892455) (lf 117659824472116)) (node (lf 55528894308389) (lf 1794255) (lf 1007667) (lf 136354877866086)) (node (lf 1532077) (lf 14295916691) (lf 3219847) (lf 1532077)))) (node (node (node (lf 873787397950718084) (lf 4228259887) (lf 1761367) (lf 3178789)) (node (lf 7674638247921714299016) (lf 105015777091751) (lf 15101321423) (lf 11275624488)) (node (lf 1269787) (lf 55531042021381) (lf 1925227) (lf 14228676692)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 16443547829) (lf 56628003282983))) (node (node (lf 7231862348606289805445) (lf 3288719377) (lf 6241869907) (lf 3227973)) (node (lf 1220629) (lf 16711622837) (lf 53332488618016) (lf 15302156388)) (node (lf 855771900466610318) (lf 56630687883271) (lf 1067481769849749676) (lf 117661971955796)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 16846119099) (lf 8486322024707362447522))) (node (node (lf 13356032135) (lf 3557187603) (lf 53332555767885) (lf 3211615)) (node (lf 954862087049461892) (lf 4228341815) (lf 59930162520101) (lf 117659019165736)) (node (lf 303139) (lf 13289160840) (lf 17248936145) (lf 126458870415456)) (node (lf 6789194545579406164104) (lf 1843409) (lf 1153061709118554302) (lf 6789194545579406164104))) (node (node (lf 1384585) (lf 3557064724) (lf 53332690034775) (lf 9663963152)) (node (lf 14429642899) (lf 507952) (lf 495453140528414758) (lf 12080472116)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 67076786634802) (lf 17046683755)) (node (lf 1532067) (lf 8043744303020015894674) (lf 3293443) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa161428587051d 0x175a147c267054d 0xfa421447858b66 0x17142ba84048f0f) (w 0x1e2e2ba85d68f13 0x1e360368077003d 0x13be277858309e9 0x143211bc2370129)) (q (w 0x162c2ee44f58b22 0x1e462bb82968f1f 0x10523c9c57d0851 0xa5a20ac41d0b0a) (w 0xfa4203441d84b6 0x1e5e07a84348f2b 0x1e6607580f1003d 0x1e6e24b83450871))) (q (q (w 0x1e7606e832d0831 0x13f23cfc1570235 0x36c20b47a189a2 0x1e961f484268f47) (w 0x169a3d3c67d0c9d 0xafc37547a98b32 0xbdc10147ab8576 0xfcc25584348f5b)) (q (w 0x1ebe37b86f50e0a 0x4fa3d8c2f50555 0xbd4153413f85ea 0x1ed60da850e8f67) (w 0x10d23dbc349086d 0x15d42e947b98936 0xb0438147bb884e 0x10e23d5c7ab0daa)))) (q (q (q (w 0x1efe25587bd8696 0x80a3d1c5a10f45 0x59c0c1818b0eda 0x1f0e17285d68f83) (w 0x39a3e2c5150eb9 0xc9420a46138c26 0x1f261ef84cc8f8f 0x1b523e5c25b04f9)) (q (w 0x12ac21c47cd81b6 0x1c0c06d874a8f9f 0x180630086188fa3 0x186638280db0e99) (w 0xdb431986610ca9 0xec43dd47d383e2 0xd2c00f43ad875a 0x1eee16e82a68763))) (q (q (w 0x18d60f886050c69 0x16b43eac585086d 0xfcc20b47d78696 0x1f6e0d982aa8fb3) (w 0x1e5a3eec57b09d1 0x19e430a47978956 0x1f7e2c382a88c2b 0x1f8636a82b50ddd)) (q (w 0x1f8415d82b10dad 0xd7c1c883608fc3 0x186e302861a8fc7 0x7a3f2c20d0405) (w 0x10da39cc6cf0e72 0x9bc00f47e78696 0x1fae0da85108fd3 0xec23f6c2ed0405))))) (q (q (q (q (w 0x5a40f243b1862a 0xfa420447ef82ce 0x1fce24887bc8fe3 0x10e23fac4a1028d) (w 0x164c15447f78936 0x18ce31981f08ff3 0x1fee0ab84a10995 0x159a3fec1b703cd)) (q (w 0x1fa415447ff8732 0xdfa3f4c1b5069a 0x1e62400c443072e 0x200e07a86b70e46) (w 0x1e6638f86b30f31 0x5a40b582a90d4d 0x3dc076801e900b 0x1722403c73d0e36))) (q (q (w 0x96c13d480988ce 0x20360bb827e9017 0xc941b183930829 0xfd41fb837f0f1a) (w 0xd5c29f856a8f1b 0x1e3420c83250656 0x34c00f478d862a 0xc543c6880f81b2)) (q (w 0x204603e81148f1b 0x105a409c3350831 0x200640784191002 0x7ec22485db0b81) (w 0x200421a480f83fa 0x16cc2e4481587e6 0x206615f86f4902f 0x206e15c82bf0ddd)))) (q (q (q (w 0xa5240ec2b90e15 0x179c3a6481f85ca 0x5a41a3878c9043 0x18aa3c6c50900be) (w 0xcac27848238cf6 0x7c4411860a904b 0x16fc2ca4085810a 0x208e1eb83628c17)) (q (w 0x15dc2e44827864a 0x20ae16e82949053 0x20b61b687a70ce1 0x15dc3e1482f8a8e) (w 0x17e2418c483103e 0x2c31788338cf2 0x106e229841a906b 0xdb400588330ca1))) (q (q (w 0x17d42fb86129067 0x16342f245f78016 0x20e612d8278906f 0x139a41dc6790ca1) (w 0x120c213483d8ae6 0x21060a984be907f 0xa52421c2e50609 0x96c14a48458af6)) (q (w 0x21260bb84e8908f 0x2f2301c6050c05 0x15e4272460584d6 0x84c101484b880a) (w 0xa3c145828905d6 0x9b42ca484d84ce 0x21460398362909f 0x1652429c1770395)))))) (q (q (q (q (q (w 0x9b41014855889a 0x21662d985c490af 0x101a42dc2e5108d 0x217e231885d8196) (w 0xdfa13ec16f04f9 0x15bc2b483b50a7a 0x8442b34861862a 0x159c29f82118ade)) (q (w 0x8a40eb81bc90c7 0x219e2de820290cb 0x12fa434c4a50869 0x14c42e2486b878a) (w 0x17ec2fc800a90db 0x17ee2cb84ea8bf3 0x15a42b783950a7d 0x21be1f4883e8a7f))) (q (q (w 0x19da438c3f90c15 0xe2c2e248738c6a 0x6e442b82a690eb 0x99c143487782d2) (w 0x21ee0d8820290f3 0x7c241ac83503e1 0x15dc2e2462f8c5e 0x21fe2b984e490fb)) (q (w 0x1e02328c65106d9 0x15d42e448818bce 0xa22442c4051107 0x2e413948878426) (w 0x207c2bb85d68173 0x17cc2f8800a9113 0x17ce23187948be3 0x10b2445c4630971)))) (q (q (q (w 0xbd42f2488d81c2 0x1c12448c47d111f 0x225641888938bce 0x1792433c52f10cd) (w 0x1d6a44bc5bb094e 0xc6c2024899903e 0x21960b488649137 0xa6244ec3e90855)) (q (w 0x15f414c489f84b6 0xcd427848a18856 0x229624184b89147 0x16962c385a5054d) (w 0x2022453c82904f5 0x112425748a98b66 0x1722224c3bd0bb6 0xbbc2f245db88a6))) (q (q (w 0x22b606585f29157 0x1652457c5990b59 0x16b2458c1290176 0xb042d748b38582) (w 0x46a45bc1bd116b 0x32c13d48b982aa 0x1d3245ec25b1177 0x11842e448bf90b6)) (q (w 0x16cc45d874c9183 0x230e2cc88090aee 0x230c462c2b90b59 0x1c3412d8898918f) (w 0xfe41fd81289133 0x8b40a48899086a 0xb040de81fb045e 0x17c0b4819b0b5a))))) (q (q (q (q (w 0x11f424188c71133 0x96445d48c99186 0x2264217880f0b2a 0x5a42d682c1037a) (w 0x1f0c386442f80be 0x21bc46385b3085e 0x230c28383391192 0x203e2e088b0885f)) (q (w 0x203e407844f10a9 0x8bc11681490172 0x6f40fd81fd0173 0x17c0b485ad0582) (w 0x1f0c385485584ea 0x1cfa40ac169102a 0x111c400870b1062 0x5a40cd8815095e))) (q (q (w 0xef4258805f062a 0x205616088ae9003 0x20040fe8749037a 0x17c0b488c710aa) (w 0x10bc2d988c30a0e 0x20c61f984349003 0x2e242ac7490eae 0xae416081bd03f6)) (q (w 0x141c02f8169115e 0x16b442d881c8173 0x11f424188550172 0x9d40cd842f1002) (w 0x9cc40740b99186 0x8bc11680eb028a 0xb0408781bd03f6 0x10be13a81690572)))) (q (q (q (w 0xb4616982d10b29 0x141c02f842f0b59 0x6f2169c0b91186 0x16b413982c103f6) (w 0x111c07980eb0b2a 0x10c41de8449095e 0x6f2139c05f02d2 0xb4c0fe80f31166)) (q (w 0x17c0b480b904e6 0x230c13a84b10a0e 0x22ec3c6874c8173 0x6f412d81f30f02) (w 0xae416088650e36 0x2e4461805f02d2 0x197a05cc8c30b5a 0x123c139c36d0f4e))) (q (q (w 0x10be2de88aa85a7 0xc1a223c0e10855 0x15d42134449848e 0xbd441b87b2891f) (w 0x179c05c450781e6 0x1e362c287968173 0xafc3d3c59b0b59 0xafc44a86f69003)) (q (w 0xd2405c819b1036 0xce44378892901f 0x1bdc40788af0dea 0xb6205cc0b90692) (w 0x200405c42138426 0xb5c0fb82da8173 0x17c0b488b685af 0x3cc15342db8172))))))) (q (q (q (q (q (q (w 0x207615c85ae901f 0x16cc3e148378172 0x14fa44ac48310ab 0x169a44cc5a70b2e) (w 0x2262455c5df0b02 0xb6c0f981fd0452 0x2e628480b9106e 0x165c0de81f30a7d)) (q (w 0x169c15c82c110ca 0xb6e0b487810b5e 0x16bc15c82c10379 0x5a416d88ab045a) (w 0x52c26442db80be 0x142416d44c988a6 0x14fe24d84c485b7 0xb6c05c85ed0ecd))) (q (q (w 0x219618d8414906f 0x20da44cc3b50989 0x203a16dc2db0bce 0x11b42e448378572) (w 0x22c623687949157 0x101a45bc0910145 0xf7c1ad48c388da 0x232626a850e918f)) (q (w 0x10ca465c5570405 0x10da466c3f90922 0x1782467c10107f6 0x16cc45548d18942) (w 0x17402f82a891a7 0x235e2bc850091ab 0x70246cc4d50a19 0x14c08d48db845a)))) (q (q (q (w 0xa9c46a88da91bb 0x236e07d84370552 0x35c08e80310515 0x23861ea84cc91bf) (w 0x2012471c3cf0995 0x236e46d880581f6 0x45a472c3390a25 0x1052017c11b005e)) (q (w 0x165c2d648e788a6 0x23ae2f685ae91d3 0xa2c14482c70425 0x235e46b842a8427) (w 0x6f2476c3390a01 0x23be11682a300b6 0x230a3f2c22b0fc9 0x15428748f1817e))) (q (q (w 0x23ce06d841880ab 0x23d62c185910515 0x23de2d083f311e5 0x10e2301c6030015) (w 0x6ec15448f98932 0x23f601a80a491f7 0xb62179c2f30fd9 0x11b42e547ed83f6)) (q (w 0x167c0c8828a91ff 0xa3c11682a89203 0x134427f490384ce 0x221e443828a920b) (w 0x1402483c4990869 0x240c426490989a2 0x242e1ef8360909b 0x13aa402c2911009))))) (q (q (q (q (w 0x230a486c539064e 0x135428548c38196 0x24462d985d4921f 0x219a489c34d1215) (w 0x154e2f185e10aa6 0x16c414b82dd0bc1 0x20ec31f49158aee 0x1eca31fc32306da)) (q (w 0x154a41dc26701e6 0x1eb62a5842f0f5a 0x245e01a82150329 0x23ba11bc3c1046d) (w 0x59c48b43c182d2 0x6fe0b481be91df 0x15622e0c52f0b81 0xc541aa45598a56))) (q (q (w 0x135e18c84d686ab 0xcda1ffc31707fd 0x5a40de43378626 0x70e0b481c2837b) (w 0x6520e0c1690381 0x59c0c9419582ce 0x65e0b381968327 0x20ea0ccc1670331)) (q (w 0x59c3f2483b8562 0x14de29085368fcb 0x6b20d5c1610355 0x58c13241ad82c2) (w 0xfc618783f084cb 0xd02191c30b0645 0xc341a14341861a 0x152629185488687)))) (q (q (q (w 0x151a190c30b0641 0x149426945478a46 0x5fe0af817e89a7 0x1efa0c0c15f0301) (w 0x1bc3fe47bf820a 0x201e36988068ffb 0x228a412c59d1049 0x168447948a38b3a)) (q (w 0x21860fc886091e7 0xeb23f4c3150fd1 0xa4446d43ad8912 0x17fe2ff800a91b7) (w 0x2a2fac5f50015 0x18ac0f8400b8bfa 0x18ae31681f08bfb 0x9920f8c63103e1))) (q (q (w 0x19341b642658c6e 0x18c6327836c8c5b 0xdb231bc65306d9 0x195c1b6464d8caa) (w 0xfc632e83f086db 0x134a327c66509a5 0x199c26946538cc6 0x17f633d85fc89a7)) (q (w 0x1882316c67b0c59 0x19f42fa46218cfa 0x18ae33e862a8beb 0x194a318c67d0c61) (w 0x19e431146538cfa 0x191e33c86468c47 0x2a327c6790c9d 0x19d40f8400b8cea)))))) (q (q (q (q (q (w 0x18de33a863683e3 0x1902308c6610c21 0x198432446418cc2 0x1956330865a8c93) (w 0x19322ffc6610bfd 0x18ec314464d8cc2 0x182631d86088c53 0x7a31dc735003d)) (q (w 0xc5c00f437586ea 0xc4e189801e862f 0x7a32bc6ab003d 0xc5400f43098612) (w 0xc6618c801e862b 0x7a1b8c371003d 0x1b6c00f437b86f6 0x1976395801e8cb7))) (q (q (w 0x7a330c71f003d 0x1c8c00f46638e7a 0x199e384801e8ccb 0x7a33ac72f003d) (w 0x1bcc00f46798e4e 0x7e345801e8cf7 0xdfa00ec01d06fd 0x4c1bf467d8d5e)) (q (w 0x6600c837e8027 0x18ea1bfc6cb0cf9 0x5b426b463b8d96 0x195e0ae865689af) (w 0xc62184c6ad0611 0x594269431982da 0x194e0b2865289a7 0x196a327c1650c9d)))) (q (q (q (w 0x1afc32e465b8d3e 0x198635986608cbb 0x1992331c6d30cc5 0x1a9c33346658d6e) (w 0x19d636186748ccf 0x19ea33cc6bb0cf1 0x1a0400f467b8d46 0x19f643b82aa803f)) (q (w 0x163c2e5853109e5 0x167420a841908a6 0x5dc3ee82788d03 0x1a9e03689128d17) (w 0x1aae12f825d1069 0x1abe13f827b02ea 0xf7c36dc32b06c5 0x221c01881948de7))) (q (q (w 0x7439c47098516 0x1c7e3be80130032 0x1c8e1ef832f06c5 0x1c9e07b80ed0625) (w 0x1cae29c83d90acd 0x1cbe249849d0031 0x1ff40f2820d0331 0xbcc1534735836e)) (q (w 0x1f7606584088e7b 0x1ff606980d90cb5 0x3dc393831506bd 0x6cc18b487781da) (w 0xf3c26147f98ff2 0xfdc1894917893a 0x4ba48cc4150f46 0xbb43f240818102))))) (q (q (q (q (w 0x13d40f381e5054a 0x19ea176c1b50a96 0x143248dc0f701da 0xfac419491d836a) (w 0x69441a483387da 0x68c27f419f833e 0x24860d18904923f 0x248e0b0815f0395)) (q (w 0xa5a492c3490a25 0x1154202492784c6 0x24ae25585e49253 0x1344496c1a30a01) (w 0x24c60d08298925f 0x1e0400980190cc5 0x24d622984069267 0x1ef220dc0bf0835))) (q (q (w 0x149c2e34937820a 0x2fc20b49398a42 0x24f629385c49277 0x10e249fc1050fcd) (w 0x16dc2e449418952 0x1e762d0879c9287 0x41607f81050e71 0x251610f82210ba9)) (q (w 0x251e187830b0809 0x19661e4862d0cb1 0xa419086030c85 0x15ec28043218616) (w 0x87c10e829a8c87 0x24f6290893c9293 0x252e299831d1095 0x139a4a6c04b0a01)))) (q (q (q (w 0xebc27e44e789a2 0x1244a6494f8752 0x25462a5856e929b 0x174a272c4d109c9) (w 0x175a4a9c5270a46 0x178a4aac2e10b72 0xf8c2b549578a96 0x256e1a4850a92b3)) (q (w 0x13444a6495d8a96 0x258629a85c692bf 0x15fa4b1c2e10601 0x171a26fc5c309be) (w 0x12ac38d487f90fe 0x259e01e831292cb 0x25a629a883d12c1 0x19724b5c0270399))) (q (q (w 0x25b6009801d0032 0x17924b7c2090b95 0xfcc3db49718a96 0x25d62a5851092e7) (w 0x259a4bbc1bb0559 0x41c156496782ce 0xe0c1c3884a92f3 0x16e62dc85d49097)) (q (w 0x25ee20c839708ed 0xc524bec19b0559 0xe1c3c4497f803a 0x19dc2a349818706) (w 0x26162a5850c9307 0x261e11d82410c65 0x26262a781b90a19 0x7400980190cc9)))))))) (q (q (q (q (q (q (q (w 0x16d42e4498b8eae 0x263e29985ca931b 0x142a174c63905d1 0xd242a5843b0b1e) (w 0x26462c485e48c73 0x25d431c850b0782 0x10da1e0c3490a96 0x1f4a4c9c34b0212)) (q (w 0x1344274499592aa 0x24841d58500932f 0x26660d184d10a2e 0x4ce0528133013d) (w 0x266e07083390871 0x1c7a4cec34906c1 0x14324cfc3cd07ae 0x179c2a585dd0b12))) (q (q (w 0x268e2c4850a9343 0x152c05c89a58bba 0x24a24d0c5e71342 0x74499492987d6) (w 0x15042ec49338f02 0x26a6255873a934f 0x26ae13381070f65 0xa1a4d6c4670971)) (q (w 0x143a4d7c16b02ce 0x25fa4d8c43b0b1e 0x1e724bfc3450696 0xca41b149b387e6) (w 0x26de1a48438936b 0x26e63f1833706bd 0x1ce1f1807306c1 0x143c28582310379)))) (q (q (q (w 0x1a41f183609377 0x135e29684d6937b 0x26fe1b0803306b1 0x72a4e0c0d50831) (w 0x1441ad49c38346 0xd2c0848438938b 0x27261fd8316938f 0x26a4e5c5b30ba5)) (q (w 0x1544431409b841a 0x273e2f385a6939b 0x10124e8c3a505a5 0x21cc2a444e189c2) (w 0x251c38e4873834e 0x253e4a784bc93a7 0x14dc19186410cdd 0x14cc18e87888cdf))) (q (q (w 0xb8c0d382948f13 0x275e0d4829893ab 0x253c1d383a309f9 0x28c01680a0929f) (w 0xcf40d4850093b3 0x276e29885ca867b 0x142a4eec4a30865 0x150427f49df8a96)) (q (w 0x17242d885730bca 0x142c16d850c93c3 0xdcc23a42db8b9a 0xb4046447588f6) (w 0x222a016c0a10146 0x8cc04a40a182a2 0xddc24a81430282 0x11ee2f485aa8467))))) (q (q (q (q (w 0x196a1dec3bd06a9 0x35c08e49e380da 0x11f421349e580ee 0x1ee607a87b893cf) (w 0x46202ac05300a9 0x10d24f4c2a900a6 0x179c2d749eb81f6 0x27be036831693db)) (q (w 0x19c0aa80f10235 0x2794075865a80cf 0x45c028811c93e3 0x27d61e2835c93e7) (w 0x27de2f8863d0645 0xa220cac8870329 0x63c27649f98b42 0x2e428649fb8a76))) (q (q (w 0xfcc21b49fd8a16 0x280602d81c093ff 0x104a1d6c3ad0765 0x4244ff43b38656) (w 0x115c23f84b89407 0x25be4b78306940b 0xa52503c3df0995 0x15fa504c16102c6)) (q (w 0xec20b4a0b8b66 0xa62506c5990826 0x11844a34a0f8346 0x284e204871c9423) (w 0xc2250ac5ed0985 0x283420b8a178162 0x2866222844d0b32 0x166450dca110e39)))) (q (q (q (w 0x131a50fc5a7143b 0x287c3928a2182ae 0x1c9250fc4450896 0x1c7450f85ed1422) (w 0x54425c4a199432 0x288e24180a0943f 0x285a512c46d128d 0x13f250bc41701b2)) (q (w 0x15042a5872d0a2a 0x15fc2d9873b0bba 0x1ca4188830f061a 0x28a61958728944f) (w 0x1312515c80b0de1 0xf842624a2d82b2 0x11142268a16945f 0x167445d871c942f))) (q (q (w 0x96c225844f144e 0x16cc39d85eb0e0e 0xc44187825b0afe 0x112e50c87370e0e) (w 0x1684227ca250e39 0x113a225c44b0de2 0x212225c44b142e 0xc1c17180858132)) (q (w 0x4b44a1896f0602 0x1c940a88467097e 0x1c39886a90896 0x26608f870706ce) (w 0x4b44b78085060d 0x1aa42338151097e 0x1e1b380070e62 0x152428289710e59)))))) (q (q (q (q (q (w 0x1cec188836b061a 0x1a042c6350cee 0x1e16f82e3023e 0x47e187830d088d) (w 0x1cc435482450109 0xd9e1a3850a810b 0x146c274444b8aaa 0x285e2a585dc8aab)) (q (w 0x1c50cc1510601 0xfcc3cb40078e0e 0x289e12d857e944b 0x1c92518c311061e) (w 0x125c44c4a33800e 0x13141ea80129133 0x28d607a849b0f36 0x28de24b83cb0989))) (q (q (w 0x28d63998a350611 0x28d400e83d50a7d 0x14fe0ab8733146e 0x28d6187830d0855) (w 0x2fc06c87f10e39 0x3841858077022a 0x14fc3908157146a 0xb0a51bc0991466)) (q (w 0x28e608a811700fe 0xc24058844f1232 0x1ab451a80e1146e 0x55c29f87210b46) (w 0x178a29fc0991466 0xc2251bc551093a 0xf3c51dc01d0026 0x28fe3998393147b)))) (q (q (q (w 0x205a520c5eb0ff5 0x290439d8a4388a6 0x264519853f147e 0x28fe19584188a7f) (w 0xc4418581770aa9 0xd2426a89ba8aab 0x291e10b8192948b 0x462340c32b0d01)) (q (w 0xf6451e4a4980fe 0x292e484872c947b 0x178a526c4a10bc5 0x13122a8c551095a) (w 0x16c42bf4a4f87be 0x294e17282fe94a3 0x204252ac345086d 0xb941804a5782aa))) (q (q (w 0x105c1cb841894b3 0x25ee4bd841694b7 0x13f252ec2470609 0x1ccc51e4a5f8a82) (w 0x1bc2530c7fb147b 0x298e2d982bf1462 0x2982532c5b31461 0x299e39d8a618bd2)) (q (w 0x169a534c8550e75 0x298c5334a6b8b2e 0x1cdc5308a3294c7 0xb62530c0990a7e) (w 0x166c2d54a678592 0x29943788a6d8bda 0x28cc5318a610e76 0x1c1c04c853f0e6e))))) (q (q (q (q (w 0x14fe17285d48133 0x10d2519c4730829 0x10e2530c43300ba 0x21544d4435186a2) (w 0xfe400c49a988fa 0x1f8c21b8439076e 0x143c029805b06c2 0x298e02d8436876f)) (q (w 0x96c537c2e5052d 0x29ce15f88ea94e3 0x225439d8a1d139d 0x29d619584ea943b) (w 0x28aa53bc0bf04f5 0x167451f4a2b81b6 0xcdc1e68362947f 0x29ee036811494f3))) (q (q (w 0x29f607c849b0f79 0x2fc3f88a2b0e39 0x28ae53e87210616 0x1b451580f10229) (w 0x264003872502ae 0xc9c1ad40078e0e 0x17ac534409987aa 0x133626284cd08fa)) (q (w 0x1332515c0191479 0x1336383815707be 0x34413583fb0179 0x1fcc00c4a3d81de) (w 0x1fc1b147f38f36 0x28ee00c8a3a94d3 0x28aa53ec14d060d 0x274a515c3cf0e66)))) (q (q (q (w 0x28aa4e9c45308e2 0x205c39d43938726 0x1c82515c4530bd6 0xc3c18684271352) (w 0xe4c51584cb08fa 0x55c266870713a6 0x13363998a3a8727 0x1c8a1a8c0f906a1)) (q (w 0x2643f949a980ee 0x26603680f90696 0x13123f9c3f7147d 0xc3c50549d3893e) (w 0xd242884a0b8622 0x28ee532873a9457 0x1eda53fc0d30611 0xedc4dd4a8187f6))) (q (q (w 0x36453f43b78692 0xede26a83b694ff 0x28ee38389cf1475 0x161453287970e75) (w 0x1c1c40086f11476 0x1c2603f87089477 0x1c841c98a1d0e49 0x202a50ec7071476)) (q (w 0x5bc2774a3b817e 0x2a0e23e8a1e94cb 0x2862542c151060d 0x1b41ba4a8785ba) (w 0x3e407783089513 0x2f41a583089517 0x2a360038a8b086e 0x242427e817b10e5))))))) (q (q (q (q (q (q (w 0x282c2bf84e90b6e 0xc3c1b5830d0a2a 0xc4418587310d52 0x1c1c12d8a1d0e6e) (w 0x11f454385e486d7 0x152c2d883930e4a 0x16cc39d836b0e5a 0x1c821b5c7071462)) (q (w 0xdac398c427144a 0x16cc39d830f061a 0x1cc21b5c7071462 0x204a398c30f061a) (w 0xfcc21a8a8b01b2 0x2a1c39248138b3a 0xa4c28248738726 0x15042a5872d1432))) (q (q (w 0x1c94188830d0bca 0x21cc23e87070726 0x11f44098721146a 0x16cc39d85b10e62) (w 0xdac39487071462 0x1cc607a811486d7 0x1cc4019806d0611 0x1c840a58a3d11ee)) (q (w 0xc3c18684270972 0x36c1c98725000e 0x2a2c3de83088e63 0x1c1f98a3d0f3a) (w 0x2123dec73108fa 0xc1c2d882e30526 0x250c2e48a870602 0x28d40a581550d12)))) (q (q (q (w 0xc341c98725107e 0x1812042c707061e 0x13c03b830907ee 0x3840428141022a) (w 0x1c3de8721146a 0x1bc4398847d01b6 0xc22027c45306d6 0x1c721b5c06b00ea)) (q (w 0xc3c229804f080a 0x6f4286404f8616 0x1cc623084048e0f 0x2a323dec34d0a15) (w 0x105420b832d0b0e 0xc22027c3f3009e 0x3640698a8b0fce 0x284438e83f3009e))) (q (q (w 0x212027c3930e4a 0x11f4439814308ce 0x1c8451a842701c2 0x1c187830d009e) (w 0xd7a003c3930e4a 0x25fc26688cf1512 0x13e00387330d5a 0x13c042c3f910d1)) (q (w 0x23a2027c00701f6 0x208c02743938572 0xab40cd81ce809f 0x91c0a9830505ba) (w 0x1f9c3dc87248fcf 0xfec3db872d0a32 0x1b64344830904de 0x18c03f807d00da))))) (q (q (q (q (w 0xe4c39b80fb009e 0xfe421a404f800e 0x2141eb84cc8fcf 0x1dc1b1835f076a) (w 0x13e027800701f6 0xc22266c0db1425 0x9bc02984f10062 0xa9c15585870b22)) (q (w 0x9bc1544813800e 0x13c452384ea90d3 0x1f72439c5850b1e 0xd8a3eec30b061e) (w 0x21b42774a0b87be 0x9ec13f857702de 0x104c05f8a1388a6 0x1f7438e859d0832))) (q (q (w 0x287600382b10de2 0x28c620a84530b95 0x21cc27580d90a62 0x1c742ce8a1d0b1e) (w 0xac415a86f10fba 0x2fc13e47dd800e 0x161c2c8811909e2 0xbd43d9881304b2)) (q (w 0x10ac41f80e10e76 0x1f74003830f061a 0x1cea13ec04f0e42 0x109c00384831076) (w 0xc3c186827d0de2 0x9f6392804f0e42 0x1c843ee811f0f3d 0x104a027c27d009e)))) (q (q (q (w 0x34c1b588731426 0x2fc204871d0b3a 0x9d40ab8117005e 0x1f74187827d0616) (w 0x2fc266411f809e 0x1a221b5c30b061e 0x56c18386d9048e 0xa2c08b818b0296)) (q (w 0x1bc4133859f06d6 0x9f43ee8007023e 0x3b403b8308823f 0x1c027811f00a2) (w 0x47e06987f2809f 0x3dc13ec06d0235 0xdae07b89e88613 0xbfa266c2f50559))) (q (q (w 0x8942a4468985ba 0x1fce437873a8fbb 0xa92409c19b0a01 0x6d4525487385ea) (w 0x152c28349e98336 0x1c23e84830e76 0xc3c186872d084e 0x3840cd87b08a0f)) (q (w 0x20fc21589090e76 0x1454003830f061a 0x179c3f945078a0e 0xc34457871d0b5e) (w 0x13c39485070e6e 0x1fce2aa86d88a0f 0xae415a86f10e6e 0x1c2838a138562)))))) (q (q (q (q (q (w 0x1a283c04f0e52 0x1fc46d4a139426 0x29fc20c81190b0e 0x1c07d89930f6e) (w 0xfcc02787291426 0x1fca283c5070e42 0x6d436c47f380fe 0x1c28a851b0e5a)) (q (w 0x141e2838a1a943b 0x23aa50dc07f0f3d 0x1c940038a3d8572 0xf7c5344a478a0e) (w 0x1ca428d86d91497 0x1cdc2838725009e 0x1fcc39b4a7f948e 0x282c0278729148e))) (q (q (w 0xaa2283c5070e4a 0x168414547f3836a 0x5bc2278a4781b6 0x1ca4188830b09d2) (w 0x1bc41588267009e 0x13e53f80070a0e 0x462283c157022d 0x22ba019c0330076)) (q (w 0x22bc39b47298572 0x27a22aaca130aaa 0xbfa4f4c007061a 0x78453fc2dd0472) (w 0x13a40b789e90556 0x27a600383110616 0x1fa43da85910551 0x287428a872d065a)))) (q (q (q (w 0x1b64457873713d2 0x13c00386ad0aaa 0x168442645559426 0x1ab42aa86f101b6) (w 0x28a450980070e66 0xcb43934555809e 0x13c00386ad0aaa 0x99c2cf828a809f)) (q (w 0x62c068828a8aab 0x1fc08d472d8b3e 0x1c2638481188fd3 0x64a027c04f089d) (w 0x32c3f8444f842a 0x284e157828893d3 0x2876157818b0aa9 0xd644df8399066d))) (q (q (w 0xdbc1e789cc9453 0x1e4c14c49cd8bd6 0x4c00e86608f27 0x1982544c7490032) (w 0x2722545c0d101ae 0x272621c843506a6 0xa6416f80a71069 0xcda41ac29513aa)) (q (w 0x64a19bc03b0822 0x11844424411807a 0xfdc06a8604951b 0xf2c1ea8018951f) (w 0x2a4e16382029523 0x2772355c6ab04f5 0x1f408949dd87f2 0x97c01585f6952b))))) (q (q (q (q (w 0x100c13d827f04b6 0x2a5e07d84388bef 0x188c072893102fd 0x24c6319862f0bfe) (w 0x2a6613c820b0b95 0x39414c804d0855 0x2a7624187869537 0x29b254fc2dd0f09)) (q (w 0xacc3d34a6d8566 0x2a8607d84368f4f 0xaa2551c499152d 0x83c5494aa5820e) (w 0x62403a828503d2 0x7a2549c6c702ba 0xb641078aa780fe 0x3cc1478285058e))) (q (q (w 0x161405e4aa9855e 0x60c10182cd109a 0x57454986571552 0x6cc14789030d8e) (w 0xabc13380f30552 0x34406b86569527 0xaa40d98a931553 0x2a4e157826701e6)) (q (w 0x2aae0d782f10555 0x15aa556c0f31205 0x6e446c4aaf87be 0x2ab61588aac91b3) (w 0x11f4558c1070875 0x16cc2bf85d307ce 0x257428586d10a82 0x13540b281630692)))) (q (q (q (w 0x1464360851b0d7a 0x13ac229886c9567 0xfa4358832b0766 0x1b442d9857f07ce) (w 0x13540b281630a96 0x80c2df801c956b 0x6440c785390cae 0x1ac4195882509d6)) (q (w 0x58c2d8857f07d2 0x2ab40b286c702ba 0xd1c28681bb0b3e 0x146c35e84d50a16) (w 0x1e9c36685190d82 0x1b42556ca930d3a 0x109c2d9847d111e 0x2ab42ca83e70afe))) (q (q (w 0x58c55a850b0672 0x146436084d502ca 0x1af42cf8ab30d6a 0x1b34549869d0a36) (w 0x28a447c2670f4e 0x1962556c3e502b6 0x103425f83eb0706 0x1ae42318151080e)) (q (w 0xeac123867f155a 0x1ac4360850109fe 0x2aa406d81bb00ae 0x1b143548165017e) (w 0x73403189230472 0x1a74447815f02c2 0xac413382a91526 0x44c0a5830080af))))))))) (q (q (q (q (q (q (q (q (w 0x18c14782dd00ae 0x223c0af8161039a 0x3cc1588a930d3a 0xfae26a895c80af) (w 0x19fe0b18161103d 0x146c3608a450d79 0xa2a354c69d0a32 0x3843cf46c58b26)) (q (w 0x55c5548116911f 0x223e070888f00d6 0x4c00c801d0cad 0x291615f85ae8caf) (w 0x192549c3f3147d 0x152412386770c12 0x140419d81cd1246 0x140b0851909fe))) (q (q (w 0x7ac0b2815f0012 0x17942c5843a800b 0x129425486568013 0x120c2e941eb8d8e) (w 0x29442f244a98b66 0x5940b1847d0846 0x152c28286c08847 0x26b421284230a82)) (q (w 0x58c0b0829902ca 0x282416e867f0da2 0x108e0a880570d4a 0x58415d888f0531) (w 0x1ae402b86a502c6 0x255c36045058846 0xb7400284a10bd6 0x1a7433f8a090da2)))) (q (q (q (w 0x1a9440086cd0a0a 0x1621186b900ae 0x11f424c88550da1 0x1435a80570d4a) (w 0x10e43f181ea8847 0x92c0e180f90696 0x62c03f81e503d2 0x145434e86bd0576)) (q (w 0x200436680570a32 0x7ae36080050d6a 0x150419c84ab0011 0x140436880e105ba) (w 0x19fc14c8a0909fe 0x58c0b086c103d6 0x1ad402b86a502ca 0x16c42e44009800a))) (q (q (w 0x12ac358846112e2 0x282436882dd144a 0x15c35286b90cfe 0x59600286b50012) (w 0x1a7435480630399 0xbc06b82bb022a 0x3d421c89c906a6 0x57c0ae816102ae)) (q (w 0x2402b88010d9a 0x59421180050d6a 0x262c1850c800b 0xb6a02bc339088d) (w 0xadc2d6415d8a96 0x57c0b1827882c3 0x44a002c0050d42 0x2fc432415f80fe))))) (q (q (q (q (w 0x59603f811482c7 0xb6a0f5c3c50979 0x179c2a585a90b06 0x16142c388da85b7) (w 0x111e0778a808847 0x15a42b883b90ab1 0x56c1f284ca8a0b 0x134e18884d28ae3)) (q (w 0x194a2d4c3110c9d 0xe5c19b43118622 0xe5e2cc87d8866f 0x245a327c0db1515) (w 0x145448446538bd6 0x19fe28a89048caf 0x1cb21d9c59d0765 0xafc457469d8576))) (q (q (w 0x1a9623487888d43 0x1cd2354c3791399 0x36c48c46b1801a 0x20606480808d6b) (w 0x25a235cc5171241 0x9ac34e46bd840e 0x1be03786b08d3b 0x212a358c4691295)) (q (w 0x11a44c046c1870a 0xd7c01d89b88d8f 0x146428d87688d9b 0x1cb60bb87ca8da3) (w 0x1cd622a845f06d9 0x14543c4c4d11091 0x212600289f68fb3 0x13fa26bc4d70b29)))) (q (q (q (w 0x88410f8845908a 0x21963b6896c9097 0x792447c4990ae1 0x198a484c06b0366) (w 0x1bb248bc0f901de 0x3406f49198a36 0x197c2464921802a 0x4a40a446318c62)) (q (w 0x38c13182989247 0x11a443a84049297 0x57e15d815e90eb 0x6024abc2070301) (w 0x65452349698c3e 0x19e20cac0db0b42 0x3ac33c496d81da 0x14ac465498181e2))) (q (q (w 0x161c15a87f29197 0x27de1338a12939b 0xa5c14a804901d1 0x23361a488cc9413) (w 0xd0a3c8c7910ba9 0x24d42624a138c96 0x121c24487d2926b 0xe1425c4a51800a)) (q (w 0x143574385897a 0x67e002819e8d5f 0x2a2f8c0050be1 0x142fa400b800a) (w 0x20ce00288328beb 0x17e2301c0050c05 0x142ff45f9800a 0x18ce00286328bff)))))) (q (q (q (q (q (w 0x18ba31ac0050c69 0x142fe462f800a 0x18ae002862a8bfb 0x26520f8c00503e1) (w 0x143e94995800a 0x261e00289868fa7 0x20d2190c0050641 0x142fb4835800a)) (q (w 0x1aae00286aa8bef 0x79a002c0051261 0x6b2498c06b0366 0x1c4a540c5ff0c4e) (w 0x18ca545c7110a2a 0x17e43394aa98bfe 0x196412287d28ce7 0x5821c2c4bd070a))) (q (q (w 0x8342b549cd939a 0x17c43034ab3842e 0x5fc2ff86248c0f 0x4c00c8678956b) (w 0xdb255bc763003a 0xb7c4c34ab98c06 0x26b255dc301060e 0x15ec27f4abd82a2)) (q (w 0x40421a4abf8532 0x14cc3e94ac187f6 0x17242e585b70b6a 0x79c01881e09587) (w 0x21ee0b4887a958b 0x20c2481c2b11205 0x9c55a4ac781f6 0x184a55ac27904f6)))) (q (q (q (w 0x7c417446138bea 0xba6157887883e3 0x21e60db83530a1d 0x2b26240847f0ca1) (w 0x215a2a3c2210a8d 0xadc15582a7035e 0x2b2e06588a690af 0xac44804acd88da)) (q (w 0xbcc2f2490181ae 0xcb406c8414959f 0x14a42ce8a7495a3 0x14ac3de4a758a5a) (w 0x191c1a147bd8a5a 0x2bc08e46478ca2 0x68c4234ad38236 0x2b5e152871695ab))) (q (q (w 0x73a56cc0d30c75 0xce44fa4adb8346 0xa9450082a693eb 0x2b7606c811c9403) (w 0x2232509c6031425 0x13aa446c2ad0672 0x14a40fc84ed0822 0x38c21444118a5a)) (q (w 0x34406b863a95bf 0x17402c892295c3 0x3ac08b4923802a 0x2b8e4f2831501a2) (w 0x159a46ec05b11b9 0x27f43b185ed07ca 0x2b9629685290a56 0x109c52b857d14ed))))) (q (q (q (q (w 0x131423e849b0eae 0x1c040ad85c908a6 0x7f40fc825707ca 0x1d22573c3390b66) (w 0xf9c1f485950b42 0x126c3ab842715d3 0x52c22984c508fa 0x14b429783070b92)) (q (w 0x2ba2575c5b30472 0x2baa574c52d0a5e 0x159c2f587810672 0x95c295852907ca) (w 0x1d5a575c1fd03f2 0x2bac5734aed8692 0x17ac3c0829d0542 0x95c29483e50ace))) (q (q (w 0x7f43de81bd03f2 0xa76295852d0a1a 0x24ea571c6cb15c5 0xa9c13d87490b0e) (w 0x3842be83e707d2 0x131423e842d084e 0xbfc2e482dd08a6 0x1d5c0ac8ae30e02)) (q (w 0x1ef40de829d0692 0x16cc11c852d0a1a 0xf942b385eb0f02 0x7e412b852b0a52) (w 0x142a14ec33903fa 0xa7449dc52b0a5a 0x14ac2978890853b 0x1c041338ae89123)))) (q (q (q (w 0xbe41be892295c7 0x210a491c1fd0402 0xc52421c2390296 0x10b2058c03b0162) (w 0x2c452b4ae78906 0xd8c57380e10286 0x248c1f1884300fa 0xde4365841f095e)) (q (w 0x95c14e876306fa 0x1e0449d833903f2 0x7f410082f90e2e 0x1d5c1a987069087) (w 0x14b40fe852b1086 0xd2449d47079276 0x2c414f81429087 0x5541b18a570236))) (q (q (w 0xf8c365807d01e6 0x12bc0fe81f904ae 0x1c1c28687bd1086 0x14b41be83790a56) (w 0x2b8a058c93b053a 0x1db428d81cb02ee 0x109c1f4874914ea 0xce4572877d1122)) (q (w 0x14ac296850d0336 0x14343de81bd15da 0x14b4295893b0162 0x7e412b86e90472) (w 0xac40ca40b183fa 0x1f04276419584ce 0x14a410081fd0eda 0x14ac48e42018a5a))))))) (q (q (q (q (q (q (w 0x544182429d8a5a 0x14bc34485e486fb 0x1e02383c2390a56 0x1c1e11c870714a6) (w 0xb7417285e50f01 0x1c5a3e0c52b0a5e 0x1c1e0588707053a 0x464421c0d915b1)) (q (w 0x1e4c3d280e10e92 0x7643ab833908fa 0xd241a6819b03ae 0x24ec14e87170e0e) (w 0x14b4295850d0162 0xa76079879e8163 0x95434b470780fe 0x534182479382a6))) (q (q (w 0x247607982aa8f4b 0x12cc5614923856a 0x15fc19d8441091a 0x17e41f7842b0852) (w 0x134439982990352 0x147c315865f0c5e 0x39414988349277 0xb7c0bd817d1276)) (q (w 0xbfc183827904f6 0x275411c87330a3e 0x147e058877504b6 0x9e412c825b15ad) (w 0x1d220eec16f03ba 0x774276859d159a 0x14b429482ff05ba 0x24ac3c041dd8472)))) (q (q (q (w 0x248c38b892b85ca 0xbfc16e852b0a5e 0x248c38b493b8472 0x2b0e16e82e51247) (w 0x2b0c3c084a10bc9 0xbfc295852f05ba 0x1e4c1824ad78472 0x1e4e56b87630472)) (q (w 0xb74561851f1245 0x1db449d87570f26 0x8e454241dd83ba 0x179425087630a3f) (w 0x8e4344852b0a5e 0xabc13382a48d13 0x1e0453f8a530e2e 0x77438082390d12))) (q (q (w 0x1db42cf820083bb 0x1a26212829a8403 0x14ac29782dd1255 0x145453a876c8a5f) (w 0x248e2f687628f27 0x24ae2c380f30551 0x214a143c2d9050d 0xd8249dc5170346)) (q (w 0xafc2d64a7580fa 0x24ec400870094ff 0x2c43ba82390eda 0x29fc208493b8dd2) (w 0x67a49dc93b0b2e 0x1c5a53fc25d04be 0x16b2561c93b0572 0x24ec38b8ac31256))))) (q (q (q (q (w 0xf8c2b3492b83ba 0x1c040ba82789277 0xaac158894d0c26 0x1c5c2be857907de) (w 0x10b442a842705ba 0x1dd428c87330f0a 0x290c2624ac38162 0xf94561847d15af)) (q (w 0x7e412b86e902aa 0x190c40f4ac383fa 0x180c32546438346 0x98c21283ab0682) (w 0xa6c2ea8043004a 0x2b6c40f86430396 0x16cc0d182e510aa 0x26f41894ad98a32))) (q (q (w 0x1ce1ac8073119e 0x295a467c49b1581 0x7e412b803b020e 0x1df456c871703fa) (w 0x8e405887750dd2 0x21441a5863b0e66 0x1cc1a588cf0c76 0xf9456c87170d96)) (q (w 0x1d8c0fe81f904ae 0x774374892b0efa 0x1ccc11c80b10eea 0x1b2e03e835c80e7) (w 0x2c41bc835514e9 0x233e0ca870090a3 0x23c03083391585 0x1d5c428810300d2)))) (q (q (q (w 0xf9456c871700e6 0x95c11c87330ec6 0x77437481fd03f2 0x24ac3be80b10eea) (w 0x1ce1f186ca80d3 0x29d2034c51f00d1 0x5dc3b646cb8672 0xb7407082ac90a3)) (q (w 0x1c0420888509257 0xaac15682b10b0e 0x17ac2b344118dd2 0x14a429583e510a3) (w 0x8e4297837c9587 0x181e303806486fb 0x181c19f80e511ad 0x1ccc1be87571296))) (q (q (w 0x940588775012e 0xdf60798410812f 0x73c04b871705ea 0x1ba428c82390396) (w 0x2b0c3b180b10eea 0x77412b80690f02 0x1c0204bc1fd03f2 0xab4158825904f2)) (q (w 0xbd4079837d0556 0x1dd404b81a30e2e 0x1a43c086e90162 0x179c49d409783ba) (w 0x1a43c080970efa 0x14ac0fc81dd04ae 0x18ba034c52903fa 0x11642e240978c46)))))) (q (q (q (q (q (w 0xbd446841dd8b6a 0x104607a843886fb 0x2222311c0c50c25 0x68c17286430d12) (w 0x14c0ec81c08d13 0x6fc02f8a0283b3 0x17c53147338382 0x14a40e984ec91a3)) (q (w 0x16740e9c0690a5a 0x1db43ec88ce91af 0x7641ad831b0656 0x7e412b83e3037e) (w 0x7f40e0805f001a 0x2c43ba86e900d2 0x195c19c890a8fb3 0x1a40fe81d90336))) (q (q (w 0x1db4467c0b10eea 0xc1a46bc7d911ae 0x1d8c11c869702a6 0x1f663ec825511ae) (w 0x80420480cb0e01 0x17c28081c10af2 0x282c1b0831b0672 0x7640cd83df119e)) (q (w 0x2c43ba81fd00d2 0xbfa100c7d90e92 0xd5431d81010f76 0x1c8c2c3805f0386) (w 0x1db40eb81d31216 0x80428c85150dd2 0x1a40ec823906f2 0x1d8c058877503fa)))) (q (q (q (w 0x8e418341d38a3e 0x8040a588dc8403 0x2c40fe82910386 0x10d2100c06903ae) (w 0x46c2c285a5026e 0x2c40ec80fb02c2 0x1c5c03481d703fa 0x147e0e9877d0402)) (q (w 0x7f40ec86cd0231 0x147c1aa81d7115e 0xe4c1bc80b10366 0x1df4100871700d2) (w 0x80438b80f303a6 0x75c0e9877d0b5e 0x19c12b41d780d2 0x6fc0fc82b90382))) (q (q (w 0x2c403481fd03ae 0x171a034c1d30efa 0x1a42b440b18b66 0x179c0dfc5290a56) (w 0x75e230881683a7 0x1e042d685990e92 0x216c44041d383a6 0x1c5c37487010346)) (q (w 0x74c15c82c1057e 0x14b429589fd0eea 0x6fe0df8923037e 0x9e20e9c86b0ad5) (w 0x11dc20941d982ee 0x7f616e891c83f3 0x9e2100c31b11cd 0x98414a425784ba))))) (q (q (q (q (w 0x12142a185d286f3 0x147e2fe866a890b 0x15a60b9824103a1 0x18ee0bc831f09d1) (w 0x1db60d2833f0cad 0x17e23ddc2250c69 0x1e023ecc62f0342 0xc023c0c4831122)) (q (w 0xb84319488185ba 0x534180489185ce 0x235e1f48874919f 0x1aba46ec9250ee9) (w 0xc02357c27f02e2 0x14ac55748e78256 0x1d8e3b180690a52 0xf8c25e81530d2d))) (q (q (w 0x14ac2b58763078a 0x1e0425ec0690a52 0x54425f47818ec6 0x12f423e87c0923b) (w 0x1d8a3c0c7810e2e 0x25623c0c7811432 0x1f0603485290a56 0x17e2491c1510ec5)) (q (w 0x89c27f492581ca 0x9644be42278446 0x256603a81189277 0x9e24bec0d90231) (w 0x96c17f8847038e 0x282400586169407 0x66c0d188dc8c2f 0x20e246ec52d0a56)))) (q (q (q (w 0x1f0434b4a0982ee 0xb744918305048e 0x248e37482b1051e 0xd242bd85010ee9) (w 0x237421c82950672 0x12f423e87810eae 0x1c0449187170a5e 0x14be37487810eae)) (q (w 0x217a374c15314b9 0x14bc38bc8bb0afa 0x20c43a4452f8ec6 0x1e043ab852f10bf) (w 0xd6a297c4bd08fa 0x1034035831b0696 0x1e043ab80bf15c2 0xaec25f83c51492))) (q (q (w 0x1d8c23181510a5e 0x103438b8700881b 0x1e043ab885f0ec6 0x1d5c07a84bd08fa) (w 0x118c0e9440d8f02 0x1a4294852b02a2 0x210c20a41d38ec6 0x142c3de845306ae)) (q (w 0xf1434b8153097e 0x14a4295856b0f82 0x1e4c3ba80690a5a 0x1d8c20681d30e92) (w 0x10aa034c1bf0efa 0xeac4e541bf867e 0x1bb20e9c489084e 0x151c2dc43578bd6)))))))) (q (q (q (q (q (q (q (w 0x103631788910912 0x12fa25ec4591319 0x1340e645298d82 0x14b62db85c68a57) (w 0x1a2414d81a11425 0x10ac1d48a3505ca 0x255c0e6452f87d2 0x284c31281a315b6)) (q (w 0x255c0e745b98bfe 0xe244244697839a 0x1c063d987048d83 0xdb23a4c5ff04c9) (w 0x121c24485b311ae 0x1d8e0bd827e8eaf 0x72a3bac2b1051d 0x20ec3b3477d82e6))) (q (q (w 0xf7c1ac47818e1e 0x1ef62508a4e8f27 0xaa23e0c9a70a21 0x180407348438562) (w 0x1df63be862e8c03 0x18fc30d800301cd 0x11541c4804f0e6a 0x217e0dd850e8007)) (q (w 0x32422d846b1571 0x11ae011896a88b7 0x8e011802703a1 0xb942ec83ab08b5) (w 0x109c02580a7009e 0x116e4a9878707d2 0x29c0118601130d 0x255422d86130096)))) (q (q (q (w 0x22c4053804f12a6 0x1e1c1f484270096 0x1806133884288b7 0x29c02780c90c25) (w 0xfa4213804b0c27 0x14942bf48dd8f0e 0x1dfc55d49238a4e 0x255e06485ff0256)) (q (w 0x1ef60ab84530f79 0x255c3de87611575 0x29c06485ff0256 0x1e1c1f484270096) (w 0x22c422d88dd009e 0x8f611e862e88b7 0x188a3dec17104fd 0x13c311c04b019a))) (q (q (w 0x25ae2a5890e92af 0x8f2269c64d09a5 0x181c0e6423d8486 0x17e4317823d043a) (w 0x2374458423d809e 0x101c36084088487 0x3340ba87ca8d83 0xfa439686c091bb)) (q (w 0x38c02780cb11ba 0x53409646c181ca 0xda42dc81210c0e 0x11b4202884906ca) (w 0x38c2fc861d07d2 0x15fa090c04f01ca 0x482096c295058a 0x101416f8849071a))))) (q (q (q (q (w 0x38c1f4846d05fe 0xfa4213804f01ca 0xd9442441218f0e 0x181c22d85b9080a) (w 0x394071804f048e 0xfa421386c10242 0x1df2090c2430f0e 0xbfc14982e305be)) (q (w 0x394236893d0bf2 0x261c3c380e3009e 0x484236893d1286 0x394071804f0bfe) (w 0x22c406482430f0e 0x48450f84630243 0x90e023852a8243 0x10ac02480430399))) (q (q (w 0xd422741cd8486 0xb162a585de8487 0xd962e5838b0a6d 0x19b21b4c4d51309) (w 0xe362bf85370b52 0x140a227c3e91185 0x3dc33c445b8346 0xc8c32086248a07)) (q (w 0x10c02486970a57 0x18fc00083a90856 0x13c31f40018002 0x5bc0e645a98052) (w 0xac405487490aaa 0x13c0f789230ed6 0x3cc28341ef817e 0x16a41c1891c8b73)))) (q (q (q (w 0x189607189268c3b 0x68421580470d2d 0x188631085f501ca 0x15042bd882b0bc5) (w 0x19060d1845b0a02 0x14be17286250a5d 0x151c20685270ba9 0x17fc17f823b0482)) (q (w 0x19c429780e50bf2 0x13c1f480290c42 0x1a2417286250912 0x14be26a84ea881b) (w 0x19f2101c0690405 0x1a4426466d80d2 0x1a5e03488628cfb 0x1f92360c0690f59))) (q (q (w 0x1a4179474980d2 0x1cf6034873c85e7 0x4a176c06905d9 0x1a400c401380d2) (w 0x76034801c8033 0x25fa397c0690e5d 0x1a404c477d80d2 0xede03483b68133)) (q (w 0x215a3d6c0691521 0x1a456747e580d2 0x1a6034887a909b 0x602096c2610259) (w 0x3b428141818416 0x1bfc0f787148a07 0x1b4c1b486c283df 0x1be238ac1690d7e)))))) (q (q (q (q (q (w 0x4c33d47818f02 0x11fc240861c90af 0x1cc4230893d0242 0x4424461d87d2) (w 0x101425e85cb0716 0x30c064846d03de 0x13c227812107d2 0xbfc14981ca8003)) (q (w 0x10ac30f89870302 0x2a6c1d485f10bfe 0x172c32f8577091a 0x250c31084bd0b92) (w 0xfa406180c908da 0x1874027844f0242 0x11b449e41818002 0x10120c0c18103df))) (q (q (w 0x4206829388da 0x113c09083e90302 0x48617186328003 0x18ba000c0011161) (w 0x17e417f81cb0446 0x138c29a81cd047a 0x10142e580c30192 0xfa423689431162)) (q (w 0x60f78001009e 0x606009801d0ccd 0x324061833f0bf1 0x1ac420386510856) (w 0x96c54d423d87d2 0x242c02b8118881b 0x6442b405780fe 0x14ec276444f803a)))) (q (q (q (w 0x178230ec187091b 0x3cc17a87b30b1a 0x4c00e865a8b1b 0x197e17b82028c43) (w 0x1cc64a1896f0c65 0xc02431c5350b95 0x1cc63988307043e 0x66c0da89e10df9)) (q (w 0x21ee07982f50f62 0xe0c25a864d0e61 0x10144a3847f0902 0x9e21c1c91d07d2) (w 0xe2c2e544b58aee 0x249e2a58696923b 0x436b80570e1d 0x25fe1f48795017e))) (q (q (w 0x269e00085070dc1 0x1cc44d3814b02bd 0x38405380e50bfe 0xa405f83a90856) (w 0x57e3ca83e9080a 0x57c318c4bd0c61 0x57e003838312fe 0x24761f4891d0809)) (q (w 0x295c341415f82be 0x3942ff8731029a 0xea421580e1014e 0x101401480bf0002) (w 0xaec318879507d2 0x1c1c180010fc2 0x57e48e815f04ea 0x5bc27184ef0e21))))) (q (q (q (q (w 0x14c42e4857704f2 0x101418d86ef0b96 0x2ad24bfc3e902be 0x172c54c827909c6) (w 0x101c062840d04b6 0x4524d3c3e9080a 0x1cc40a6868500f6 0x29c07281570bfe)) (q (w 0xfa41d4842b01c2 0x18c400086d5017e 0x44bf89a70df2 0x101401480070706) (w 0x24740af83e9080e 0x2ad410382fe82bf 0x20ec376463184f2 0x1d7a398c15f0002))) (q (q (w 0x251c03f82ed047a 0xfa402b423d8562 0xe0c1d48425047a 0x1e5405f82b10e62) (w 0x15c3af423d82be 0x1fcc421819b0cae 0xe0c11e842b01c2 0xac41f4873104ce)) (q (w 0x8f63ca80bf02be 0xfa411e80570ecd 0xac43ca80bf0706 0x1dc211ec73102be) (w 0x1cc450e823d1076 0x8f60af8795017e 0x8f611e84410b91 0x138c176c4b50b91)))) (q (q (q (w 0x1b54220c5cb0753 0xfa402b86f88e63 0x15e39882b50882 0x17242bb8a6504f1) (w 0x1b8c220c5cb0a62 0x8f402b831b0daa 0x1e5405f83e9080a 0x1cc6000838302be)) (q (w 0x8f423e887b0e09 0x1cc60af8731056a 0x2a6413c852b02fd 0x172c1c585c90aee) (w 0xa411e80570e62 0xfa43ca80bf080a 0x15e0af83830002 0x195a0afc07f1215))) (q (q (w 0xd7211ec7a10fba 0x59c14543838672 0xe0c215452b82d6 0x1cc606587048707) (w 0x11b402b47dd880e 0x1f6e07b87da80af 0x78c12582510405 0x187e30f817e9087)) (q (w 0xba62cf818b05d1 0xbae17882eb0405 0x1a1243dc5410f41 0xd761ae815307c6) (w 0x101a48ec957084d 0xa52309c3e90c26 0x184c17182ff043a 0x15dc42485350c5e))))))) (q (q (q (q (q (q (w 0x17e42e585c90716 0x10144a180a70192 0x109c025804f080e 0x29e236878707d2) (w 0x29a309c2bb1491 0x5ec13c405780ae 0x5ee13787f2814f 0x17de025804f0bed)) (q (w 0x602310c0190c41 0x16443da41818032 0x27cc4f848498fe6 0x1b844a3c157022e) (w 0x25fe00080570906 0x9f24d3c1570611 0x35c32d827d81e2 0x1b840ab897f01a2))) (q (q (w 0x25fe00080570906 0x6b431386490685 0x13ec112804d035b 0xfa421587910536) (w 0x402b82e50912 0x180c06488b0809b 0x402b86d90eae 0xb94312804d01ca)) (q (w 0x402b897f0fc2 0xd0e51180568193 0x6b2313c7e1128d 0x22241d584fb044a) (w 0x12c00082e50bb2 0x15c3c383e9084e 0x35c4d3865a835b 0x1f8436b862701a2)))) (q (q (q (w 0x3241a186e1035a 0x2a413240c98002 0x250c42c84dd0afe 0x16cc01484030c7e) (w 0x16cc46b83e90c9a 0x122424383e90526 0x2a64588057009e 0x19e2112c1b703c9)) (q (w 0x2fc45842659436 0x137607086128687 0x13407086130191 0x133c40944fb8152) (w 0x89427881e50ebe 0x1e7c3ae859f0316 0xc6c15d826500d6 0xe241b68603063e))) (q (q (w 0x34406b87950812 0x109407284fb017e 0xb94026862501c2 0x121c244804f0152) (w 0x32402b83e90906 0x15141c28302844b 0x6ac48242658bb2 0x15fc13282e70b9e)) (q (w 0x39c00180ad09a2 0x13743c3400388aa 0x2b61a180c9044a 0x2922064c0f31491) (w 0x38400086d50fc2 0xfa43c38409017e 0x2922073c0ad0152 0x38400086d5017e))))) (q (q (q (q (w 0xd7400141ab8f0e 0x18a403f804b12aa 0x57c37c87350c36 0x212437e833b0636) (w 0x1bc43c380e10672 0x109c3f081ab0f2a 0x436a86ef07d2 0x15c05680a901ce)) (q (w 0x2fc1ef89348007 0x1be4070815702ca 0x6b423e8483009a 0xfa405686d50006) (w 0x27a4000c0570002 0x17542a382fe8007 0x2a615a8706809b 0x2944056c94505fd))) (q (q (w 0xac19187631122 0x22ec13f857704ba 0x18f432684030002 0x121c24483890c5a) (w 0xc42e830b00ae 0x109a001c00107d2 0x13c3c384090c46 0xae001800107d2)) (q (w 0x1e1c1f485f7084d 0xae01580030002 0x101c001891d0f0d 0xe000802b07d2) (w 0x7bc00188bd0001 0xe079867c8003 0x322015c5e90b5d 0x11844524057817e)))) (q (q (q (w 0x15e02b88b08193 0x15c15b82af0e05 0x3c439c40578002 0x153c28640e781d6) (w 0x55c4f280e68357 0x22120d6ca1b0002 0x21ac1c141ef88da 0x11b41f481ef0636)) (q (w 0x6b43b2807f02a2 0xc7c0f742258002 0x172c2998ac90bf2 0x1d940a8888b08da) (w 0x3940718007035a 0x15c0008719044a 0x6b624f871e80af 0x1c7a0f7c1250465))) (q (q (w 0x8642764225894e 0xa2c47a826905b2 0x62c142818b0b3e 0x15c3b783e911e2) (w 0x3ac33340578002 0x99603586628467 0xd54181c36f14f1 0xc7e2cd88b28617)) (q (w 0x534348405780ae 0xd0e17387848647 0x1c121aec53514a1 0x12e2015c02b11a6) (w 0x2a74070811b0296 0x16ba1c1c4610906 0x438183859126 0x1fc01586f90706)))))) (q (q (q (q (q (w 0xae02b80010e06 0xaa02bc5e90b4d 0xae0e280010f56 0xe0e29c832709dd) (w 0x2b2112c4ad0449 0x234c3c140ad85ce 0xd8c1da83548713 0xbac3f2440986be)) (q (w 0x8ce0788232884b 0x115607880eb0cc5 0x22ca256c0bf114d 0x13ee3d984dd8b0e) (w 0x70a29ac8d50629 0x165c45945478452 0x173e0cd82988a9f 0x116623484590fa5))) (q (q (w 0xaa28fc51f0a6d 0xab2015c3e91186 0xb0447542f185e2 0x184e17a88368bef) (w 0x186e19f833b1571 0x13d20d4c1a91551 0x188e152826d1196 0x92612782490405)) (q (w 0x48204bc09702fd 0x3940df412185be 0x6fe1728ad482ff 0x1be2127c54d0a21) (w 0x644278462791d6 0x16c2874629865e 0x18f648c87708c5b 0x143231fc07f0fdd)))) (q (q (q (w 0x146c36a47078aae 0xd1c12747358df6 0x80c0348706849f 0x8601085f480d3) (w 0x17d62a5854d1265 0xd9a126c24d116d 0x145c27343678a9a 0x1c1e065827e89cf)) (q (w 0x197a032c15300c9 0xae42d542ef85de 0x197e175866c8b57 0xbc2336c64d1121) (w 0x155c46c42f18372 0x1d5e0b882788aaf 0xb5405d844d07fd 0x240205dc26d109e))) (q (q (w 0xad43ed42d584ce 0x8ce079823287ff 0x1e22226c2b51211 0x17ac44747898a2e) (w 0x1e561608aa68f23 0x28ba3edc2b51261 0xb043f447e582b6 0x18a62cf86288fdf)) (q (w 0x2b6a187c30f1065 0x13c30348138a32 0x7be00a81ee8c0f 0x191a295c52b0cf9) (w 0xc3430d4647861a 0x186e0d3884a861b 0xd820d6c4950359 0xf2c009467d80da))))) (q (q (q (q (w 0x10439c483387aa 0x212624e88e2906f 0x1bba425c15114b1 0x7442b485d8196) (w 0x215e24e84930e5e 0x1b4437185150dc9 0x1bb428c87789113 0x22461e589d2911f)) (q (w 0x1c1245bc591054d 0x14543bc48ad915a 0x145437e48cb8ee2 0x1f143af48d58df6) (w 0xab416e85d88f8b 0x143c28885910a82 0x20fc214833901c2 0x145436148e38906))) (q (q (w 0x261436949018d7e 0x1a2484c16902da 0x1dba48cc59104da 0x5f4355491d901a) (w 0x1312355c76304fe 0xe420a476387a2 0x5ac0b482a89263 0x25160498146926b)) (q (w 0x13544124947893e 0x8ae115820292ff 0x150428884f51119 0x15d43c585d305ba) (w 0x1ed227ac48311c6 0x9ea2e9c319062a 0x74189478b84ba 0xcd4198837f0032)))) (q (q (q (w 0x5dc0b88004866b 0xc041708986800b 0x96c00247b5860e 0x2b7a002c291000e) (w 0x3b40bd488d87de 0x36433c417b856a 0x55c0b248e381a6 0xe441dc801882cb)) (q (w 0x1a2c0b1827e8773 0x18d44c1416382ee 0x9fc12f83209307 0x261612d8a0e8643) (w 0x5b41bf83f50b29 0x57436149a782d6 0x124c50b49d382da 0x27a61bf831693c3))) (q (q (w 0x105c08a83f713dd 0x24c01649f195a2 0x3c40758312805b 0x27c656889f1082a) (w 0x1a8a4f9c07d06c5 0x68c55f49af935e 0x36c15880029427 0x286e095827e8007)) (q (w 0x5dc0ec83210d15 0x254e4a9877e8643 0x191a50ec241060d 0x191e21384290096) (w 0x14aa030c1bb00c1 0x4ac4054a1f8562 0x24960718924945f 0x10862bc842109f9)))))))))) (q (q (q (q (q (w 0xe461ca839109d5 0xab227ec013062d 0x7562c888b703aa 0xab245bc1591121) (w 0x24944eb4a358206 0xb7c090862f0bfe 0x996069826494a3 0x29761e683d70025)) (q (w 0x47408d80d9100d 0x1c6c15a807b02b6 0x28d60dd8a3494c7 0x299637682e50dad) (w 0x394540817d04f1 0x96c4238625052e 0x2a0607d87b694f3 0x143a548c4990865))) (q (q (w 0x1f544624a9d8692 0x2a9e15c82da8fab 0x11224bec07712f9 0x11f42ec4aa982a6) (w 0x148c28c84fe8bb3 0x153448745258a4a 0x2abe2c28432921f 0x11da55cc9bf0625)) (q (w 0x163c1fa84eb0a72 0x2afe1958a3f082a 0xdbc1eb85591565 0x205c4494ab383e6) (w 0x1f62449c2bf08ce 0x1174328419d833a 0x13123ecc04f0bf2 0x1d8a561c49508e2)))) (q (q (q (w 0x9c04b4763893e 0xb341298202812f 0x251c0498141155a 0x9360ad83cf049a) (w 0x161433084510039 0xc0c09b81310b02 0x1fc4e681851566 0x1e541c987ef1166)) (q (w 0x173412884750fb6 0x94e35980f3084a 0xadc12984dd054d 0xadc3cf825381e6) (w 0x13ec3a642cd81e6 0xb3607982b7059a 0x1ecc3a685f704a5 0x1d4035866104de))) (q (q (w 0x94e15b80f3059a 0x6f20d3c1a71209 0xb36286850b00be 0xab2212c14d0891) (w 0xd1421944dd80be 0x1df43c944fb892e 0x6400e80130626 0x1e7e19584ee8f2b)) (q (w 0xda23edc07d0d09 0x243a3f7c96b00be 0x11cc209490f868e 0x161c2c98a5a8827) (w 0x2a3c09182d8939b 0x115c1b64aad81d6 0x2b6623e8784959f 0x15042a585d50cc5))))) (q (q (w 0x2b7e224801e95b7 0x1dd2570c14b02aa 0x2a9c3a6477581e6 0x2e605c87de954f) (w 0x23ac3a088a9154d 0x16343a647df8572 0x120c410847d0906 0x24841b5458d8572)) (q (w 0xa9c154822d0382 0x17b42fb85ab0b0e 0x2a7c3a6436b8572 0x23142d785e70b4a) (w 0xdac3a082b90b1a 0xdae3d387df01e6 0x1f7c15c84230b59 0x94e129836b0e7e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1098995419349164194),(2,17614035657403322253988199937570127876),(3,1491011),(4,134706148204710),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,1769987775509184518),(17,468400752277233669),(21,761166618121920597),(22,62871780490838325389951121),(23,101165808402565),(25,108314244595845),(38,13503588686185122873406),(39,67),(42,127008760733831),(43,140204444647649),(48,69822771817639228533178503),(50,9740317738225044078596),(51,12349218951),(52,77077544414110445611589794),(55,8523422683936004055175),(57,13289160849),(64,414377897109889029),(66,14698602646),(75,262473513614020486333089488917),(76,125909182636167),(77,52292129844532700460974216),(80,6510329941),(83,55528894382125),(84,15100993705),(86,8523825199),(88,1040492),(92,616568194793862852483726098529),(93,5071206583964293841118646878298295),(100,572010484829167648),(115,136349576364152),(130,1117010915222388856),(143,15369674899),(144,1819512527802261548),(150,441397847418920998),(153,7674638251220450508936),(159,9408663724294946341006),(174,140204444541154),(175,15101116585),(176,136905573720233),(177,8117526716334215700521),(178,123706400751764),(189,127005875314835),(191,463918595878346759),(192,981897982156128310),(201,810742502202318980),(202,8412674664949647474820),(203,1026919682362613892),(204,1026919682631049348),(206,2150098843603716459575852614696964),(207,2150190453584585897409895756611588),(211,4058752127208975163439),(212,17614360195764928077432756408097587204),(213,127008761045158),(214,1117016417612955768),(222,819750800968704134),(223,572013781216305193),(224,1035923583082487942),(225,1035927981531652230),(230,3837314625581896466439),(233,69824827506767),(234,8375677594009993519254),(235,8523620437),(236,55528894382121),(238,7248502869),(245,114905475432480),(247,8302021209458690121872),(248,38085074311363111413989420),(252,73752740119739232385859780),(254,101167352037439),(256,117107921231941),(257,102266259734690),(264,140753461969069),(265,9002871396666306871444),(274,1148554259388268664),(275,468430992672546863),(277,860289795288826018),(281,10134519862),(283,131401304367238),(286,906210194384796718875747663942),(289,98967322140813),(292,837766848812695697),(294,68010268640025811493200008),(295,15503843494),(297,136903426236500),(299,3959857188),(306,76774648619694612699709566),(313,12950091770787864870978),(318,12349341831),(322,846777897163456660),(323,73751338014049648795549860),(327,855785096552554646),(329,5704925252),(334,123707407655048),(354,1153061709118496958),(358,8781690634856698331304),(360,1099002567986733211),(361,311992929939422362203222278210),(362,125906363785349),(363,1548468),(365,140204444541112),(372,1031427681043259561),(373,105015642783906),(374,6174449700),(375,140200551743650),(376,1040432131183337622),(377,1148522920622260386),(385,1026937277165666436),(388,101167351988359),(389,569521334739154296395780898948),(390,262474421489161483201370275844),(391,32039670540121858879045636),(392,216060880781411),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,16711590057),(400,31435797930627401569869830),(401,123154966773793),(410,1031444175731146949),(411,125359158239381),(414,3837386691974577709063),(416,1468220762757849094),(417,8523595823),(424,122060220784775),(426,1035945575865442438),(427,1157548810567663656),(430,21103705478206154725143263955883868206),(434,1639365246118830124),(435,15503999183),(436,140203236565158),(438,15053020595190753755202),(440,923326993851793540),(442,932334193106534532),(444,34088820334630),(445,986377388634980484),(446,1153061709118447799),(447,119860593524899),(449,15369609380),(450,1121497474365636660),(452,139654620708949),(454,302090316577803481804960055340),(456,1099004218328096973),(457,16711983287),(459,1121517267924459668),(468,490947890895167541),(470,38387453479846891496267846),(472,968383332164452484),(473,125908847075538),(475,1040457422433861800),(476,1076480171736342663),(478,1035950524204638342),(480,1148544913472413864),(501,140203236565207),(504,14757800630218742456338),(511,104465886945415),(516,1035945575193837702),(518,391858251249393671),(520,14899929286),(521,9003024534998502449348),(522,120960574849172),(525,9002970490152766119957),(526,34088551882774),(528,4058752127208572772435),(530,335889),(535,140203706269883),(544,125907235471413),(547,15503909011),(548,2751725585),(549,140203236540623),(550,100616656683143),(551,981897982156111924),(554,139648111247486),(556,262471398990104467996261335084),(557,4058752127206894788649),(565,468396903785209861),(570,15034196180),(573,1148554810553540792),(578,572024229798355023),(582,1099004218327802020),(583,67626274054214),(596,69826371133527),(598,9999974453),(602,8254824484),(606,745557),(612,9445746397715198877729),(614,1148518522240155798),(617,262474119626695511910847709250),(619,9224471041622993944754),(622,7342659925882862485639),(623,4021845122763840700453),(624,4021863141561068068946),(626,486445941273698372),(627,486445391383175204),(631,129757741613220),(634,8523220012053610373207),(637,123709488251087),(638,65894242622850079749456006),(641,1008906931979452512),(642,9445877009802451091630),(643,123707407384724),(655,32947139744644019507281964),(658,544994385696464934),(660,31435797989182994966487072),(661,9002839870919159234708),(662,884795),(663,1099008066954502340),(666,60150848751903525773131908),(667,1639370194458083372),(671,69827176546359),(675,1035927981732978822),(676,1648386740299874350),(679,16711983273),(680,140754602811582),(681,9445881505702812680354),(682,8449437548707872800916),(683,1148544913941913775),(684,1144045712428351662),(692,468429889603969032),(696,140752589668497),(722,9482747984896851370134),(724,32040223973969267557703701),(732,123707407655060),(736,139654822838458),(743,91812912316438),(745,69822218352273219801628804),(748,122604070223934),(749,1810554),(760,1751936540138848260),(761,53332153114644),(762,1076487319165960318),(763,16711950505),(764,1787965337157812228),(765,1121526064957112516),(766,1751958533056086060),(767,1823994134176776196),(768,100617462005910),(769,1842008532686258180),(770,7748447747163028619411),(771,81073589989720068),(772,3350793),(773,9003029041896664555698),(776,3318037),(777,140204444147890),(778,3252503),(779,212945636320753039272520499204),(780,1143996227424780340),(781,468430989786751023),(782,1099004218327802025),(783,14315123785353289572356),(784,981897982156013608),(785,631419242512218195991316447394),(786,47832917008403),(787,1121497474365390900),(788,125909249466501),(789,1769972931565568044),(790,1040455772025315463),(791,1783483730447679532),(792,247607957420734679771917729798),(793,1819512527466643500),(794,1842030525603495980),(795,14794766178158820032578),(796,1148544913472413846),(797,3837377684775725506565),(798,9371972902526926135401),(799,12349415587),(800,633902377325937933076073472041),(801,4685941425713019543593),(803,262474119405294048980687765580),(804,3318087),(806,14942340130748496445506),(807,99515802632276),(808,14610298737421724516418),(809,140202833838287),(810,3318097),(811,544992186539229222),(812,32039854998555396720312336),(813,756685010740740136),(814,1026900988382969956),(815,8523224525002107011222),(816,954843394345042004),(817,1143994578694602878),(818,963850593599782998),(819,819735405523927094),(822,314468809833471633322033012780),(823,4021840609817492029444),(825,1652857348336697348),(826,1035908187637710950),(828,1008886589873487968),(829,810728206269186100),(830,13960265863),(831,544996034964398118),(832,125908376912020),(836,4685941425714160394281),(837,468429891147571241),(843,1153052361793077452),(846,125906229469331),(848,16711852213),(850,6778691661),(851,15503990919),(852,140203035205839),(853,32040260759357278010900486),(855,32038969428721474560229382),(856,57181383336013),(858,8117526758669507674244),(860,495452590638030889),(862,57181383041069),(864,9445881510652762488994),(866,9002961468658854166676),(867,5704917069),(869,13959831623),(870,1026937276561793160),(872,1035953266741813289),(877,125908377272456),(884,53330475032593),(889,125909182619784),(896,55617340021349719261298740),(899,5704687652),(900,73752887540551840397705364),(906,89618654216292),(907,6510256181),(911,1117012568181407864),(913,125909181988997),(915,887309742778802308),(916,16711852215),(917,1153052361860325581),(918,454893802491289620),(919,1148541615004549255),(920,1144013269855019029),(921,8486470664935945076903),(922,8412526037911579992116),(924,1116972980930379896),(926,77075810226508334890238102),(932,105015844151461),(939,29140413947945),(945,1013430876330262673),(950,4464575992130506661895),(954,12752183477),(958,8043748802220791185540),(960,1008875592206434356),(962,8523595838),(963,51682885672982),(964,463926291520200745),(965,3959857172),(966,17114767575),(967,1153061708313116883),(968,140202833797265),(969,15101116612),(970,8302016736099391078562),(971,17114521810),(972,116558367064148),(973,123709488226454),(974,117112082702469),(975,129757741752484),(976,495453140528439366),(977,120960574963893),(978,4161142801),(979,16711606453),(980,17181909205),(981,101712879058984),(982,123709689569415),(983,6641503475754548756532),(984,1148519072331514006),(985,1148519072331612310),(986,1819524075559919648),(987,127008023134358),(988,15101255890),(989,15089936610131060293671),(990,29140078370836),(991,17114521735),(992,8523287566048020906046),(993,69827176415287),(994,8486529217774857560160),(995,120960574922900),(996,140752589652128),(997,30240126828564),(998,959359089606295592),(999,140202162569366),(1000,1116974629257904180),(1001,262470492037476332793191841836),(1002,1121514518004293782),(1003,1121514517064499335),(1004,32039965665507936691077124),(1005,98965240840208),(1006,9371756706652786171986),(1008,101708449873960),(1009,13758939272),(1010,123709958094993),(1011,122060489285782),(1012,101166412464278),(1013,1071983718196240553),(1014,12685009068),(1015,140203236565127),(1016,47834460618772),(1017,8523224525002509721750),(1018,9408852891972372971662),(1019,123709488152726),(1020,522466313918402277334697787524),(1021,140754602959056),(1022,959359089606967336),(1023,1153052360450875589),(1024,2039989),(1025,10134519894),(1026,118209849516195),(1027,1143997327339405366),(1028,999521),(1029,3691421716),(1030,55528894308372),(1031,104465954169010),(1032,87970997764241),(1033,4464575966839121977352),(1034,16711852201),(1035,1040476),(1036,1121512867863625780),(1037,136901613240372),(1038,17181909175),(1039,69822679760934),(1041,13758922888),(1042,125909249728676),(1043,14295867528),(1044,753715),(1045,105007051849766),(1046,13540387581146570522690),(1047,274854729019115366590001463342),(1048,122060220833942),(1049,123709689569413),(1050,17614360195764021198591594200123359236),(1051,1116972980796063751),(1052,3691421732),(1053,17114259637),(1054,554002134774620196),(1055,572010484829143110),(1056,53332488618001),(1057,6862949995027451101320),(1058,4058752127206357917734),(1059,34088551882790),(1060,1153061707440578720),(1061,8523620407),(1062,77078245444448234050519202),(1063,9224471039422762541239),(1064,1148548762702717136),(1065,3837377660034230853670),(1066,8523595831),(1067,9408852910117267865652),(1068,8523710556),(1069,69822679785510),(1070,819754093932625941),(1071,1040455772025577607),(1072,9445804942310728138925),(1073,6778748973),(1074,1026940575633997924),(1075,1148555905367113890),(1076,828762947891413139),(1077,114905475416096),(1078,15905800284),(1079,572010484829167686),(1080,9003029041897000100018),(1081,1148519072331612326),(1082,67075914219597),(1083,824247802385203332),(1084,1040455773166313607),(1085,1076417492459233350),(1086,7248511027),(1087,59380608049220),(1088,1564704),(1089,753747),(1090,6174711876),(1091,9002839869819446468756),(1092,1035953269896061033),(1093,53332622876704),(1094,51682885427219),(1095,9371981909726180876393),(1096,123709823770784),(1097,1157562005847810100),(1098,69825498636343),(1099,140203706245310),(1100,8302025743298712887456),(1101,108308070047826),(1102,47834460635158),(1103,30240126844950),(1104,391851654179504150),(1105,1031448573777313925),(1106,572010485164728352),(1107,6174449684),(1108,1040481),(1109,999509),(1110,9371756706653121732693),(1111,16711852216),(1112,5839167508),(1113,16712106153),(1114,17181909161),(1115,123709823770769),(1116,101165137272968),(1117,5704687666),(1118,5704704053),(1119,9371900798748634554406),(1120,8188076117),(1121,5704925237),(1122,16712106167),(1123,123708347285640),(1124,127008962560166),(1125,9371981942711529709673),(1126,127008694296791),(1127,507921),(1128,118211594215559),(1129,1040469),(1130,8486529193585601749044),(1131,67076048461901),(1132,1071983720276615343),(1133,69521167673649961752740008),(1134,382836208453361669),(1135,9002839869819446362245),(1136,1153045214430601376),(1137,1008923424519667808),(1138,1071983720075149383),(1139,6241632277),(1140,16711983288),(1141,16711950520),(1142,896273507364388902),(1143,125355601207437),(1144,9999917138),(1145,117112082825397),(1146,1022418282630906004),(1147,118211795779765),(1148,1148541614467629206),(1149,8523224525002509566087),(1150,62870636617056572025143429),(1151,884821),(1152,1035953269560516713),(1153,100617462079638),(1154,495453140528439334),(1155,1148541614467727510),(1156,15503483006),(1157,15101116552),(1158,134155788370125),(1159,15504023759),(1160,8523726910),(1161,127008693616775),(1162,9445881505698315427862),(1163,1144032512986611838),(1164,77077544220451813343961250),(1165,824257697989820468),(1166,9150611947249232846868),(1167,4058752127208773836841),(1169,7181320242),(1170,14647106643980540108804),(1171,9445881510653165437132),(1172,53332421550148),(1173,824256599484260375),(1174,3837386691973973729321),(1175,3837386693623241170985),(1176,990909029164556421),(1177,1144034165945630846),(1178,101167352012950),(1179,14899929223),(1180,107),(1181,855784544581083175),(1182,876636),(1183,14430126215),(1184,118211393142934),(1185,753723),(1186,8191286718314249896081),(1187,8301967182756507205777),(1188,30239858483222),(1189,47832447107091),(1190,468430992672219143),(1191,3837386691975785865248),(1192,1153061707843240112),(1193,17046528094),(1194,8523595835),(1195,3136266277794537988117),(1196,828755250236260485),(1197,130857387704535),(1198,140203236540631),(1199,468430992873545735),(1200,8188108845),(1201,8523309088),(1202,1004420926618452022),(1203,108312969494662),(1204,14315123789751604518916),(1205,140203236565190),(1206,8264965586775809491040),(1207,6174384160),(1208,1148555359436914878),(1209,127008023158934),(1210,140203236311206),(1211,8523251546600273789063),(1212,968378385771675814),(1213,9003020034147855515796),(1214,117110337618053),(1215,127008962683044),(1216,123155436830816),(1217,33551602663459632861003820),(1218,463901001746030614),(1219,1819512527466668073),(1220,127008761110703),(1221,981902380337037398),(1222,753755),(1223,6778749005),(1224,1148548762098712766),(1225,118211594346631),(1226,2576128491365168170659189658861612),(1227,468430992873914404),(1228,463926292258414633),(1229,122060219670551),(1230,127008023117960),(1231,136354073288824),(1232,1148554809681100897),(1233,138004683088070),(1234,9445881514501657575622),(1235,9224471032275668664483),(1236,15369773189),(1237,1148536114828992693),(1238,6510329888),(1239,1098981675520778292),(1240,8523395679381877997718),(1241,118211795656837),(1242,114362967720069),(1243,127008492937366),(1244,1026937276561686660),(1245,8523413684433464918150),(1246,13288743047),(1247,13960265861),(1248,9002970490152766840979),(1249,3837386668332997222436),(1250,936857587298787463),(1251,122060220588167),(1252,8523395679379461947524),(1253,8523726942),(1254,117111747141780),(1255,17114800372),(1256,311992929939422362203423604802),(1257,140204443983974),(1258,56628540227631),(1259,463901001544548359),(1260,7674638256168252850309),(1261,1941596),(1262,140202431144134),(1263,140203236540614),(1264,9445881521098727366875),(1265,756685010942066728),(1266,101167217770629),(1267,122601385640006),(1268,65894242622850078675615876),(1269,122060220809399),(1270,17114800312),(1271,950348591616041092),(1272,9003002016997144002708),(1273,13960249489),(1274,107761266991175),(1275,9002857885317668872340),(1276,7859159753297432559764),(1277,1099004218327867565),(1278,1121527164602957921),(1279,118211795796118),(1280,69520245219352135872135336),(1281,34088551882793),(1282,53332421566496),(1283,140752589668512),(1284,55529028624425),(1285,15101100168),(1286,1121517267790217349),(1287,463901001544704022),(1288,6510256195),(1289,4058752127205888040982),(1290,1121520017173348560),(1291,1153061709118496990),(1292,794686),(1293,51130847756321),(1294,3020234784),(1295,1098978926540275860),(1296,140752589668572),(1297,69825498636373),(1298,17114521813),(1299,549493036112338997),(1300,1067478470241157318),(1301,130857387614374),(1302,1013431976714698897),(1303,51130982113313),(1304,117111142908012),(1305,1013427027905642644),(1306,1040435979809603719),(1307,1153061707440578750),(1308,9150404814658904178836),(1309,9999671349),(1310,16711950519),(1311,125908377288852),(1312,17114603728),(1313,1810559),(1314,17181909173),(1315,959367887847833764),(1316,101166412382356),(1317,15101100201),(1318,1153061708313141438),(1319,123709958095008),(1320,144296839149656701945826493130459018575876),(1321,8523276336),(1322,118211594543254),(1323,10067542161),(1324,8523276320),(1325,1098995421161300116),(1326,14631444613),(1327,1076417492459208774),(1328,122060220809351),(1329,76775091539721760986349622),(1330,1144014372185038888),(1331,12684984475),(1332,13960249513),(1333,17181909221),(1334,136904298651829),(1335,69822679760918),(1336,69822679785494),(1337,16711950517),(1338,13960265873),(1339,9999654962),(1340,2069055869756977856147480488820776),(1341,87970997764231),(1342,393233),(1343,2150190453584401461496005454520324),(1344,127008023134391),(1345,14966071388),(1346,794672),(1347,1564769),(1348,981901280825409620),(1349,8486529194685113376822),(1350,6510256196),(1351,959366236768223379),(1352,1148541614467727558),(1353,125908511531156),(1354,828750302433935505),(1355,122060220711095),(1356,50581092057133),(1357,391858251249369095),(1358,127008761372838),(1360,118211594469559),(1361,1148541614467629239),(1362,968375087236792486),(1364,6509895697),(1365,828762948495548566),(1366,959370636626854035),(1367,134705074331846),(1368,999917328870719671),(1369,1144040762948034725),(1370,247607957088679772347728805894),(1371,1008926177124515936),(1372,7674737355702160998534),(1373,1819512527265275936),(1374,794718),(1375,1099004218193911956),(1376,122060220588179),(1377,1013430326977495200),(1378,828759099802173573),(1379,122060220833975),(1380,119687567288493311217205314),(1381,6174711861),(1382,696373),(1383,123314344747336098625716290),(1384,14765695109),(1385,101165808377992),(1386,463904850171043881),(1387,1013431975908999295),(1388,14966317118),(1389,72241840775335368736063550),(1390,959367886438203525),(1391,5387097861545668190240),(1392,725159813349146665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174a1b5c47d1395 0x6d40f2844d00ea 0x143a211c17b056a 0xd24226c16902da) (w 0x234455c458d8d6e 0x16ae1a4844706b2 0xc3c322812d0c55 0x8240e5412d8682)) (q (w 0x18aa0b9c17309ce 0x2534338829904c2 0x4b6000812d0a92 0xa1a187c78d139d) (w 0x59c0b581f50b36 0x282432d428783fe 0x165c4e744e78c7e 0x6c1728ada8ba7))) (q (q (w 0x1b0c2d980170022 0xae411989348c57 0x5c008801b0cce 0x4400d84e68c8b) (w 0x2b5432d44e7802e 0x4400d84e70582 0xa1a273c2e5002e 0x139c3224287857e)) (q (w 0x5c143867b0da6 0x19ea273c01b0022 0x6c00880171412 0xb0415c865b0cce) (w 0x5c14384e713da 0x1b4a273c01b0022 0x1b3c28689d30c56 0x1914361816902da)))) (q (q (q (w 0x169a273c6cf09ce 0x13b40b4850d0ab6 0x156e0b6859702ce 0x199c32d81bf0da5) (w 0x6c1c988b3139e 0x19d42cb80170022 0x19ec27386bf0ab6 0x4400b86cf050e)) (q (w 0xac440242878036 0x156e15a880489cf 0xb9433382330559 0x2894331423385ba) (w 0x9ce139848a8c57 0xb9c2e3838f06b9 0x16cc40b89cb05c2 0x25fc32e89091222))) (q (q (w 0x6c2c680010cc2 0x1ab40b380170022 0xb94333435d8d92 0x242431f82b51222) (w 0x4400d851b0d3e 0x6c119448b802e 0x5a400b801102d6 0x122c48887148467)) (q (w 0x24221aec6c306ba 0x8ce361835d0466 0x4433288030f9d 0x8ca1aec0170036) (w 0x5a4361850d0a82 0xb64146423382da 0x5ac0fa848b8b42 0x19ea322c1ff02ce))))) (q (q (q (q (w 0x17242bb864503b2 0x105403f84530cb6 0x209432e841f0812 0x8cc27b816d02ce) (w 0x1b0e008801b002e 0xc1c367c14d003d 0x1fc0f1823904aa 0x191433d81d90d3e)) (q (w 0x59c412865d02d2 0x5c008801b02da 0x199c15a863e8c8b 0x6c0bb825b0d3e) (w 0x1aea3c6c0170022 0x98c3298603159e 0x269c3b681791332 0xac42c5865b0cce))) (q (q (w 0x291c2d087a30576 0x1724229878d0d46 0x13a429986450aee 0x1b0c18d832509ca) (w 0x209432e890109a2 0x1ab40b6816702d6 0x6c11984f70d92 0x19ea272c0170022)) (q (w 0x1a7c31f82bb1186 0x1acc1f480010a32 0x4400d823309ca 0x1fc20444e5802e) (w 0x1fc428c831b0d3e 0x107c27b80170002 0x1e3413f4603817e 0x209433d865d04f6)))) (q (q (q (w 0x2fc30186610c9e 0x8cc0b6816709ca 0x139600b80110036 0x199c19081950d45) (w 0x197432d86890eda 0x24042e38817071e 0x5c20085b309ee 0x199a0cac0110036)) (q (w 0x78c15a823914a6 0x654301c07f0c7e 0x5b40b48167104a 0x656008801b002e) (w 0x428c86030d3d 0x139436981950d66 0x5c119816902ce 0x65614380110036))) (q (q (w 0x139618d84e31461 0xfc4005833d0c6d 0x1ab426f843f0156 0x18aa055c4d10d92) (w 0x21fc29980ab102e 0x96c41c817d09ca 0x4433285150cc2 0x29fa055c0170036)) (q (w 0x76435e86570052 0x196c17f83390f12 0x3ec2ad82dd086e 0x5ac055866712f2) (w 0xfcc36486ad02d2 0x4433285150cc2 0x1a7a055c0170036 0x9fc33381770ab6)))))) (q (q (q (q (q (w 0x5c008801b1016 0x5f405f80aa82fb 0x5c00d80110cca 0x209435f40ab8466) (w 0x19840b681670156 0x2ae00b80110036 0x2ac351864f0915 0x59c0b581f50cc2)) (q (w 0x5c008801b03fe 0x15cc476835c8157 0x11b440b85c90cc6 0x2ac00b801b0022) (w 0x199c11981a30466 0x5f600d80170022 0x1a7c15d82d9135d 0x1a8c0ff81f502fa))) (q (q (w 0x1a7c15d863e82fb 0x1e5c33141f58a32 0x5f42c2846d102e 0x1a8c0fa80ab0cca) (w 0x6c00b80110466 0x1a8c2738287032a 0x6c00881950cca 0x1b2c280417d802e)) (q (w 0x9ec13f857b038e 0x7c40883e3017e 0xc0417f814b048e 0x5a44bc82dd01f6) (w 0x156c32d851902d6 0x8cc00d80170022 0x5c00d80110cca 0x71e2a1827282d7)))) (q (q (q (w 0x5ac33388bd0155 0x6c143819502fa 0x101a055c0170022 0x59c412416b87da) (w 0x11cc470416782da 0x5f6441840682db 0x21620cac471098d 0x11c41bf41f58a62)) (q (w 0x3d43fb41ff88e6 0x9ce255843a8467 0x7e2143c59d0831 0x125c53041f98b32) (w 0xcf62488a6085b3 0x1992182c1210609 0x19921aec0d101ae 0x27e21f6c0ed01ee))) (q (q (w 0x1d433243f181b6 0x20a40ec443f80d6 0xf441ed89328917 0x73c19f860687b7) (w 0x1bb4447819f0a02 0x67e3bc873b0efe 0x1d3219fc4551491 0x137e3c187050d42)) (q (w 0x7cc10682170a09 0x139e01e893089cb 0xae438d816f1071 0x45a280c783115e) (w 0x99622a811b04ca 0x99406c80310239 0x914090426582ae 0x1d3428084de8a0b))))) (q (q (q (q (w 0xcd4209893289bf 0x16741f984970922 0x198c4c9871a8827 0x5bc30c811f0f96) (w 0x2a4c01c80bf07e6 0x18b44dd40398e9a 0x1c1422982ec8a03 0x23dc273816f0ab7)) (q (w 0x181e48b8603807a 0xc6c3db89970ef1 0xfcc0b7819711ee 0xe4303863d0ee2) (w 0x1d34301874d09be 0xfcc24884348c07 0x1de446589968c0f 0x1dc41f9816f0f6e))) (q (q (w 0xe401e89170636 0x2702315c4df0e9a 0x17bc272462d8b42 0x168c331862d0332) (w 0x6242ad84e689cb 0x282c1a4834b09ca 0xfcc0b7807f06be 0x137c01c86030c56)) (q (w 0x82418340398e9a 0x13961fb862c89bf 0xf222adc6730a91 0xf2625f84b9074a) (w 0x6244fb8aad0cc5 0x1d3438286190306 0x7c426f85c68c07 0x180c13c825d0aee)))) (q (q (q (w 0xc1c10f816f0efe 0xc0416e871b07fe 0xaec0c4833e8c07 0x5bc41c87050c32) (w 0xad42c3880e867f 0xb7419f871b0c06 0x1b4331433f8602 0x180e08f89a90de6)) (q (w 0x1a6c0ad807d0149 0x23bc1838239048e 0x180e37683df0c06 0x12fc24083870cb1) (w 0x91c2da85cb157a 0x1d9c23383070b92 0x1bb439d877f0c06 0x18ae41c87048c07))) (q (q (w 0xe43ad833f0c05 0xaec31540398e9a 0x83401a808c867f 0xf6c04980a3013a) (w 0xd623984711266 0x90c0c9808f0135 0x45406980db0cc6 0x1f401a84e708aa)) (q (w 0x5340a8869b0ece 0xd601c814b0e9a 0x1d9c531833f04c9 0x5bc0a681510d36) (w 0xd63a68039006a 0x251c11b83bb0ad5 0x86417c849f028e 0x299c16481f3041e))))))) (q (q (q (q (q (q (w 0x11cc238828d1266 0x198c35a8a8f04d6 0x115408b82b114f6 0x1d342d080350da6) (w 0x23621286ec8073 0x24e3a680350d01 0x18f424582010d15 0x1c14049809b8ee2)) (q (w 0x1d340ab86ed0072 0x67c16e89768073 0x1c6c403823b05fe 0x9642bd825d04be) (w 0x10404686af02ea 0x198c13f827b1016 0x2fc30c80d30f7a 0x1d3439d877f0072))) (q (q (w 0x20343b840398dda 0x186406986630132 0x1d6c3a686ed017e 0x26c376408d8072) (w 0xa1c1a883348127 0xfcc30380930826 0x2b0416185068137 0x198c13a85a30826)) (q (w 0x24e04989170136 0x168452d8a551265 0x181c1f980930e0a 0xe43ad8917011a) (w 0x12443f340398e9a 0x24e1e78a14811b 0x282a04dc3490f25 0x17ac4a8409d80fa)))) (q (q (q (w 0x118436384be833f 0x8de07784368403 0x9761b7837708ed 0x9963be83450025) (w 0x206a143c3311465 0x11f4382862710aa 0x12c41ef84cb0ff6 0x1ee2164c5ed02ae)) (q (w 0x3ec16e82a70b26 0xf3c1ec844e85f3 0x169c2c1815c8663 0xd4629c852e867f) (w 0xf141f188410d09 0xeee1ef84530df2 0x14ba1edc0f50fcd 0x25344eb44138a76))) (q (q (w 0x10142d4840688ef 0x14ee07a8a568a0f 0x1f9a301c07713dd 0xeec2634607820e) (w 0x40415444c78996 0x11fc283462784de 0x17343d7450787d2 0x18ae07a8401083e)) (q (w 0x18ae31588a90e09 0xfcc31587b90df1 0x7560ea84ea8c57 0x182316c2e50dd1) (w 0x1982030c06d069a 0x8aa31bc0f701da 0x217a107c2c7041e 0x13544fd422b869a))))) (q (q (q (q (w 0xff4305463f8b3e 0xa2415086048c17 0x8d415642a184ce 0x7211ac1b911b2) (w 0x143c1dfc3bf121a 0x18161fe859f09aa 0x99c163829f0511 0xe641b3801c8513)) (q (w 0xa0414fc4f109da 0x167c26a80bb051e 0x2dc1fd83f70b16 0x181428640b787fa) (w 0x135405980b70512 0xefc28640b38b3e 0x2cc2ca85bf0a1e 0x2de2cf84d504ce))) (q (q (w 0x2bc1478283053d 0x16fc16780b70542 0x2cc2ca82d10596 0x2ce2cf826709aa) (w 0x13540dc89fb0405 0x2de059801b0b3e 0xaa410182830919 0x167c13380af046a)) (q (w 0x135405b80b30036 0x13b410c828c815f 0x8d205bc59f031e 0x2bc05b820301fa) (w 0x99c26a801b0166 0x198c43786788037 0x5c057c6610cca 0x16c47d40118022)))) (q (q (q (w 0x18a429a80af0a1e 0x6c008826709aa 0x5e26a822a8023 0x199433184a90cf1) (w 0x18a429a850f0376 0x2be00d826709aa 0x4405783390899 0x18a418a40118562)) (q (w 0x143428581690376 0x152c057c01b09aa 0xec11583128167 0x13540c780b709e2) (w 0x2de00d859f04ce 0xc5418987930021 0x2bc2a0801b002e 0x4626a86290166))) (q (q (w 0xce4488892b1139 0x1c5435b86b3089a 0x2bc2a0801102d2 0x4613384f709b2) (w 0x64427888a30625 0x143428581bb062a 0x59c00d859f09aa 0x15741ac40178022)) (q (w 0x18a4195831509d6 0x440b380170456 0x4600d859f09aa 0x4a00bc35310bd) (w 0x2be18983330a9a 0x1e5433c846710b1 0x14c41b883750bea 0x2bc27884eb0322)))))) (q (q (q (q (q (w 0x6e405b820310e2 0x99c287850b089a 0x4400b801b0b3e 0x46008834909aa) (w 0x1bda00bc33509d5 0x6e37a87030002 0xe7a00bc59d002d 0x7543cf40af8486)) (q (w 0x20ba059c32b0b3a 0x175411083af087a 0xe3c49c82ff0bae 0x2de40b85b30b8e) (w 0xfdc06981250179 0xcb419283130c42 0x34c06c83748177 0x11c42398620831f))) (q (q (w 0x17242db81f083ab 0x9140ea86e1114a 0x53453e8301047e 0x105452b84530d06) (w 0x2ea10cc6e70522 0x864196831304de 0x13d437640bb8ffa 0xd3435389750dc2)) (q (w 0x93c05d89730dbe 0x2ac36e89730dbe 0x8d613687488433 0x1fc3f982ab03ce) (w 0xa121c423056a 0x4d415540038b42 0x4d60dd80610612 0x1e4c0a0813f095d)))) (q (q (q (w 0xdec18980950252 0x34c0c7807d062a 0x25cc08b811b005e 0x197c0fb81f3026a) (w 0x2f409882a6805f 0x4a61fb80d304de 0xbe4be8ae1005d 0x4a60698129022d)) (q (w 0xbe0948135005d 0xb7415685910455 0x1142094c1bb0602 0xcdc51a813b027a) (w 0x16242c8858f0772 0x19f428888c906be 0x1b40dd834d0456 0x1b40a5811500c2))) (q (q (w 0x36439c40618252 0xcac209412981a6 0x55c56141318b3a 0x122c473880c826b) (w 0x146c0bb81d105f6 0x47c0a686930fb6 0x18c03b807d0d9e 0x242c55b413b8562)) (q (w 0xc541b8837b02a2 0x45406980d9031e 0xd7a09dc14b0276 0x52209ec3150626) (w 0x160c4c480951102 0xfd422184450832 0x295c196836314ba 0x25656880f301b2))))) (q (q (q (q (w 0x2b4408a815704ba 0x7209fc0f301b2 0x25ec2c18367104e 0x2f408a812502ae) (w 0x4f41fb80d304de 0x4fe05580f3027e 0x3cc055813b060d 0xe741cd821b0472)) (q (w 0x1b408b8325082a 0x1dc0e2811f032e 0x80c00182d7022a 0xbc41fb80bd0246) (w 0x50605580f304de 0x17ac22988170071 0x160c10889f112f6 0x741b3854d079a))) (q (q (w 0x4ec09f81110282 0x4940918203005e 0x34c13780bd05e2 0x714007801507ee) (w 0x3e05580f30802 0x1dc04a834706bd 0x4ec0078adf065a 0x2ac079802f00c2)) (q (w 0x3c03e813e801f 0x3cc01780610276 0x1c8c55f400f8156 0x85c0c980d900ee) (w 0x13544bf832b09d6 0x109434c40158b3a 0x3c030812914ae 0x90a007c72901e6)))) (q (q (q (w 0x205c376402f836a 0x25ec01cc5eb08a6 0x160c2c78697082e 0xddc1b3854d079a) (w 0x6ec05d87fd06de 0xbc10c80150dbe 0x10044b98003001e 0x1f4a007c0ab01e6)) (q (w 0x172c00ac21f070e 0x25bc4a183070602 0x11c02288a080c3 0x2562bb881e808b) (w 0x171c026838f1059 0x172421e85b3102e 0x24443c283af0b66 0x16242de8068809b))) (q (q (w 0xbfc10485c680d3 0x11c4239871e8177 0x44607d83ec817b 0x2b1a091c5e7067d) (w 0x12941ed41258936 0x4ee07d87d48253 0x8da09fc3f90679 0x148c4c1414187f6)) (q (w 0x63e1bf87948293 0x5ca0b4c1690b55 0x127c12641738a2e 0x18649e8060832f) (w 0x6ee3ad8a530e19 0x74618d84030881 0x227405f80e102c9 0x292c19c831b0fe2)))))))) (q (q (q (q (q (q (q (w 0x2bc1c1416582be 0x24f42d440af8a72 0x11b410cc405080e 0x8de12387a4843f) (w 0x191a121c32706a1 0x235c10f424d92a6 0x12f41f481d30b66 0xc544b5421f89b2)) (q (w 0x24cc00e80190026 0x242426a836704bb 0x8a41664281843e 0x1c12141c56b0a1a) (w 0x167c141854b1186 0xfa414085390486 0x87c0b284d507be 0x1f742a588508503))) (q (q (w 0xc9c29c80af08a6 0xa04008836704ba 0x59426a83df07d2 0x2782057c21f1212) (w 0x7ba12ec5eb0b76 0x34422a815714ae 0x1a9c33188c30e0a 0x2bc12e83e91352)) (q (w 0xc6c14940af843e 0x2ac179421f9496 0x16cc520888e8503 0xd541d0821910ea) (w 0x292c3c98a0b00da 0x12f423684050636 0x13641ef83e9083e 0x862057c001015e)))) (q (q (q (w 0x87c444428391ae 0x87e05783e90002 0x114c10c84e110b1 0x93423e8157098a) (w 0x12f42d981d311ae 0x13dc1ef83e90002 0x130a10cc5cd043e 0x28a41cd833913ce)) (q (w 0x152c2f586970ace 0x10040b282190c7a 0x2bc1ef800107d2 0x1ffc34b40af843e) (w 0x219c114850c82cb 0xf3c1e142198b12 0x248c269857e843f 0x2c41058838849b))) (q (q (w 0x2334193818e8513 0x1fb204dc09b121e 0x2a84333418f83e6 0x1d7a146c315062e) (w 0x1722149c75d0f12 0x13c214fc5b5087a 0x3e433c42a1865e 0xccc29742c781de)) (q (w 0xe9c1d289ca8597 0x9b430e8202859b 0x12540ca42cf8b22 0xb461ce80a4832b) (w 0x1782178c9d514a1 0x26e2199c5bb094e 0x10c022430b8616 0x1161a48a748087))))) (q (q (q (q (w 0xcd61fa84710f45 0x99c06b80d10a69 0xcf62b1895a866f 0xaa219fc5850d89) (w 0xfec483435184ce 0xe9400a435381de 0xa7c180896f097e 0x54455e83070b96)) (q (w 0x119c37886ff1286 0xdbe1ef8a40802b 0xdbc00ac0150df1 0xd0e241834286ef) (w 0x131a1bfc7bb0ced 0xe662f5816d10ae 0x29aa1cdc5eb1441 0x126c261439d8bd2))) (q (q (w 0x5840da8008873f 0x58655e86f88013 0x26d21d3c47d0592 0xd2c132867b07ae) (w 0x10e43f383fb0c06 0x3d41dfc6a3086a 0xce449643a7874e 0x134428b889b06be)) (q (w 0x48c4f686fd1036 0x11840a888a50e0a 0x1bdc1f482c90df2 0x22941c243c3874e) (w 0x119c0a883a70dee 0x1f6a1c2c2c90df2 0x165c37d83c3084a 0x1eac3d485a70dea)))) (q (q (q (w 0x1be41c288930b46 0x161c16742c98592 0xd3c24b8a96859f 0x27242c282ca870b) (w 0x126c29c80fb13d6 0x2341c2844f0d46 0x1bd2165c6f901f6 0xb2438180af001e)) (q (w 0xb2e37c82cb0dee 0x6c07d849b136d 0x1be41658735001e 0xb2e0e282c90e06) (w 0xb2c38281d70de9 0x1a8c01742cb801e 0xbe07982cb0daa 0xbc13780fd0999))) (q (q (w 0x164426640fd836a 0x40c01781b50456 0x61403c88428207 0x7dc07e81030cf6) (w 0x1bda03cc1b50d46 0x11f42188339085a 0x384034884d0fd6 0xbcc0da8919055a)) (q (w 0x152c01786a300f2 0x3c00d4069805e 0xb2438186d50a36 0x279c2f2407980d2) (w 0x113a07ec58b07ce 0x152c12e85eb0e56 0x80c433884e8207 0x155c26a81310b3a)))))) (q (q (q (q (q (w 0x141c2d888d68263 0x109c23e84810bca 0x4c437a83e908c2 0x40c19c86f901fa) (w 0x1a8c225854b12d6 0x135437b802f0dfe 0xf0203cc0790df6 0x1e4034802f0956)) (q (w 0x64a017c02f05ea 0xc9c4d48ab31496 0x21ec0b240698706 0x3cc1df40798672) (w 0x3f616484010036 0x11f424d80a10df1 0xb24200801b01fa 0x3f60aa87e88037))) (q (q (w 0x1fa41538137077d 0xb3c38080c90dee 0x1be407e868502a6 0x1b543f080a91556) (w 0x3cc00d851911aa 0xa4416487030d46 0x7d200dc02f0dfa 0x1b541d980b308a6)) (q (w 0xbc37e851911aa 0x15fa054c2c90e06 0x2ce26889051276 0x2cc37d8a430765) (w 0x272c37b80a90842 0xbc37e85d505ba 0x6c37a862b0b66 0x11f40ab8ad68153)))) (q (q (q (w 0x258437d40b38f0a 0x117423783b3132a 0x1bc437f881708a6 0xf7c05985d10b66) (w 0x1bf405485450a86 0x2a6017801b0dea 0x1bdc064c4831579 0x3f600d86f50c56)) (q (w 0x3cc07e80a90df1 0x3f61bb87048153 0x18425f40a98152 0x2562081c46700c3) (w 0x1b543f087f901b2 0x2a41fb82910d46 0xd6a098c01b0dea 0x4de568832d0776))) (q (q (w 0x29ec0ad84250d09 0xd6c48d867b081e 0x57c30186d5026e 0xcc41fb86a30672) (w 0x6c37a80a907ea 0xe640598704826f 0x1a14156815b05ba 0x1bec32b84250336)) (q (w 0x164c35186030de6 0x4dc1fa833107ee 0x2a401786fd0262 0xb24381801b0dea) (w 0x4c60b0802f81e6 0x1bdc098848301f9 0x6c37a80a907e6 0x171200dc02f0df2))))) (q (q (q (q (w 0xbe23284b7070e 0x40a054c2e30bf9 0xf7c05940fd82a2 0x6c37782e5002a) (w 0xa6a00ac3770e0a 0x68c28c86431336 0x444147401b85ca 0x12744c540b385aa)) (q (w 0x2542ea41318926 0x6204ac2e50346 0x287a09bc13f05b2 0x1ec161413f8b0a) (w 0x291a0afc115022e 0x19ba0b0c2670562 0x172c0b2c4e30716 0x3342028a9905da))) (q (q (w 0x118446088a70aea 0x6a20fac25b019b 0x96c20e82990446 0x7de25187e68353) (w 0x36c115c4730f8d 0xb2e1a489be8593 0xb3e3ad80af0e99 0xb664c580af1511)) (q (w 0x14e02980510555 0x1d12198c4911441 0x9fa1bbc753015e 0x12a438d43858416) (w 0x1c3c4fe85410bce 0x17b43868a6b09aa 0x22440c0438794d6 0x153c1db83868717)))) (q (q (q (w 0xe66305801c870f 0x171a1c3c393070d 0x10435543a78aee 0xe9e1d3827a8083) (w 0x58e0b184530915 0x1c1a0a7c14f1359 0x1d041c3875d02ee 0x29a21dbc70f0e52)) (q (w 0x22d44b380090abe 0x9d4037842302f6 0x1aec3878387056e 0x1c3a004c3b70dc2) (w 0x22ac3a0406f8a06 0x84c3ba417b81ba 0x5ec2cd82670566 0xb6c3b385b300de))) (q (q (w 0x1c3c00480150566 0x5ee469874080df 0x3540bd42b781ba 0x14ac47d82b70cf2) (w 0x1bc13382b30b36 0x5415982db0ece 0x2032004c70f0012 0x169c2cd801510ba)) (q (w 0x1ea438583870e22 0x3fc333406f8bda 0xace51e800882f7 0xacc2fb806f0dad) (w 0xf5c0c040098012 0x1440bd406f879a 0xfec02a866682f7 0xb2c0bd84370b1e))))))) (q (q (q (q (q (q (w 0xd24252806f133a 0x76c4ce40558e1a 0xfe42808a9d00de 0x2abc21985ad0b1e) (w 0x1c341a480550872 0x2684064871a80ab 0x2202ac00900aa 0x15602a847d157a)) (q (w 0x2e409d406f903a 0xae400488c501f6 0x231402a40b980aa 0x16640eb82528277) (w 0x4ee02a813b0012 0x2e412988ad0eb5 0x1543d382b9115e 0x1bc2f3813b0012))) (q (q (w 0x200400a880b0013 0x40a02ac8010e62 0x20543a6406f853e 0x282400a40b980aa) (w 0x1dc405c88010dda 0x1543a6803512fe 0xee41b040558012 0x29e205cc35f0a22)) (q (w 0x119c3a04103843a 0x16bc40a88170bda 0x9c2ff413b8582 0x9ec053812101ca) (w 0x211c14c894b04f2 0x5ee12d8291000e 0x4ec0c0c2db00a9 0xc7c00a413b8582)))) (q (q (q (w 0x16cc1f48a2683b7 0xacc26d88388567 0x19a41888a268567 0x168c01582b30a3a) (w 0x243b081c509ee 0xb6c02a85b307d2 0x17dc3a781db0582 0x205c0c0402b8276)) (q (w 0xac09d82c108c2 0xb942ec84328057 0x6060cd881e8277 0x216c070819b1361) (w 0x57402a41db94e2 0x14320aec8b30b06 0x22cc2c1825b0302 0x27220c0c00902ba))) (q (q (w 0x2b1418a80ef0bb2 0x15042b0813b0a12 0x21e40ae82e50302 0x22cc2d785830b0a) (w 0x2418f80150582 0x152015c0ab0056 0x4ee091800905ca 0x520aec8010029)) (q (w 0x1b8409d88011406 0x280a0c0c0090056 0x1b72004c0090276 0x1ea402a82b391a6) (w 0x60400485ed0246 0x29cc00a40098056 0x260c080090057 0x280a02ac0f51281))))) (q (q (q (q (w 0x20f42e3412385ca 0x4ec50c80088303 0x24417b81448013 0x51641989be8277) (w 0xf541e587ad09f9 0xb6e00989e8856f 0x146028805b0171 0xe6202dc01905b5)) (q (w 0xaf400a40b984e2 0x205c095827a84e3 0x10d215ec25b14b2 0x1bb216dc3fb01fe) (w 0x2a202bc6e100ae 0xcb420440a985be 0x2ad4299865085ef 0x3040638a9b0bf2))) (q (q (w 0x202c2e585750b6a 0xc4612d8a990b92 0xc442e483a3091d 0x15b42d8886c863f) (w 0xd1402a43878bba 0xd162e88a1880ab 0x293a1ccc4b50b8d 0x756370815703aa)) (q (w 0x2fc3fe80410dc5 0x8ac007801500d2 0x1e1453282e70592 0x128424a86ed0c42) (w 0x1b9c36c81d508fa 0x125c04940418dc2 0xe0c2e084d680d3 0x964156873303f6)))) (q (q (q (w 0xb7413f827b02de 0x202c36b81070602 0x2fc18783730012 0x5442cc83f314b6) (w 0x7560eb86dc8127 0x24e18786ed0126 0x26cc49f84e50cb5 0x1bb40ea83f3064a)) (q (w 0x24e0498015061e 0x286450085e714c9 0x27341f88213031e 0x242d187ab148a) (w 0x63e3e680150b32 0x1b5a0eac467114d 0x2b242fc861302fe 0x1b9437386d90972))) (q (q (w 0x31c45286ed0012 0x296c1f384670182 0x16641c080bf139a 0x63c0a886df03aa) (w 0x273c376417f8126 0x5fc36e8461114a 0x166c0a880930dbe 0x5fc36e8acd002a)) (q (w 0x5fe186842a8127 0x24c09480550c41 0x15441998620831f 0x7ee42a86d683ab) (w 0x52109c8a50dd9 0x2a1c0ea426b84d6 0x54436f82130bce 0x24e049818f08ce)))))) (q (q (q (q (q (w 0x12d20c7c5ed0f51 0x137c18385c7040e 0x4be236812e83ab 0x520c1c1830029) (w 0xa2c00a4213857e 0xa3e14780148517 0x5206dc0db0029 0x9d406f4285850a)) (q (w 0x346068801481bf 0x5206ac0d50029 0x37400a40d781ae 0xafe2cd801481bb) (w 0x52186c5a10029 0xaec00a43738b3e 0x6260c480148577 0x52157c2af0029))) (q (q (w 0x99c00a42b18562 0x9a6134801484cf 0x520c5c18b0029 0x9d416141918322) (w 0x64e13a81928587 0xb5a0ccc2750331 0x1e8c00a42d784ea 0xe8e29580148703)) (q (w 0x521dbc83b0029 0x221c00a43b991e6 0xefe46f80148777 0x521e1c8f50029) (w 0x279400a43cd8f3a 0xfb64d5801487b7 0x521f8c64f0029 0x26cc00a43f78e12)))) (q (q (q (w 0x101e2aa801487fb 0x52207c69d0029 0xb5400a44139206 0x1086300801485ab) (w 0x52174c2e90029 0x29b400a44238eea 0x10c613a8a38885b 0x52001c0030029)) (q (w 0xcd400a40118022 0xd461a88014866b 0x5219fc33f0029 0x2cc00a4337866e) (w 0x5860b080148167 0x521aec35d0029 0x9d40af413f827e 0x9d6164801482bf))) (q (q (w 0x29200ac63f0029 0x243a240a587ba 0x1b41ae42c98e96 0xa821eec1170236) (w 0x119c18842a189aa 0x120418f84b68623 0x119c2e485270622 0x281a188c291000e)) (q (w 0x12ac208431f8932 0xa3e158828e8823 0x27fa21ec0ab0519 0xc52220c34b138a) (w 0x110e56880d30156 0x2b4406980ab06e1 0x8ac1ea83250882 0x27fc08688c6864b))))) (q (q (q (q (w 0xfcc09b84430626 0x2ac0698ad1064a 0xc4e0558312821b 0x4dc20a83d5865a) (w 0x4de19283f3021a 0x12443f380b508a1 0x160427d8137003a 0xfcc192810d082e)) (q (w 0x7407f879a816b 0x3fe05a847308e2 0x24ca086c3f309f5 0x4c18a8a91102e) (w 0x3fc086801903fe 0x2d4229847108e6 0x11740e340b587e6 0x3fe40b89110f0a))) (q (q (w 0x3fe07f846f102d 0x43614a857b1259 0x241c19c8a5f0f1d 0x4de2f5849911f2) (w 0x2c20e3c78f0869 0x7fe0b881cb0412 0x8264f580fb027d 0xc96158826711b5)) (q (w 0x14da086c1a30219 0x105e2e485c7071e 0x1b7c0df88c50e19 0x1d44230848a8883) (w 0x1b7c2cc85970e7e 0x97c3ec44418882 0x1ef43ab81a50046 0x1e144ca82fb03fe)))) (q (q (q (w 0x121432687b50966 0x205c1c78457015a 0x11043ac85190162 0x16cc36f87210eaa) (w 0x48c007870c8047 0x1d4c460873f0dbe 0x1c32011c5b30046 0x1d4436f8a09147a)) (q (w 0x1d6401587590bee 0x6942f68a6a834b 0x75c39f41a58eb2 0x1d640d2874f102a) (w 0x97e054861e83ff 0xb040ff89ed0eb5 0x273c3ac41ff8eb2 0x11060a5830685f7))) (q (q (w 0x1b7c0aa868f048e 0xbec3ad444383fe 0x1d6415c89ec85f7 0x1114504870c888b) (w 0x8c3ad86df0ea2 0x11160ff81a50e9e 0x118445381d11519 0x1d3c01182fa889b)) (q (w 0x7fc2228597034a 0x283c38640238eb2 0x69636f825904ce 0x110c1ee83db1005) (w 0x8e3ac80230426 0x7a20c8c1911005 0x1fd40dd41ff8472 0x1a3c3a783ff011e))))))))) (q (q (q (q (q (q (q (q (w 0x52c0a6815105ba 0x200c0ff830705fe 0x10fc0c580d706ba 0x10fc0ff41bb881e) (w 0x77a0ffc18b081e 0x1a3a124c2490b9e 0x1adc070824914fa 0x101c386840f087e)) (q (w 0x6ec145826904b2 0x9260ff818b06e6 0x7fc12484410225 0x6ee207843f0376) (w 0x1d4a0ffc00d1005 0x38433281a50542 0x6ec0ff835d0516 0xd74145826b06e6))) (q (q (w 0x6460c8837303fe 0x28c089808f06b9 0x1a3c0aa83e300fa 0x1b7c1838239048e) (w 0x2a52051c1910376 0xd720c8c1910296 0x646051819100ce 0x28c0c8814d0d1d)) (q (w 0x12c13180e88147 0x1464086881f0536 0x18bc0a486150346 0x1204037404b85ca) (w 0x1be36f86e10972 0x47c0b386030db5 0xe541da805a81d3 0xcac2ce84eb06be)))) (q (q (q (w 0x59c30183f50b1e 0x28fa02dc0e9023e 0xee41d98453095a 0x137202dc32b00b6) (w 0x276c27740e980ba 0x54436c806e823f 0x12c4233806f8dc2 0x1d8c01c84ca82cf)) (q (w 0xe61e88159093e 0x19b20acc5eb146d 0x1bb440b846f08ba 0xc0412282dd02b2) (w 0x1b64373814d14fa 0xe601c86830742 0xe601c84b10081 0xe4370841f02cd))) (q (q (w 0x205c51286ec8083 0x1b7c01c86e108ce 0xe9455e40398082 0x17242da84bf01fa) (w 0x165c46281fa8083 0x131456082b681fb 0x2340ab849b0f72 0x1b7c3c28a6501f6)) (q (w 0xe436e869f015e 0x1b820c8c6eb0b9a 0x1b742d981911182 0x28436e41918072) (w 0x3f40c841a58072 0x64624c8a2081fb 0x6ee3e984591319 0x69437085eb0321))))) (q (q (q (q (w 0x1baa0c8c0fd0dda 0x64436f80af073a 0x3f437681a50dc2 0x1b8207ec0390dba) (w 0x59e36f80af02ce 0x9920c8c0390565 0xc41af83630722 0xfe42c7858509e2)) (q (w 0xc5a018c69f065e 0x1a7c1fd8031126e 0x1bb43cb80fd08fa 0xe436e81670322) (w 0x24c1ce86e08063 0x1bb2018c0310dd6 0x1b7401880fd91a6 0x12420e40318072))) (q (q (w 0x15dc54c4049908e 0x69642586d682cf 0x12c4018803908e9 0x7fe1f4828283f7) (w 0x1bac2cb88d300ad 0x1b8401c86dd015e 0x290c018405783f6 0x7ec37083570063)) (q (w 0x1bb40ab831e848b 0x1b7c0fd86e10062 0x26e2018c24500ae 0xc401c814113c6) (w 0x172c1d48a8c80af 0x11ec376414188c2 0x2b3446982bf0426 0x107c03780af0dd6)))) (q (q (q (w 0x1be01c86dd08da 0x7ee205857d1175 0x24c3708acd0055 0x15a049c0390dba) (w 0xc444483490596 0x24c375806f0dbe 0x3ec48a86d680af 0x38403786df0b92)) (q (w 0x222422984d1026e 0x12641e08a210dca 0xc437181910dda 0x24c375806f0dbe) (w 0x1edc19281a48127 0xf9c3cb80f50dda 0x118c03786df080a 0x1bb209bc0390dba))) (q (q (w 0x1e842a081c7068a 0x10e419c83490dca 0x11f41e2805701ea 0xc437180a1097e) (w 0x1b74231806f0dbe 0x24c37081510072 0x1b742f580fc80af 0x274202bc0570072)) (q (w 0x172405084bf0b6a 0x1c5c09b831d0322 0x15c370846302a2 0xc437186d90dce) (w 0xc603780390dba 0x4fa01cc3490465 0xe0427384150e4e 0xfda02bc16101b6)))))) (q (q (q (q (q (w 0x1be06d82670562 0xb342a184890759 0x3f617480308127 0x250c453809705d9) (w 0x4de17280b6812f 0x25a09fc4610e15 0x96c54c884705c6 0x586226874c812f)) (q (w 0x1c3c38580af0e19 0x6961a48a908323 0x1c320e3c0cb03f5 0x25120fdc0a30562) (w 0x7a4018424582aa 0x62e0c5803083d3 0x926068826b0515 0x104a09ec58d0279))) (q (q (w 0x23c39c426381f6 0x35c03b8118811f 0x198428d800084cb 0x16c3a042698cba) (w 0xace28c80008507 0x1c42035c06b0061 0x119c2e542b780b6 0x7960f28030859b)) (q (w 0x4f620f84470279 0x211a174c99112b9 0x5dc0c041038206 0xbee0a886788303) (w 0x1a3c34c80af0d19 0xac40a58308863b 0xd74057871e8613 0xdd421e837b085a)))) (q (q (q (w 0x35c06883f106e2 0xc242dc80ab0522 0x54419143098562 0x52c06b811300e2) (w 0x1c607983090562 0x53434882b11529 0xc96184814b01e6 0xc94068806705f5)) (q (w 0xc24158814d0d22 0x8ca038c15100e2 0x3d413942fb862a 0x4c624c813084e7) (w 0x2ca184c2b1066d 0x148428f40b38562 0x69e2a281a6864b 0x1f42195c523105d))) (q (q (w 0x145411e432f91e2 0x2b62d980ac847b 0x12049c33b0125 0xb04018400582ea) (w 0xc2160c5af02eb 0x614018425184a2 0x60e0c18030830b 0xc212ac2550061)) (q (w 0x1ec018424b8496 0x1fe03f803080f7 0xc203ac0750061 0xad401841898312) (w 0xabe1578030856b 0xc20d7c1af0061 0x6dc01841b18362 0x6d60da8030836f))))) (q (q (q (q (w 0xc20c3c1870061 0x6cc018418d831a 0xaee15d80308367 0xc2138c2710061) (w 0x77c01841e183c2 0x79e0f3803083bf 0x6f2018c1e30061 0x7140e041bd838a)) (q (w 0x64e0e281928383 0x12a0e2c1c50585 0xdac558404b84c2 0x198c2a08231037a) (w 0xc644b5850f0a16 0x2ada0f1c317062a 0xc4c18a879303ae 0x19841b8837506f6))) (q (q (w 0x14c443e41d780b6 0x68c1b9829909d6 0x2ac40708667130a 0x75c33184ab0876) (w 0x19843c98ab708c2 0xc640f1867500b6 0xdc418b83150626 0x13c20ebc37506f6)) (q (w 0x11340f1c3730316 0xe62161c3190626 0x5c278853102de 0xdec16186610b3a) (w 0xc6418981e306ea 0x5c1198678802f 0x64a00bc31503ae 0x165c2fd84f1042e)))) (q (q (q (w 0x85e03f835e83af 0x1992161c3150626 0xc5418b800104e6 0x14640f1865c84e7) (w 0x19d418982730a2a 0x78e18c831513be 0x19d428a844d0cb9 0x78c18c831513be)) (q (w 0x1974504828c84e7 0x433280170586 0x58a0f1c1e304e6 0x19741dc82170a2a) (w 0x19d40f1866100b6 0xc5c18c831313be 0x106c13f41e3862a 0x2ac161421785da))) (q (q (w 0x146c02d865c84e7 0x172c20d83a6851b 0x85c0b784f30a62 0xc5c0b1865d0b3a) (w 0xa3418c83130156 0xc5c20c421784e6 0x85c18680db0156 0x2ac17d42178626)) (q (w 0xa3626c82690cca 0x7a161c273042e 0x198c21e80730c5a 0x1994161867903c6) (w 0x85c18984d904d2 0x7e13980ab062a 0x14c44b588590cc5 0x118428c84eb0cea))))))) (q (q (q (q (q (q (w 0xb6433286790002 0x7c32e8373002e 0xdc41bd837504e6 0xc6418980ab062a) (w 0x198200fc2170cc2 0x197400f8217089a 0x1994055801680e7 0x19740398679015e)) (q (w 0xa3400bc2170cc2 0x50433c4073842e 0x85c330801700e6 0x23aa00bc273003e) (w 0x282432e401f82ea 0xae4109866703ae 0x5c39c83190626 0x205c331407384e6))) (q (q (w 0x7e433084610bce 0xdec189831706e2 0x16bc2f686790156 0x5e00b873900e6) (w 0x152c48483150a15 0x732039c6630632 0x73613c83210afa 0x12fc1d2829f00c1)) (q (w 0x75e03f81e680c3 0x7920f1c07f0061 0x26720fcc2b500fe 0xad4552421787be) (w 0x9ce0d9801684d3 0x268a052c2550149 0xa3650b82798a96 0xa7e128824b0405)))) (q (q (q (w 0xd82161c00d05ed 0x3dc00b42d980fe 0x5a17bcad30236 0x46a17dc2f700d6) (w 0x3b400b431380f6 0x5a07bc0f7062b 0x58a18cc0f101d6 0x271c0e043218a36)) (q (w 0x15ec41585e4866f 0x68c22d892d0a82 0xd160ba88e88677 0x14421abc5e70581) (w 0x79a1a6c34d036e 0xc1c47182390366 0x1aec16188770232 0x16b21aec2b500fe))) (q (q (w 0x2acc0c9427184e2 0x6cc47181188327 0x9b414f435f90ee 0x9a615a826903ce) (w 0xbda193c3271045 0x62414242f795ba 0xafc138428581ae 0xdae1fd83b084e3)) (q (w 0xc404f82150331 0x26f412a805900be 0x70202cc00d07c6 0x1ac471409f845a) (w 0x79210ac1170236 0x79a1b8c1e90a8e 0x8d615582a9046a 0x9b415581af0405))))) (q (q (q (q (w 0x7a2179c73d05e6 0x9bc139437584a2 0xdc21bdc7b30f62 0x1024019803d01e6) (w 0x5d4004841f001a 0x1ca4185403380fe 0x1fc00483930366 0x17c2b28360807b)) (q (w 0x7940f4803d06e2 0xb0403f81750012 0x8340cc82708583 0xc0c1aa805f03ce) (w 0x1fc0ba80091372 0x260408c42718582 0x462185c0db0607 0x79c0e180f11476))) (q (q (w 0xc2c0cc81f3041a 0x24387834504e2 0xcc160807f02ea 0xf411a4199883e) (w 0xcc160819910ee 0x107c35d817500fe 0xf656687408067 0x1a420ccc8af02ba)) (q (w 0x216c10941f3846e 0x66415c870f0346 0x8de004875f0066 0x8de11b85d30ecd) (w 0x1c3c11b8a090eb9 0xcc0cc82b90426 0xc84186806e8067 0x1c3c079805b0eba)))) (q (q (q (w 0x1d9400087410d12 0x52c1ae406f8066 0x3cc15a8741042a 0xcc3b2800109ee) (w 0xc020ccc06f083e 0x209c34b83e30646 0x14fc2a0828300fe 0x1bc0cc870f05ca)) (q (w 0x1d042d985cd0bde 0x1be01987650002 0x6660f382c306bd 0x12f4049846d03fd) (w 0x16c3a085150b66 0xcc3b2806f0f8a 0x62c203406f89ee 0x1c940fe80b68127))) (q (q (w 0x1bc3af81b5056a 0x5c0768868816f 0x1d020fec06b00ea 0x1d7428d80010006) (w 0x1d7c05b86bb0022 0xe019876500de 0x7fe001805b0079 0x146c0bb80010399)) (q (w 0x16cc2e485c7071e 0x8540ff875c842b 0xcc3b280b70006 0x2de172804c8007) (w 0xdb413080ad0c69 0x1f0c05d8487049a 0x13643b0872505ca 0x74c2d988d700de)))))) (q (q (q (q (q (w 0xc387828307d2 0x14b4299832a83a7 0x7b62d9853f03da 0x2ec29f80ad0291) (w 0x12240f682e50b66 0x74c3ae87c3090e 0x16cc03780030e1e 0x1ec08940038e4a)) (q (w 0x8ec34880e10576 0xbfc0a5814d1292 0x1be38782e30602 0x2fc06d88b10e81) (w 0xc14887808293 0x18c2037c14900de 0xbfc31289d50206 0xb8c12d8a030092))) (q (q (w 0x5360da81e68207 0x6340d9896d05e5 0x1d740f481e7030e 0x1ec0a6875f0cfe) (w 0x88410e823f0d22 0x74e15a86bb0472 0x29dc00b80750225 0x1ecc0d9825904de)) (q (w 0x52c16e80f30556 0xad40e9830705fe 0x112c44b8ab68227 0x1d7c26a854b0706) (w 0x414141d38a32 0xcc3b281d303db 0xbb20e9c0030ece 0x1d740e9816f1436)))) (q (q (q (w 0x74e17f82dd060e 0x88c0e9851b10a5 0x1c3c089823b05fe 0x1d94392806f0206) (w 0x1be00187670066 0x1d0403f814d0331 0x1d9420f86bb0002 0xbca081c2b50066)) (q (w 0x7a40c3818d062a 0x6d40d987c500fe 0x79a089c2b50d76 0xad4081811303fa) (w 0xc3b380330eca 0x20e40b781e28207 0x75c081870f0576 0x5240c483028227))) (q (q (w 0x1fc0f4816f1072 0x25c09581d4829b 0x227c0bd80e5156a 0x53415d825b1016) (w 0x1c3c089819b1296 0x25e3b087250206 0x95411c8a7d0d21 0xc843b24097812e)) (q (w 0x1d72081c7410066 0x25c081811380b6 0x9dc1c641038e82 0x219c426414d82e2) (w 0x1c3c19281b9040a 0x170c0a6883904ae 0xbfa0a6c75f0d76 0x5c40e4800503e2))))) (q (q (q (q (w 0x11f40a683990a5a 0x221419c8469084e 0x7442a5836912d6 0x146c28c875d0ebe) (w 0x40c00083e9018a 0x1bc00187670ec2 0x160198765012e 0xd9c55b822d112d)) (q (w 0x13543f7890d037a 0xdcc2a583690022 0x146c28c875d0ebe 0x1d9404b80030ece) (w 0x2c30741038066 0x40c0f6400b819e 0x53600280330eca 0x156a0b8c0030f01))) (q (q (w 0x1ae44cc894b08d6 0x1c943b681710346 0x1d9404b806f0006 0x1d7400281030066) (w 0x15a4090417b829a 0x17c407280430536 0x252c067860d0c22 0xb744c888e48087)) (q (w 0x38c312847d0856 0x684005888d07de 0x1432005c0430336 0xa40cd84e9099e) (w 0x1e02014c17908d6 0x1d7c2a580290016 0x40a6875d02f6 0x1d8439280050206)))) (q (q (q (w 0x1d9404b80030ece 0xc6c1dc40058066 0xb7c0ce817909d2 0xfbc14c829712c2) (w 0x15f42ba83e70af2 0x43a087610e4a 0x1d9a005c0330eca 0x25d2014c00304f2)) (q (w 0x25c416e829b0336 0x10a419c847d0052 0xc3b3800b0856 0x2e0b88103012e) (w 0xa652b84250d21 0x9044c3812106f1 0x2c07080288087 0x2e0a480970ebe))) (q (q (w 0x15244c080210ce1 0x1ae44cc894b0052 0x1c94005876d0346 0x52404b806f0006) (w 0x2e0b880330eca 0x66c0d183690ebd 0x1d0400581128043 0xcc3b281030002)) (q (w 0xa61c783248017 0xe9c453878b02ee 0x14005827f0f7a 0x792002c06f012e) (w 0xd2c471400b846a 0xfcc1638397086e 0x181a019c0330e9e 0x152c1a6406f8946)))))))) (q (q (q (q (q (q (q (w 0x33e0d881aa812f 0x5a071c1a31089 0x4e0098019003a 0x82200cc2471025) (w 0x26400b401d8612 0x43c1b840999352 0xca423c806f0fce 0xd2c1d88a0b12ce)) (q (w 0xf7c24c82d900fe 0xdfc11e406f86a6 0x862072c6570f42 0x152c081c19f0422) (w 0x44e24c828c821f 0x4c1ec853d0ad9 0x5a089c113069e 0x9bc0a4c06b00ea))) (q (q (w 0x3b406883a2829b 0xaec1df82fa82e3 0x35c139417984ce 0xaec0b883a30842) (w 0x6cc084835082f7 0x143a74109855e 0x1c2c000870c830f 0x66615783ec831b)) (q (w 0x5ec0b8810b02f1 0x24e15a83730126 0x42e38e84670081 0x4a051c2bb0145) (w 0x5c62f581590666 0x10ca0bcc5410bc9 0x1134388417b8b16 0x7dc009419d8282)))) (q (q (q (w 0x6a20cfc05501ea 0x1bc26541a181c2 0x2ac1ef85eb1442 0xc941d3406f8932) (w 0x54408541ab8f16 0x2b340dcc7410217 0xdbc0dc41c986de 0xdc40c4801683a3)) (q (w 0x74e15d80f901de 0x74c08c80bf02f9 0x1c3c09f807f0576 0x5f60c18374827f) (w 0x4fe0e48199027d 0x10443cb826506d5 0x1020c1c2bb01ea 0x666148800708c2))) (q (q (w 0x1fc15d81d30235 0x46e14881990296 0x72408d86bb0305 0x27d4072411b827e) (w 0x250c25f896f0636 0x5444a78461151a 0x1fc051875109a2 0x1d543a981c90b9a)) (q (w 0x396000811b0e9e 0x2ac24c801d1545 0x46e03780e4803b 0x17ac505807906c1) (w 0x1fc051875107be 0x39408d87530002 0x60a03cc1c90002 0x47a051c1c90156))))) (q (q (q (q (w 0x119c072c8850636 0x10208dc18b030e 0x1f14020c46702a2 0x222a08dc0070236) (w 0x1f142338a1100c2 0x72408d80710126 0x392030c0a300f2 0x1d440c5809388da)) (q (w 0x18405783770a2a 0x1860e480790146 0x1e6151820f03bd 0xdc2051c0610371) (w 0x265a02fc1e500be 0x5bc0c587430a2a 0x282c16c831b00be 0x1843a280a307be))) (q (q (w 0xedc0e482bb00fe 0xa0431140618392 0xad40fc81e7041a 0xc5a051c1b500fe) (w 0x23e40a283fb00a2 0x1464668349034a 0x5a409e89dd14b9 0x152c515809700fe)) (q (w 0x1844ae858f0692 0x7d4051819c81cb 0x39403080ab030e 0x84417785de8147) (w 0x17ac2a583df021e 0x28e05580610146 0x46e08e80eb0291 0x47e12581b103cd)))) (q (q (q (w 0x1ca09ec1b510e5 0x33c22582030172 0x62c1b982430542 0x25c2e684d5002a) (w 0x10bc23e8abc802b 0x1fc0be811f0406 0x184055854b0576 0x1ce07281870146)) (q (w 0x23fa00ac0ab0029 0x17ac1ec85670a62 0x97400a86a90026 0x1cc05180610a96) (w 0xa7c43040158372 0x128421786c1134a 0x1ce2f5825d0a96 0x560558061002a))) (q (q (w 0x10e42c583390675 0x3140b54097886a 0xab411881c08147 0x25a05cc0e90bca) (w 0x164c05c409781c2 0x17e44a1862e818b 0x5e2051c04f0146 0x68c14d8a1305ba)) (q (w 0x23e42c580b8819f 0x33a05cc499120e 0x5ea04bc519012e 0x146432080970672) (w 0x27ac0628438812f 0xfac3ae40c581f6 0x33e28c851b0ebe 0x39638983eb0e21)))))) (q (q (q (q (q (w 0x2a02059c0b30da1 0x107c059895d0b1e 0x163c48640b3802a 0x3a61b9819f0f2e) (w 0x1344113886303e1 0x24e438980e90e22 0x250c07a86390b9a 0x3a62e6896508c2)) (q (w 0x24a40ee802502c9 0x88c16981cb039e 0x80425c81f1074a 0x3a403884bf12de) (w 0x542e68a111286 0x2b3420f893908c2 0x146c05980e481d3 0x5416e80e90a32))) (q (q (w 0x243400940b3959a 0xdcc44b834701cb 0x1c442a5896b09aa 0x63428c851b0e26) (w 0x2cc16e83b7002a 0x17345668781159a 0x3a607d828e8167 0x2a3209fc0a912d1)) (q (w 0x4b20a2c46106ca 0x134432b81730c76 0x4b60d186b91332 0x25c42a0891f0ebd) (w 0x5962d885730bca 0x17242e384690649 0x2a4335841682d3 0x152c17440a98ec2)))) (q (q (q (w 0x1c0dd89990ebe 0x1d8417182df0522 0x12ac0b280a90d62 0x2cc00a82dd150a) (w 0x1d3c0678a850e9e 0x2a140028a85002a 0x82c01081ca8153 0x5944b085c70eba)) (q (w 0x54000874f0956 0x1d741f581868043 0x146428d875f019f 0x84054416b802a) (w 0xb740598a8502d6 0xc1c26485c88043 0x4c054c3d90b62 0x17ac24c85e10b76))) (q (q (w 0x8416e80b382b2 0x5c4054837c82f3 0x842f582dd0942 0x2bc0bc870d0153) (w 0x40c16241718042 0x40e1ef85eb0a96 0x9441a880b027d 0x1ae40e580470af6)) (q (w 0x204c0d1864109fe 0x29342a0854b06ee 0xb7405987550942 0x5414880070bd6) (w 0x2ce01080af02e2 0x16042c485bb01c9 0x126402885e10da2 0x5642f580150156))))) (q (q (q (q (w 0x144081837680a3 0x14600a80ab0a32 0x3962f584990aa5 0x68c0e5820b11fd) (w 0x64425086c106ee 0x2cc10280e50152 0x8425885eb00a2 0xbfc00a80ab05ba)) (q (w 0x21f443a83248043 0x2a61a9809880a3 0x250c2fe866b0289 0xedc38740b388c2) (w 0x8ec1208acd0166 0x136449c8021002a 0x19540a883c881cb 0x2cc4a186a5130e))) (q (q (w 0x8ec123893908c2 0x100c13f41038482 0x1d7414981770916 0x4fc17a80e8827f) (w 0x8400a81030e1e 0x5041db40e581ca 0x1d3c11d82410166 0x449c80e5031a)) (q (w 0x2ca072c021002a 0x1dcc059c23b0482 0x146428d875f027f 0x396010801501ca) (w 0x40e00a81030041 0x15dc2be826100a1 0x5a4255816480a3 0x50612082dd05be)))) (q (q (q (w 0xeac130845900a1 0x504071810d052a 0x68c3b08291000e 0x4b2028c2410c36) (w 0x1d3c30d80510d4a 0x408187610ebe 0x5407280210b9a 0x146c09f816a80a3)) (q (w 0x8400a80510a32 0x1161f1804480a3 0x1d3c01082470d22 0x40c00a80510002) (w 0x118449e80b281c7 0x5401080e30a36 0x144071851b019e 0x9740894051802a))) (q (q (w 0x1a1a059c5eb0a96 0x91c566801d0f22 0x7602880150042 0x17ac3c880970d29) (w 0x841238499002a 0x7600a8051003a 0x4c1ec846d070d 0x219c1168513069e)) (q (w 0x285c05985e30b12 0x2ac00e854b04ba 0x126401085eb0472 0xb44098401d80a2) (w 0x56c3e48a0700fa 0xf942f580af0472 0x5412385a3063a 0x56028801d0042))))))) (w 0x5600a87410216 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,123153825923159),(2,15033172055),(3,1491011),(4,2040039),(5,6789226069126456344616),(7,15503892663),(8,127008962437172),(9,14631420108),(10,140202766663801),(11,9798992004),(12,4464575966838652018696),(13,67103315660587294345584681),(15,16711950376),(17,14362280022),(20,4021840619162602684460),(21,16711950388),(22,62871780490838325389951121),(23,67076719624269),(24,792724804889280552),(25,9187487475984462020704),(26,139649050722388),(28,15503990999),(30,123159530176565),(32,794690),(33,14905446623357677412390),(34,15503909009),(36,34088551882759),(37,172883549220882921580418949849594584203305),(38,572015433637969982),(39,67),(41,855785096552194183),(42,1761487),(43,990909028292116532),(44,8412368394333375078440),(45,1876181),(47,69520577260744911948415016),(48,1148544363044741160),(50,9740317738225044078596),(51,12349218951),(52,1121520017039089871),(53,9195020328),(55,9408875429215654805544),(56,12281348129),(57,1148544913673306152),(58,9195003944),(60,3874408231249658874001166062125096),(61,9731907624),(63,1122344),(64,414377897109889029),(66,14698602646),(70,123709756727446),(71,9150242665829724356728),(73,15369273429),(74,572017632728244265),(76,125909182636178),(77,127008962781399),(78,15101100177),(79,1035932928863944745),(80,6510329941),(81,262471096758536963352227266564),(82,7563885725885284810792),(83,55528894382125),(84,140203102314711),(85,163),(86,1040431),(87,123703179010133),(88,1040492),(90,15101255893),(91,572015433637969975),(92,5172583969359257542092135320436777),(93,8187789357),(94,9150598491986426708088),(98,631424986385772045755894652969),(100,8523620439),(102,53332018634802),(104,10000425012),(106,117107988783156),(107,10000310324),(109,14295408692),(110,117107988668468),(111,954845044417790005),(115,136349576364152),(116,118210252169268),(123,12282159236),(126,1031427681042202664),(127,38387305946431646671061054),(130,1117010915222388856),(132,968374534258720808),(133,14227873876),(135,77380661425344374216720546),(136,100615448461398),(141,828750302501044264),(143,1040432680737505320),(144,1819512527802261548),(145,69822679785513),(146,123709488275639),(148,1794263),(151,46731391827980),(152,1148541615004549206),(153,7674638251220450508936),(154,123709756711120),(155,69825834008631),(157,9408839372927153684625),(158,9408879910273146044456),(164,9799016488),(166,100617327550504),(167,6510329873),(174,2039860),(175,74960116151608252793233461),(176,9371977430315809120309),(177,959323902012989481),(179,67626139557933),(182,1153045213960839328),(185,463926289976598566),(186,16711622696),(190,828757448319205416),(191,2150190460839210897409972111556612),(192,486445941139087401),(194,95118829854760),(195,15034138720),(196,90718635196456),(197,125905154768936),(199,16711950549),(200,7896161326732369723446),(201,76775275971131501166633001),(202,1153045214363558048),(203,8301967167362673287304),(207,17114521804),(208,25091328610893871687006314351854501892),(211,4685941425715099918383),(212,17614360195764928077464281604348329988),(213,3689691117453735985172),(214,1117016417612955768),(215,100617059360808),(217,100616522227752),(218,127005875298344),(219,127004801294376),(222,819750800901324841),(223,572013781216305193),(225,1035927981531652230),(226,1116994424627699753),(227,50583239688245),(230,257522056758416179544839233572),(232,17114497108),(236,55528894382121),(237,69823657405496341939281973),(240,828759099600830504),(242,828753601908244520),(244,828759099466383400),(245,114905475432480),(247,8302021209458690121872),(249,1008885487811149865),(250,53332018651189),(253,1031441968183820340),(257,102266259734690),(263,105016045478050),(265,16711622708),(267,127008694263944),(271,8781663611061588770958),(274,1148554259388268664),(277,123709353992340),(281,15101255878),(289,134155922612429),(290,999912929481638033),(292,1098979475155214388),(295,15503843494),(296,11879686184),(297,136903426236500),(298,11879456808),(302,140203236532443),(303,262473513798528459466831339524),(305,118209782341684),(307,12282388532),(308,7932924201697253851176),(309,12013690932),(314,123709353992244),(318,12349341831),(322,846777893941313576),(323,1031448024021835924),(324,69822679785517),(325,9002839868169239298100),(334,123707407655048),(343,101717106917416),(344,12416639028),(345,544992185599828009),(346,12416639016),(347,117110202990646),(349,12415565864),(350,8523276341),(351,16712114228),(353,1035945576334688389),(356,116556286443604),(357,127008023117957),(358,884833),(359,9371959417022582866041),(362,125906363392052),(363,1548341),(364,13960265768),(365,14899929235),(373,105015642783906),(374,6174449700),(375,140200551743650),(376,17614360247760827874246398087079804932),(377,77075810226505035684167720),(379,959367887981904008),(380,1013428126007877695),(386,14905446623357610328096),(390,16443416628),(391,17114800343),(392,436896996302168104),(393,828750302433910824),(396,1237124),(398,9150598488138068394000),(399,1153061707440644256),(400,959333247861825577),(402,4021840609816753848364),(403,15369609352),(407,1116974629257887796),(408,1153045214430716119),(410,123709756710964),(411,69521425950584441463431209),(414,1040455773166641329),(415,950360687451996212),(416,1468220762757849094),(417,69825498636335),(424,828762947891413044),(427,17114800168),(435,15503999183),(439,2089185),(440,69520023849405603923410984),(441,16443547700),(443,8486515701484524347494),(445,9408668240538688847912),(448,120960574963764),(449,15369609380),(450,59926940852244),(452,139654620708949),(453,68010194902612204447858742),(457,16711983287),(461,140202833854684),(463,1153045214430683344),(465,9002839870917078843444),(467,7248191508),(472,968383332164452484),(475,17114259508),(477,9002839868169843277876),(478,1035950524204638342),(481,1022418281489924148),(484,12396648917279309037584),(486,117112082309172),(490,117111210000518),(493,101165808263220),(504,81922609545268),(510,118211795263540),(518,391858251249393671),(529,12752183348),(530,335889),(536,9150404803663116795957),(547,15503909011),(548,2751725585),(550,125900591636533),(571,3837386691972967055367),(581,55531511652393),(596,69826371133527),(642,14905446627756126642193),(658,544994385696464934),(660,31435797989182994966487072),(669,14429618321),(681,9445881505702812680354),(684,1144045712428351662),(696,140752589668497),(722,9482747984896851370134),(732,123707407655060),(745,17114800357),(749,1810554),(761,53332153114644),(767,1823994134176776196),(769,116009349562505),(772,3350793),(779,212945636320753039272520499204),(780,1143996227424780340),(787,968375087236694163),(793,1819512527466643500),(795,954863736451006548),(804,3318087),(806,14942340130748496445506),(808,14610298737421724516418),(810,3318097),(836,4685941425714160394281),(843,1153052361793077452),(851,15503990919),(852,140203035205839),(853,32040260759357278010900486),(870,1026937276561793160),(872,1035953266741813289),(907,6510256181),(911,1117012568181407864),(916,16711852215),(917,1153052361860325581),(918,454893802491289620),(919,1148541615004549255),(924,1116972980930379896),(939,29140413947945),(962,8523595838),(963,51682885672982),(968,140202833797265),(971,17114521810),(972,116558367064148),(987,127008023134358),(991,17114521735),(992,8523287566048020906046),(1000,1116974629257904180),(1001,262470492037476332793191841836),(1003,1121514517064499335),(1009,13758939272),(1010,123709958094993),(1025,10134519894),(1028,999521),(1029,3691421716),(1030,55528894308372),(1032,87970997764241),(1033,4464575966839121977352),(1035,1040476),(1036,1121512867863625780),(1039,69822679760934),(1043,14295867528),(1048,122060220833942),(1050,17614360195764021198591594200123359236),(1051,1116972980796063751),(1052,3691421732),(1055,572010484829143110),(1060,1153061707440578720),(1061,8523620407),(1069,69822679785510),(1074,1026940575633997924),(1075,1148555905367113890),(1077,114905475416096),(1079,572010484829167686),(1088,1564704),(1096,123709823770784),(1098,69825498636343),(1100,8302025743298712887456),(1107,6174449684),(1108,1040481),(1111,16711852216),(1115,123709823770769),(1116,101165137272968),(1118,5704704053),(1119,9371900798748634554406),(1120,8188076117),(1122,16712106167),(1125,9371981942711529709673),(1127,507921),(1129,1040469),(1134,382836208453361669),(1141,16711950520),(1150,62870636617056572025143429),(1157,15101116552),(1160,8523726910),(1161,127008693616775),(1166,9150611947249232846868),(1170,14647106643980540108804),(1171,9445881510653165437132),(1172,53332421550148),(1175,3837386693623241170985),(1180,107),(1185,753723),(1194,8523595835),(1195,3136266277794537988117),(1199,468430992873545735),(1200,8188108845),(1201,8523309088),(1208,1148555359436914878),(1214,117110337618053),(1221,981902380337037398),(1222,753755),(1223,6778749005),(1225,118211594346631),(1228,463926292258414633),(1230,127008023117960),(1231,136354073288824),(1236,15369773189),(1238,6510329888),(1242,114362967720069),(1243,127008492937366),(1249,3837386668332997222436),(1255,17114800372),(1258,56628540227631),(1260,7674638256168252850309),(1261,1941596),(1269,122060220809399),(1272,9003002016997144002708),(1273,13960249489),(1282,53332421566496),(1284,55529028624425),(1285,15101100168),(1286,1121517267790217349),(1291,1153061709118496990),(1292,794686),(1294,3020234784),(1297,69825498636373),(1298,17114521813),(1302,1013431976714698897),(1303,51130982113313),(1309,9999671349),(1313,1810559),(1323,10067542161),(1324,8523276320),(1325,1098995421161300116),(1333,17181909221),(1335,69822679760918),(1342,393233),(1344,127008023134391),(1345,14966071388),(1346,794672),(1349,8486529194685113376822),(1354,828750302433935505),(1356,50581092057133),(1364,6509895697),(1373,1819512527265275936),(1374,794718),(1381,6174711861),(1382,696373),(1388,14966317118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x73200ec0430609 0xdbc00a402182ee 0x9743958012802b 0x52021c54b0bd6) (w 0x36400b4051944a 0xfcc06d8a5a812f 0x1fc41340b3861a 0x38e1a48358819f)) (q (w 0x6d413486270291 0x1d5c0ec832481cb 0x39605580e48207 0xbac101826d054d) (w 0x17b4198410d8156 0xfcc50680328227 0xf641cf40338e82 0x1a42f681130026))) (q (q (w 0x119c229846d0066 0x1a605a874a8067 0xcc233876508da 0x44e0ad83128067) (w 0x41c418847d1359 0x4fe0428012825b 0x219a0a0c0ab0405 0x2ac2a941458156)) (q (w 0x59605589f082b3 0xbba0b4c0ab032d 0x2ac301416b8156 0x5e6055820e82e3) (w 0x15a0bdc0ab0761 0x2ac13440578156 0x1e605580788307 0xbca087c0ab021d)))) (q (q (q (w 0x2ac039418d8156 0x2ae069814880e7 0x3120cbca250f05 0x12ac17a87970b16) (w 0x3040638616818b 0x29640cb40c784b6 0xad4072419782a2 0x666425878281cb)) (q (w 0x156429e82510ad5 0xad40c181af021a 0x43602a80f500fe 0x64a096c1510259) (w 0x60e193838300ee 0x4b43a580cb123a 0x2144cf871f021a 0x3d402a81990e32))) (q (q (w 0xf5c4da8738825b 0x12ac3df819f05b6 0x64e3b2812d00fe 0x67c16d8171064d) (w 0x1cb43b784ab0f2e 0x65e0cb874b0196 0x64c0cb80c50e31 0x2672062c765025a)) (q (w 0x2143db899f02e2 0x216062844701ea 0x31601988170f05 0x27ac16e85930171) (w 0x1cb438c82fd01f6 0x1a643b7814b048e 0x1e4403780a9063e 0x32c06285eb0932))))) (q (q (q (q (w 0x1be04280b50e96 0x111c35382cb0e71 0x1be04283df00de 0x1c2a042c4730025) (w 0x4943ae40b984a6 0x2b2c40b874c818b 0xaa2065c175115e 0x1f5c2c385a5013e)) (q (w 0x3ec15c88c50b5e 0x122c3b8409f8012 0x15409480130306 0x4a606580090246) (w 0x27c09488170e35 0xcc037830f0196 0x1be0d68a2c8067 0x27e18082e70d55))) (q (q (w 0x51c06980d9011d 0x534005408f94ae 0x2e15a81b50552 0x53a04bc0d3012d) (w 0xcc3ac87830906 0x32c45c86988197 0x66438c82b501e6 0x20dc04f40cb80fe)) (q (w 0x295c05f80d301b2 0x16c3b78aa90d32 0x1cdc0a88a230e96 0xcc3ac87830ef6) (w 0x66438c80f30196 0x22604480a4813f 0x21c0c289db0435 0x2440938140810f)))) (q (q (q (w 0x9140a381430e3e 0xf4c016409182aa 0x4e443589d8805b 0x157c47e8030814b) (w 0x4ec0e181590bca 0x1c7c2dd8971014a 0x21c0b58091005a 0x1ec0aa800d0112)) (q (w 0xc1a006c25508ce 0x2022016c3010a0a 0xb2043c7d30b6e 0x11fc233898f0c9a) (w 0x25c0af402d8902 0x340aa805901ce 0x1dec39b802d0d32 0x1dbc01987190eb2))) (q (q (w 0x33c112807f00b6 0x14cc166400d813e 0x96c54c82e3010e 0xdc073405988ce) (w 0xf8c047813313e6 0xde34c815504aa 0x12ea043c4671319 0x1cdc0438059078e)) (q (w 0x119c02d876f0ef6 0xc0416e80370e32 0x33c11282d7001a 0x472006c09f00fe) (w 0x55401bc067012e 0x2a14123869900fa 0x360a8800d038a 0x343a581f50e31)))))) (q (q (q (q (q (w 0xad44be837a801b 0x3604f800d01e6 0x340bb846705d9 0x1d2a006c05b0ede) (w 0x71a006c00d159a 0x384537405988da 0xdbc3c18a3b0862 0x1d9438c825b02ae)) (q (w 0x2ac17b4067801a 0x21e15a81570b72 0xad4044c07f0539 0x343b28067011f) (w 0xf7c2ed84c480cf 0x1a6421280668123 0x1e0c0918066813f 0xc6c04e40a58e32))) (q (q (w 0x5a405e874b00b2 0x27c03e80a501e6 0x247204ec00d0eca 0x2fc04e806f064e) (w 0x19c05280f3022a 0x27c0ad807d07c2 0x1d941b7800d0eca 0x5d401b400d801a)) (q (w 0x1d3434d815500f6 0x19e22988a6806f 0x1c6a037c05b0ee1 0x54c016407b8e52) (w 0xdc3bf806f00f6 0x8c006804f0906 0x2e2016cabd0066 0x34016874d112a)))) (q (q (q (w 0x341ab80330046 0x240918778805b 0x28240374037801a 0x58a01bc037037e) (w 0x1ca4389407b8a2e 0x1ca415b409d8012 0x3401b809d00f6 0x342cc89cf005a)) (q (w 0x2e40d188be806f 0x2600680090e8a 0x242e98a090e85 0x3401680370172) (w 0x61c0c7800c8013 0x1d32016c0330012 0x2e400f812306de 0x340048187005a))) (q (q (w 0x1d4a004cacd0066 0x1c6a006c77900a2 0x1d9a00fc70d00a2 0x1dfa016c74f00a2) (w 0xe9a019c75500a2 0xb840144037870a 0x1dc402887508053 0x66c23e87c080f7)) (q (w 0x276172885b03b6 0x1443b380b50e99 0x29600a874c813f 0x1c2a055c1670b91) (w 0x21205cc70d016a 0x16c1cd86a908e2 0xde01b81aa810b 0x604245838f0041))))) (q (q (q (q (w 0x272010c0090a36 0x244c1ea409d8692 0x4da05ec1491416 0x43c50b40cb809e) (w 0xd1c1e5836081a7 0x974067801281b3 0x1c3409b875b002a 0x2403f80d9011e)) (q (w 0x2a047c753009e 0x23c0c340d981e6 0x38603f8216811f 0x96c02780c704f5) (w 0x23a024c2e50092 0xbe446740c781c2 0xad407d81130d2a 0x384024871281c3))) (q (q (w 0x23c0638009001a 0x1c3c04e802c818f 0x31c004875f01ca 0x1274069408f811e) (w 0x4d4009409d879e 0xf7c48580cf068e 0x31e047800500fe 0x107c06380d90321)) (q (w 0x10c2069c009011e 0x242d180bd01d6 0x366353809702ae 0x2f2069c0cb01a5) (w 0x1a5a05ec00b01da 0x17ac2a583df019e 0x2405280bd0e36 0x2bc06c80a4817b)))) (q (q (q (w 0x34c05e82910012 0x240478005015e 0x17ac04e8042817b 0x6dc02e850e8087) (w 0x2c4d4863680bb 0x10c2005c0090322 0x1d3204ec80b017e 0x31c00580150196)) (q (w 0x1400480af017a 0xdda005c08f083e 0x107c0058005010e 0x27205ec009011e) (w 0x242d181570632 0x2c1bb82c30e26 0x23c002841f0012 0x102005c0bd00fe))) (q (q (w 0x13dc005808f809e 0x2e188800a813b 0x96c00a80cd0e99 0x255c3c340bd8012) (w 0x31e43784830be6 0x15409f40cb8e16 0xd243f1805581ea 0x250c0d040cd80fe)) (q (w 0x52c51784310156 0x304148804f0b46 0xbc2055c0091016 0x2ac1838301040e) (w 0x20e449c80270182 0x96c0278a3b1016 0x200c218400b8016 0xc411c83070296))))))) (q (q (q (q (q (q (w 0x9c41a82c30336 0x28ec405883902de 0x1fc148804f0b46 0x29c26884770eaa) (w 0x16c03d851504b6 0x2404e800b001a 0x5b442480128017 0xc62f58157032a)) (q (w 0xd82043c087030d 0x2141ef872f077a 0x1c6c067808f030e 0x2e03f800b013a) (w 0x2c042c08f010d 0xe2a043c2bd0017 0xf7c2298157026a 0x61c0438817019e))) (q (q (w 0x2e042800b1152 0xb3c38d80bd030d 0x2404e800b00c2 0x13c09b8712810b) (w 0x29e4548084810f 0x2c05382bd0321 0x232a042c009010a 0xb3c0008187089a)) (q (w 0x27400580610e9a 0x230408540618012 0x18603085b30016 0xad40308089030d) (w 0x2b3439f4061810a 0x2e030800b010b 0x6a412f895f0bfd 0xc1c16f82070c66)))) (q (q (q (w 0x13c0a88a190182 0x1de412d89d50efe 0x14441c880b004e 0x2c20f801f013a) (w 0x2c200809f0012 0x2e438740278012 0x2c20f804880c3 0x2c20f808f00c2)) (q (w 0x7a013c0270802 0x1c2a024c74d117a 0x12401382bd159a 0x2c028841f004e) (w 0x13e448840278012 0x27442d808705ca 0xc6c02c4049804e 0x1c2c226870f1416))) (q (q (w 0x124545807f00b6 0x1260138009013a 0x232c02d88bd0e99 0x2740138049003e) (w 0x240058051083e 0x1541eb810c804f 0x9c0048051013a 0x5dc15b400b8016)) (q (w 0x2fc005880b04fe 0x1c5c425870a804f 0x168c0e28119004e 0x7a013c00b0012) (w 0x2fc20f80271016 0x242d181c50232 0x1a1a013c0f50016 0x1f4005884b1552))))) (q (q (q (q (w 0x6434d4049804e 0x111c0248779003e 0x1f403b806d002e 0x14420f802700c6) (w 0xb200cc0090016 0x107c00c870f0246 0x1a4a00cc0090016 0x25c29d8aa90642)) (q (w 0x24005805b1326 0x1a32013c01907e6 0x54438b800b0892 0x1d0a024c0fb14ae) (w 0x1c5c005880d0306 0x12405f800900a2 0x166013801900aa 0xec1ad815103d5))) (q (q (w 0x5c423e804901be 0x111c1a48a81136e 0x9c00c80fb00b2 0x16c19080c4804f) (w 0x6401e800b0012 0xf640094019804e 0x126c1198899098a 0xee212800a804f)) (q (w 0x3d40468a43004d 0xf600c802782ae 0x71400f8a3b022d 0x12600580090b46) (w 0x1240928acd0e99 0x107c07a8157007a 0x6600c800900a2 0x4d405f82871315)))) (q (q (q (w 0x114c2378037116e 0xf9426c8817015a 0x23c0c3803b0d1e 0x56c0b6403d8032) (w 0x1d6c2f585710262 0x61c01d868f007a 0x1d4201dc019011e 0x24005803b0642)) (q (w 0xee00c80850032 0xec00080210015 0x23c0c340218012 0x258c192403d8032) (w 0x11bc01b812b143a 0x2c0588817015a 0xdc018806e806f 0xc6005803d02c6))) (q (q (w 0x543a684d9006d 0x2401d80010062 0x401880210e86 0x1ba010c0090076) (w 0x17ac49340318246 0xf7c04b822b0062 0x146c02d86d10d4e 0x61c00580090042)) (q (w 0x1b42018c019011e 0xc415b805b001e 0x2c00480210a36 0x3c226873e801f) (w 0x48c06540318032 0x584018800f0016 0xde004800f002a 0x61c0c88123059d)))))) (q (q (q (q (q (w 0x540058019006e 0x28a01bc009001e 0x10340c3834308c2 0xfa405788dd0512) (w 0x1dac3a887710e22 0x8428d80370e86 0x2400780150016 0x255408140378032)) (q (w 0xce441f857d0b8e 0x135401785410a16 0x16cc24183430952 0x8428c874d0e8a) (w 0x2400780150016 0xc72017c44d0062 0x242d1800b084a 0x640178187001e))) (q (q (w 0x125403387e48063 0x295c19380bf0026 0xd9c31b803100fa 0x135401d80af1352) (w 0x1464017818706ee 0x24007800b0042 0x61a017c0370032 0x1d443b880af018e)) (q (w 0xdc148802f0e86 0x8428d800f002a 0x26004800b0032 0xa2a005c47d0035) (w 0x3e004826b01aa 0x2400f8a430701 0x6e00481fa8033 0x7840f2817900a5)))) (q (q (q (w 0x8600481b3055e 0xdc2017c0090575 0x1e12018c01700ea 0x152005c2e50016) (w 0xde00483730486 0x10201dc5191385 0x240ae403d800e 0x95453e868c8093)) (q (w 0xc403581e90472 0xdcc0c582bb0492 0x146004805b09ee 0x1464172868901fd) (w 0x1d1c00380a500a2 0x23aa028c05b007a 0x14e004805b1032 0x8a410f84c10add))) (q (q (w 0xd1c12781bd045e 0x1662a683cf0d4e 0x7bc00984791121 0x5c3cc815714ae) (w 0x26a4353824307e2 0x14c3a580510e8a 0xf402d83730e82 0x2414540138012)) (q (w 0x14e00480d080a3 0x35a030c00901a9 0x2406e40638012 0x1ae00482be80cf) (w 0xdca036c0090619 0x24133406f8012 0x21600487d080ef 0xeda043c0090745))))) (q (q (q (q (w 0x241dd40898012 0x25e004832e811b 0xf3204ec0090785 0x241ed409f8012) (w 0x29e00483fc8147 0x1862055c00905a9 0x2421140ad8012 0x4600480108173)) (q (w 0xcfa05ec00906a1 0x2413a40bf8012 0x31600483348183 0x84a063c0090561) (w 0x2406d40cb8012 0xae004802a81a3 0x622069c0090315 0x2403840d58012))) (q (q (w 0x15e004805680e3 0x92206bc00904c5 0x2407e40d98012 0x376004828481b7) (w 0x42206fc00902f9 0x2405940e18012 0x2600480e88167 0x24a072c00b0ec9)) (q (w 0xb2049c01301a6 0x14024876501ca 0x3a6049803d030e 0x109434d81571021) (w 0xe2407780530016 0x26601580a90132 0x150c40f80bb0095 0x16cc17280950a8a)))) (q (q (q (w 0x5429280af059e 0xdbc3c140958346 0x16c04a88d30056 0x4c04980e90132) (w 0x5c02981168127 0x26613e80a30632 0xdc0c340a382ae 0xde049803d0ebe)) (q (w 0x32054c8d30025 0x2bc04980a90136 0xb3a04dc0370026 0x26c02d801511a6) (w 0x1e0a009c0370026 0x24c3bb80430152 0x4e00980370056 0x4c02d88d30e15))) (q (q (w 0x17ac5358718806f 0x1c3c01b871b002a 0x4e01e805b0026 0x1d9201bc0a50e95) (w 0x543ad4043805a 0x2bc3b340938eb2 0x14021409b802a 0x2ac06c8016800b)) (q (w 0x4c15a80d300de 0x4c06d80d30042 0x1c444080088043 0x1e0a052c01300df) (w 0x4c00887790566 0x4602d80370042 0x29400982910035 0x8ec12080288037)))))))) (q (q (q (q (q (q (w 0xc1c0588301102e 0x8402d84d9006e 0x42010c01300e2 0x4c01088d30112) (w 0xe4c00940118036 0x2cc02a40118022 0xd8c19683188027 0x34403e83e314ae)) (q (w 0x354196803e8037 0x37c0aa83190116 0x1fc06780990232 0x4c3a7402181a2) (w 0x142009c8a90e82 0xa6036806701aa 0x21a01fc0c70041 0xa400b80610202))) (q (q (w 0x1b403b82b501c2 0x18c0bd86cc80a3 0x4403f811900a6 0x114072875e80ab) (w 0x10040178054808b 0x1140f9405b81ea 0xf4387805b05ca 0x117c29440138026)) (q (w 0x27419e899c808b 0x18c06a803103d2 0x15407c80ef020a 0x5a018c02f00fe) (w 0x1fc08c805300c6 0x14e07082b501f6 0x35c4db83370179 0x28423e805b818e)))) (q (q (q (w 0x1bc0094061820e 0x1d3c39080408027 0x35400b40138026 0x19e041812e80c7) (w 0x1ac2d680cb0025 0xbc01040138026 0x1be064801280d7 0xe03780030025)) (q (w 0xd2c02f80ef00c5 0xf7c16c807f00aa 0x13dc005802f016a 0x1d44015876f0522) (w 0x1da2005c0110006 0x1d44001800b0072 0x2b6402d400b8022 0x2416e80fb00a6))) (q (q (w 0x443a8800b0e22 0x2e08d81168013 0x344001802f02ae 0x15628c86888027) (w 0x3040b2805910c9 0x55c06280d100da 0xa4402a87690022 0xc05787430026)) (q (w 0x16e2009c0110012 0x3440098711018e 0x2400180af0e86 0xac00140098022) (w 0x2600880090ede 0x68c0d3804b103d 0x1e1448883af0a46 0x16cc28d896105ca))))) (q (q (q (q (w 0x2444291804d0012 0x2602782e500d6 0x4e38683f30031 0x240098a4300ad) (w 0xbc05180028013 0x6601380028027 0x13c0018095016d 0x6439f80131272)) (q (w 0xb7405c40278012 0x12e0c880710602 0xc2588019004e 0x41408c40098012) (w 0xac46980688033 0x234c3a540278006 0x240138022809b 0x55c068800a8013))) (q (q (w 0x1b452181648017 0x8e001815701a2 0x12c0048055016d 0x12c402780230e8e) (w 0x4c00180af083e 0x6b404840098012 0xc0ab85b30182 0xac004804d0012)) (q (w 0xbc00540038006 0x2e06a80788013 0x1dbc3b880210029 0x4e0018011005e) (w 0x39c06a80bf013d 0x214017807f0232 0xbc05140218802 0x8e001803d005a)))) (q (q (q (w 0xc406880a70031 0x8c3ac802f00fe 0x403580368033 0xc00c80130a2a) (w 0xdc2013c0210047 0xbc07880e701aa 0xb61f480968057 0x482018c4811579)) (q (w 0x5fc061830100ce 0x263c3268651124a 0x281423083e90102 0x2a52018c03102a2) (w 0xc434c81550056 0x4c0038005005a 0xbc38c877b09ee 0x9c01b802300fe))) (q (q (w 0x1e0c1b780030032 0x632009c0030046 0xa4046875b0222 0x1dc036805101a2) (w 0x24a00cc003056a 0x66001801900a6 0xdc00a88cb0001 0x4c27b8019007e)) (q (w 0x1e0a00cc0030022 0x4c00c80030112 0x4c06687788027 0x5a00cc0030eb6) (w 0x1fc04f811900ba 0x3c05f809d005e 0xdc01a80ad00da 0xc01780130ef2)))))) (q (q (q (q (w 0x1004020809a801f 0x1c00c800f0006 0x240208004801f 0x3c0038003002a) (w 0x25c2004c021000f 0x37c0a2816b1506 0x1184017807f023e 0x4c3bb80090592)) (q (w 0x2600180070f06 0x1e0c00980730eed 0xc00380090eca 0x1de401f8014800f) (w 0x2c06e40098006 0xaa415280f700ea 0xad403b8009036a 0x1dda004c0070026))) (q (q (w 0xad40048783027a 0xc009800700ee 0x1043b340078092 0x12004c003009e) (w 0x273c002c003011e 0x2600481d100da 0xc212801b0d35 0xdbc004400b800e)) (q (w 0x7443a640098016 0x72004c0030012 0x192c324860900ca 0x266401280470682) (w 0xec0b98813125e 0x1c03d80330346 0x22005c0110006 0x38c006400f8802)))) (q (q (q (w 0x91c494800b0636 0xf141d283c90c9a 0x2aec25f80450caa 0x423180a102a2) (w 0x1c00480030a36 0x400f873b0efe 0x1c00187710a36 0x2403080110012)) (q (w 0x40498043000e 0x243c187710a36 0x440038003001e 0xce449787788017) (w 0x1c3b882330072 0x7c04980110006 0x1dc43c1851b0002 0x2400880070006))) (q (w 0x126c02d400d801e 0x24c006800701f6 0x1e0c3b8851b0002 0x3c00380030016) (w 0x12000c0110012 0x24800106de 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h108 h116 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u62 (R u32 (R u14 Z1516 14) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1073 85),Z2117,Z3326⟩,⟨(R u14 Z258 14),Z1325,Z2387,Z3899⟩,⟨Z554,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4045⟩,⟨Z908,Z1905,(R u121 Z2931 121),Z4161⟩⟩,⟨⟨Z35,(R u21 Z1133 21),Z2181,Z3489⟩,⟨Z403,Z1375,(R u79 Z2418 79),Z3983⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1734 u36 36),(R u37 (R u21 Z2710 21) 37),Z4083⟩,⟨Z944,Z1958,(R u121 Z2982 121),Z944⟩⟩,⟨⟨Z88,(R u32 Z1193 32),(R u37 Z2290 37),Z3639⟩,⟨(R u14 Z465 14),(R u76 Z1440 76),Z2464,Z4003⟩,⟨(R u79 Z772 79),(R Z1787 u36 36),Z2806,Z4115⟩,⟨Z985,(R u101 Z2000 101),(R Z3155 u126 126),Z985⟩⟩,⟨⟨Z139,(R u57 Z1248 57),(R u62 Z2341 62),Z3756⟩,⟨Z512,(R u32 Z1557 32),Z2553,Z4025⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2894 120),Z4135⟩,⟨(R Z1037 u116 116),(R u100 Z2055 100),(R Z3260 u123 123),(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3359⟩,⟨Z286,Z1337,Z2399,Z3904⟩,⟨Z558,Z1659,Z2639,Z4052⟩,⟨Z923,(R u37 Z1910 37),(R u121 Z2939 121),Z923⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3506⟩,⟨(R u1 Z414 1),(R Z1391 u123 123),(R u79 Z2426 79),Z3989⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z4087⟩,⟨Z956,(R u37 Z1969 37),(R (R Z3100 u116 116) u123 123),Z956⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R u101 Z2316 101),Z3649⟩,⟨(R u14 Z477 14),(R u85 Z1481 85),Z2485,Z4007⟩,⟨(R u79 Z776 79),(R u100 Z1799 100),(R Z2830 u56 56),Z4119⟩,⟨Z1002,(R (R Z2034 u36 36) u56 56),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1002⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1268 121),(R u62 Z2346 62),Z3794⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1579 u15 15),(R (R Z2565 u58 58) u178 178),Z4029⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),(R u120 (R Z2907 u116 116) 120),Z4141⟩,⟨(R Z1041 u116 116),(R u57 Z2067 57),Z3296,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1106 85),Z2161,Z3418⟩,⟨(R u79 Z334 79),Z1341,Z2409,Z3909⟩,⟨(R u76 Z608 76),(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),Z4057⟩,⟨Z929,(R u101 Z1932 101),(R u121 Z2943 121),Z929⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1168 85),Z2214,Z3522⟩,⟨(R u65 Z437 65),(R u76 Z1423 76),Z2435,Z3995⟩,⟨(R u79 Z753 79),Z1755,Z2753,Z4091⟩,⟨Z969,(R u37 Z1974 37),Z3105,Z969⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1221 120),Z2325,Z3665⟩,⟨(R u76 Z488 76),(R u85 Z1490 85),(R u57 Z2490 57),Z4015⟩,⟨(R u32 (R u14 Z793 14) 32),Z1809,(R u120 Z2840 120),Z4125⟩,⟨(R (R Z1015 u28 28) u148 148),Z2046,Z3231,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1280 121),Z2356,Z3820⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1596 79),(R Z2591 u116 116),Z4036⟩,⟨Z894,(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120),Z4147⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2086,Z3317,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),(R Z2167 u108 108),Z3428⟩,⟨Z369,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3915⟩,⟨(R (R u76 Z615 76) u108 108),(R u101 (R u65 Z1704 65) 101),Z2656,Z4062⟩,⟨Z934,(R u101 Z1937 101),(R u121 Z2975 121),Z934⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R (R Z2221 u108 108) u123 123),Z3610⟩,⟨(R u65 Z449 65),(R u76 Z1430 76),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3999⟩,⟨(R u79 Z761 79),Z1765,(R u120 Z2791 120),Z4098⟩,⟨Z980,(R u101 Z1987 101),(R u57 Z3118 57),Z980⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R u62 Z2335 62),Z3689⟩,⟨(R u76 Z500 76),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2541,Z4020⟩,⟨(R u79 Z812 79),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2858,Z4130⟩,⟨Z1021,(R u120 Z2051 120),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1021⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2380 u78 78) u126 126),Z3854⟩,⟨(R u76 Z547 76),(R Z1601 u96 96),Z2601,Z4041⟩,⟨Z899,(R u101 Z1896 101),(R u57 Z2926 57),Z4153⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3321,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R Z1075 u69 69) 85),Z2135,Z3327⟩,⟨(R u14 Z261 14),Z1328,Z2388,Z3900⟩,⟨(R u79 Z555 79),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z4047⟩,⟨Z920,(R u37 Z1906 37),(R u121 Z2932 121),Z4166⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1140 21),Z2183,Z3491⟩,⟨Z404,Z1384,Z2420,Z3984⟩,⟨(R u79 Z656 79),(R Z1735 u36 36),(R u37 (R u21 Z2716 21) 37),Z4084⟩,⟨Z945,(R u37 Z1959 37),Z3052,Z945⟩⟩,⟨⟨(R u1 Z90 1),Z1194,(R u101 Z2304 101),Z3641⟩,⟨(R u14 Z466 14),(R Z1442 u96 96),(R Z2482 u108 108),Z4004⟩,⟨(R u79 Z773 79),(R Z1788 u36 36),Z2823,Z4116⟩,⟨Z988,Z2009,(R u62 Z3166 62),Z988⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u14 Z2342 14),Z3767⟩,⟨Z528,(R u32 Z1558 32),Z2560,Z4026⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2895 120),Z4136⟩,⟨(R Z1038 u116 116),(R u120 (R u100 Z2056 100) 120),(R Z3262 u123 123),(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R (R Z2142 u58 58) u170 170),Z3372⟩,⟨(R (R Z297 u69 69) u78 78),Z1338,(R Z2404 u15 15),Z3905⟩,⟨(R u76 Z592 76),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u116 116) u123 123),Z4054⟩,⟨Z924,(R u37 Z1911 37),(R u121 Z2940 121),Z924⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u1 Z415 1),(R Z1392 u123 123),(R u79 Z2427 79),Z3990⟩,⟨(R u14 Z684 14),(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z4088⟩,⟨Z957,(R u37 Z1970 37),(R (R Z3101 u108 108) u123 123),Z957⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R u101 Z2317 101),Z3651⟩,⟨(R u14 Z478 14),(R u85 Z1482 85),(R Z2486 u108 108),Z4008⟩,⟨Z777,(R u100 Z1800 100),(R u120 Z2837 120),Z4121⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2042 100),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1271 121),(R u14 Z2347 14),Z3810⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1591 79),(R Z2588 u116 116),Z4031⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1878 37),(R u120 (R Z2908 u116 116) 120),Z4142⟩,⟨(R u21 Z1049 21),(R u57 Z2070 57),(R u120 Z3298 120),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1107 85),(R Z2164 u108 108),Z3424⟩,⟨(R u79 Z335 79),Z1358,Z2411,Z3910⟩,⟨(R u76 Z612 76),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z4058⟩,⟨Z930,(R u101 Z1933 101),(R u121 Z2944 121),Z930⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1169 85),(R (R Z2217 u108 108) u123 123),Z3524⟩,⟨(R u65 Z441 65),Z1424,Z2439,Z3996⟩,⟨(R u79 Z755 79),Z1757,(R u62 Z2770 62),Z4092⟩,⟨Z970,(R Z1983 u167 167),(R u62 (R u57 Z3106 57) 62),Z970⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),Z2329,Z3666⟩,⟨(R u76 Z489 76),(R u85 Z1493 85),Z2511,Z4016⟩,⟨(R u32 Z797 32),Z1811,(R u120 Z2841 120),Z4126⟩,⟨Z1016,(R u120 Z2047 120),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1016⟩⟩,⟨⟨(R u100 Z180 100),Z1282,Z2366,Z3821⟩,⟨(R u79 (R u76 Z544 76) 79),Z1597,Z2592,Z4037⟩,⟨Z896,(R u101 Z1891 101),(R u57 Z2923 57),Z4148⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3318,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1128,Z2168,Z3430⟩,⟨Z400,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3917⟩,⟨(R (R u76 Z616 76) u108 108),Z1712,Z2662,Z4064⟩,⟨Z936,(R u101 Z1939 101),(R u121 Z2976 121),Z936⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1187 32),(R Z2222 u123 123),Z3613⟩,⟨(R u65 Z450 65),(R u76 Z1434 76),(R (R Z2459 u64 64) u176 176),Z4000⟩,⟨(R u79 Z764 79),Z1782,(R u120 Z2792 120),Z4101⟩,⟨Z982,(R u101 Z1988 101),(R u121 Z3143 121),Z982⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R u14 Z2336 14),Z3694⟩,⟨(R u76 Z501 76),(R (R (R Z1552 u78 78) u96 96) u126 126),Z2545,Z4021⟩,⟨(R u76 Z821 76),(R (R u100 Z1866 100) u108 108),(R u120 Z2887 120),Z4132⟩,⟨Z1023,Z2052,Z3240,Z1023⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2381 u78 78) u126 126),Z3866⟩,⟨(R u76 Z548 76),(R u32 Z1614 32),Z2613,Z4042⟩,⟨Z901,(R u101 Z1898 101),(R u57 Z2927 57),Z4156⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3322,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R Z270 u5 5),Z1335,Z2390,Z3901⟩,⟨(R u79 Z556 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z4049⟩,⟨Z921,(R u37 Z1907 37),(R u121 Z2933 121),Z921⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2188,Z3495⟩,⟨Z405,(R Z1389 u123 123),(R u79 Z2421 79),Z3985⟩,⟨(R u79 Z657 79),(R u100 Z1749 100),(R u37 (R u21 Z2719 21) 37),Z4085⟩,⟨Z946,(R u37 Z1960 37),Z3091,Z946⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1196 32),(R u101 Z2311 101),Z3644⟩,⟨Z469,(R u21 Z1462 21),(R Z2483 u108 108),Z4005⟩,⟨(R u79 Z774 79),(R u100 Z1796 100),Z2824,Z4117⟩,⟨Z989,Z2011,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z989⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1256,(R u62 Z2343 62),Z3769⟩,⟨Z532,(R u32 Z1560 32),(R (R Z2562 u58 58) u178 178),Z4027⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),(R u120 Z2905 120),Z4138⟩,⟨(R Z1039 u116 116),(R u120 Z2057 120),(R Z3263 u123 123),(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412⟩,⟨(R (R Z298 u69 69) u78 78),Z1339,(R Z2406 u15 15),Z3907⟩,⟨(R u76 Z593 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u116 116) u123 123),Z4055⟩,⟨Z925,(R u37 Z1912 37),(R u121 Z2941 121),Z925⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u1 Z420 1),(R Z1393 u123 123),(R u79 Z2428 79),Z3991⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z4089⟩,⟨Z959,(R u37 Z1971 37),(R (R (R Z3102 u108 108) u116 116) u123 123),Z959⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1218 120),(R u101 Z2320 101),Z3661⟩,⟨Z479,(R u85 Z1487 85),(R Z2487 u108 108),Z4011⟩,⟨(R u32 (R u14 Z791 14) 32),(R u100 Z1801 100),(R u120 Z2838 120),Z4123⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2043 100) 120),Z3211,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u121 Z1274 121),(R u62 (R u14 Z2348 14) 62),Z3813⟩,⟨(R u76 Z541 76),Z1592,(R Z2589 u116 116),Z4033⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z4143⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),(R u120 Z3307 120),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),(R Z2165 u108 108),Z3425⟩,⟨(R Z349 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3911⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 (R u65 Z1698 65) 101),Z2649,Z4059⟩,⟨Z932,(R u101 Z1934 101),(R (R u121 Z2945 121) u123 123),Z932⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),(R (R Z2219 u108 108) u123 123),Z3525⟩,⟨(R u65 Z443 65),(R u76 Z1428 76),Z2444,Z3997⟩,⟨(R u79 Z758 79),Z1758,(R u62 Z2771 62),Z4094⟩,⟨Z971,(R u101 Z1985 101),(R u62 (R u57 Z3111 57) 62),Z971⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1227 120),Z2330,Z3668⟩,⟨Z495,Z1496,(R u121 Z2516 121),Z4017⟩,⟨(R u79 (R u76 Z808 76) 79),Z1817,Z2849,Z4127⟩,⟨Z1017,(R u100 Z2048 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1017⟩⟩,⟨⟨(R u76 Z181 76),Z1288,(R (R Z2378 u78 78) u126 126),Z3823⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1598 79),(R Z2593 u116 116),Z4039⟩,⟨Z897,(R u101 Z1894 101),(R u57 Z2924 57),Z4149⟩,⟨(R u85 Z1061 85),(R u121 Z2096 121),Z3319,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1130 21),(R Z2169 u108 108),Z3445⟩,⟨Z401,Z1369,Z2416,Z3981⟩,⟨(R (R u76 Z617 76) u108 108),Z1729,(R Z2669 u56 56),Z4081⟩,⟨Z941,(R u101 Z1940 101),(R u121 Z2980 121),Z941⟩⟩,⟨⟨(R u65 Z71 65),Z1188,(R u37 Z2278 37),Z3632⟩,⟨Z455,Z1435,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4001⟩,⟨(R u79 Z770 79),Z1784,(R u120 Z2795 120),Z4102⟩,⟨Z983,(R u101 Z1995 101),(R u121 Z3144 121),Z983⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u62 (R u14 Z2339 14) 62),Z3703⟩,⟨Z505,Z1553,Z2547,Z4023⟩,⟨Z830,(R (R u100 Z1867 100) u116 116),(R u120 Z2888 120),Z4133⟩,⟨Z1026,(R u120 Z2053 120),(R Z3258 u123 123),Z1026⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3868⟩,⟨(R u79 Z550 79),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),(R (R Z2615 u59 59) u179 179),Z4043⟩,⟨Z903,(R u101 Z1901 101),(R u57 Z2928 57),Z4157⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3323,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨Z285,Z1336,Z2394,Z3902⟩,⟨(R u79 Z557 79),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2636,Z4051⟩,⟨Z922,(R u37 Z1908 37),(R u121 Z2934 121),Z922⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u1 Z408 1),(R Z1390 u123 123),(R u79 Z2424 79),Z3986⟩,⟨(R u79 Z660 79),(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37),Z4086⟩,⟨Z954,(R u37 Z1961 37),(R (R (R Z3099 u108 108) u116 116) u123 123),Z954⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1199 32),(R u101 Z2313 101),Z3645⟩,⟨(R u14 Z476 14),(R u85 Z1475 85),(R Z2484 u108 108),Z4006⟩,⟨(R u79 Z775 79),(R u100 Z1797 100),(R Z2829 u56 56),Z4118⟩,⟨Z990,Z2020,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z990⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1265 121),(R u62 (R u14 Z2345 14) 62),Z3773⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1562 32),(R (R Z2563 u58 58) u178 178),Z4028⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1874 37),(R u120 (R Z2906 u116 116) 120),Z4140⟩,⟨(R Z1040 u116 116),Z2064,(R u120 Z3295 120),(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),Z2152,Z3417⟩,⟨(R u79 Z331 79),Z1340,(R Z2408 u15 15),Z3908⟩,⟨(R u76 Z597 76),(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u116 116) u123 123),Z4056⟩,⟨Z927,(R u37 Z1913 37),(R u121 Z2942 121),Z927⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),Z2207,Z3521⟩,⟨(R u65 Z434 65),Z1422,Z2429,Z3992⟩,⟨(R (R (R u14 Z697 14) u30 30) u142 142),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z4090⟩,⟨Z967,(R u37 Z1972 37),(R (R (R Z3103 u108 108) u116 116) u123 123),Z967⟩⟩,⟨⟨(R u65 Z115 65),Z1220,(R u101 Z2322 101),Z3663⟩,⟨(R Z483 u12 12),(R u85 Z1488 85),Z2488,Z4012⟩,⟨(R u14 Z792 14),Z1808,(R u120 Z2839 120),Z4124⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2045 120),Z3226,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1277 121),(R u62 (R u14 Z2349 14) 62),Z3816⟩,⟨(R u76 Z542 76),(R u79 Z1595 79),(R Z2590 u116 116),Z4034⟩,⟨Z883,(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120),Z4145⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),(R (R Z3313 u96 96) u126 126),(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),(R Z2166 u108 108),Z3427⟩,⟨Z353,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2413,Z3913⟩,⟨(R (R u76 Z614 76) u108 108),(R u101 (R u65 Z1703 65) 101),Z2651,Z4060⟩,⟨Z933,(R u101 Z1936 101),(R u121 Z2974 121),Z933⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R (R Z2220 u108 108) u123 123),Z3560⟩,⟨(R u65 Z447 65),Z1429,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3998⟩,⟨(R u79 Z760 79),Z1763,(R Z2776 u56 56),Z4097⟩,⟨Z972,(R u101 Z1986 101),(R u62 (R u57 Z3112 57) 62),Z972⟩⟩,⟨⟨(R u65 Z126 65),(R Z1229 u96 96),(R u62 Z2332 62),Z3670⟩,⟨(R u76 Z499 76),(R (R (R Z1549 u78 78) u96 96) u126 126),Z2537,Z4018⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z1845 100),Z2850,Z4128⟩,⟨Z1020,(R u120 (R u100 Z2049 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1020⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1296,(R (R Z2379 u78 78) u126 126),Z3825⟩,⟨(R u76 Z546 76),(R u79 Z1599 79),Z2594,Z4040⟩,⟨Z898,(R u101 Z1895 101),(R u57 Z2925 57),Z4151⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3320,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1131 21),Z2170,Z3488⟩,⟨Z402,Z1372,(R u79 Z2417 79),Z3982⟩,⟨Z618,Z1732,Z2700,Z4082⟩,⟨Z943,Z1957,(R u121 Z2981 121),Z943⟩⟩,⟨⟨Z87,(R u32 Z1190 32),(R u37 Z2281 37),Z3635⟩,⟨Z459,(R u76 Z1436 76),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4002⟩,⟨(R u79 Z771 79),Z1785,(R Z2804 u126 126),Z4114⟩,⟨Z984,(R u101 Z1996 101),(R u121 Z3150 121),Z984⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2340,Z3752⟩,⟨(R Z510 u78 78),(R u32 Z1554 32),Z2548,Z4024⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2893 120),Z4134⟩,⟨Z1036,(R u120 (R u100 Z2054 100) 120),(R Z3259 u123 123),Z1036⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2383,Z3898⟩,⟨(R u79 Z551 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4044⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4160⟩,⟨(R u85 Z1069 85),Z2112,Z3325,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
