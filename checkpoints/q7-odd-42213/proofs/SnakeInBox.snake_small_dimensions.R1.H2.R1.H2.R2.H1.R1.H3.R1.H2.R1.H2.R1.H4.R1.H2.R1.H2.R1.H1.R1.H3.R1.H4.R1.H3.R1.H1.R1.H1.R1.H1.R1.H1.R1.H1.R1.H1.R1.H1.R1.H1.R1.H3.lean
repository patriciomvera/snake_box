import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 13758931085) (lf 1007667)) (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 117112149942421) (lf 140204578824383)) (node (lf 117108257235091) (lf 483355) (lf 139103053652125) (lf 3457321)) (node (lf 720662262378037388) (lf 47834058006599) (lf 130307766132933) (lf 3408215))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 16040730831) (lf 3080313)) (node (node (lf 3154255887) (lf 136353669906516) (lf 3154255887) (lf 3154255887)) (lf 837769598330101906) (lf 122060220711062) (lf 3195139)) (node (lf 100615582834835) (lf 8389042205) (lf 8523604059) (lf 3522869)) (node (lf 1351717) (lf 127008023109831) (lf 128108608643271) (lf 3195235))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 12396644407632502292496) (lf 17114833147)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 170428463505458) (lf 1810525) (lf 3244303)) (node (lf 153933305774088) (lf 8523341871) (lf 1144036915530088654) (lf 3178821)) (node (lf 99517413499013) (lf 114912455614661) (lf 136904835899593) (lf 3195245))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 6107586579) (lf 140754468946140)) (node (lf 46731190509587) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3359007)) (node (lf 3959660571) (lf 11953940561512800755716) (lf 1013431976714698912) (lf 3195211)) (node (lf 10847144907794660253702) (lf 1794253) (lf 130307430383788) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 8707854109071898083468) (lf 1666398938913718322)) (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 3959857203) (lf 990909030104334484) (lf 1153061708313116862)) (node (lf 86321931657349) (lf 12550824091) (lf 1826911) (lf 3195179)) (node (lf 990879889489035404) (lf 56629748359175) (lf 1062977070778040516) (lf 3539287))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 163831125229612) (lf 13893165199) (lf 140754200363192)) (node (node (lf 113809185431687) (lf 125358687682646) (lf 113809185431687) (lf 113809185431687)) (lf 1387137825643986964) (lf 8255152219) (lf 3293443)) (node (lf 118209782161559) (lf 516155) (lf 8523604047) (lf 3473719)) (node (lf 55528894308389) (lf 963883583378350214) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 123709085556937) (lf 17114816699)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 68725718605909) (lf 3490067)) (node (lf 101715094462613) (lf 139650796044462) (lf 1585320401457348688) (lf 3342661)) (node (lf 810742502202318980) (lf 128106595131529) (lf 1117020816129425608) (lf 3244399))) (node (node (node (lf 40133852274697) (lf 1474612) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 14698602707) (lf 69827243532351)) (node (lf 46731190542357) (lf 136901614297241) (lf 139103053766869) (lf 3178789)) (node (lf 119857237680274) (lf 112713432342661) (lf 1859683) (lf 3342667)) (node (lf 100616656707719) (lf 5436448837) (lf 69826438291503) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 7449747535) (lf 1859795)) (node (node (lf 7379454317793297612932) (lf 136352864600136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3959840787) (lf 188022797295698) (lf 141304358969569)) (node (lf 117108257235077) (lf 483357) (lf 53332690001999) (lf 3326251)) (node (lf 157236471513102) (lf 12027736546106405347334) (lf 1062977070777794724) (lf 3293533))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 8781650092566125265038) (lf 2056315)) (node (node (lf 44533509398537) (lf 138552827412566) (lf 44533509398537) (lf 44533509398537)) (lf 101167217918116) (lf 14967087323) (lf 3449251)) (node (lf 963853893275631750) (lf 8523341879) (lf 140202833862871) (lf 3277117)) (node (lf 10773348923201055662084) (lf 44535120453701) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 1008921229322191048) (lf 8389615709)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 53332555767837) (lf 3293461)) (node (lf 101715094446217) (lf 46734412161093) (lf 193520556802128) (lf 3342663)) (node (lf 30239724216359) (lf 1044945627757707400) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 1744981) (lf 1720444884026638398)) (node (lf 29139004465157) (lf 136901614182553) (lf 139103322218709) (lf 3326245)) (node (lf 1946378261) (lf 125908377247941) (lf 15436906723) (lf 3293521)) (node (lf 127005338427527) (lf 7315497029) (lf 140203773452463) (lf 3342715)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 7449862223) (lf 2039929)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 118211661586583) (lf 141304291852512)) (node (lf 117110136348821) (lf 1024053) (lf 6510338127) (lf 3375413)) (node (lf 123705863905425) (lf 113812943986823) (lf 1612349146651181126) (lf 3440993))) (node (node (node (lf 1006706695) (lf 109961632350236) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 53331750395977) (lf 8523833435)) (node (node (lf 7674638256168252850316) (lf 1835104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167217803412) (lf 16846151899) (lf 3547567)) (node (lf 1253401) (lf 69823216705591) (lf 1008928926708973774) (lf 3440961)) (node (lf 125905692598437) (lf 1477224663142154308) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 22541666164743) (lf 1376296) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 6107603027) (lf 141304224768221)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 68725718556749) (lf 3424537)) (node (lf 828746454143238280) (lf 55530236715013) (lf 141302345490593) (lf 3457353)) (node (lf 56627600613383) (lf 745549) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 125356540198966) (lf 110511187370119) (lf 110511187370119)) (lf 3288702993) (lf 1531270608053633044) (lf 141304358985919)) (node (lf 83417800140907063963435012) (lf 1116994424494424216) (lf 139103322218653) (lf 3326247)) (node (lf 6241361933) (lf 954875284611965060) (lf 1603340847750594628) (lf 3473749)) (node (lf 1035923583082487942) (lf 15906513101) (lf 131407076245678) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 15906611405) (lf 811091)) (node (node (lf 110511187370117) (lf 139650191573046) (lf 110511187370117) (lf 110511187370117)) (lf 97318457409704) (lf 120960574963908) (lf 1153061709118554334)) (node (lf 99516339626131) (lf 1007675) (lf 8265136760400524181660) (lf 3506473)) (node (lf 990879889489084564) (lf 56630151028807) (lf 130307766132901) (lf 3424599))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 14027448463) (lf 3080313)) (node (node (lf 5301739535) (lf 138552693194836) (lf 5301739535) (lf 5301739535)) (lf 1482805) (lf 999917328870719638) (lf 3227907)) (node (lf 118207768879251) (lf 11658900732827557789724) (lf 69825364418639) (lf 3359031)) (node (lf 29140078370853) (lf 118211393151111) (lf 131407277777095) (lf 3309923))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 123709085573321) (lf 16980599003)) (node (node (lf 3422724115) (lf 1867876) (lf 3422724115) (lf 3422724115)) (lf 170427993702438) (lf 53332555817045) (lf 3293455)) (node (lf 18790686728) (lf 140200551866551) (lf 1843297) (lf 3195205)) (node (lf 125906229502117) (lf 128106595147973) (lf 136904835899561) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 14430150867) (lf 139105000063196)) (node (lf 46732801122323) (lf 136901614297269) (lf 123709890978005) (lf 3440927)) (node (lf 6107144219) (lf 11953940565911115702276) (lf 1153045214564941984) (lf 3244363)) (node (lf 10847144912193109417990) (lf 1794255) (lf 138554371571884) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 1333088032240467976) (lf 1695823) (lf 2056419)) (node (node (lf 110512261243017) (lf 125357748158536) (lf 110512261243017) (lf 110512261243017)) (lf 3557187603) (lf 120960574849172) (lf 1148555359906676926)) (node (lf 99516339658901) (lf 16845856923) (lf 53332690034775) (lf 3244331)) (node (lf 157234323734542) (lf 56630687948871) (lf 1062977070778040484) (lf 3178845))) (node (node (node (lf 11074117765) (lf 1245208) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 16040845519) (lf 17181909176)) (node (node (lf 113261375774854) (lf 126458199326806) (lf 113261375774854) (lf 113261375774854)) (lf 101716973740197) (lf 6241869851) (lf 3326211)) (node (lf 118209782145171) (lf 8523341883) (lf 123710025195735) (lf 3506487)) (node (lf 55528088969221) (lf 1035941177416278150) (lf 1071984270166999238) (lf 3424613))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 114912724066449) (lf 1144052860663316666)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (lf 101717107957911) (lf 51133398294557) (lf 3178773)) (node (lf 101715631349911) (lf 516145) (lf 193520556818524) (lf 3211591)) (node (lf 1026915284316102788) (lf 1044949476249747652) (lf 1117020816129425576) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 136351522422836) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 14430134419) (lf 1720444884832075870)) (node (lf 29138736029701) (lf 101716973658265) (lf 121510733455517) (lf 3227941)) (node (lf 119859250954395) (lf 125908377215173) (lf 6913040483) (lf 3178833)) (node (lf 127005875314855) (lf 6241787981) (lf 1648378493358686254) (lf 3195259)))) (node (node (node (node (lf 1409359877) (lf 1179664) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 5436465167) (lf 1859763)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 11289668611578937106450) (lf 188022327492678) (lf 141304224751841)) (node (lf 117110136316053) (lf 1024059) (lf 69825498701911) (lf 3211569)) (node (lf 88521223381137) (lf 12027736550504854511622) (lf 1892455) (lf 3318163))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1712209) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 139652339056726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167217918100) (lf 16846135515) (lf 3482023)) (node (lf 963870386017198226) (lf 516143) (lf 140202833862863) (lf 3350935)) (node (lf 10773348927599370608644) (lf 40136939708425) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 1008921229322190992) (lf 8389501021)) (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (lf 105015642742935) (lf 68725987057741) (lf 3326229)) (node (lf 6789122479188201341064) (lf 55530505183301) (lf 141302345490653) (lf 3375433)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 116560447045686) (lf 84122371432583) (lf 84122371432583)) (lf 3288719401) (lf 51132995510293) (lf 14093884496544365527102)) (node (lf 46731190509573) (lf 833265998702641304) (lf 123709890928797) (lf 3211559)) (node (lf 51129237069845) (lf 117111747289221) (lf 1876069) (lf 3375445)) (node (lf 127005875298439) (lf 7315628109) (lf 131407143362735) (lf 3391869)))) (node (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 7449731087) (lf 3080313)) (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 12550856883) (lf 122060220809414) (lf 141304157634784)) (node (lf 117110136283269) (lf 368669) (lf 8523620447) (lf 3391797)) (node (lf 88521156264080) (lf 127008023060679) (lf 1612349146651181094) (lf 3490145))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (lf 368677) (lf 53331750395921) (lf 8523833403)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 14967070875) (lf 3383707)) (node (lf 153933305774088) (lf 4228309039) (lf 1144037465621479638) (lf 3506497)) (node (lf 99517145063557) (lf 1477220814650114056) (lf 136904835915977) (lf 3506535))) (node (node (node (lf 40133852209159) (lf 136350717116456) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 5704933395) (lf 141304224653533)) (node (node (lf 15944596496403) (lf 139654620758136) (lf 15944596496403) (lf 15944596496403)) (lf 855785096552431766) (lf 51132995575837) (lf 3473689)) (node (lf 828750302635278472) (lf 55531042086981) (lf 123709890896033) (lf 3490121)) (node (lf 56628540203047) (lf 745551) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 110512261111943) (lf 126456051843126) (lf 110512261111943) (lf 110512261111943)) (lf 3288670225) (lf 1531274456545656852) (lf 141304358887647)) (node (lf 83418980840616371454885892) (lf 1531963) (lf 139103053717709) (lf 3375401)) (node (lf 121506840682645) (lf 1026932878649892996) (lf 1603340847750594596) (lf 3490133)) (node (lf 1035927981531652230) (lf 14027432077) (lf 139654017433774) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 14832738445) (lf 811059)) (node (node (lf 110512261111941) (lf 116561655005256) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 120960574963860) (lf 1153061709118554302)) (node (lf 117108525670547) (lf 12819325083) (lf 9298167940976811278492) (lf 3522857)) (node (lf 990879889489084556) (lf 56630687899719) (lf 128108474179749) (lf 3473751))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 14966972615) (lf 141303956185273)) (node (node (lf 9961593105863934074886) (lf 139652204838996) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 29140480991253) (lf 6376104027) (lf 3252619)) (node (lf 100615582834823) (lf 1564735) (lf 6376054863) (lf 3408183)) (node (lf 55528357437477) (lf 127007486173319) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 114912858284177) (lf 16980598971)) (node (node (lf 10109185075051814354963) (lf 136354743648356) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 170428463505446) (lf 68725987057755) (lf 3326223)) (node (lf 153933305774088) (lf 140200551833775) (lf 53332690051153) (lf 3227973)) (node (lf 125905692565637) (lf 110514274869385) (lf 128108474212521) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 14698586323) (lf 140754468831452)) (node (lf 15944596496389) (lf 101717107875993) (lf 139103322218715) (lf 3490079)) (node (lf 120407060603027) (lf 117111747322053) (lf 1153045214564843680) (lf 3260747)) (node (lf 100617059377319) (lf 14631420108) (lf 1957999) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 5436465223) (lf 2056403)) (node (node (lf 6198790635083801870468) (lf 126457259802696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959873587) (lf 1761367) (lf 141304359002361)) (node (lf 117108525703317) (lf 1126004372998078618) (lf 69825498701915) (lf 3260715)) (node (lf 157236471218190) (lf 56630687883271) (lf 1044961022799544484) (lf 3244381))) (node (node (node (lf 13221601413) (lf 136349643374616) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14966972559) (lf 16712007864)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 101716973740181) (lf 6376087635) (lf 3350935)) (node (lf 118209782145159) (lf 4228309039) (lf 140202833862875) (lf 3522871)) (node (lf 55528894275589) (lf 1035945575865442438) (lf 1071984270166999206) (lf 3457381))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 1062946280693858444) (lf 123709085556881) (lf 2072701)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 105015777091751) (lf 53332555767885) (lf 3195157)) (node (lf 101715094462601) (lf 21475344432) (lf 1585320401457348688) (lf 3227975)) (node (lf 1026919682631049348) (lf 936859236700815496) (lf 1049465172316979368) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 14698569875) (lf 1720444884832075838)) (node (lf 46730922074117) (lf 136901614280873) (lf 139103053766813) (lf 3260709)) (node (lf 119859250946194) (lf 117111478853765) (lf 194620404039779) (lf 3211601)) (node (lf 127004935774343) (lf 7315529805) (lf 1648386740299874350) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 6375989319) (lf 1728691)) (node (node (lf 95117487743109) (lf 139651399532616) (lf 95117487743109) (lf 95117487743109)) (lf 12282405043) (lf 188022797295686) (lf 141304291885304)) (node (lf 99516339626117) (lf 434221) (lf 6510338135) (lf 3244337)) (node (lf 123705863938201) (lf 118211393167559) (lf 56631493189671) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 98966515908636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 53331750412361) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 828761849185206420) (lf 14832853147) (lf 3514795)) (node (lf 963870386017198214) (lf 8523341871) (lf 140202699612375) (lf 3375425)) (node (lf 99517413531813) (lf 44535120453641) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 117659019165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719375) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 2064508) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 53332555702301) (lf 3375385)) (node (lf 720660063086346376) (lf 55531042054213) (lf 123710025212065) (lf 3408201)) (node (lf 30239321546759) (lf 1044949476249731208) (lf 1639370194458083372) (lf 3391859))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 3288719377) (lf 1531274456545771588) (lf 141304358985967)) (node (lf 46732801187861) (lf 1116994424628740264) (lf 139103322218701) (lf 3227943)) (node (lf 6241361947) (lf 125907840311429) (lf 59930162520133) (lf 3391829)) (node (lf 819750800968704134) (lf 14027432133) (lf 140203773255855) (lf 3416479)))) (node (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 14027448519) (lf 3080313)) (node (node (lf 112711552966797) (lf 126458065109076) (lf 112711552966797) (lf 112711552966797)) (lf 12282388627) (lf 122060220809366) (lf 3162371)) (node (lf 6641530511650192507012) (lf 1024045) (lf 69825364451415) (lf 3473717)) (node (lf 123156108116120) (lf 118210990497927) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 53331750363153) (lf 8255135803)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680295) (lf 14698569883) (lf 3211529)) (node (lf 153933305774088) (lf 69823216672815) (lf 1144037465621479630) (lf 3522881)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 136904835915945) (lf 3539303))) (node (node (node (lf 40134925950983) (lf 138549740404776) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 6107619411) (lf 1153060609606910172)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 855784546461073558) (lf 68725718556701) (lf 3490073)) (node (lf 828750302635262088) (lf 55531042021381) (lf 141302345474209) (lf 3539273)) (node (lf 56628540137479) (lf 181425459019852) (lf 130307497500845) (lf 3408249))) (node (node (node (lf 84122371432581) (lf 1490998) (lf 84122371432581) (lf 84122371432581)) (lf 11215841098488869093392) (lf 121510330785989) (lf 141304358756543)) (node (lf 86321931657363) (lf 516155) (lf 121510330736797) (lf 3408169)) (node (lf 121506840682637) (lf 1026937276964839556) (lf 1603336999258325028) (lf 3539285)) (node (lf 1384489) (lf 14832738501) (lf 1007715) (lf 3383707))))) (node (node (node (node (node (lf 141838207991812) (lf 83572547584016) (lf 141838207991812) (lf 141838207991812)) (lf 10920688686960707141640) (lf 15906480269) (lf 679987)) (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 3691421747) (lf 117112082825364) (lf 1153061709118423230)) (node (lf 117110136283283) (lf 16845889723) (lf 9298154428528259072156) (lf 3162411)) (node (lf 990878240020267148) (lf 47833655336967) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 16040714439) (lf 17181909224)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 3557072917) (lf 6241869907) (lf 3260675)) (node (lf 118207768879239) (lf 4228341815) (lf 8523604055) (lf 3424567)) (node (lf 29139809902597) (lf 127008023044231) (lf 127008828350631) (lf 3375461))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 123709085573265) (lf 17114816731)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711974) (lf 53332555816989) (lf 3391763)) (node (lf 88520954929301) (lf 105015844192430) (lf 1585320401457348688) (lf 3293509)) (node (lf 125906229436549) (lf 128106595147913) (lf 136904835670185) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 14295916691) (lf 2089087)) (node (lf 29139004497941) (lf 136901614297257) (lf 123709890977949) (lf 3522847)) (node (lf 102265051635858) (lf 125907840344261) (lf 1153045214430625952) (lf 3293515)) (node (lf 127005338443943) (lf 1679437) (lf 69826438291535) (lf 3539321)))) (node (node (node (node (lf 9798992004) (lf 109960827043856) (lf 9798992004) (lf 9798992004)) (lf 1333091880732491784) (lf 6376005711) (lf 2056371)) (node (node (lf 7379454313395251101828) (lf 1638472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691405331) (lf 1540282755446358086) (lf 141304359002337)) (node (lf 99516071190661) (lf 483381) (lf 6510338139) (lf 3309867)) (node (lf 157236471513114) (lf 12027664488512367419398) (lf 1062975421309026468) (lf 3277149))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 16040714383) (lf 140754200363192)) (node (node (lf 44531361898505) (lf 136353804124246) (lf 44531361898505) (lf 44531361898505)) (lf 101716973625493) (lf 8255168603) (lf 3416479)) (node (lf 819738705199775878) (lf 516151) (lf 123710025162959) (lf 3178813)) (node (lf 10773132750418941878276) (lf 1646665) (lf 1044962122311188646) (lf 3506533))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 123709085524113) (lf 68727732019293)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 105015777091735) (lf 68725987057749) (lf 3277077)) (node (lf 101715631349909) (lf 1613893) (lf 193520556818512) (lf 3293511)) (node (lf 1368103) (lf 8560226109437932765320) (lf 1941613) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452239) (lf 981902380739747986) (lf 1720444884831944766)) (node (lf 46732801155093) (lf 136901614280857) (lf 123709890928845) (lf 3309861)) (node (lf 1286173) (lf 125907571875973) (lf 15504023779) (lf 3244369)) (node (lf 127005875364007) (lf 6241755205) (lf 140203773452495) (lf 3309947)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 7449731143) (lf 137454121795762)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 122609976631495) (lf 141304291885280)) (node (lf 117108525670533) (lf 434205) (lf 69825498701903) (lf 3309875)) (node (lf 123705863938193) (lf 127007486189767) (lf 61029808136231) (lf 3408225))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 401453) (lf 53331750412305) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517749035156) (lf 14967070931) (lf 3522821)) (node (lf 963870385950048390) (lf 1040447) (lf 140202699579599) (lf 3408193)) (node (lf 95119098552453) (lf 44535120437257) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 5839167571) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 2080894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530070) (lf 68725987057693) (lf 3408153)) (node (lf 828750302635278484) (lf 46734143692805) (lf 141302345490641) (lf 3424585)) (node (lf 56628540153895) (lf 647245) (lf 1639378441399271468) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 123157516910646) (lf 92919001325703) (lf 92919001325703)) (lf 3288703017) (lf 1531274456545771540) (lf 141304358985951)) (node (lf 46732801122309) (lf 1116994424628641944) (lf 123709890863261) (lf 3309863)) (node (lf 6241361941) (lf 125908377182341) (lf 59930162274341) (lf 3424597)) (node (lf 1035927981531660455) (lf 14832771277) (lf 139654017630414) (lf 3441021)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109961363914776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560118005452542083208) (lf 14966989007) (lf 3080313)) (node (node (lf 918828892453707908) (lf 1736788) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 118211594469526) (lf 3187075)) (node (lf 7822122132367603810436) (lf 1024029) (lf 6376087639) (lf 3506485)) (node (lf 123156108116112) (lf 127007083520135) (lf 1612349146650951718) (lf 3539297))) (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (lf 892973) (lf 12396576851988690042896) (lf 13946306041455445753914)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3227913)) (node (lf 18790686740) (lf 8523341879) (lf 1144037465621446862) (lf 3547567)) (node (lf 125905424130181) (lf 1477224663142137864) (lf 128108608430249) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 139649252048936) (lf 13745036271621) (lf 13745036271621)) (lf 7449468943) (lf 5839151123) (lf 140754468946156)) (node (lf 46730922074131) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3522841)) (node (lf 1946378259) (lf 11953868503918762827780) (lf 1153045214564942032) (lf 3162443)) (node (lf 10846928735012546469894) (lf 1695949) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 136351656640566) (lf 110510650499205) (lf 110510650499205)) (lf 97318524493969) (lf 121510330785941) (lf 140204578824415)) (node (lf 99516071190675) (lf 483379) (lf 139103053717661) (lf 3424553)) (node (lf 121506572181645) (lf 1630279) (lf 1603340847750348836) (lf 3359063)) (node (lf 26940786663461) (lf 15906480325) (lf 1007699) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6246fc385091d 0x238e36c88e18fc2 0xa5416b48e58a96 0x4540dd82b891cf) (w 0x23ae319866e91d3 0x115c24848ed867e 0x19542ff847491df 0x23ce2ff866e91e3)) (q (w 0x3a1e7c5bf079d 0x1ea247ac0790106 0x1dfc24a48f78fea 0x23e60a186d50d76) (w 0x145424a48fb8a2a 0x23fe29b849a91fb 0x1d4c480c7fd0efd 0x167430282c29207))) (q (q (w 0x1ad43dc872b120b 0x12543c287870d66 0x1c8a483c38503ae 0x242e36a89098ffa) (w 0x2436143813f0582 0x146c476490f81de 0x1fce3fa87f29223 0x244e02c8061000d)) (q (w 0xf9404f80a9016d 0x245e3068682922b 0x124448cc9010da9 0x19bc30082c09237) (w 0x1ad4400872b123b 0x247e3c187870d62 0x3a490c6070921 0x12140188923820a)))) (q (q (q (w 0xa1c16049258906 0x24a622b8476924f 0x3fc495c10f001d 0x24be3fe87fa925b) (w 0x1242498c4570925 0x115c2938933923e 0x14bc1ca84a0926b 0x24e6074813a926f)) (q (w 0x46c49dc36d090d 0x24fe2b58598927b 0x187c3fd87fd0fb5 0x250e08984849283) (w 0x1dca4a2c5c70c5d 0x1d824a3c77f0ffa 0x190433049498fda 0x25363fe87949297))) (q (q (w 0x25462a7894f8ff6 0x1f4e35d87d30c11 0x189a4a9c68f1295 0xe7402a49558d1a) (w 0x1ee43e8878492af 0x256e3fa877492b3 0x17142c4495d8f2e 0x25364a6877e92bf)) (q (w 0x1e6a4b0c39b0b5d 0xe6c24f49638f3a 0x1dde3f0877692cb 0x123c4b3c5ff0cd5) (w 0x25ae1b2848292d3 0x12824b6c6410cbd 0xcc4337496f873a 0x25ce3fe873492e3))))) (q (q (q (q (w 0x8c24bac9090e69 0x44c41d4977836a 0xd942454979906a 0x25f639182be92f7) (w 0x25fe430811310e5 0x227a4c0c5c70c59 0x1f924c1c8690226 0x1e6e3cd861f0d6a)) (q (w 0xf7438787930ecd 0xa6415949858452 0x3a4c4c107130f 0xe74007498b820e) (w 0x263e0da82b8931b 0x1c4611486ad0e21 0x123a4c8c4630909 0x18142be499391e6))) (q (q (w 0x265e192834c932b 0x25e4085810d10c5 0x25e627f848490c7 0x266627584fd07c9) (w 0x213642682e510c1 0x213417582e1109d 0xf441fa83d2909b 0x267612082309337)) (q (w 0x1c7a4cfc7f50e35 0x2686154877b0f3a 0x1f443bc49a388f2 0x15f423c89a58f5a) (w 0x13f4082848a934f 0xa7400749a986ca 0x26b61a182309357 0xd343fdc9730ff5)))) (q (q (q (w 0x26be3ce877a92e7 0x18a24d8c68d0c51 0x156433049b385da 0x26de2e78664936b) (w 0x187439c87e10fbd 0x256c3ee47df869a 0x115c30f84791373 0x25be295896e9377)) (q (w 0x19ba4dec7fd0f65 0x185416c49bf8c72 0x270e32184be9383 0x8a24e2c4ed07c9) (w 0x13c44a9470f8e1e 0x16fc0f68220938f 0x272e27c86609393 0xf924e6c9ab05b1))) (q (q (w 0x274625889cf87fa 0x5962368165097d 0x3a4e9c8f30921 0xaca4eac1270246) (w 0x48400749d7852a 0x1c8c16149d9824a 0x46c4c549db8d76 0xf5401282b693bb)) (q (w 0x3c1b2848b07ee 0x1854232846707ca 0x2786259861693bf 0xd9400783e50532) (w 0x277c243848506da 0x13f44bd49df93ba 0xf541fb848a93c7 0x119c1f288f506ca)))))) (q (q (q (q (q (w 0x1a2c34b49e588ca 0x12c427484b313cf 0x121c242836507ca 0x40400749e593ca) (w 0x27944f5c11113d3 0x27b6044815493cb 0x27be219805707a9 0x274624389d10909)) (q (w 0x19dc32549f193d6 0x12724f9c22f0972 0x185a4f8c46313e2 0x121415089f58cb2) (w 0x118c4f881490246 0x1aec39182c493e3 0xcc44fbc34d0e6a 0x27ee19882be93f3))) (q (q (w 0x4244fec0fd001d 0x28063fa86fc93ff 0x1ce2501c10902b9 0x178a502c6ff0fc2) (w 0x19642424a0787fe 0xe5c4f24a098c2e 0x27962d485a500a6 0xf92505c36b0b19)) (q (w 0x31c0074a0d88ca 0x121424e8031141f 0x118c25984b90906 0x284e16482f29423) (w 0x17ac1ee89490f8d 0x1e1c4c94949866a 0x1cac35886b51002 0xcc428982bf0e4e)))) (q (q (q (w 0x264e3f087828d63 0x25c42478a159002 0x144c35886010c0e 0x285e19b834c8d63) (w 0x1d5e3cc87e10ead 0x286e2a78a19877a 0x1c9a50ec6410d05 0x28864008a1f8fc2)) (q (w 0x201a511c66f057e 0x1f643514a2580d6 0x28a6003870b144f 0x16242c682490bc5) (w 0x28b63f086fe9457 0xf740038a270ec5 0x28be3ec8762944f 0x123a518c2950569))) (q (q (w 0x1fd43aa4a338a26 0x1aec4be4a358eea 0x162251bc79512fb 0xcc41a64a398bb2) (w 0x28f62ec858a9477 0xafa51fc605057d 0x14044e24a41850e 0x290e13480aa938b)) (q (w 0x19ba522c1a90af9 0x146c2a78a47929e 0x1ab43554a49866e 0x1ab614c80d68d57) (w 0x88c2c68245140d 0x292e17681bd0b16 0x11d4526c6030af1 0x1ea635787750f52))))) (q (q (q (q (w 0x185a527c103001d 0x1e743c34a518536 0x152a52ac72b14a7 0x29662678a578f2a) (w 0x296435d877f091d 0xaac5094a5988ae 0x261e08189869427 0x82252dc10313ad)) (q (w 0xa6c1184a5d8352 0x298608a89d694bf 0x298e3bf86bb14ad 0x18cc32a4a65891e) (w 0x29a61988a4094cf 0x185a535c3311445 0x3d423b4a6d8c86 0x25742a54a6f89a2))) (q (q (w 0x29ce22b848e94e3 0x23f253ac5a50c4d 0x8540fa4a7794c6 0x1924118421584c2) (w 0x29ee52a82c294f3 0x23ea53ec6b110f9 0x1d6a53fc85900da 0x1ae436f475b8f3a)) (q (w 0xef2540c1450dbf 0xd5423a4a8380da 0x20d60748834950b 0x1fda543c2ed10d1) (w 0x1a8c00347778eee 0x251c5194a898d4a 0x1dd2545c45708ee 0xd5423d820b1402)))) (q (q (q (w 0x2a3630384769403 0x21a2472c8e50289 0x1b40a24a8f85c6 0x2a4e116864a9523) (w 0x281e2c58a070b19 0x28ca54ac51b0a95 0x2962531c51314c6 0x1ac44564a598a26)) (q (w 0x2a661cd888e952f 0x72254dc0670285 0x1b41dd4a9d8066 0x2a8638887ce953f) (w 0x2a8e43c835510e1 0xd32552c3f10ca9 0xa541584aa784e2 0x1bfe47086fe9553))) (q (q (w 0x10f410688e18aa2 0x1c1635c87049557 0x3a396c6b90e59 0x150c34b4aad8532) (w 0x2abe3338a750c9a 0x1c82558ca4510b1 0x28a411446b98d72 0x28a61ff83788e43)) (q (w 0x292c2c5858d004e 0xb8c3164a4b837a 0x8bc55ac1f51567 0xa641f086170c96) (w 0xcc007837908d6 0x2ade02985890b16 0x154255cc2e31461 0x23841034abb8eae))))))) (q (q (q (q (q (q (w 0x1b4409827b087a 0x2dc42c8207911e 0x8c4470c26904c2 0x100430b8ab70c92) (w 0x244235829907ea 0x6f40e1800f06f2 0x16242c580330342 0x238255bc053039e)) (q (w 0x178c118840707f2 0x185c46b81cf0c92 0x3c048846b0532 0x14c0d081c3038e) (w 0x8ac2f148e18c9a 0xde40188ab903ea 0x292c470858d07fe 0x23863268053156e))) (q (q (w 0x2384525c31910d1 0x20ac2d385a5155e 0x2386267839b08e2 0x4fa385c70b0451) (w 0x1dd43578aaf8dae 0x230c1aa847b0d5f 0x1dd61cd888f099e 0xf7255bc5fd0af1)) (q (w 0x1dd441547638ec6 0x6ec556477591c2 0x2af617682b90566 0x1b442c4abf80a6) (w 0x1acc36d81429583 0x2a7c561c7590d67 0x2b1603688c306aa 0x2b1e2a887570771)))) (q (q (q (w 0x2afc4478ac510b1 0x21a406c839b06fe 0x20ac47083190eea 0x238634688d48eeb) (w 0x2b163138abf91ae 0x2b12564c22d068d 0x1fd436b4ac58b4a 0x844509471b8e36)) (q (w 0x2b2e47b87549427 0x211403680e91401 0x28064e288c310b2 0x2a7c3ae87050415) (w 0xb4429e849c959b 0x1dd456286670a86 0x24405b4acf8742 0x2b4601983f50802))) (q (q (w 0x1c0c1aa875b0771 0xac05b820b0866 0x16240e588c3004a 0x27e413d881315a2) (w 0x684447806d10fa 0x9a4130885906fe 0xf9456781f50456 0x169402986170c86)) (q (w 0x1dd456283a10b4e 0x73c1cd82111426 0x3a441c47039056 0x2b3e074884493f3) (w 0x198c2608a01111d 0x11ac00780330b12 0x169402987030c1a 0x68410883a10b4e))))) (q (q (q (q (w 0x1c0e0e7882b0736 0x82c2bf88f70df9 0x2164461806d06aa 0x11a41f285d9111e) (w 0x1c0c2e786570c2e 0x169c0e782111426 0x68441583a10736 0xbc159470394ea)) (q (w 0x24601280909403 0x1b446183551599 0x1694381862c9427 0x2b3607782a88e07) (w 0x21f4568c33f121d 0x1dd456281eb15a7 0x18b256ac8691056 0x169456a8ad785da))) (q (q (w 0x1d663e8875895ab 0x3bc41a4ad98db6 0x34e06982a0906b 0x51256dc0970499) (w 0x2ac05b4ad995b2 0x2b7604981888157 0xd3256fc2e31551 0x1a44054ae18e72)) (q (w 0x238c2a84ae380da 0x1a8c4894ae5828a 0xb8c47346a38d4a 0x244e2ed858a8d4b) (w 0x284e46181a91425 0xf9451e885910d2 0xdfc234862d05c6 0x195c2c58a1295cf)))) (q (q (q (w 0xb2442c88690c2e 0x73c313862d05c6 0x16940e7837f15ce 0x19ba509c3a10b4e) (w 0x2ba64fd8ae78c02 0x50a575c6d50285 0x1b4576c2c51216 0x21f442c8aef8662)) (q (w 0x2b1454c8a13039e 0x20ac3818ad50eea 0x284e4ad86d68e07 0x1a54cc4cd08e9) (w 0xb1234ec69f0d3a 0x1c0c46a469f867e 0xcbc16247038eea 0x1e1c35a872b0eeb))) (q (q (w 0x73c1bf88810926 0x3641594ac588ae 0xacc0178a4e95ab 0x2bc614a82e315be) (w 0x21242688a8b157d 0xa543148ad515e2 0x1694029837f05c6 0x22c456287031162)) (q (w 0x1f443804ac58e06 0x4fa579c6db15e3 0x2bd63bf86bb0daa 0x4fc57bc9190925) (w 0x3bc1bf8af988ae 0x1c0c4588ac510da 0x13442a54ac59056 0x29ee53d849295f7)))))) (q (q (q (q (q (w 0x29da57ec6b91599 0xdfc2678aff8a2a 0x2c0e35784769603 0x1c0c5628b011159) (w 0x2c063268abe958b 0x115c5808af51465 0x1b6257ac0ef06fe 0x2c1639c86d98fc2)) (q (w 0x3a57acaf51159 0x211452dca5b14c2 0x21f2583c05305c6 0x1e1c35a872b0eea) (w 0x73c1bf8b0711fa 0x1c0c5628af510d2 0x134457f46b59056 0x1c0c456837f0d6a))) (q (q (w 0x1c0e32086848d6b 0x29be2688a7114dd 0x1ad62d286b50c4d 0x9742f5832b1541) (w 0x223a538c66b0cde 0x1c6c1544a7f94fe 0x39c422471b828a 0x2b1614382c29543)) (q (w 0xf9257ac6b5113d 0x12141fe8aff89d2 0x13ec57f4b07890e 0x2c26231849c95ff) (w 0x169431682d1115a 0x29fe1bf8a7e9617 0x2b660368ad9153d 0x364241834f10b2)))) (q (q (q (w 0x223c30b8a090cb2 0x29fc58588ad092e 0x29d457a85a706fe 0x18b416481eb1056) (w 0x25ac1f244978b4a 0x29fe30b86430cb2 0x153a585c43307a9 0x122c06c814513de)) (q (w 0x27be3ca86d509f6 0x27bc506ca0d14fd 0x27bc1b28a0c93df 0x28cc22a8a7e93df) (w 0x22b44f786bb0efe 0xb2424b839b072e 0x169c2d2837f0c5a 0x20ac53a8af50a36))) (q (q (w 0x211418b8868892f 0x283623188ac93df 0x14c4f784ff124a 0x2bd40e7837f14fa) (w 0x2a5c43e4497892e 0x125c55f492586fe 0x277a24bca750c9a 0x169c2d28053072e)) (q (w 0xea42318b0693bf 0x1c8c4fd887c94fb 0x152c30387950d76 0x22b428984c114c6) (w 0x2a7c4474a6386fe 0x28cc3bf86bb0ea6 0x12142458455069e 0x277431682e314c6))))) (q (q (q (q (w 0xdfc0e788ad00a6 0x16944ef8a7d0742 0x125c580805313ba 0x1aee4158a7515ea) (w 0x277435d8abd10b1 0x125e0298af5092e 0x2b5a35dc467001d 0x29f642c8a638b4a)) (q (w 0x279a53fc3770b19 0x181c24949e78c1e 0x2af6036888e952f 0x185c56bc299025d) (w 0x12741fe83e50966 0x118c4e88485090e 0x14c4ee85a70742 0xcc00749d183de))) (q (q (w 0x119c583c2b715eb 0x2774242848b0c2a 0x5f405b4b0d80a6 0x68404882070176) (w 0x141431389e7056e 0x16940e78b0d0982 0x298c4ee882b0b52 0x9a453e8543092e)) (q (w 0xf8c1ef826104ce 0x27441d48425083a 0x298c55a805313be 0x1ad444f85a500a6) (w 0x5f607581448123 0x2162103c3191101 0x25342a746b58446 0xddc24549d1892a)))) (q (q (q (w 0xc6424b88d493bf 0x2154289885e892f 0x119c14e861693cf 0x364540879e94c7) (w 0x125c4344a7d8a96 0xbbc43440918122 0x16943168091092f 0x1e743d7857e956b)) (q (w 0xba42d2862c961b 0x1f405a4b0f8122 0x2c4e174862c9623 0x1622535c28714d5) (w 0x176451e8a9d953a 0x7241bc858c947b 0x190c30b82a10016 0xf9258aca3d07ca))) (q (q (w 0x28f458a8b1788d2 0x17f43d38ab0947b 0x146c3918a6b0ffa 0x21f44478a6906aa) (w 0x2ac618b884494d7 0x73c55f8a6b1185 0x8bc31389f1147a 0xbc402981f50456)) (q (w 0x1bea51ec2a30c5a 0x28f444f4a6b8ffa 0x7d4117862713e2 0xa8c31682f100a6) (w 0x2442d385a50742 0x24922d3cb0f156a 0x27c62d38b0f039e 0x235a49ac33f1269)))))))) (q (q (q (q (q (q (q (w 0x10944f88abf143a 0x16a402985a70752 0x1e1c28a8a728b4f 0xdfc562872b0f3a) (w 0x249444188a51166 0x7d4133854313ca 0x18b4178868d00a6 0x169c1cd85a50c4e)) (q (w 0x73c0488ab5161e 0x153c20885ea8b4f 0x1fb43e3851b0ce2 0x9dc18782290e12) (w 0x1e5439a8331069a 0x1f8440087230ffa 0x93c0e78a690e4e 0x18b417881f510ba))) (q (q (w 0x164c55f888100a6 0x169c55a80910b4a 0x2462d28627161e 0x18b22d3c3370cdd) (w 0xc2430b45a985e2 0x264c247430b8616 0x1c9e0498b108e47 0x124a492c08b02b9)) (q (w 0x242163c2c714aa 0xba443e40918632 0x27c6177862c93cb 0x24455a4a3d90d2) (w 0x2ad60748af88123 0x1c02587c7050411 0x1c0610686b38d66 0x235c588c6911171)))) (q (q (q (w 0x121a53ac09114ea 0x1ff43d34b1588c6 0x169e29385a69633 0x2c6e15486050af5) (w 0x83258ec33115d9 0x180c2cc4b1f80da 0x2c8e07488369643 0x5860b081631309)) (q (w 0xd220b1c7e11001 0x16ba592c22b045a 0x2ca62da8b278ade 0x2cae00580090261) (w 0xefa596c5f10461 0xbc5544b2f946a 0x2cce297849a9663 0x280614a8a0115bd))) (q (q (w 0x2cd6234852b0935 0x2cde095846b093d 0x11da59cc12b001d 0x203a59dc8ef128e) (w 0x1d0a407c06d00ce 0x2cf63b687438fda 0xac259fc5c10c59 0x2d0611682970396)) (q (w 0x2d0e028805305b1 0x17ea283c5070abd 0x17a44c24b45884e 0x180c2ce4b478bce) (w 0x2d2e2b785ac9693 0x7e25a6c5bb0c59 0x270416b8b4f84ce 0x11c0ad4b518c2a))))) (q (q (q (q (w 0xb5c5a18b4e96a7 0x2d3e094849f05b2 0x43c0ae80250569 0x2d5e29388ec96ab) (w 0x18143ce87bb0b39 0xb1e24982c70f0e 0x1e1e27a84490acd 0x1eba3d5c7e10f55)) (q (w 0x26942bc47bb8f3a 0x2d662e7865e934b 0x1ee20b1c1630f6d 0x139c2b147b98fa2) (w 0x29ac3d94b5b8a56 0x29ae0418a028f67 0x1dea050c0a102c1 0x169416c477b961a))) (q (q (w 0x1f443d64b0d893e 0x56c01181568f5b 0x2d762da862c8fa3 0x124a5afc10b0571) (w 0x24043ed4b619692 0x115c30d849116c7 0x2d9e50a88ee96cb 0xae25b4c94111d5)) (q (w 0x11da011c023004a 0x7d24dcc61b1372 0x99c1698b6b809e 0x22b41c2888e96db) (w 0x15f458c877e96df 0x15ac1c283550926 0x98e131899c9633 0x26762938b6716ad)))) (q (q (q (w 0x121a5abc0490b5d 0x184c1584b678226 0x2dce30982b496e3 0x159a5bac46316cd) (w 0x1aac0034b7787f2 0x2de629884a08d57 0xefa5bdc2450b1d 0x7cc16c4b7d80d6)) (q (w 0x115c1c282c696ff 0x220c45288b3112a 0x26b61a289ac9703 0x63a5c1c1c70569) (w 0x1b8c23c847502e6 0x1e0c3fe87e10ee6 0x115c1aa84910efe 0x1b8e13582d482e7))) (q (q (w 0xa54473826705b1 0x1e0e3fd86708eff 0x2e16322877f0461 0xf4a5c3c56b0b35) (w 0x14c424e4b89873e 0x2c00481369717 0x2e3e13d8812971b 0x1cf25c8c55d02b9)) (q (w 0x26b4473473d8e7e 0x2e562b5859c9727 0x28542484b97870a 0x2e6631985270b4e) (w 0x1b725cdc36b0395 0x3409947bb8f76 0x5cc4134133826a 0x13c16a4135902e)))))) (q (q (q (q (q (w 0x1ede3f087b682e7 0x158a3f0c4f10909 0x115c59d4b9d8a12 0x200429387229677) (w 0x1b9e39f86e68e47 0x19723bdc77b08e9 0x18cc3364b9f8b02 0x2e8e31985a69743)) (q (w 0x20da5d2c3370fbd 0xc7c4214ba7863e 0xf7451787449753 0xcdc4b94a2f86c2) (w 0xa6409b49739746 0x149c4754137852a 0xac12381ca9757 0x290e0258a42975b))) (q (q (w 0x2722069c30901a5 0xb8c500430980f6 0x1c9e0c987269393 0x1a354c6a9000d) (w 0x1a9c00346a18d42 0x7e35b801e800f 0x312353c6c70189 0x1c1c11440c58d92)) (q (w 0x1b1e38482288d6f 0xa4a114c70d0451 0x1d7c1ee42938e2e 0x1c1e3b083dc8d93) (w 0xf72384c76507b9 0x1da41ee470d8ece 0x1c5e3d2856c87bb 0x15b23afc7a10ad9)))) (q (q (q (w 0x1f54304456d8f46 0x18263eb86088ec3 0x18fa3b2c7f10c7d 0x1fbc31f47678fd6) (w 0x1b863fe86e08c7f 0x1d82353c7f50d4d 0x1e7436e47618fea 0x1b963ce86e48dbb)) (q (w 0x7a062c79d0189 0x1fa435b401f8e7e 0x1b263f486c88d6f 0x1f02366c7ed0d99) (w 0x1fb4350473f8fda 0x1b1e3f686c68d43 0x1d7a383c7ed0e0d 0x1fb43b3475f8fda))) (q (q (w 0x1afe3ec86be8ecf 0x1bd2375c7d90dd5 0x1f643a246f58fb2 0x1d363ec874c8e8b) (w 0x1a376c7cb0dd9 0x1f2c11440078f96 0x1c263e587088453 0x1b42361c7930d85)) (q (w 0x1e4c3a346d18f26 0x1d3e3c9874e8e8f 0x1e423b4c7930ee1 0x1e4c35447718f26) (w 0x1c363c9870c8d53 0x1bc2362c7330d89 0x1ccc37c46f18e66 0x1b4e39986d28df3))))) (q (q (q (q (w 0x2c6a399c0091229 0x6a42bf47918352 0x119c1b6800e8f27 0xc5c18c88488f3b) (w 0x1e8e19782c08f43 0xb023d2c1eb0b5d 0x1f2e40287c18e5a 0x19823eac53307c9)) (q (w 0x1f6624287d78c1a 0xcfc49347e989e2 0x1fb630782b28fd7 0x26123f7c9ad05ad) (w 0x15ec2be823907e2 0x1a1c13683468fe3 0x1ff63208a1d0feb 0x125422f83871511))) (q (q (w 0x147c38649158922 0xd5444a4a018a4a 0xcbc4414b1b9192 0xa1c3d14baf866e) (w 0x2ece092800e9763 0x250a5dac1e9001d 0x2840c84bb78d76 0x2860c880a3031e)) (q (w 0x15ea051c91f11dd 0x152a5dcc71d0f5a 0x28141044bbb8982 0x2efe31d8970977b) (w 0xa5c5e0c02f0561 0x1d041af4b419682 0xae45d681889787 0x116c22c8a26978b)))) (q (q (q (w 0x514509847a978f 0x13445e5c0e91793 0x2aee55d83be979b 0x180c15c81a10af9) (w 0x2f3e23d847501b2 0x2f3a5e8c2490bc1 0x1c825e9c95b11ee 0x1a1a5eac1d303b2)) (q (w 0x14344df4bd78c82 0x2f663078662937f 0x5125edc60d093d 0x75c5c34bdd81ca) (w 0x2f86287854a97bf 0x50a5f1c28d0e41 0x37c09f4be58dbe 0x18402c86aa97cf))) (q (q (w 0x2fae5f3814317d3 0x14344df894f0a95 0xa34160494f8986 0x8340d281d10e22) (w 0xa3c1604bed841e 0x2fbc5f48bec97df 0x188c57887e297d3 0x2fc6261847497db)) (q (w 0x130c5f9c50d0a95 0x2fde26089b697eb 0x17825fcc4c317c1 0x23cc23b4bfb8806) (w 0x1e5c3ca895b125e 0x2ffe2608bfd8a96 0xb02600c53507c9 0x242423b8c038c0e))))))) (q (q (q (q (q (q (w 0x4fc36b86d512b6 0xc8c1148730980b 0x1e00386ce8453 0xd7a398c4c717e5) (w 0x2fce2bc857b0356 0x19ba603c03306f5 0x36c09f4c098a12 0x2f94351870a9817)) (q (w 0xc6c1a68327065a 0x1a8e36f8c0b0e7a 0x16725f2c23f0451 0x303e2b58c0d83ae) (w 0x304619f851b0ce1 0xd32609cbe907b9 0xe641e64c15865e 0x1cb43828be8982f))) (q (q (w 0x306608c848497d3 0x100c3304c1b89fe 0x307e1ca88fe983b 0x1212610c4fb12d5) (w 0x1cf450b4c238236 0x309628d854f0f3e 0xefa613c601057d 0xb0a614c06d06aa)) (q (w 0x1fc05e4c2b83aa 0x130423b4c2d8126 0x30c602c8142985f 0x582619c06d0285) (w 0x6440c78c110836 0x1cac50f86e51002 0x1b520b0c51b067e 0x4ec3378c35925e)))) (q (q (q (w 0x1a7c16082030c02 0x135424280d902c2 0x58628d833f0982 0x30de40286e7031d) (w 0x1cb448ec92f1239 0x154261cc79f0f2a 0x1841af4c3b899e 0x2ce261ec20f0afe)) (q (w 0x95c3364b39825a 0x95c3384c3f84a6 0x2a6c21f4c4184a6 0x103c2eb87c30ed2) (w 0x310e2a8854b07da 0x1db2622c0d90289 0x9ec21f4c478e0e 0xa5417b4c49988e))) (q (q (w 0x30c217bc2b9056e 0x311c21f4c4b8dbe 0x103c5fc8c48989b 0x31261ad85510a96) (w 0x313e36487bf0bad 0x2a12628c23907da 0x8e46288c4308b2 0x310e2a8854b081e)) (q (w 0x310c3d483551891 0x1b7c4ad87e512c6 0x310e31187dd0fce 0x313a624c0610415) (w 0x309c61f4c518472 0x15fa613c25304a2 0xe6c24d4c538036 0x315e11c85d698ab))))) (q (q (q (q (w 0x6c1af86ab0e91 0x316e60d884a98b3 0x103c62ec50f1899 0x36415b4c5f875e) (w 0x81443e8145052a 0xfa41f6857f0342 0x23dc3f386df18be 0xb0a62fc6230fba)) (q (w 0x1b7c39681430406 0x315c5f98c618c0a 0x10fc3b687430e7e 0x2fce3ee88f70fce) (w 0xfa41f68c610af1 0x23dc3f38c5f17e6 0xebc20786230fba 0x152c2a88c4304f6))) (q (q (w 0x2fce31187e512c6 0x1b7c621cc33111d 0x2fcc62fc6230fce 0x3186302859c97e7) (w 0x94e12982510589 0x318e2e8835b0f51 0x17441f48ab70ca9 0x31962878984956f)) (q (w 0x258c2a88ab7081e 0x1fcc18988f70fca 0x10fa633c6230fba 0x9cc6334b3d967a) (w 0x1c07d4c67846e 0x2fce6338bf2800f 0x152a633c1a105ed 0x188c3f2896317e6)))) (q (q (q (w 0x95c1288b8697e7 0x184076814498d3 0x31b63d687e298d7 0x31be2b586210af6) (w 0x11dc23d835b178d 0x105420c859898e3 0x816102814298e7 0x50c63ac6df0fcd)) (q (w 0x2a2438a4c778c42 0x31e61f4835e8e2b 0x15e263dc3ed18ad 0x6ac6294c7d8ad6) (w 0x1a741028c4898a7 0x10d43b14c498f7e 0xf6c1ec843e98ff 0xfbc1f9857e87b3))) (q (q (w 0x37c06d84e09903 0x1c24544878f1907 0x183c3304c858ec6 0xfcc6284c87856e) (w 0x315c38887c49913 0x130c26380fa9917 0xcac31d866e991b 0x31662398c58991f)) (q (w 0x32462528c85027d 0x188a649c3f30af1 0x1e342704c9598ea 0x31641af80db0e8a) (w 0xe6c2d5478d88e6 0x1b34646870698b3 0x1222366c43f0eda 0x1b7c1024c8d88c6)))))) (q (q (q (q (q (w 0x3242102c6230fce 0x315c2bf4c919902 0x1db43a1873f06be 0x153c366843f01be) (w 0x312c3f289631922 0x4fc3ee88f71902 0x1b7c0a1806100da 0x320a366c6230fce)) (q (w 0x315c3e18c490ee2 0x1b341ed878d0afe 0x4fc03680610406 0x312c38286df0286) (w 0x1f7447b8c810fce 0x814151827b0c46 0x173c32e420597e6 0x153c208866a8d9b))) (q (q (w 0x118c60c473f8a2e 0x1db6209854e8e87 0x6323c6c6530afd 0x261428c854f0826) (w 0x1c060818d8626 0xa8c0a1813f00c2 0x1b9c36f84c509a6 0x133c26b87e512c6)) (q (w 0x9dc31187e71896 0x8165f9820504e6 0x230a5f9c43d077d 0x641054205840a) (w 0x312e34d86869893 0x258c3f386e70319 0x30419986230fca 0x4fc0308059000e)))) (q (q (q (w 0xd3436f82a30286 0x188c3f3873d063a 0x63626984c509ae 0x30f40f186f90e91) (w 0x6ac030820e8df3 0x1aa46058322987b 0xc8e35b870f0e5e 0x3204637806d0df1)) (q (w 0x69411f8209041e 0x23dc36f8c310646 0x1cf41a682fd0fba 0x188c3f38705187a) (w 0x1be623189648647 0x1cf4397c3330699 0xc8c605c6230fce 0xd3419782a3031a))) (q (q (w 0x63631187e70e7a 0x8fc2bf8473027d 0x23dc36f8229034a 0x188c3f382fd0fba) (w 0xccc15184d1099e 0x188c3f3873d069a 0x4fa0c6c205031a 0x46c00743238dba)) (q (w 0x3246578820c9907 0x2bce0a28af3041d 0x319a64bc5fd0e7d 0x32660a2820f01b2) (w 0x31da5f6cbed041d 0x1c1464c4c9b80da 0x32660fe81390dbe 0x10fc06f8a890edd))))) (q (q (q (q (w 0x1dbe02c806718e2 0x31c61f483ed0f51 0x1b7c635876f1931 0x15442a5840f18e2) (w 0x1f743f2895b12c6 0x17aa3b7c6230fce 0x19c62e4c9d8f92 0x154455b854b081e)) (q (w 0x23dc3f987e512c6 0x1b40c686230fba 0xfa459e4ab798ee 0x9645f24b3d98f2) (w 0x1f7447b82090afe 0x2f9617e87e70e0a 0x15ac37a86a303c5 0x8242be82590e16))) (q (q (w 0x8fc39e834d0e0a 0xbdc0d0857f17ca 0x4fc03380d9167a 0x4e41a683291932) (w 0x23dc39e81fd0546 0x103c3828c3d0fba 0x188c3f386df1862 0x258c2a58551040a)) (q (w 0x2adc0c686230fca 0x18ec33646a39936 0x121c1fe8504956f 0x1dbe64d876e967b) (w 0x1f8e31087b90fc5 0x1a8c0c682050edd 0xfb4478418d9186 0x2f9c513420587d2)))) (q (q (q (w 0x1a8e6358bf91862 0x1dbe38687c30ba9 0x1c825f2c7cf0bd5 0x31766358c3117ce) (w 0x9dc13986df0626 0x814207898498f3 0x15442a58bf90626 0x31e43be879f0ff2)) (q (w 0x1fe6267827704e6 0xccc63cc31d0e41 0xc4c6358c3117ce 0x1e7c39e86df069a) (w 0x50a64cc4cf0a96 0x9dc3874c9f91c6 0x46417b4ca184e6 0x329619a834c9947))) (q (q (w 0x1d5e2a78757077d 0xccc653c3131309 0x1b6439c834d063a 0x281410646a38d46) (w 0xd2c4754a05869a 0x1e5439e892f142e 0x32a628d854b0f3e 0x1a8c63187371829)) (q (w 0x2812655c551081e 0x127a656c1d1065a 0x1542657c39d025a 0x7642ce4a199432) (w 0x1e2c18884e09963 0x19ba3c5c6c9130a 0x323c4c24cb3900a 0x32de22c8474996b))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c40286df17d5 0x9dc1398cb507ba 0x24245168c128f17 0x304e5828144945b) (w 0xd3265cc92f0ce1 0x191433147838f06 0x6360c688d29977 0x586139827702c1)) (q (w 0x1cd448ec9091239 0x2b0c1df4cbd869a 0x1b0c3e685ea997f 0x74430080a50ce6) (w 0x1a7c160803f03ae 0x1b84484892f0322 0x19ce19f81430daa 0x15ac5ef84170b39))) (q (q (w 0xcec3904cc183ae 0xb0c162828d051e 0x82411c857a8677 0x1c1447b833b034a) (w 0xcee3de87b50e5a 0x128262ac46318a9 0xe6c1e94cc386fe 0x1a7c5108910998b)) (q (w 0x32663fc8c989223 0x2ffc3324cc78a36 0xacc0e5824901b2 0xb8c14a8aa91392) (w 0x121c1fe837a97ff 0x2c0838cc9890a 0x126c028812f1997 0x1a7a666c463093a)))) (q (q (q (w 0x1cf4396834d0406 0x2fac4858bee8407 0x333e3b183dd1512 0x151455c80d91791) (w 0x1d641058c290342 0x73c0a186db15e2 0xd54171829505aa 0x33463dd81448a8b)) (q (w 0x298653081cb1551 0x1dfc4eb8b410691 0x32d455f43498d4a 0x9cc13b84c3099e) (w 0x2bc43cc820d0a96 0x1b5436d86d9125e 0xa5416a81cf0286 0x1d5c21c843505c6))) (q (q (w 0x27240e54b4186aa 0xd32669c2e31552 0x1440974c139826 0x1a8a66ac49d0936) (w 0x146421c873b12c6 0x326455d834d0a1e 0x2a22351c4cf0ff2 0x335e6188be718d6)) (q (w 0x29f266cc34f0775 0x29f624184870982 0x273e24289cf090d 0x1c3266dc72d0f79) (w 0x32b266ec5170a1a 0x14343b14cad84e6 0x2adc6504cdf8a2e 0x1d743a98be9125e))))) (q (q (q (q (w 0x1d342f58393153e 0x337466f83dd0f9a 0x1d4e28685170662 0x18ee31d828d1445) (w 0x1b843cc876d0321 0x1db60a186d50db2 0x19cc36c827b15c1 0x1c3a339c76d0286)) (q (w 0x3b463c476d863a 0xd542678bc901be 0x2fa622c8bf095c3 0x328421a84390e1a) (w 0x2bc43ac820d1852 0xd5436b86db12b6 0x32b41898ae097e3 0x25f64be86fa95c3))) (q (q (w 0x1d4c3ab84350f15 0x1e2e5708355099a 0x10d421c80ed199d 0x2aee4a78abb1792) (w 0x1cd439c84351459 0x1e2c3a9834d0eae 0xd544a78abb099a 0x1e2e65c87948ea7)) (q (w 0x2ba2516c46314f9 0x46c4e74a7d925e 0x2ba640286709577 0x2bb25f8cbf10285) (w 0x284455d4cb9865e 0x4b41d08617001e 0x127424d85cd0b42 0xa54231862d1996)))) (q (q (q (w 0x1a344b64a1185c6 0x21c450888849577 0xb5433c88d69423 0x17342d085a50c2e) (w 0xa54171862b0c5a 0x4e42318ccd0936 0x1d6466c45a183fa 0x50c28d86db145a)) (q (w 0x118c24d837f0b42 0x16860fe8a11113e 0xd3439c86d90285 0x29841248aa88cf3) (w 0x235c55f88d512da 0xc942a24a1185c6 0x211450886a31932 0x230c43e8355179a))) (q (q (w 0x2ffa2a2c18d03fa 0x21145308b251682 0x331c1718bcd11aa 0x7f4461887d06aa) (w 0x151419b851b0cce 0x2af42d0888f0a8b 0x46c55c45a1831a 0x2c34096800f15ea)) (q (w 0xb8c31685cd145a 0x118c665887d052a 0x284655e81fd113e 0x223c50885450319) (w 0x6342d08509157a 0x16863468bd68a8b 0x2fc2508c1391999 0x28b6570831303aa)))))) (q (q (q (q (q (w 0x19842e784c10f51 0x23543d4c6411576 0x50c36b8a2d157e 0x2bb2516c8d706aa) (w 0x1d4e198875303ae 0xcc43a981d515d9 0x227c6568a2d0ea7 0xaec0c688c31422)) (q (w 0x28462a2888f157a 0x1e640c781750a95 0x211436a86d90dc2 0x273c19781190286) (w 0x118c28485350a6e 0x235c19886728dc3 0x1b8644f85090dc2 0x1e64516cbbb0cc1))) (q (q (w 0x235455f86d90c82 0x235c19786a30286 0xd5465687530a12 0x223c55e88c30dc2) (w 0x1516508818d0a8a 0x2fd42a584cd199d 0x1b86267854a8d47 0x152a3a9c43b0aa1)) (q (w 0x276c36a479989ae 0x1a845f5828f1423 0x16741c7874b0ea2 0x18402c833b1982) (w 0xad219dc1d70ad6 0xdfc2514a618c1e 0x514471854e9573 0x2af61ca83e491c7)))) (q (q (q (w 0xd3439d89631955 0x133c64c87f90a1e 0x10fc3b4870e8ff3 0xa342e885d30826) (w 0xb040c886550a9a 0x1cb437387f312c6 0x74440287ff1006 0x146c319891111da)) (q (w 0x13ac1f24ae1867e 0x464243899106ca 0x118c60f884508c6 0x2c3462d8696961b) (w 0x2112586c4630a86 0x2c3433386971836 0x227a586c54308c6 0x230c55f832f0ff2))) (q (q (w 0x30423fcc66710fa 0x2014351854f0822 0x18402c82030f3e 0xcfc28d889f0ce6) (w 0x1fe4339c8d710fa 0x15141718b0d0d47 0x135c5704b41831a 0x63c0b8813a95c3)) (q (w 0x5c619f86e70406 0x17f465a83e90af1 0x201460889710822 0xf6463d81710f62) (w 0x328438887690f8a 0x9cc570851b0622 0x5860b0854d04ee 0x16c20b8c31f11c1))))) (q (q (q (q (w 0x80e1cd8c550cf6 0x1b543ca81610699 0x235c28d891d0e6a 0xebc0b0c32f1186) (w 0xb8c0b8887d08c6 0xf640b8867287b3 0x63417185451682 0x1da6231893c87b3)) (q (w 0x25c6225836907a9 0x1282570c34f1615 0x1d41e94b0b8736 0x11141e94b41873a) (w 0x266c1be83d09777 0x2476198891c97d7 0x9ac0fa4bf18daa 0x25c25ffc5af0b56))) (q (q (w 0xb8c43e497180fe 0xf4c4cd84529823 0x5c60b88b0c98b7 0x316e62d841f07a5) (w 0x15c45044c7b8936 0xe6c0078299020e 0x118c3b4808d18f6 0x127c0228c7a9413)) (q (w 0x5c434b8a09073a 0x7f42a1813908c6 0xf2a504c0ad0c4a 0x244263dc3d3004e) (w 0xdf41e5491183ae 0x151450486a29957 0xf661ec818d05c6 0x3a351c3311979)))) (q (q (q (w 0x262c2434a09966e 0x32bc504898b8786 0x18b443e876908c6 0x28262a2818d07b2) (w 0x262a656c1d713ed 0x118c0b0498b873a 0x331e0838486997b 0xebc0b88cbd1619)) (q (w 0xcbc0eb8a04961b 0x126c28486a311a2 0x19c13d81711316 0x118c3b48a09161a) (w 0x6341ec862d0b76 0x272400741718a8a 0x1424250812d1413 0x2cdc44f88e11932))) (q (q (w 0x2822586c171031a 0x19dc24e8a098256 0x2d4233bc2950c2e 0x15c433b4b518932) (w 0x2c341ce81fd16a2 0x6341ec862d0b76 0x257423b46778a8a 0x28225a8c54b161b)) (q (w 0x19dc0fe8349025a 0x1fe21ecc18d07b2 0x19de0c683d902e2 0x19ca3fccbc10565) (w 0x5c60b883d90cee 0x1f1c0c783010d8d 0x9dc24d85ed0a12 0x16741a6837f04e6))))))) (q (q (q (q (q (q (w 0x1b9439a8cc117be 0x1ca439589090f72 0xcbc0eb856b058a 0x199c2dd88c31196) (w 0x118c4c543d988c6 0xf6443e46778ed2 0xf66313862b05c6 0x28744c5c26d0bf1)) (q (w 0x307455d4a0997ae 0x307602283cc9783 0x6340b88c110c55 0xcbc19d8aec9933) (w 0x230c44f88cb03ae 0x151431385bb075e 0x178455d433b831a 0xda422583cc997b))) (q (q (w 0xcec64c4ccd80fe 0x5c40c6854507b2 0x232c48888d48677 0xcec2dd887d11ae) (w 0x5c4313862b05c6 0x5821ecc18d0a8a 0x126c28486a304f6 0xebc46b88450cee)) (q (w 0x19cc2318c1b08c6 0xb8c19d83d91932 0x15140b886270c56 0x12cc3254161831a) (w 0xe7409684a082e3 0xcee235800e831b 0x19aa1ecc37d0799 0x2640c445458c66)))) (q (q (q (w 0x19de08c82b28ce7 0x18aa0b0c1611159 0x92456f49118d2e 0x1a343208cd30cbe) (w 0x146c19b87829933 0x336621085fa999f 0x153a5f9c06917e5 0x338621a83b9082a)) (q (w 0x1542671c2750e5d 0x31a41a6479b8f36 0xd4c2e8857899cb 0x33a61bf849a99cf) (w 0x153a675c3ff06f5 0x1041c74c7398e6 0x1ebc4d7847499db 0x33be1978190935f))) (q (q (w 0x33c619681db057d 0x31cc208840d0b31 0x33ce3e385ec98e7 0x126a67ac5190a9d) (w 0x8f40d74cf78a6a 0x33e63ee861e835f 0x33ee1ae80ed08f5 0x199c2d58a750b59)) (q (w 0x33f621383aa94eb 0x138c1f245a38b46 0x1f92680c4ef19ff 0x10f42a74d0392c6) (w 0x341e21d854c9a0b 0x1592684c10b0565 0x1a4c3154d0b8886 0x343e348862a9a1b))))) (q (q (q (q (w 0xa4202817f013d 0xa605a80bb0486 0x5720bfc4571371 0x26d2121c083021e) (w 0x2f4c67c45558aaa 0x168c34149b586aa 0x33e61aa83ba8b47 0x2d5a688c0490755)) (q (w 0x11c0ac4b57808e 0x135c42e4d1385b2 0x345e2ff84909a2b 0x25362a5894d0921) (w 0x127268cc5cf0af1 0x340c2a74d1b8252 0x1f40ae4d038c36 0x2ff268fc1091a3b))) (q (q (w 0x270424f4d2189a2 0x1e40074d238252 0x349e28a894c9a4b 0x1274694c4250755) (w 0x34b6235849f1a57 0x56a697c07d02b1 0x2532698c073024e 0x16140e54d338982)) (q (w 0x1140ae4d358066 0xdb45cd4d3782ae 0x2dce5b9858c9737 0x34e634e874106c1) (w 0x237a69dc0970179 0xd543bd4b499692 0x16ac04885ac8ef7 0x34f628a854e8123)))) (q (q (q (w 0x124269fc7db0c35 0x15bc2c44d419202 0x9b43714d438b6a 0x3516231849e8dc7) (w 0x1a926a3cb9b0915 0x35020b9c29502e6 0x153c52487950bfe 0x291e523854a9493)) (q (w 0x35062da856f0121 0x1d8a6a4c23d189d 0x25642cc4d4b922a 0x25642ce4d4d892a) (w 0x35461cd83ca9a9f 0x269a6a9c4630905 0x120a6aac56b06aa 0x13c43324d5786d6))) (q (q (w 0x5d60ba818e9ab3 0x11e20b1c1630cd9 0x240424949a5934a 0x35760968d449ab7) (w 0x11ea1a4c12d0691 0x15ac2bd4d5f86aa 0x358e22e894c9ac3 0x19b26b2c4c50a16)) (q (w 0x2f8a6b3c6331282 0xb141608bef03b6 0x129425684769ad3 0x2d8e5b1861e9ad7) (w 0x1f6a636cc6d0c35 0xb0430f8d6d9212 0x35c62b786169adf 0x2f32191c3230e3d)))))) (q (q (q (q (q (w 0xc4242471f80da 0x256c23a4bcd8906 0xacc14c8af49ae7 0x39c09f4d758572) (w 0x35e606c8af89aef 0x35ee2898331123d 0x122a6bec51315f5 0x124a6bfc11706da)) (q (w 0xe5c2d54d8196c6 0x6f415c4d838bde 0x1f726c3c2eb1b0b 0xf326b9c61f1ae6) (w 0x9240e44d8986de 0x36362c384889b17 0xf426c7c36b090d 0x13fc3314d918736))) (q (q (w 0x32ae63d8caa9b27 0x1e226cac6411395 0x176433147c18f82 0x366617889809b2f) (w 0x552587cb0f0f61 0x8608481890042 0x15926cdc6931395 0x109424f4d9d888e)) (q (w 0x30e42a54d9f893a 0xbbc1594da1865e 0x369627d89909b47 0x121a6d3c5bb0c4d) (w 0x12126d4c48507fa 0x1eb42be4b3d967a 0xe8447f4dab8e3a 0x36be29b849c9b5b)))) (q (q (q (w 0x266a6d8c27b0699 0x1a0a6d9c39b0b76 0xcc433647f58fea 0x36de2da86269b6b) (w 0x12726dcc6910c4d 0x5b26ddc49b00a2 0xffc2f044bb8976 0xe8e1d184a09b7b)) (q (w 0x1caa6dfc4631b75 0xcbc0c786e58dca 0x10ac2fd4dc18f46 0x370e2d785ab03e2) (w 0x127c250841f162d 0x11c02783d31336 0x2de46e184a09b8b 0x371e1d385af009e))) (q (q (w 0xd1a6e4c04f093d 0x240c24943478be2 0x372e03689038776 0x1a1a6e6c0690285) (w 0x27ea343c6831316 0x373e3de898b8e5a 0x1dd2358c1d70d61 0x7dc02a4dd183ae)) (q (w 0x7de2318c2080ab 0x25e26b7c6011add 0x37562318dd3821a 0x375e25e84b50909) (w 0x19926ecc60d1b75 0x11242b04b7796ee 0x11241b383cc9bb7 0x377e13d87de9bbb))))) (q (q (q (q (w 0xdac2454de1865e 0x35a6f2c1131bc7 0x48c07f829908d6 0x24dc4b783e481af) (w 0x379e233848492df 0x14bc1d1c1270745 0xe746ee896e9bd3 0x363a6eec079024e)) (q (w 0x183432e4deb88ce 0x37b61fa83f90906 0x36ea6f7c0830799 0x16f43164df188d2) (w 0x2ba63968ae89be7 0x16ba6fac46b12c9 0x16ec1cd8bff1b8a 0x37de4a886709b8b))) (q (q (w 0x26426fcc56f1b89 0xdac1e54dfb821a 0x37fe1cb83d29bfb 0x128403c841f0799) (w 0x14542a54e01824e 0x38161d5849a9c07 0x354a703c1131321 0x11a424e4e0986d6)) (q (w 0x16346c585889c17 0x4046f54d8b8c22 0x383603c815a9bd7 0x55a689c1251a25) (w 0x96c2f64e0f832a 0x384e346862a9c23 0x38562bc84c10d99 0xb6270bc4f10905)))) (q (q (q (w 0x44c15a4e1983d6 0x11c0248d229c37 0x387e1f0853c9c3b 0x198a710c5c11625) (w 0x3fc15a4e238982 0x22c0ad4e25837a 0x1f8e3f1859c9c4f 0x78a714c2710fbd)) (q (w 0x91c0e44e2b8dea 0x38be16f82b29c5b 0x38c616f81bd1461 0xdf2719c07f0799) (w 0x38d61e58c7b07fe 0xcea71bc9210585 0xcee250849d074e 0xac271cc2650bf5))) (q (q (w 0x360271dc1bd052e 0x12941ee4e3d88ae 0x96c0ef4e3f87e6 0x1e92720c5990b3a) (w 0x32ec1184e438ade 0x38c07b86aa9977 0x119c08386ac9c8b 0x392622483e49c8f)) (q (w 0x24841604e4b8886 0x393e48089091c9b 0x3bc42284ff113d 0x11a467b4e5181ce) (w 0x394e09484a099ef 0x390a2eec5dd0b1d 0x13bc4b54e438b72 0x1bac61581b09cab)))))))) (q (q (q (q (q (q (q (w 0x30ae387870b0d52 0x395e137842f0bf1 0x240416180410925 0x39663f387db0e5a) (w 0x1cac72dca5311dd 0x23ca72fc9271cbb 0xcdc5b184911282 0x325409f49418a4e)) (q (w 0x2c6622b8b1896c7 0xe145cb89590929 0x1b41c288fa9cc3 0x19c13d8c129cc7) (w 0x39962988e529827 0x512733c3550af9 0x15c63ac61f18ea 0x39ae49788f29cd3))) (q (q (w 0x15ea5a5c1ef1695 0x146c5fe4e6d8b9e 0x259e4b384909cdf 0xad2738c4f11c0d) (w 0x262c3c44e738c2a 0x39de0e189129ceb 0x316273cc4631b1d 0xfc41dc4e7b8ade)) (q (w 0x39fe177862a9cfb 0x3a063b087810925 0x19aa741c6910c51 0x1542742c6330a26) (w 0x109c1d44e87887a 0x1dc0a94e898b5a 0x3a243d24153824a 0x3a2e1fc85888f4b)))) (q (q (q (w 0x1782746c2e70c59 0xf2a747c4070496 0x3a461a7837f0866 0x159a749c2e91a19) (w 0xfac2704e95883e 0x10342ff8a329d2f 0x48c6fa4e998e7e 0x3a6e231893a9beb)) (q (w 0x16725bbc4f516ed 0x118c3f04cc39986 0x65c2278c2c9d3b 0x5ce17181729d3f) (w 0x37b26d7c4631b5d 0xbac7124ded87ee 0x54e17281529c4b 0x34b2631c4d918c5))) (q (q (w 0x19045e04d2d801a 0x29262898a489783 0x14fa3d4c68d0f51 0x389229dc53b07c6) (w 0x119c665453f8532 0x2f063468bc09997 0x812638c3eb18e1 0xb8c1a4420589b2)) (q (w 0xf440188bea8693 0x130c26683dc97d7 0x29162b58a449c4b 0x1994643860d1b19) (w 0x363608c84ff0cc2 0x18341248dbd0911 0x4643308c870cca 0x289440f4ea189fe))))) (q (q (q (q (w 0x3a3c0c44a25901e 0xb0a751c6651d1f 0x3a960eb82870e5a 0x31a412e897d0411) (w 0x1bea4becbdf03ae 0x1bee0eb828713b6 0xd7c31a845b0c11 0xecc1f88c570d52)) (q (w 0x15f42bd87f1002e 0x82401e8ea50f62 0x1d1c3df86fb0416 0x1674660870f0d6e) (w 0xa1c4be856b03ae 0x118430446fb8352 0x2f1c30444618c7a 0x313c3a2863706be))) (q (q (w 0x2f0a31bc3f10ec6 0x1184304869d08b2 0x8e437d86370c7a 0x15f42bd83b307e2) (w 0x8246608ea50f62 0x75c2ce820b007a 0x1f242f644618ad6 0x18de3888be48c13)) (q (w 0x82a31ec1ad0551 0x287237dc1d900b2 0x2c0b647bf8d1e 0x1fc65d681cb030e) (w 0x25f632184ed0cc1 0x19924edc5710c2d 0xb8c3154bad87fe 0x24244808e369787)))) (q (q (q (w 0x315e227856697cb 0xe1471bc45f0925 0x36ae6d582a89d4b 0x3a9e09f891911dd) (w 0xdea51fca3f0b35 0x16622c2c0330b0a 0x3aae2b58ea9870a 0x3422756c6410c2d)) (q (w 0xe2c5134eaf85d6 0x3ace1c284929d63 0x128a75ac9dd0909 0xa3c1614eb788d2) (w 0x136455284749d73 0x31e275dc7f312b6 0x256c23b84750036 0x1a7436580f898f3))) (q (q (w 0x8d611a81b29d7b 0x55a68ec10f1a39 0xaca75fc12301fe 0x14544594ec18226) (w 0x19d430b4ec38a36 0x3b1e26b88469d8b 0x223a596cb2d0b65 0x3a542b14ec9887a)) (q (w 0x3b2e3468a1c9d2b 0x38ba766c8f70f21 0x14c2504e2f852a 0x1242504ecf809e) (w 0xe6c59a4ed1808a 0x38ce1b68e329da7 0xf66004807507b1 0x3b5631c851d0cd5)))))) (q (q (q (q (q (w 0x19b276bc51f0921 0x1d441c84d6f9ade 0xf40768ed98d56 0x124c5f38143027e) (w 0x1f9c3ed86df1202 0x261276dc4570c42 0xf9276ec51d0a46 0x152a76fc44d088e)) (q (w 0x2612770c54f07d6 0x170c7464ee3886a 0x16f42e188c09dcb 0x3ba62f388ca9dcf) (w 0x3bae41782e51101 0x3a5c776c7090f1d 0x39ee2db8e7a9d2f 0x2612777c0c1031d))) (q (q (w 0x16b213ccc4d04f2 0x3bc62b781eb0b72 0x61a779c0c9097d 0x2c017802b02da) (w 0x1c2c37a81de9deb 0x2ff62898bfc8deb 0x3bde21a83810771 0x8e15880231559)) (q (w 0x26f416186050b35 0x2ab63f387db0e5a 0x3be6235812b0939 0xaa25d6c3fd1759) (w 0x183c32e4efb8352 0x1dfe170877e9dfb 0x3bfe0938ed102a9 0x49c7678ed112ad)))) (q (q (q (w 0x3c060948b0892af 0x3c0e19d83ab0941 0x16ba782c2df1551 0x1d8a783c1ed074e) (w 0x297a784c5110a16 0x297e16d87ef03ca 0x3c2e08782e11705 0x289a786c9ad0d15)) (q (w 0x4442454f0f86a2 0x6a41074f1186da 0x16b402985aa9e27 0x1d8c3a683909e2b) (w 0x3c6609482d89e2f 0x3c6e0ad80c702b9 0xb12520c1d71481 0x1eec2bc4f1d83ae))) (q (q (w 0x23ac2908b468f77 0x3bc0a04f1f8cda 0x3c8e3028ea89e43 0x237a587cb0f0af5) (w 0x2a5c1614f2592b2 0x2a7654e858a952f 0xad25a9c04f16a5 0x1a8a793c29505c2)) (q (w 0x32400746a38a26 0x35ec24a40c98062 0x27fc0aa4f298a26 0xb847604f2b8326) (w 0x1cb453e4f2d852a 0x29f630f87e70fb6 0x1cb4601cc030925 0x3cbe3ed89010fce))))) (q (q (q (q (w 0x2f32798c4631c2d 0x3cd62788f3388c6 0x26124e0c9c10939 0xc543884f37865a) (w 0xa2c5ea4f39861e 0x2a2466f42898512 0x75c63089fa99bf 0x1f6c4de87e70e5a)) (q (w 0x2d261c28b4898c3 0x19525b0c38d16c1 0x3c7279dc6350992 0x55279ec7e70e5a) (w 0xb12688c49f1a22 0x75c19887e70e5a 0x37260298dc89e7f 0x2d2648089bd1691))) (q (q (w 0x2e1a7a0c0530755 0x19c23d9ca5d0f66 0xcc46bd89210f96 0x1aa437b4a5d8a26) (w 0x165c5114f439c82 0x144c6bd8f291242 0x120a511c33114ba 0x180c7544a5d86f6)) (q (w 0x20044c987b711be 0xee2742c5131d0a 0x1f2a565c5791596 0x23b448f87cb9242) (w 0x1ddc5424ea98662 0x115423b47778caa 0x3d1e1aa84789e8b 0x15e27a4c5130929)))) (q (q (q (w 0x19aa0d7c57d035e 0x32da7a5c5170bce 0x110265bc3550992 0xd742be4441988e) (w 0xe345ca4c478356 0xfbc2a841d983b2 0x1c527a6c439077e 0x1c5613e806300b6)) (q (w 0x1c427a7c32b156d 0x113c2b04f5184b6 0x1c2c0ea8a889ea7 0x18d425286549eab) (w 0x3d6616f88e69eaf 0x2a5a7adc4cd0aa1 0x1aaa54bc03d0076 0xcac3874f5d8082))) (q (q (w 0x115c75d4f5f866a 0x3d8e013815c9ec3 0x166a7b2c1cf0589 0x10444c24f678bfa) (w 0x3dae0ea8ebc9ed3 0x3db628a89210f45 0x166a3a9c4d30ea5 0x26127b7c25904ba)) (q (w 0x87221bcce3086e 0x3dc54441cd839a 0x3dc602c8140843b 0xf47b9c0410419) (w 0x4545274f758722 0x3dde3478bd6949f 0x3de6104823b0365 0x3dee355838d0925))))))) (q (q (q (q (q (q (w 0xa4a7bec38d1c79 0x38fc2bc4f7f85fe 0x12bc3b1835b08ea 0x115c4778493082a) (w 0x24043ee88f712b6 0x3dfc3e986210fb6 0x115c7bd86a91512 0x3b431087db1202)) (q (w 0x38fe2b58f7d01be 0x324e1ad8c9308e9 0x2e1c5ca84170bd9 0x12a625487d29efb) (w 0x123c7c0c4170a89 0x1e3c26f4f838a46 0xf6c26f4f858e12 0x2d8c1518e3e87b7))) (q (q (w 0x124c02c8f729c7f 0x10547ba4f738d56 0x1d4422b88ef0926 0x1f9c38284571ee6) (w 0x3b431087db1202 0xc4c3854f8781be 0x31c42528c849f13 0x115c6148a85070e)) (q (w 0x1f943ad87dd12b6 0x82a7c5c41501da 0x3b6402c804118ce 0x186424984151f16) (w 0x1f9c382813908ae 0x36431087db1202 0x38fc5b280df01da 0x32dc1ee4c6796c6)))) (q (q (q (w 0x1c1422b8f871ee6 0x1f6c480895b0fce 0x1f7463180df01da 0x30c45444f878c42) (w 0x9dc1398f891f1b 0x319c24984151f0e 0x24043f386df08ae 0x37c07686210fb6)) (q (w 0x319e5b18e3f16ca 0x124c1c58ed707b9 0x115c2b58f7b1926 0x24043ee88f712b6) (w 0xe4271fc6210fb6 0x32de3a883dd196e 0x13e44a9894110bd 0x32de3558cb69f0f))) (q (q (w 0x318c65b803d0285 0x124c20a8f8710ba 0x115c42b8e3f11de 0x1f744ad87e70dbe) (w 0x3b431087db1202 0x2d8c074883301be 0xd6c23a4c6798ce 0x142c3558e2507ba)) (q (w 0x23bc249803d0a22 0x3b406f8c670286 0x1f9c36f845716c6 0x1f6c48087dd12b6) (w 0x3ae45134c678c42 0x2a5c78b8e3f83ae 0x35ac1f7835506ba 0x1cb423b84790282))))) (q (q (q (q (w 0x1f744ad87e70dbe 0x23bc22b8493082a 0x3e2631087db1202 0x2a2419683310c11) (w 0x26f40ec8f3d17be 0x31c465b46098fb6 0x256c76c8c291f16 0x10543f2875b0fba)) (q (w 0x182461880df01da 0x1b7c7c480ed01be 0x115c24984150fce 0x18843ed890111de) (w 0x2f7e1968d688c13 0xa3442e8c79063a 0x12bc42b87d31f0e 0x2a241ee8f09094a))) (q (q (w 0x15ac1c68f7b1926 0x115c249841511ee 0x20cc06f80ed11de 0x1f6c480813f01d2) (w 0x1cb436f87dd12b6 0x319c30486210fce 0x318c7c3885c996f 0x129471283dd10ae)) (q (w 0x10543558ed9150a 0x3b447784570926 0x4fc074883301be 0x1f744ad87db1202) (w 0x182431087e70dbe 0x3b6a304ccb718ce 0x105465b8609070e 0x1f6c480849311de)))) (q (q (q (w 0x78a304c4570c42 0x319e105820f04a2 0x82a65bc067041d 0x1642498d698082) (w 0x6cc11382929e7b 0x83411281e2844f 0x78e63382350366 0x3dcc35582351e79)) (q (w 0xc040c542938de2 0x9cc65080a50652 0x3cf631f87d28603 0x2f543e9831d0ec9) (w 0x3de47bf82fd0b2a 0x3b5c37383010fbe 0xa4c66b86c100ce 0x3b6435486ef0e0a))) (q (q (w 0x1f6c480849300b2 0xa8c06f80ed08ae 0x1f9c36f814300da 0x16476c8dd10c42) (w 0x1824293814300da 0x3b43f386df0e5a 0x124c20a8b6301be 0x115c31087db1202)) (q (w 0x8d4106429396ca 0xecc51743018416 0x124c0a08415002e 0x11e41f788ef1ad6) (w 0x2162304c45708ee 0x3bc43442938526 0x18cc7b083dc8d83 0x1b023b2c51d0a46)))))) (q (q (q (q (q (w 0x3652149cb630526 0x205c4178dd18d1e 0x20aa7b9c8251062 0x254c46b4f798526) (w 0x3e2607f800e9f0f 0x275a7c5c52d07c9 0x3e460858f8f85c2 0x329a7c9c2e105b1)) (q (w 0xe045134ca78992 0x16dc5934f9586ae 0xe2c0e989849f2f 0x38ae715870a9f33) (w 0x3e6e4258f911105 0x232a181c3030fa5 0x3e5e461888f1f2e 0x289a7cec1f30b5d))) (q (q (w 0x132e07984cb09b6 0x83a624c0131891 0x220200cc0130032 0x272a7cfc82f05c2) (w 0x190443b88370d1e 0x3e8e14a8f929f43 0xefa7d2c29505b1 0x20c2220c3810882)) (q (w 0x8fc2eb4f9b9f36 0x2fdc3c9423f8f22 0x1c342b6479388ea 0x3cf27d3c381070a) (w 0x3cf61c08fa70e1a 0x3e9e26c84c90ec5 0x3ea645a84f91081 0x3eae45c84f91089)))) (q (q (q (w 0x3eb619483330e15 0x32821ebc3d707b5 0xc4465043db861e 0x8fe3e2823e9f5f) (w 0x1c243c7831709bd 0x26b45eb44df8a4a 0x190432e887d0bb6 0x1c2634788b88cbb)) (q (w 0x11dc1f78d6b09bd 0x1f744ad845708f2 0x3e5226fc5150c42 0x19723c7c351070e) (w 0x142438488c31f56 0x124a32ec51501ea 0x147c07184570f1e 0x137c32e88d49f57))) (q (q (w 0x190c1f244df96ca 0x137e26f88d68cbb 0x1f0c288877107ad 0x32042eb8c4f062e) (w 0x11dc3c88d6b062a 0x35a21ebc1a908ae 0x39146b4c493007a 0x115c292851f07ba)) (q (w 0x23dc4ad87929f63 0x1e4c1ad8fb08f27 0x14540d484570e12 0x24043f387050fba) (w 0xf5c46a86210fb6 0x1ae43ee895b11ee 0x235c5b286210fce 0x149c5b243d789be))))) (q (q (q (q (w 0xac71643d787ae 0xef226fc58f0057 0x1cb43d1479380ba 0x18843f38e2d850e) (w 0xf5e18c83d71f63 0x1761c3805d0775 0x78a7d9c1d70b3d 0x78e2498eb30766)) (q (w 0xc7bf4fb586c2 0x1bbc37b87411f6a 0x1c14480870d0d92 0x11e41f78d6b0fce) (w 0x18843ee895b08ee 0x89a001c52508ae 0x103c3c942278dde 0x1d1c3868361082a))) (q (q (w 0x140008d69044e 0x11e46b583ef0006 0x1c144ad875b08ee 0x18843f387dd0fca) (w 0xf5c5b2890108ae 0x57c06240039a7e 0x5c7d7820e818b 0x3e1406286ab003a)) (q (w 0x14941f7870d07ba 0xc3f387050fca 0x11dc23c8b651ad6 0x115c31087dd12b6) (w 0x31620a84928007 0x28bc113c3870925 0xc3a0c001018a 0x11dc23c8d6b07de)))) (q (q (q (w 0x1f743ed895b1202 0x14545b284570c42 0xe347ba400396ca 0x35a402e82350926) (w 0x1d2c07080f30996 0x1c343838f850dde 0x2e4a02ec47308ae 0x3e7c4eb423593b2)) (q (w 0x78a3c9c86d1102 0x78e51786ef0dee 0x149400d8a010e82 0xb8415946ef8a3e) (w 0x36443e82951056 0x6846b44a2f90d2 0x34fe07084ca9727 0xc1eb8293145d))) (q (q (w 0x28be1f485508007 0x75c1478f951e2d 0x14943ba87a30926 0x19a43e94f7f88ae) (w 0x1dd40ea8f7e8cd3 0x1f6c48087e70e5a 0x11dc23c83ef1ad6 0x18843ee895b08ae)) (q (w 0xa3c3348bee9f2b 0x7400b820a8cd3 0x3b62105ceb90d56 0xefa7cfc01b0f1e) (w 0xfac75e8f970026 0x3e7c23a805d1a7e 0x2fbc0e781d503ae 0x1c14396832f0eea)))))))))) (q (q (q (q (q (w 0x1d6c3ee895b0fce 0x2404249837f0fca 0x3e5422b86210fb6 0x72202ec51f0a4a) (w 0x1740014d3f8bb6 0x1761498b6507ae 0x3e5e3df85ef07c9 0x1760fe864d00b9)) (q (w 0x3e7e75c8c4901f1 0x6c3558a2f07b9 0x3ebc51787409f5f 0x258c3ed890108ae) (w 0x142c28886210fca 0x28be239805d16ca 0x1d7e3af87670fa5 0x1d2c1c883511e79))) (q (q (w 0x2fbc24983270ebe 0x115c51780050186 0x1f6c48087e70e5a 0x144432680030c42) (w 0x2d9402e850b0a26 0xa34181475f83fa 0x1f7c15e87d28607 0xaf61818ca10c7e)) (q (w 0x1c34369856d1f3e 0x11d426884cd1c4a 0xa4c1eb84570ebe 0x1f9c382872d0fb6) (w 0x142c28887dd12b6 0xc310805d0a26 0xc0e0fe8b650c9a 0x1d042b682bd0415)))) (q (q (q (w 0x11e42668e250e1a 0x1cb422b830308ee 0x1f744ad87e70e0a 0xc31087db1202) (w 0x142c28985110c9a 0xaf602e81fd16ca 0xc041f483b71a71 0x134437484750aa2)) (q (w 0xc066248ebd0d3a 0x11e4266820b07b9 0x3ae45b0830108ee 0x144428582bd03ae) (w 0x24044de896300ba 0x1f94396870512b6 0x18843f387dd0fb6 0x2d9422b864d0006))) (q (q (w 0xe0fe829307ae 0x17636786ed0365 0x1b22105c23d0365 0xaf607c86cb018a) (w 0xc0648080050002 0x205a181c51516c9 0xede06c88371f1e 0x3e231fcf8f10ed)) (q (w 0x1760028d6900ba 0x71c34ecd37001d 0x29ac34e46cf8572 0x1a760ca86cf1116) (w 0x18fc34e82e110f9 0x21a406c83b71056 0xc7402e8ebd017e 0xf5c5b286ef06a2))))) (q (q (q (q (w 0x24043f387050526 0x6c18f83030fb6 0x18843ee895b08ea 0x15b202ec45703fa) (w 0x6cc3e982090b2a 0xc4c18e86511942 0x10547d3870d0dd6 0x115c75e80c30926)) (q (w 0x1f9c382829307ae 0x129431087db1202 0xede26c81fd16ca 0x9cc13b8525194d) (w 0xc041db80190adb 0x115c02e84a509b2 0x1c1414983d716ca 0x7f431087db0fce))) (q (q (w 0x2fbc7b5405d863e 0x11d400d832f0eea 0x1cb414983d708ae 0x18843ee895b0fce) (w 0xc0618f805d03fa 0xedc34ec1d50ee9 0x17431087e70e5a 0x329a02ec301063e)) (q (w 0x641398277018a 0x115c18084d900ba 0x24043f3870516ca 0x78a02ec6210fb6) (w 0x24043a085251402 0x1f9c38287db07ae 0x13645b28d6b08f2 0x256c22b805d08ee)))) (w 0xf1c6210fba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9334597491833365504041),(3,25389360799403214108672004),(12,1333091880732368901),(15,130868728892618215167950853),(16,8117288054694513655941),(17,828761848245461126),(20,66800826099900788803485832),(21,98967322140813),(42,4665444488107986224187216522969223),(46,37783396425430796618506261),(72,9187550532977523703905),(80,86441664432639502880841745),(81,4685896380921659506743),(85,515045322516465967765447049350),(98,1540283305202171983),(100,108312298430598),(105,100067639189659),(107,968373436022988947),(153,117659959230615),(154,4624775672867487420407409579376664),(155,963869838073323654),(169,6752269527285920596103),(176,8412530502476195242009),(177,1616862093402554430),(178,9224371956933029240979),(184,1144052860663341242),(185,1121500773102297223),(186,1288081176716099613),(190,1261037034399662085),(191,544986138285875220),(198,999917328266616967),(215,881501563282706316697627066372),(230,4706083583113257583045430704406660),(236,13208332683068834127879),(241,309521583517129085899675869188),(251,1139528917520589001),(257,636378257774015593834987724966),(258,14021056788617746849869),(259,138550679355445),(261,10773389486384832880644),(266,833265998501306502),(270,14647097629632178044934),(275,1540278906820042759),(276,4575053767648745979932),(282,77075810226509984157606020),(287,8276104624689716081488280485699604),(289,7416419879479216906373),(297,170427993694255),(305,105015844151461),(316,222853690697250034379311685678),(324,31131795439656287464644612),(329,756671263690891289),(350,3813556751203746239079683124430947417143263236),(355,31133049957879183223218214),(379,9150400304462475493524),(385,66526963753045),(388,8523301086745796616327),(389,124258908332187),(401,20736843796),(413,1040453574142902404),(419,9408915964909225197750),(420,628948804001927862463782781063),(465,999917328669024391),(487,69823140833611887920095368),(491,544983389372325929),(492,564564738657337360201624461447),(493,222104905981993),(494,224306412503116),(539,792310944914547797315796959249),(544,54500295161359005361595757087886016520),(560,59488956659663841706005026728650768388),(587,136901614051380),(596,15237452008780970213426),(605,122608030015634),(613,28110661603829374198628358),(623,71335072983970160288530573),(643,5192920848324896149781944565596316),(669,139653010940118),(671,1031423831812808851),(674,1720444885033402462),(682,1139548159779528865),(694,309513725241047173779583017001),(706,1049450876786745509),(720,1148557009912316094),(721,633902378359536630985406341254),(723,210015244730455),(724,136904768299161),(750,8449626711987856973988),(772,846853755896494440585397215252),(795,4095636594410358423596),(797,4685896367176019271718),(798,11363649242107861958661),(799,8264956580677005606966),(814,139105066926284),(820,1022632168886658640545730453523),(825,8117490718327281189009),(827,959367887847833757),(828,34088081891336),(835,9445881521098660233422),(846,170427993628679),(847,170432825581606),(848,216055242866692),(849,572010484828921904),(850,1121500773102297238),(851,15384953880132746117139),(852,222652312633348),(853,224851335888900),(854,7748447747163028619411),(855,22884327444),(856,38387195238940657773371433),(857,19931537416),(858,8560118009300698333224),(859,213858904293420),(860,3547445),(861,117112149426308),(863,3252489),(864,98961750958101),(865,3318031),(866,3350799),(867,216057927548972),(868,213861052039244),(870,1153060609606778989),(872,3318037),(873,3350805),(876,3449113),(878,3514649),(879,3547417),(880,1585335794821480533),(881,1076461478293684399),(882,2547999),(883,3547423),(885,3252517),(888,3350821),(890,17531416839961858464342022),(892,1040449725718405270),(893,10920936384940078211079),(895,2892073),(896,216195324652494856),(897,1153061709319880894),(898,3547433),(899,216060075294796),(900,141304359002208),(901,217707194990636),(902,222657145061452),(903,222105241501740),(904,224854020571180),(906,1480737233094692327419541605974025),(907,224307217989731),(909,1955580071587468181512),(911,29319587400947447055491097),(912,2140029502323630850052),(913,1724948482110406726),(915,7674552683927042113669),(918,3547447),(919,21475229743),(920,1585336894333083677),(921,4422080338314117699579800034803847),(926,3547457),(927,14094897809210108289103),(929,990910129817165981),(930,3252549),(931,3318085),(934,3252551),(935,3318087),(937,1585335794821341201),(939,3579091732649990455304),(940,3481929),(941,3514697),(944,1878068121400131634),(945,217709342736460),(946,126045569810015116986081365),(948,968391031363379333),(950,222109737893934),(951,4021840617514677665836),(952,3318109),(954,20804198438),(955,309521886043794948981476966473),(957,32644723786275777512284196),(959,824258249356419222),(961,572017632124321840),(963,9445872500153832251552),(965,1589840494832894014),(966,13134644785966200946724),(967,27204041057644087159070738),(968,107605761626495690282967060),(969,9297825614067810074648),(972,1585335794821480477),(973,66526963794000),(974,959382732597141638),(976,16912711733),(977,20804198450),(978,4706091024657542299553403883536518),(980,126039925673850285035528260),(981,3449189),(982,3481957),(985,33249260523574189116170278),(987,3449191),(988,3481959),(989,1265570875697807428),(991,1148557009174143198),(992,188570405363762),(997,14131746243216962732087),(1000,828750302635278469),(1001,1860053722890649650),(1002,1148541615004664012),(1003,140754468700371),(1004,1153060607593455764),(1007,8120680496),(1008,1139534415078768788),(1009,544992186337902630),(1012,1153060607929000084),(1013,170432825581621),(1014,138001058799764),(1015,9408668240540568223894),(1016,4624934149143186556485144841265300),(1017,3416445),(1018,9445881521098123067574),(1020,101167217918085),(1021,3137857),(1022,9445881522747390509238),(1031,900799093062967305),(1050,810733700538114069),(1062,833250047327371304),(1073,689132662241525788),(1135,12618036868861838114889),(1136,141304358969468),(1137,3579091732646768836616),(1138,3579091739243838603272),(1139,855785096552554646),(1140,828761848581169285),(1141,1720444885033271358),(1142,1720444885033271351),(1143,188022797295701),(1144,114860497212369227316109380),(1145,1720444882952806462),(1146,110511187443849),(1147,3416421),(1148,423386198426460168),(1149,436896997308571656),(1150,188022998622278),(1151,1148536116574019782),(1152,3383639),(1153,3210102804131778953224),(1154,13209264929290070712358),(1155,3800452665382795665449),(1156,3383607),(1157,2547993),(1158,279253417023709204),(1159,382840056878374937),(1160,1144052860529148088),(1161,9335097462319832473764),(1162,14648255077280830267396),(1163,1153061708313116883),(1164,2810137),(1165,154487692648530),(1166,227057674731575),(1167,1544804497485185079),(1168,188022797295667),(1169,959353042293014660),(1170,7416419872882147139732),(1171,170428463505461),(1172,1531274456680013844),(1173,815235655194001542),(1174,99516071190662),(1175,3383679),(1176,188022327517254),(1177,4685896380921458180151),(1178,69824827531319),(1179,1013428127551529110),(1180,1261054626854281224),(1181,959382182840926341),(1182,959382182841196677),(1183,1612349146651205702),(1184,8523817047),(1185,990909030104211609),(1186,1153058407294894249),(1187,2810197),(1188,38387490409365485067534399),(1189,140754603188444),(1190,436900847076171858),(1191,572010485097603134),(1192,210562987049040),(1193,140204712927452),(1194,140204713124072),(1195,8191322753158112985223),(1196,2941271),(1197,3416405),(1198,2892117),(1199,8707894651363880632489),(1200,8560329705974398525606),(1201,3514721),(1202,1040449725517078678),(1203,14094852773213029253207),(1204,115465033918161135642271814),(1205,990909030104408265),(1206,140754603188460),(1207,8302003219252859027591),(1208,1044947826981871749),(1209,69827377684528),(1210,2629943),(1211,837769048171552933),(1212,1139527817807241364),(1213,990909029768831124),(1214,140754468692125),(1215,6715303975492518330420),(1216,136902688047273),(1217,84122639433780),(1218,3320765255823988736044),(1219,101167217746067),(1220,117110337872019),(1221,1950128461331185702),(1222,968384434159108228),(1223,828761848849703060),(1224,120960709206164),(1225,3449175),(1226,1603336997244919844),(1227,21476401200),(1228,121510330744989),(1229,1044947826982305928),(1230,572025877991956535),(1231,3416373),(1232,1535756613347213332),(1233,25692699239112873404039188),(1234,32644723813297375276466196),(1235,30528992889958886600376340),(1236,959379434061930643),(1237,100617327526020),(1238,140200551833772),(1239,1607835650211070020),(1240,1148557009912398008),(1241,1153058409375244457),(1242,55617265968618711317913673),(1243,140754468700269),(1244,544986138151632916),(1245,544983389372448788),(1246,3383655),(1247,1720444883154198590),(1248,8191322743814277611670),(1249,9335052421375286984858),(1250,139103053660317),(1251,140204712927445),(1252,136901480063109),(1253,1153060609606819997),(1254,6789226069126456328324),(1255,981901830849675412),(1256,436900846740570182),(1257,14094852773211955454014),(1258,118207768879236),(1259,101167352160404),(1260,100615582834820),(1261,1126026365982359730),(1262,117110136283270),(1263,1031445275242299525),(1264,1017935026519163058),(1265,959379434061930644),(1266,136901614051382),(1267,9371909852130196578344),(1268,959350843269759108),(1269,117108257235078),(1270,7416311777694326096017),(1271,1474716),(1272,136904768397465),(1273,1157563659545469103),(1274,9482765988852080984242),(1275,34088551841830),(1276,7379400237759766667285),(1277,1396185707164614694),(1278,707149264137011332),(1279,86321931657350),(1280,222657480679500),(1281,6789122481387425824901),(1282,279249567927812104),(1283,9298203974172413362340),(1284,9445881522747927675086),(1285,8560320698775009566884),(1286,14295916630),(1287,83023128215684),(1288,154485075099686),(1289,2793753),(1290,3137879),(1291,21475876912),(1292,3579082725450735730696),(1293,3579091732649990471688),(1294,1153061709319880926),(1295,3449143),(1296,3137847),(1297,4686022490508124414007),(1298,900803498021822473),(1299,3320765255821304053764),(1300,1067469673342738564),(1301,9298203974172413624516),(1302,12987660888501130109022),(1304,828762948898160788),(1305,12618144956902162448454),(1306,2793801),(1307,1589804757013643302),(1308,9335097462319832735940),(1309,175930383720496),(1310,136904768167988),(1311,108210298332287599078989862),(1312,11437445230550093045801),(1313,13825794191),(1314,13134545706772720951337),(1315,4686022487209388245054),(1316,69825498636368),(1317,1474685),(1318,1603340847750471748),(1319,99516339626118),(1320,1126024165750956215),(1321,3514711),(1322,2810167),(1323,226505905651804),(1324,4686035998007800537158),(1325,828762948898103430),(1326,68916889244808478203641988),(1327,77076031591943567811354774),(1328,1130504673687797908),(1329,1126024165952250003),(1330,3579091739247999860806),(1331,1711437685778645084),(1332,1396185707164639270),(1334,1139534965237235890),(1335,3579091735399373381661),(1336,115457101795687044351639596),(1337,1540282755446382662),(1338,9408961004756541432034),(1339,436900847076171846),(1340,140204578291884),(1341,3210102802481504731174),(1342,4686017981958345646118),(1343,8560320698775009263749),(1344,238045945298952),(1345,12101424440460527869977),(1346,12544240884268099321929),(1347,136901614182452),(1348,218254266122244),(1349,38386973855493776128655380),(1350,1531274456545517588),(1351,136901614297140),(1352,1261048030589820948),(1353,1144052860663316653),(1354,193522570109020),(1355,12618969110134265028615),(1356,12544222866021097775172),(1357,153934379556881),(1358,71335183677961894102401192),(1359,12101392913613734617113),(1360,85765463941141),(1361,8412616117598292582454),(1362,14020088513049064480837),(1363,21476286526),(1364,101167352160420),(1365,240188175608655739887695306760),(1366,1697917539570868262),(1367,27917492244),(1368,1278005),(1369,136904768413877),(1370,391859901523271705),(1371,1720444884026376251),(1372,999917328870326343),(1373,140204713124076),(1374,981902929958609095),(1375,141303955308668),(1376,92363875885065),(1377,22079021064),(1378,170427993727014),(1379,3579082725450735730756),(1380,105015575691437),(1381,32644723813294625893433412),(1382,11363577184513824161817),(1383,85767611424789),(1384,572003885611655193),(1385,819724956874481689),(1386,101167217917973),(1387,6715430092779323318406),(1388,2693539924121657483284),(1389,8707655931444088512657),(1390,8117288054694178070661),(1391,136901480063140),(1392,1044945623596015685),(1393,756683907134595081),(1394,3579082725447514095624),(1395,1720444882952634419),(1396,1400689310483333182),(1397,27649056776),(1398,279253416017076232),(1399,4685801787734345695257),(1400,3481897),(1401,1771072098453726330888),(1402,108312969494662),(1403,154487222845510),(1404,391859901523238932),(1405,1585320401457291293),(1406,15975263202941212065817),(1407,139103053717710),(1408,141304224751742),(1409,414377900465397780),(1410,2629913),(1411,7268832414440585576582),(1412,122060220833942),(1413,1040453574143320214),(1414,1589821251701587988),(1415,32644723813277031559643172),(1416,141304358969440),(1417,136904768413849),(1418,118211795779732),(1419,118211661643980),(1420,3800484190580992712740),(1421,9371972920119111884869),(1422,571987391796158472),(1423,10920801280799883444249),(1424,1612349146651058246),(1425,6715317451105014849557),(1426,17047216301),(1427,1044962122512515238),(1428,1121523316177813670),(1429,117657945956485),(1430,77077544414117043620905126),(1431,1535771458297954312),(1432,828762948898037893),(1433,1013428127752904902),(1434,123709756727494),(1435,118210789040275),(1436,118209782145156),(1437,423388948346871828),(1438,76170591758968490734878868),(1439,136904567234744),(1440,8560257638483815964807),(1441,896317493198864519),(1442,139654017376430),(1443,38387490413869084560539692),(1444,15237474527328594370598),(1445,8781695141208258961583),(1446,136904701452472),(1447,569517405582540486678446145689),(1448,3579091739247865643028),(1449,828754151395762311),(1450,6789217068524942598277),(1451,1044962122310688903),(1452,140754468946029),(1453,9445746396066401747101),(1454,136904701681848),(1455,828761848245624985),(1457,8120377364),(1458,66526762426453),(1459,959382182505652377),(1460,572025880273731646),(1461,819750800968704151),(1462,105014636109975),(1463,117661166788679),(1464,124806919266468),(1465,70126147029240945290018964),(1466,968391031027835033),(1467,1153060607928934560),(1468,1148541614467629206),(1469,8449626707038779580580),(1470,12101424440460393652241),(1471,8523224525002509566087),(1472,5152261941744786387369497058590758),(1473,8449437547608159715461),(1474,76473819184913246393303190),(1475,1612349146651205670),(1476,8560329696077853819015),(1477,1148541614467727510),(1478,117659959222405),(1479,9664077865),(1480,77681785940469776760602760),(1481,103374078792684203267137543),(1482,1612345298226036774),(1483,13208332683068834390054),(1484,69827377684562),(1485,7859218307238809895077),(1486,1153045214430232671),(1487,77380587633865579531305157),(1488,1720444885033402430),(1489,210015244755031),(1490,8523817008),(1491,100066028134454),(1492,126454307201126),(1493,1720444885033214014),(1494,140754468577477),(1495,17047142463),(1496,20804198453),(1497,824242854582960260),(1498,824251651749724292),(1499,8117526758668903694468),(1500,1391671665264181284),(1501,8560221605838304977032),(1502,1445681871416770596),(1503,1720444882952609847),(1504,140204713124045),(1505,140754199961781),(1506,564567155623429272985993978004),(1507,3136320334185749331972),(1508,3394583752915957219336),(1509,3394583752916225695752),(1510,120960574963845),(1511,881516073455075025397207441476),(1512,130307430383781),(1513,126037305911851280644087876),(1514,31131979875570177766735876),(1515,1153061709319749822),(1516,139104060407987),(1517,138003139313814),(1518,1261023840260128773),(1519,93695551297136766188830724),(1520,193520556802139),(1521,16624611794786442849337348),(1522,1860038328989442086),(1523,153937332346899),(1524,1531277205727518788),(1525,70126110207819738898407560),(1526,544961945942654984),(1527,170428463505427),(1528,154489907298359),(1529,12101501001654058819601),(1530,1585336894333083733),(1531,140754467790941),(1532,193520556793941),(1533,130307430523052),(1534,38386973855493776128589844),(1535,70126220951332925597876358),(1536,1148540514956067020),(1537,12618969110135272095799),(1538,3394583749619435642900),(1539,1026932878649893029),(1540,1720497661725851710),(1541,8120565807),(1542,13208332681418425950249),(1543,13208332683067693391913),(1544,136901614280758),(1545,279245718563225617),(1546,21475287088),(1547,7674777890300112208007),(1548,990909030104211613),(1549,1139527817807437981),(1550,7674750867053080666247),(1551,1148536116574019785),(1552,1139527817807634633),(1553,990909030104211589),(1554,69825498578992),(1555,14094708658021262041135),(1556,99135643833552435346219033),(1557,51509613221243524374070328495995764740),(1558,62871559003799854209179781),(1559,1531345375045763092),(1560,153934379556871),(1561,153936527171609),(1562,3137817),(1563,210562785460250),(1564,1589840493758890039),(1565,1585335794821406800),(1566,10920927381589449711621),(1567,1720444884831576111),(1568,1720444882952527919),(1569,153945049997337),(1570,153941627314184),(1571,13134536697925339521029),(1572,1333088032240345093),(1573,77078319285482020820205758),(1574,3320778767723590647824),(1575,4575283472122610548780),(1576,4575283472122610548785),(1577,13134568224769045602309),(1578,1040453574143418569),(1579,9445746396615218036881),(1580,8781695141208057897161),(1581,70125962683406745123029128),(1582,84627943580750642961260569),(1583,109959283286041),(1584,13909417045359224873001),(1585,1878069770868924493),(1586,29319956358351318570876972),(1587,732949363068065805943653335046),(1588,1612345298225864751),(1589,1261054627659587589),(1590,2924665),(1591,544994935452770340),(1592,1878056575655616589),(1593,13209454080476299665487),(1594,66522131365896),(1595,8120377352),(1596,8458074317540998078810788578082822),(1597,1044949476249747589),(1598,1603340847884836932),(1599,14610258205025279508553),(1600,1603336998922854436),(1601,959366236432646278),(1602,2515249074903823188992562502352900),(1603,9445872497403442266260),(1604,4575283473772683313201),(1605,37480722140567033904218156),(1606,990910129817288852),(1607,210015244501051),(1608,1914056232663302152),(1609,107606942186589563183054925),(1610,2302073),(1611,14094897809208564785231),(1612,77078356174455570743861416),(1613,66525352763417),(1614,1783486482179801134),(1615,23689633800),(1616,222105241526313),(1617,74961259944326311638704280),(1618,175930383663151),(1620,69827377766492),(1621,70126110207823587592184006),(1622,463904850171002921),(1623,968389382095954055),(1624,13208332681418425835527),(1625,1945624866200469566),(1626,945824576877196547209141010476),(1627,10920688686960572833809),(1628,30239120105480),(1629,1139540462862188716),(1630,9408979025202096210092),(1631,360328106927661064),(1632,13208332683068297371689),(1633,108207052178234428346875942),(1634,8560329699926614810760),(1635,959382182505652371),(1636,8412674679794329354372),(1637,1026937826452086931),(1638,923348437818286213),(1639,69826371133488),(1640,196264503443464),(1641,9187505470039859232936),(1642,8191322758107861549202),(1643,1788082989398564889),(1644,139654017458350),(1645,2941239),(1646,1824027674583752780),(1647,38386973868998523199995908),(1648,12987985061900918005828),(1649,21475221521),(1650,13209309965288424849455),(1651,13134644785966536564809),(1652,122060220809287),(1653,1067478469435760772),(1654,12027664488512367419431),(1655,157236471455758),(1656,1396172513025081391),(1657,1765480330611507246),(1658,193520556703823),(1659,140202431144134),(1660,12101519022649973981192),(1661,12544240884268098854917),(1662,1076486768202145926),(1663,1013431426489106636),(1664,123709890928846),(1665,66526963810384),(1666,1585320401457192977),(1667,12986944728738600427537),(1668,828761849185149081),(1669,9445746397715132653728),(1670,139104932864184),(1671,140204444491960),(1672,4665486586532983400160371099746452),(1673,6789226075723727536263),(1674,9297915671219567656989),(1675,188024743510103),(1676,1603411766250586180),(1677,999917328870596761),(1678,6789217058628868120709),(1679,6789122481387425898629),(1680,38386973864499874327928852),(1681,7932991765588678590617),(1682,905307647540011140),(1683,53332488675410),(1684,1035950523265114246),(1685,69521167673658758919274630),(1686,1035946125218201747),(1687,6789090952341408063621),(1688,7932928701997742432391),(1689,995348850271772754),(1690,1049447026616762533),(1691,828750302635262087),(1693,62870636653085369849487496),(1694,193520556761168),(1695,76473302878739515617616004),(1696,1121527164602982497),(1697,1121526065091354820),(1698,118211795796118),(1699,66498779297098099254927508),(1700,4575283472122610548773),(1701,846779399948766841137961443332),(1702,4058747620860099223622),(1703,1544791303614152742),(1704,8560329699926614810820),(1705,120960709206212),(1706,31133566480230643780583444),(1707,1031445275242807497),(1708,1153060608667295957),(1709,227054990278726),(1710,968391031162069127),(1711,12544240884268099248148),(1712,1603340847884836900),(1713,436900847076204631),(1714,68725987041367),(1715,572025880273862718),(1716,103374078441400680801665031),(1718,3088695),(1719,14093884495994609451063),(1720,1126026915805282482),(1721,544986138151632964),(1722,887310293809660038),(1723,153935184896025),(1724,671084178938839065),(1725,1544804497686716471),(1726,12987079838376353505309),(1727,990909029500035205),(1728,66526292623430),(1729,9408884439714182586569),(1730,1031425481885687956),(1731,1031423831812808852),(1732,8449545644995674964101),(1733,70126147096801536703266948),(1734,9445872502353392214173),(1735,1031441426750709908),(1736,8560329699926145007752),(1737,1139548160517644445),(1738,1153061709319774365),(1739,1139548160047939789),(1740,136902687924377),(1741,1139548161390157981),(1742,9445746397715132317841),(1743,118211594543254),(1744,572010485298987063),(1745,1121495824964198548),(1746,1139528917520588948),(1747,140754200355017),(1748,117112082899092),(1749,30528992813381748808515604),(1750,1148544913002610895),(1751,1148536116775346326),(1752,175926021529617),(1753,9187518998432538239112),(1754,1720444884832075831),(1755,140754200355045),(1756,140204444549345),(1757,122060220809351),(1758,130307430326444),(1759,122060220833927),(1760,51680737902618),(1761,76775349875234927529214087),(1762,75264155684704446714396840),(1763,8560329705975069728903),(1764,118211594215559),(1765,26297162171447533185081369),(1766,153936527040529),(1767,1616862088905768998),(1768,140204712927389),(1769,1139527817807241369),(1770,1139528917520195737),(1771,120410818699412),(1772,138003609215111),(1773,8302034753246612496544),(1774,8449622213886123122823),(1775,66524614565905),(1776,66524144803857),(1777,1031445275242733716),(1778,8449599694788474871961),(1779,120960574455955),(1780,1013428127551135879),(1781,1031441426146336915),(1782,1153060607123661005),(1783,7674750867053080682629),(1784,122060489285767),(1785,136904701313193),(1786,1040449724912705683),(1787,4685968444013859700798),(1788,75264155698215245596508328),(1789,990910129816969369),(1790,8560320691627848442054),(1791,8560329696078257004680),(1792,64987400661665223802036359),(1793,193520556802135),(1794,69521425950599287018160262),(1795,990910129817165977),(1796,1031445275377049801),(1797,122060489285782),(1798,7416419867933875028103),(1799,8301863581822666064020),(1800,1648386740299874343),(1801,140204713124024),(1802,881490688558824548731148017732),(1803,1139534415078768836),(1804,8523224525002509721750),(1805,7859141737249454194841),(1806,7932928714642126086279),(1807,1144037465621381325),(1808,1121522214787014809),(1809,139105000063069),(1810,1837521980522930254),(1811,7416419872882147139734),(1812,11879260222),(1813,30829748465705265861550086),(1814,29058588725),(1815,100617462030484),(1816,1031424932129874068),(1817,7859249834636969386117),(1818,71637415128354257066598598),(1819,188022327394323),(1820,139654017433777),(1821,1031427131354554537),(1822,66526292648006),(1823,6287802019983819595468743240630276),(1824,886453927976544622506294968326),(1825,1040457421293019305),(1826,1842018980395655174),(1827,959366236768223379),(1828,1013429776953229513),(1829,123709689569481),(1830,12618969113984703643703),(1831,1860038328989499447),(1832,1139532205316579349),(1833,999917328065290393),(1834,1013427028241260745),(1835,16040902799),(1836,13909236889828251287559),(1837,235851553103957),(1838,170980367065173),(1839,3468379745758382317621),(1840,3800484194429417627686),(1841,3800466176181677662233),(1842,9408852905718818726041),(1843,13134536697925339783204),(1844,75324666880020),(1845,1860056471401291838),(1846,1603411766250586148),(1847,4685909894469320687636),(1848,9335065929424987136153),(1849,950360688592978068),(1850,1544804494867841062),(1851,9335097462319832539309),(1852,1031442526463664276),(1853,1071983720276877513),(1854,12101555048698482335814),(1855,140754199945369),(1856,4501446954582872211506),(1857,1148554809748234424),(1858,38388006954235494054682697),(1859,1585320401322975249),(1860,574474002033391393989526339718),(1861,8560320698774741164228),(1862,136904768413865),(1863,8744783632610385698964),(1864,1044945619904946245),(1865,1139547610023387289),(1866,1153045214430617760),(1867,307037240588872628475169177628),(1868,945892588104301574292467490895),(1869,968391031363108997),(1870,1139534415213011092),(1871,8301940153461960220805),(1872,9445872501803636400285),(1873,77380587534779236272545940),(1874,1540287703248609299),(1875,423386199433093140),(1876,572025878461734967),(1877,13208364209366677250121),(1878,1148557008368713906),(1879,815249400431616153),(1880,255042852133805447216663412740),(1881,1540287703248683081),(1882,990909030104211590),(1883,999919528229519510),(1884,170427993604115),(1885,15385147574503101579341),(1886,15717068780756244143063044),(1887,7932928713543084351635),(1888,959367887847833753),(1889,139652338819167),(1890,9482775003198496850098),(1891,9150287690829337993309),(1892,109957673000977),(1893,1148557009912447198),(1894,126041880375618785197236244),(1895,122060220457095),(1896,122060220211335),(1897,1040455223679312073),(1898,1720444884026613847),(1899,188022595969106),(1900,30830486416546749686530052),(1901,36573769570993471343886361),(1902,38386900045993434027507756),(1903,123709689569425),(1904,193520556818509),(1905,240187571441019956135555612716),(1906,136904567087273),(1907,1121524411662123108),(1908,126452360929359),(1909,9297992271997732044824),(1910,191870819483724),(1911,1288081174635388947),(1912,1071983720276615337),(1913,75566055071195379098886291),(1914,8117549279416625111173),(1915,12101501009351378804804),(1916,122060220588179),(1917,11363649242107862130708),(1918,1153060608667254963),(1919,8191322730618124664967),(1920,999917329071923353),(1921,67103316016415098771914884),(1922,100617462030500),(1923,8560329705974398263431),(1924,1783478785128718412),(1925,8449433044008532385925),(1926,9408965508355497320620),(1927,222854899623056136557652131844),(1928,990909029500002437),(1929,10920927384338698674184),(1930,1071984270166999175),(1931,30830929165428868883472390),(1932,7932928714643804045465),(1933,828750302635253896),(1934,1396172513494884393),(1935,7748194943148349920961368431214636),(1936,1261054628464893960),(1937,13208364209365737611315),(1938,13245226167367962869833),(1939,824258248618221716),(1940,572010484829044791),(1941,5792966772360890876038),(1942,117110270763161),(1943,1697904892972613687),(1944,1139534415213011140),(1945,120960709206149),(1946,1139534415213011077),(1947,27203708975712865310138412),(1948,27447959598),(1949,1711436585126027349),(1951,1697926885419704361),(1952,1035941177416278183),(1953,7261357683376656168054850616082436),(1954,1531339877957410836),(1955,12544240880419607224340),(1956,1540300898059345990),(1957,14093884496543895789647),(1958,12987985061900783788040),(1959,210015244632123),(1960,1842033274382549031),(1961,8302034753246343725201),(1962,143617668984422448746939432964),(1963,1711436585126060123),(1964,855784546662424726),(1965,1585320400853270605),(1966,1842011282874712068),(1967,222109872152620),(1968,15385147574503235821645),(1969,7268845915344198598789),(1970,170435509993527),(1971,1612356293946564646),(1972,33551012273072582468943916),(1974,1540401503373287479),(1975,1612345298024652847),(1976,1261030437329993735),(1977,5608377720136915976216),(1978,807226369888206533188024401961),(1979,1148557008301703358),(1980,756688308402839637),(1981,123625283092460846325055492),(1982,110629920931005530200457254),(1983,465557787459732251359224409636939187429382),(1984,14093884498192559104071),(1985,115465033918169381509677135),(1986,37480242601799905253621788),(1987,139103322210430),(1988,815235655193903236),(1989,1148541615004565708),(1990,14647975824962713960452),(1991,100617461899412),(1992,100617461932185),(1993,6752323580377926148246),(1994,36573511316576437866405908),(1995,77078356093389130801299660),(1996,2089311044680134223620899460161575),(1997,9371761210249862938648),(1998,8560329705973257527431),(2000,9408978988359597080604),(2001,824258248752439446),(2002,828762948898177174),(2003,1783494178157273166),(2004,9335079443514820132892),(2005,846779702069532270404494073877),(2006,26575626284),(2008,8120623157),(2009,13208364209364596613161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7400b856d041d 0x17423b84d908f2 0x1f9c38287dd12b6 0x78c22b8b650c42) (w 0x78e196870e803b 0x2d9402e8f950039 0x7400188d4803b 0x3e6463482088007)) (q (w 0x1f4c0618ebc803b 0x3d5c2bb85751ad2 0x1c3a02ec901095e 0x174c3e98291003a) (w 0x15ac4de857b0c9e 0x338c037820c803b 0x1c344c286bf1942 0x1be78b8f990ec6))) (q (q (w 0xaf40028493082a 0xc4c1ae831d00ba 0x115c0bf8a8508ea 0x1cf41eb8b650526) (w 0x1fcc4ad87e70e0a 0x240400187dd18c6 0x1760fe86210fb6 0x740d2831300dd)) (q (w 0x240438684931e2e 0x115c2928005094a 0x1c1439e8b650526 0x1f7463188f70fce) (w 0x1740fe86210fb6 0x16001835506ba 0x124c7ba83131941 0x1c343a68a8903b2)))) (q (q (q (w 0xd5400285250ec6 0x1f9c382845706ba 0x240400187dd18c6 0x129431087db137a) (w 0x302a002cb6500ba 0x69418989851942 0x124c20a870d0f1a 0x115c00284a51202)) (q (w 0xc3ee8c6311ee 0x2d9402e86210fb6 0x311c71f4005863e 0x15ac66081d91926) (w 0x256c3f3872d08ae 0x1f6c4de87dd11ee 0x235200ec0030c3a 0x3e5c43d405d800a))) (q (q (w 0x254c0ec84e509ea 0x14247d080e11512 0x11dc18187db137a 0xd6c292876306ba) (w 0x18843ee895b08ea 0x2d9428f800308ae 0x115c23b80d91f1e 0x1be31087dd12b6)) (q (w 0x38415a8b931511 0x220c7cd829505c2 0x1d8c415863f00de 0x2d9414985250a3e) (w 0x1f6c48087e70e0a 0xd7423b80d90606 0x1f744ad847506b6 0xc22b81fd0c42))))) (q (q (q (q (w 0x149c1eb886900ba 0x254c417406f96ca 0x22e2070c8251062 0x1bc260805d1f0e) (w 0x1765b285270606 0x1cb400e869d1e2d 0xd6c542805d0fce 0x18843ee895b08ea)) (q (w 0x2d9420a800308ae 0x324c30287a2803b 0x1400184571f0a 0x23dc4ad87e70e5a) (w 0x17418186210fba 0xf92001cb65094a 0x124a002c4e509ea 0x2d9422b851f003a))) (q (q (w 0x7631087db1202 0x136c2658f7f08f1 0x1dd40018bef03aa 0x1cb422b8525065e) (w 0x24043ee895b0fce 0x129402e86210fb6 0xf72001cb65003a 0x11d406f835b1ef6)) (q (w 0x3b6c22b8cfb08ee 0x1f6c4ad8901150a 0x7622b86210fba 0x21bc41880ef1371) (w 0x1be1438e5880bb 0x39120d2c95b1509 0x251c759406f80de 0x7628f801c83b3)))) (q (q (q (w 0xacc148c2970ff9 0x3bc40e42939c5e 0x115c03742bd90c2 0x50c54b8a8880df) (w 0xaf4037881b01be 0x24043f386df0e5a 0xfa478483dd0fb6 0x1e6c00d850b0a22)) (q (w 0x256c22b847502fe 0xd2037c61b0fba 0x81c43042bd8126 0x1aac01e8492840f) (w 0xc0622b80df0286 0x2dca181cd8510f1 0x231c44981bd0b8a 0xb8416f8f78876f))) (q (q (w 0xc041f483dc87af 0x24043f386df0f36 0x256c23a801b0fb6 0x5fc22b861b0fba) (w 0x3e418f882e8997 0xc0440e832f17de 0x6c29283dd0da6 0x1b7c3ee895b08ea)) (q (w 0x240415187e70e5a 0x5fc22b861b0fb6 0x31e45ef8ed88adb 0x256c23a8a970766) (w 0x115c249831d0626 0x147c2b643b38286 0x1b4c5f780f88adb 0x15de1ee832f063e)))))) (q (q (q (q (q (w 0x186c3ed89010189 0xcb416240c588ae 0x3af436580410d6e 0x1c4438b40f981f2) (w 0x1d8419685750b2a 0x3e40618bef1d72 0x3d5c18e831f0926 0x314061c577095e)) (q (w 0x1cb4151831310fa 0x1f6c48087f30fce 0x1f744ad84750036 0x4e40bf84570c36) (w 0x2fbc7ae8492818b 0x147c1ee832f0eea 0x31444080f98a4a 0x24043f3872d0ada))) (q (q (w 0x256c23a801b0fb6 0x5fc22b861b0fba 0x3d8430087a2818b 0x36418183b7095f) (w 0x11d41a8835b069e 0x213a181c45712b6 0x314181885d095e 0x1f743f3872d0006)) (q (w 0x30a062c17f0c36 0x4e442680c38a4a 0x1cb415180030ada 0x6c3ed89010fce) (w 0x5fc22b895b08ea 0x1f743f98313018a 0x184c2c640c58c36 0xc0e0de85c5056e)))) (q (q (q (w 0x12bc43c8871109e 0xc062835b06a2 0x1f9c396817f01b2 0x1f744ad8475069e) (w 0x31646a84570c36 0x37c1d943b7840e 0x11d400d881b0a4a 0xece22b895b08ee)) (q (w 0xc641d981390185 0x1f9c36f872d076e 0x11d400d87db1202 0xc4c22b895b08ee) (w 0x31430d87dd0fe6 0x30c25782068187 0x186c3ee87e70e5a 0xc5438740c3818a))) (q (q (w 0x2ec44364207861e 0x1f9c39680c31102 0xf72061c0c50c36 0xc42c40c58602) (w 0xa5456a817e8603 0xede06183b387ae 0x12be41280ef10c9 0x3a2b6c3b71495)) (q (w 0x3640bf457591d2 0x24947d588928aef 0x20bc7758849032a 0x11d406c80ef01ea) (w 0x1f6c4ad890108ee 0xedc30d886d0fba 0xaec2b6885d117a 0xc22b85150186))))) (q (q (q (q (w 0xd6c00d80f88187 0x1cb43ed890108ea 0x1f744ad84770fce 0xede40e84570c42) (w 0x132e288850b0995 0x240424984150039 0xedc22b86210fb6 0x22d41818888803b)) (q (w 0xede4e588448607 0x3643c783030d1e 0x256c23a834f08ee 0x190422b86210fba) (w 0x132c249851f0186 0x37c07487db1202 0x18843ee895b08ee 0x3acc44a430388ae))) (q (q (w 0xcb42e286f703c2 0xb04161858d0d52 0xadc14286131cb2 0x1cb444188c9037a) (w 0xc0c3ed89010fce 0x36400d80df069e 0x1f744ad847708ea 0x115c00e882b0c42)) (q (w 0x38ba00dcf790006 0x6c7bc817f01b2 0x1cb448080f88037 0x7631087e70fb6) (w 0x7860018457109e 0x156c1e6837f1b01 0x2a8c045892512a6 0xd3c22b863f1106)))) (q (q (q (w 0x115c06c801d05d6 0xd740f085150186 0x5fc00d857306b6 0x7862b5857c803b) (w 0x7622b801d1ae5 0x15dc0de82910569 0x21dc42688790d1e 0xa8c0018883109e)) (q (w 0x22d434782928607 0x1e8a149c2eb1b0e 0x23240de82b5050a 0x142418082eb0526) (w 0x36431087e70e5a 0x18843ee895b08ee 0x115c28a801d0606 0xecc00d80c30a12))) (q (q (w 0x76360882a8037 0x20d440b80f51035 0x219c07788268527 0x12bc6e882928607) (w 0x11dc02e806f0767 0x6c31087dd12b6 0x1782037c0c308ae 0x62433180970132)) (q (w 0x65427c8562812f 0x21dc07a868f106e 0x256c23b850910c2 0x115c00d86210fba) (w 0x1be28a80c300de 0x1a22265c01b10d1 0x2ec4265455b8bca 0x18843f3872d00de))))))) (q (q (q (q (q (q (w 0x1cb45d8888280df 0x6c310886f0fce 0xecc0bf406f80de 0xece0ca884482ff) (w 0x2492265c0f51172 0x3eac42c888f05ca 0x11dc23a80d90996 0x1f743ed895b1202)) (q (w 0xc22b88690c42 0x6c037851502fe 0x3eac44a40c38186 0x3b0c45f8195124a) (w 0x11d406c80f51096 0x1f6c4ad890108ee 0x21bc17286210fba 0x1bc061885f00ba))) (q (q (w 0xc22b848d0036 0x1b7c48080c48037 0x2d8c3f387db01da 0x6c252805d8c42) (w 0x1aaa037c81d0a4a 0x50c5f380ed152e 0x1cb436f8901027e 0x20ac31087e70fb6)) (q (w 0x136429283dd00de 0x1be46a801b094a 0x190428a87090cc1 0x1be037801b0982) (w 0x13645008ce30ed9 0x30e31087e70e7a 0x30a062c5151171 0x6540cc88090626)))) (q (q (q (w 0x4c220417f89ba 0x136425283571376 0x18843f2875b0036 0x30c44781999c7a) (w 0x24043d180f9051a 0x18843f387db0e5a 0xbac22b810b124a 0x21f40bf85150602)) (q (w 0x6c03780c509b2 0x6647a988388883 0x3e414680c31012 0x1f6c39689010f46) (w 0x5fc22086210fce 0x115c26e84d910fa 0x145400d84c10a12 0x2202061c0c500de))) (q (q (w 0x31400d84c112a6 0x254c42e417f8186 0x6c26081998006 0x76c18d89848883) (w 0x3cc23c878f1e2e 0x3e42498041051a 0x24043ba87a317de 0x1f743ed872d12b6)) (q (w 0x136c19786210fce 0x115c0ca884501e7 0x3e6292801b094a 0x24941df8d871115) (w 0x3af406c80131926 0x11e424980410c0a 0x1d6c3ba87a317de 0x1cb44ad88f71202))))) (q (q (q (q (w 0x1f9c3ee87db0fca 0xfac1f7832f0c42 0xbac09c84571f0a 0x5fc22080f901e6) (w 0x1bc29280c50186 0x145400d84a508ae 0x30e06c8b6280df 0x1bc41280f39c5e)) (q (w 0x3e628a800310ae 0x3c140da81bb0469 0x1454001885701f2 0x86a001c06f07ae) (w 0xc944d681b51c52 0x4c40f4804505aa 0x3c0f482d9052a 0xc047178103022a))) (q (q (w 0x1234037829507ae 0x17602e881681f3 0x1720bfc98f1359 0x1364252852501f2) (w 0x15d202ec01b09ba 0x42c0bf8f590242 0xf5c085819502a6 0xa540bf82d481f3)) (q (w 0x22c169815882a7 0xe142f288390d16 0x7ac4218b95170e 0x1fb44208153039e) (w 0x7a47c9417f9c62 0x43c0a3800f046b 0x1f6c4de817f01fe 0x210a0bfc2950c36)))) (q (q (q (w 0x54c0e781eb172e 0x38c449288411072 0x3c092823482a7 0x54c11ac0ff021e) (w 0x5fc30d87db137a 0x1374180805d01f2 0xf5c14a801b0a12 0x38202ec00300de)) (q (w 0x1e4a070c19901e6 0x254c11a81390576 0xc02e819901c2 0x130428a806f052a) (w 0xe18c88690036 0x1304001895311a9 0x3c12001c01b018a 0xc46b401b837a))) (q (q (w 0x1c0c21585388007 0x26b452f405d97ae 0x316591881c80df 0x2d92070c68f11a9) (w 0x3bc41540038006 0x3e618b83b281e7 0x38620a9c0d913ad 0xc34118417f852a)) (q (w 0x8d61ab8f0e8333 0xe5b285270005 0xb4e06f80ed0d55 0x23dc4ad856b1925) (w 0xaa411d81b08603 0xf5e1f583b88363 0x1f9c220c72d0fd5 0x14e64978db48997)))))) (q (q (q (q (q (w 0x15b67598959172d 0x15d62de8e890b5d 0x235a2bbcb450b59 0x16560f282d5068a) (w 0x20c231fc9d710d1 0x2e62327c84b01d2 0x133c41f469d88ae 0x3a441246bf89ba)) (q (w 0x54c43446c1907e 0x1b3e19b8bfc82a7 0x2c32369c00311a5 0x1bb622b8d7d09a2) (w 0x3aba377cb2b023d 0x2bc0524709852a 0xf747c286c51492 0x12ac12f841b07de))) (q (q (w 0x63c0c884790ce2 0x1b9c4ad8803027a 0x1e243c08a530dbe 0x115c2938b3b11de) (w 0xdc0b983251056 0x275c081869d0262 0x1c240b78153091a 0x7a452d40af8da6)) (q (w 0x2be14a80af05b2 0x4f66aa89811129 0x15a44d389811635 0x4f446885bd0b5e) (w 0x7a45a189ad1192 0x6840da813102e6 0x115c2468adf0036 0xb6209ec103052a)))) (q (q (q (w 0x40c08a813d176a 0x54c38480af13ae 0x24aa057c6d3052a 0x31c37780c7024a) (w 0x2bc246847113ae 0x4f618f8844822b 0x2e1430b415391aa 0x47c0da8571019a)) (q (w 0x54c4e48adf0036 0xb640f489d7125a 0xa54238811502fe 0x18b2057c0af0da6) (w 0x1a444a241158b86 0x2be0578868823f 0x2e8a0bfc68d1295 0x1e5c701418f8e46))) (q (q (w 0x18a220dc47712b6 0x6e448946ef8b7a 0xb9c16f886a8e13 0xb4a057c003015e) (w 0x1d945298479044e 0x115c392872b12b6 0x115c35784788e2f 0x1c8e6a784928d5f)) (q (w 0x23ba3a0c4571a4d 0x2a123a6c5131af6 0x18220ecc45703b2 0x1cac4ad86dd14a6) (w 0x133c3a046098e4a 0x2dc448982308ebf 0x87c11182611c76 0xad469b81368447))))) (q (q (q (q (w 0x2e9c08581951c1e 0x8643164137891a 0x2e9c0ca810b02ba 0x235a09bc881026e) (w 0x1d9646a8d0f133a 0x4da3b3cb191195 0x4de36980af0eca 0x26743b2c0af10f9)) (q (w 0x16f42f88a748edb 0xa5c11888d71196 0x15f42b4856b0566 0x133c54287790f5a) (w 0x42c22b83551172 0x2d7c0d081b5111e 0x4de09b86d30eda 0x4f23b6c077001d))) (q (q (w 0x2043b64137826e 0x8c414b8eae8edb 0x4de09b88d48f1b 0x4dc46185c313e1) (w 0x4de3698d990da6 0x15f42bc8ef71a91 0x23dc180875917d2 0x237c3c0878512b6)) (q (w 0x115c1aa88cb0ad6 0x1e3e45c888f0a26 0x27c22a0c5410abd 0x19343c787938b7a) (w 0x142476588d68f1f 0xe147558a730bca 0x1dcc48089bd1196 0x1f4e22b835508f2)))) (q (q (q (w 0x20e444484d10835 0x1e4c06c84570fa6 0xae4686878f16be 0x1dc110441b9186) (w 0x184c2d6857504ca 0x79e3c68eaf03ce 0x32f22bac1a10ecd 0x26bc2be478d9782)) (q (w 0x106c2ba888e8f1f 0x79a2bac6d3026e 0x22e20f3c5bd036a 0x257454247939a1a) (w 0x115c42284d11afa 0x18a43268793157e 0x1f4e24681e70b7a 0x225426885131299))) (q (q (w 0x79c3e988391112 0x15d42de86290d1a 0x106c22b848d1a1a 0x79e46186d3026e) (w 0x1db4111c1bd0445 0x1b4c0f385c30a7e 0x4de3698d99026e 0x15ac46a86331d01)) (q (w 0xad414288cb16de 0x356c3b941e7891a 0x115c1aa838508f2 0x79c06c88cb111e) (w 0xb020f3c8c308ae 0x20ac1988ea90e2e 0x223c1aa841b91aa 0x87a29fc2b5050a)))))))) (q (q (q (q (q (q (q (w 0x5041628057039e 0x1b7c396882b0662 0x115c1aa84790efa 0x223c36985bd026e) (w 0x2bc43e853f01b2 0xac20f3c1e7026e 0x36430482c1050a 0x21e441383310572)) (q (w 0x79e09b80af03ce 0x2404759813f1051 0x11e43be87730dbe 0xd5422b82b901b2) (w 0x15d628487f48a7f 0x2cec3c086510ec1 0x183c14b857511de 0xae406c82b1050a))) (q (q (w 0x224c446856b08ae 0x14fe46b86910a7e 0x15d62de8e8311ad 0x35e415c453f8a7e) (w 0x209c7418ee7070a 0x79c29f888b1192 0x79e09b86d3015e 0x22e446584cf03b1)) (q (w 0x230c447853f91aa 0x1b4c0f3862d0b7a 0x24041138a8883cf 0x1e3c29187a71f4e) (w 0x106c3028ea90afa 0x3b406f835508ae 0xb4c1ee42279056 0x269c302841a8c13)))) (q (q (q (w 0xd5409b8457044e 0x89c2ba8766844f 0x2bc43e88d50da6 0x79e44781e70342) (w 0x230a113ca810f11 0x16f429f41e783ce 0x223c0f386d30c5a 0x3a435741e79186)) (q (w 0x1a4c37788ca8837 0x15d609b882a8a7f 0x3642e78efd0569 0x256c47b84790af2) (w 0x7643c081a10982 0x15ac1c284931632 0x1b4c22b86930a7e 0x389445c453f86aa))) (q (q (w 0xee475582d30822 0x256c3ac87b908f2 0x15b43c0878503ba 0xe14415849303b2) (w 0x21f429f8df31196 0x1b4c057845706aa 0x1aaa0ecc1e7026e 0xe341ee89090cd2)) (q (w 0x2c0c25285230daa 0x115c753813f15f2 0x76444741e786ba 0xc451441d99186) (w 0x762208c58d0b16 0x23520ecc6d3022a 0x235c4a28693133a 0x1b4c0ec8765023e))))) (q (q (q (q (w 0xf7c1be83ce823f 0x16c41328e3919b2 0x1ec0f68309073e 0xf3e19a88ea8613) (w 0xacc15c829712ed 0x47c3af88b88a7f 0xc041ee456d91aa 0xb0416988b70e4a)) (q (w 0x147414280370612 0x28c159800f0a46 0x1b0419888e9130e 0x115c2388877116a) (w 0x15e606c86670b8e 0x15e4328c74d10f9 0x261c184800e8af3 0x104576430991d2))) (q (q (w 0x2ad426d8f17007a 0x11c445b8309107e 0x2692184c5c7075e 0x106a334c35b07e6) (w 0x15ac3348f8503ce 0x199c32684570612 0x147458188b50662 0x21dc19880a30a46)) (q (w 0x144c75340a388ae 0x26ca051c5790146 0x28c2e3864d157e 0x2bc08f85750ada) (w 0x28e36981d9026e 0x88c03d81bd0045 0x7642e380a30ada 0xf92011c8690da6)))) (q (q (q (w 0x11d2051c4e709ee 0x24d443f40af9c2a 0x8c17686d2823f 0x1974330402390d2) (w 0x7661bc8a2a826f 0x235a0f3c4b10a05 0xc2645c82239a1e 0x1cb43dc8f230581)) (q (w 0x179475987890f0a 0x106e2d08ecb064a 0x1d8423c82a50af9 0x29ca152c95b11ee) (w 0x148c1c088ed142a 0x15b618c802289cf 0xf441ea841d0759 0x15b62b688d48aeb))) (q (q (w 0x35322bcc5e50b61 0x236a2d0c5230716 0x2e1a334c8d91732 0x2d0c007416382c6) (w 0x1b0628a8ea68d5f 0x397a0fdc26103f5 0x2612130c515065e 0xb6238bc4d90992)) (q (w 0x29543d147618242 0x1d9e14387659262 0x18aa3b6c32f121d 0xe34758477385ce) (w 0x15e61bf85788f1f 0x19c4209825f1969 0x294c37388030322 0x349c47783eb0f12)))))) (q (q (q (q (q (w 0x253c28984571492 0x39743d1425f866e 0x9fc11844138a2a 0x1f04477427f8502) (w 0x97e18a825e8f83 0x1d920f1c32703c5 0x26b402e4765870a 0x25b433085db09da)) (q (w 0x1f4e2938ea680bb 0x15b43fac6931171 0x2afc011825f0da6 0x2026369856d0c9a) (w 0xa1c3e0c3310f81 0x2024369877310fa 0x21f241ac5270046 0x18c405747738ee6))) (q (q (w 0x2be4ad88f7054a 0x1dca152c2f11a19 0x20c23b9c6d31012 0x22da152c8bf054a) (w 0x1bbe1788d0f0dde 0x1bbc41485bd0c4d 0x171c40f42a5854a 0x1d94315862705e2)) (q (w 0x15b42098287054a 0xa1c41a88090da6 0x1dcc3b680230ee6 0xd5405740238046) (w 0x26f423040af8ad6 0x6a41aa89a2854b 0x15b64d084768827 0x2902377c6ff041d)))) (q (q (q (w 0x10f45be46ff8662 0x1e9c38282a48ecb 0x15ac0d4857b0f62 0x1dce2e782a5850e) (w 0x1904342842b17ad 0x18be2e0862e9013 0x17942848f251f65 0xe14320868517ae)) (q (w 0x218630289a6906b 0x104e0d483550826 0x1f02113c2271d65 0x1eb43c847c18a4e) (w 0x219e3be87790d72 0x1e42436c4b107c9 0x199435c88f70b9e 0x124426087890f02))) (q (q (w 0x1e42437c4571676 0x170431348e9936e 0x1f0614387c0921f 0x24962c48d3f0b19) (w 0x24ae1b781c70b19 0x1182027c04f0b5d 0x23dc57887b9188e 0x6a42b587250e52)) (q (w 0x2fdc3c8492d850e 0x267c4ad88f708ee 0x15de2bb85ae9263 0xaa24a2c3671471) (w 0x3dec11f494795ce 0x1de414586b90f5a 0xd7423b856d0efa 0x6a42b589a706b6))))) (q (q (q (q (w 0x290211fc0ef08ae 0x21ea496c331125a 0x313c6b0495d8e9a 0x21be289886e92ef) (w 0x1aa45ea8ca1161d 0xc54566830f0516 0x173c6b087b10d72 0x193411f84c10cca)) (q (w 0x35a42b589a706ba 0x24c437e81a90f02 0xc9c615423f88ae 0x1cb45208cf11d72) (w 0x15b43be81a3034e 0x75c143845708ee 0xc9e00481c88347 0x213a2bcc1cf0af1))) (q (q (w 0xcac5a3493184c2 0x1dea195c66f0cd6 0x98443c477b8352 0x1ac61c286b0931f) (w 0x19842e784c10ef5 0x19723bdc6411576 0x1f0443b49a19d2a 0x26be130887a934b)) (q (w 0x2aea4d9cda7111d 0x15b430288d71cda 0x11dc3bc87ad0352 0x26de174862a8adb) (w 0x230441381a310f2 0x1b3c22b86c10ada 0xba44d746cf9172 0x27924d7c8290c56)))) (q (q (q (w 0x2aec2e7862b054a 0x3dc4d788d71056 0x1dcc43b49af81de 0x12bc45f89b71576) (w 0x1dce07b89af116e 0x25764ae89b71051 0x26be41589b710f9 0x3bc4ae89b9925a)) (q (w 0x24b44db887692bb 0x1dcc4ae88b7095e 0xc0c4db898e8ee7 0x1b3c3b9895d916a) (w 0x235a367c4c11366 0x22e23b9c6610c82 0x1b3c3b988c310de 0x190436682a48ee7))) (q (q (w 0x3dc46b88cb135e 0x1b3c3b989b301de 0x232a07bc77312ba 0x230c07786cd9372) (w 0x3de3b989b301ee 0x8fe465823f0d99 0x3e1a367c5f90e05 0x15b622b856d0982)) (q (w 0x1b7c749813f104d 0x11dc0d1877d10f2 0x13044a9470388ae 0x15b446088c90e06) (w 0x8fc461456d9366 0x8fe07b856d1366 0x15b633087871341 0x13e444a8831032a))))))) (q (q (q (q (q (q (w 0x13e411f80ef1296 0x654751470381ee 0x3646d3881f0ee7 0x21e23c3c4f901de) (w 0x1b341818e930f82 0x8fc07787030f0e 0x8fc07a884501ee 0x20644db893081ef)) (q (w 0x3a4c40c423f8d82 0x217c3e087d3109e 0xc5c41943039b2a 0x8fe11f88570606) (w 0x15b209bce95026d 0x24c442b819509f2 0x3d440c8833136e 0x3dc428823f01de))) (q (q (w 0x12347618ea681ef 0x9861308882847f 0x1a4c181c25f1171 0x3de07b856d9602) (w 0x2d42366c90f111d 0x1b3407b470388ae 0x1a3411f88be8d9b 0x3884130423f8d26)) (q (w 0x225411f82619062 0x1b34349868d117e 0x98444a423f81ee 0x176320805c84c3) (w 0x1e1e74a8f8b0ac5 0x1a4c3468261117d 0x3dc11f80ef0d9a 0x9863868f5e847f)))) (q (q (q (w 0x194471087d31055 0x194634988b9111e 0x12bc4448e211349 0x1b34349865104be) (w 0x198207bc0f7047e 0x124211fcbc110da 0x3dc434425f94aa 0x12be260866081ef)) (q (w 0x237c3c0895b1252 0x235c3208db71196 0x194622b84131186 0x230a366c06d11c5) (w 0x235c22b8db70ef6 0x20d41928a408ef7 0x1f0402e887c8f83 0x1e0439680af1186))) (q (q (w 0x1dec46588df0f12 0x115c24688d7108a 0x145432880f50a86 0x36dc461405d90b2) (w 0xeda057c4570826 0x22e432080af01ea 0x22e21dbc05d11ae 0x20fa328c6411b36)) (q (w 0x4fc415477b862e 0x21f43be8e930dbe 0x198426081a31252 0x115c20986411196) (w 0x104e40486ce8347 0x68e32881a30ef5 0x3a4c1c28767106d 0x1944149883f1086))))) (q (q (q (q (w 0xedc46b81a301ea 0x198202ec85900ba 0x200c18a832b0c62 0x294c26084cd0986) (w 0x232c1c288df1516 0x22e4057851308ae 0x177c33241a380ba 0xde4492432b8462)) (q (w 0x89a328c00b076f 0x115c465882b00da 0xa1c0eb8e74844f 0x1b3e465887d11be) (w 0x3a4c0ca85630a12 0x2ac422b84f9044e 0x2be02e81a3015e 0x2ba0d1c30300b9))) (q (q (w 0x13e43b94227803a 0x36dc07a80d9108a 0x89e0d180af044e 0x1b3c27c81951739) (w 0x89c00e8e93108a 0x115c05780f50346 0x21a42b6885900ba 0x393c36a401d81ee)) (q (w 0x2be2f88b4a80bb 0x140422580990811 0x2b7207bc5d906ce 0x7446941a38212) (w 0xc0e2f78916844f 0x35606a84bd08dd 0x112e14d8a51061a 0x3c2a25ec5351d6d)))) (q (q (q (w 0x8e4645456d852a 0x1b3e22e8ed68473 0x2d8a148c2950521 0x6a4230476781ce) (w 0x161c1248dbc88c3 0x183c33186150912 0x46415c84ff0566 0x1dee6c68ea08ee7)) (q (w 0x369a3e0cc9911ad 0xbbc5a647d38d26 0x115c2578b02906b 0xbbc68744af8c82) (w 0x1a34257882a90db 0x21be4808f6c895f 0x24c62468baf1701 0x384a257c4af11ad))) (q (q (w 0x7446b84af05de 0x3e443768844895f 0xb8c3c986c11056 0x21f2360c4af003a) (w 0x12be25786c1126a 0x1b0645c86b11195 0x1182257c023095d 0x1b4a376c9bd15e2)) (q (w 0x14403744af895e 0x1e4e66d859c80df 0x1cdc497899f128d 0x14cc68549478e6a) (w 0x36417189d692bb 0x1e3c28e8490931f 0x1c94395830114a6 0xb1e0eb82c7058a)))))) (q (q (q (q (q (w 0xc06391860514f5 0x1c8e43e874d11ad 0x1d361cf81f11651 0x21da33cc0670cf1) (w 0x1c8a4d0c8bf126a 0x744c789a1131e 0x323c1144723895e 0xcdc1a6827304ee)) (q (w 0x3a472d873b1006 0x12bc326882d01de 0x3e3a4d0c51310b6 0x89c08f84af01b2) (w 0x1c8c45d88db1342 0x89e567882a823f 0x232a391c68d1785 0x130469349a183ae))) (q (q (w 0x1a3432084570cc2 0x55208fc8d3023e 0x17bc53a407d80fa 0x22e24d2c56f0b6a) (w 0x263c257411f823e 0x9243f8498f803a 0x25f43328c870c8a 0x1fc634984f91b36)) (q (w 0x743f8898f0189 0x31625780d9023e 0x207a4bec2ef1a19 0x3a4419498f93f2) (w 0x2b3c09a48199032 0x1a4c6d3898f0a4e 0x3643f8897d0662 0x21041638842826b)))) (q (q (q (w 0x115c07680e901be 0x149c12f869e858f 0x4d4163882903ae 0x31432783311032) (w 0x36422b87f112fa 0x31600e811f095e 0x366c3078c110565 0x189a09ac0d9044e)) (q (w 0x19942c1825f8d26 0xb1e34984f9190e 0x4d416389350c9d 0x7408f84af01b2) (w 0x3a4c43e4135818a 0x23440eb8930858f 0xb1c49a847110be 0xbbc749862f16ba))) (q (q (w 0x47c34980c5026a 0x142476540c5803a 0x19046cd8ace826b 0x74062897d1056) (w 0x20da00ec11f095e 0x7446940c581ea 0x17a45748cf0803b 0x8c00e411f8662)) (q (w 0x8e13b8228803b 0xb1e1e083f506f1 0xb5a00ec0030039 0xe7c00744af8c26) (w 0x193e077813e8c5f 0x1fc6415808b111d 0x8e240cc91b027d 0x1e7c3c88f4d061e))))) (q (q (q (q (w 0x9cc4cf88f70eb2 0x2bcc36b86db0dbe 0x246e03681a9028a 0x23cc335873f1291) (w 0x17fc3cf88051dc2 0x1b40d4871a9263 0x267c47b88e88e37 0x252600e889e91d3)) (q (w 0xd324bec62711a5 0xc8c1544947928e 0x1cfc53843238516 0x1e7c18a82a90c02) (w 0x1b5436f899f125e 0x251a4c7c1a90dae 0xc3c18a8ca11ebe 0x3dc403086a90352))) (q (q (w 0xc8c289898f028a 0x117c40c49478352 0x235c4a388c2931f 0x251e34688590b26) (w 0x234a4d7c99f1d99 0x251e4be8869128e 0x246e461891b111d 0x234c4bec25f1171)) (q (w 0x246a4a3c9471367 0x2164469864d0b76 0x23a4557491b90d2 0x230c45c869309e2) (w 0x246c469801d113e 0x20ac4a3886910b2 0x196c0178d469237 0x189c2c489250492)))) (q (q (q (w 0x227c492c36b1416 0x251e2da856f003a 0x19c4770843504c1 0x24bc2898ed50d9a) (w 0x51436f879f0daa 0x1454516426180da 0x2afc4dcc8d70c82 0x1b7c3cf831504c2)) (q (w 0x1934447806d028a 0x26cc4a38d410bca 0x2164469891b0b6a 0x25e2130c82b10d2) (w 0x122a48dc10508ce 0xddc53f8947805e 0x26ee0368c749367 0x3b62130cb6304c1))) (q (q (w 0x7bc11849cb882e 0x986130882a93cb 0x282a4fcc3350fbd 0x163a500c56f0b6e) (w 0x345a50ac5d906e2 0x3a32514c5a70a4e 0x11744984a2d8b7a 0x234a517c5130922)) (q (w 0x98643e8261145a 0x7323d2c1eb0f49 0x39ac36a41cd8456 0xcdc293813f1032) (w 0x15bc0df8a7e9033 0x9865b18260837f 0x28e6188831b0e1d 0x6b431e83591329))))))))) (q (q (q (q (q (q (q (q (w 0x18f61fa837a835b 0x259a130c2611055 0x15e67a48be50af2 0x4fc36a89090f45) (w 0x9861308995850e 0x144c480892f0af1 0x29563968cb28af3 0x2222130c26110d1)) (q (w 0x10424a4a5b9b4e 0x16f41794a5f8586 0x986130882a94d7 0x25e2538c4ff0cc1) (w 0x25a23ebc4ff0fae 0x390c778837f0bca 0x29ce153820e92d3 0xf92545c94111a5))) (q (q (w 0x25044504a9786e2 0x245420b8c9c9547 0x3b6220bc49512ce 0x1644e54aaf807a) (w 0x50c24a896700da 0x124412e88f29397 0x28a220bc41712ce 0x1cb4402872b14a6)) (q (w 0x28b454548f38fd6 0x144c52b496790fa 0x295e34987e89453 0x2a2c13080d91172) (w 0x272c36f8930956b 0x117449780dd01d6 0x216448085130922 0xe7c3ce49318b26)))) (q (q (q (w 0x16ec1e983d5090a 0x1304219888f0f3b 0x152c2a780571582 0x1e5436a80d90286) (w 0x3a498c9310a26 0x9c308846716ae 0x16ec3ce84850916 0x2a2c49882608f3b)) (q (w 0x23cc4a48ab512ce 0x2404497841691e7 0x23cc434441795d6 0x21146e888b891e7) (w 0x98407388f311ae 0x23ce47988d69263 0x1f6c48085150921 0x3644bc84550c3e))) (q (q (w 0x234c13089311542 0x124c2888aae9263 0x24c444f49678922 0x1c145394931803a) (w 0x1a34538884492f3 0x98407388f30c82 0x21a4130c9491262 0x24c622e849091e7)) (q (w 0x1242479c8f31055 0x1cc463f49cb88be 0x2612538cee10a9e 0x2e3c42c4a7389aa) (w 0xfd421083e49543 0x2ad61bd8e16955f 0x159c3308ded0c1a 0x1f4c088814f0b6a))))) (q (q (q (q (w 0x343412f84f10d26 0x1194241414f94ae 0xc32567c4e9159b 0x2404726416982d2) (w 0x18843f387db0e5a 0x2ab65568620861b 0x185a437c90910dd 0x3046e04ad588ca)) (q (w 0x8ac5644add851e 0x2b9e2ec83e49593 0x1c1435c8c491df5 0x6a41528d610f62) (w 0xa965ac81d7050e 0x1e4a561cac30779 0x1e4e53d82c30c06 0x1e4c28486070835))) (q (q (w 0x106e1c281d7120e 0xc0618086070f25 0x2ad23c9c60d0905 0xc02483c4f1179a) (w 0xe141804a7b83ae 0xe942d9430183ae 0x157a0f8c5f303e2 0x31c08e4ab58886)) (q (w 0x2bae7278aea95d3 0x1e324cac0e71329 0x2bb640489b71592 0x1b542f781351c9d) (w 0x21dc20d8143116e 0x1b418b88651932 0xbb4709413590ae 0xc9409a899510ca)))) (q (q (q (w 0x2bfc27f883f1012 0x106e27f883e826b 0x385a432c60d120d 0x198467588b78c1a) (w 0x13c4483c11b1ab2 0x190c5cf8ace932b 0x19842c088b695f3 0x22de12f84f11ab2)) (q (w 0x176197805d027d 0x2c0639480671921 0x2c363d186071d65 0xd7a587c52711f1) (w 0x14cc2b24b1987e2 0x2c8e3868ca09637 0x6ac1ac8065003d 0xd6626a8550803f))) (q (q (w 0x9cc1a644d58872 0x2cee51c832d1657 0x206e40d8119102d 0xcfc48f87cb13a5) (w 0x247e2b58c728f97 0x21bc4e9c7951c05 0x2cae19a8b2a9687 0x21125acc86f0f29)) (q (w 0x258c4dc4b618ef6 0x21a24dcc6230fca 0x1e4c3304b6196c2 0x2ab60eb8aac8f27) (w 0x1f6c49786310b4d 0x152c26086610c46 0x1f944b189b90a26 0x13824dcc8b90c46)))))) (q (q (q (q (q (w 0x3a3c6c94b659dda 0x248452f4b7389fe 0x272c3f3872d0d56 0x3212490c7db1202) (w 0x297e5b1814300b2 0x5f25bec06117b9 0x2d942a54b8180c2 0x240474c854e970f)) (q (w 0x5e400f4b93925e 0x152c3f3892102ee 0x7e30f87e512c6 0x21f20bcc4551285) (w 0xc5c434801f1e5a 0x3b842a584c707ba 0x7e30f87e512c6 0x36c443e832d1471))) (q (q (w 0x1c3400f8c4d1e5a 0x153c77087e70e7a 0x1f944b1854b098e 0x7e18b88690c3e) (w 0x7c2068179091d 0xc5c3ed890110d2 0x152c260854f10b2 0x7e30f87e512c6)) (q (w 0x19340bcc9311d2d 0x187c3ed8901003a 0x1f944b18e031a06 0x258c770801f0c3e) (w 0x374a196c61f0fca 0x1034247884508aa 0x240400f832d1a06 0x1f7a00fc61f0fb6)))) (q (q (q (w 0x145400f432d84e6 0x24862068494803f 0x2a6c0a1806d087d 0x1b2452f876b0aa2) (w 0x1f944b187e70dbe 0x2df4490843f8c3e 0x24043f386df1056 0x1f944b18ee10fb6)) (q (w 0x152c2a784c70c3e 0x187c3f289630c9a 0x1b2600f88590a2a 0x30f40a28c5118a5) (w 0x1c1436f843f00c2 0x187c3ee88f70fce 0xfb41f4857e887f 0x1b3c5c3476b8aa2))) (q (q (w 0x1f6c480801d0c9a 0x187c36487e512c6 0x297e20688fc9243 0x3b844904b878a9e) (w 0x258c3ed8901170e 0x20aa490c61f0fca 0x2164288801f087e 0x10fe32689210a16)) (q (w 0x6840d48ca310d1 0x2484640876a9243 0x7c364843f108a 0x1f743f288f712c6) (w 0x7e42c86190c3e 0x10fe086819316e5 0xf5200fc01f1185 0x43424546c98b6e))))) (q (q (q (q (w 0x16640e985ec8ed7 0x237c1c28b490c06 0x3c9a46fc9bd1202 0x6840d388691306) (w 0x403288df18ce 0x1d8c37b87cd122a 0x199c43e88590e1a 0x1a6428a8901003a)) (q (w 0x380c69e84c7086a 0x1c142a1861910de 0x258c26a87db0fce 0x1252032c6230fca) (w 0x1944dc41a7870a 0x131c2a540658a86 0x19444746f78a16 0x1f3669283cc80cb))) (q (q (w 0x355c22a848f06fe 0x153c26084331e22 0x258c3ed89010a96 0x14546f5836b0fca) (w 0x7c3118065091f 0x3b8421a817880cb 0x74326854b0a9e 0x1f944b187db1202)) (q (w 0x1943118515111e 0x7e311801f091e 0x20ac21a8b7d1a95 0x1f9c36f888f10b2) (w 0x153c37b87db1202 0x188c3f289631dc2 0xf43c78ed880cb 0x23f40a180db081a)))) (q (q (q (w 0x24043f386df16c6 0x1f944b186f70fb6 0x1b7c42c882b16fa 0x258c770854f0fce) (w 0x1941d786230fca 0x3a5a00fc515003e 0x743268a5f0d9e 0x1f6c4808ee1003e)) (q (w 0x1f944b1854f0a96 0x6b200fc5150c46 0xd04338406581e2 0x5e6175853e81e3) (w 0x6b6311886f0fb5 0x28e2032c0651a95 0x5e21a0cba51882 0x1920bcc8691306))) (q (q (w 0x24c45b240658dee 0xd0414a8594891f 0x74032886902f2 0x1f7447b87e70d72) (w 0xb943ed892f1202 0x10d477086f70e1a 0x188c3f289630a9e 0x10d4461887d091e)) (q (w 0x240400f801d0c9a 0x152c2a78ee10fb6 0x6b431187e512c6 0x2edc092815880cb) (w 0x223c43489831e22 0x213409c887d0fe2 0x6b4032831703fa 0x1f944b1854b0982))))))) (q (q (q (q (q (q (w 0x5e600e801f0c46 0x3c4408689d902b1 0x1fc4447884505ca 0x152c260813910fa) (w 0x5e431187e512c6 0x19600f81ad00ca 0x1e94384806f11ad 0x15bc2dc89691c86)) (q (w 0x21f417281a71196 0x1f6c4978901091a 0x19400f83af0c46 0x17141ea406f835a) (w 0x1fc4447836b02f3 0x22c0bc41a78272 0x10cc0d3417986d6 0x1f944b1801f0a9e))) (q (q (w 0x19603780650c46 0x33ca037c03b1511 0x3aac5cb870704b6 0x19628a8064834f) (w 0x12521a0c4451bfd 0x1354784854f076a 0x10342638c84891f 0x153c2a58ee1092a)) (q (w 0x3c2421d83588a7f 0x1af424780710a7e 0x4c06d8a890d42 0xd66032882a80e3) (w 0x1b3c47e838b1d2d 0x18843ed89010ece 0x3b841ac801d0c9a 0x1f944b1854f0a96)))) (q (q (q (w 0x117c003438b8c46 0x1254009803d00e2 0x258c0a1813f0922 0x1b7c3ed89010fca) (w 0x7f4038c6230fce 0x7c1c5864d003a 0x19447988cb06b2 0xa8c03840658a2a)) (q (w 0x7400f81fd00ca 0x7e28a83590c9a 0x22e2032c5c51415 0x1b7c619401f803e) (w 0x4446c540718fce 0x7c4e388d686b3 0xe147528f42803f 0x10ee0cb8f528717))) (q (q (w 0xada00fc941003d 0x223a247c66317a2 0xffc331453f9376 0x161e2c382b68b2b) (w 0xa9235ecc331055 0x21ac35888db0c82 0x2244462885b119a 0x1bde313801f1176)) (q (w 0x223c42c86c1157d 0x7c32686f711a6 0x1bde00f88d28d83 0x1b0437b8b1310f9) (w 0x26f41c546c18b9a 0x16c03187951202 0xe2e1c28a1b0a9e 0x232c42c8e631055))))) (q (q (q (q (w 0x23e2360c8b90d82 0x223a1c6c059071a 0x1a4c46946c18d82 0x1e9431386f68f4b) (w 0x1b0400f87a58b9a 0x1fc61c288f88d83 0x29ec43e85130f81 0x22e403687f1070a)) (q (w 0x1bdc42c89f11056 0x1b0646586c10b9a 0x144c5118d7b1a2d 0x1e94360888e8fe3) (w 0x1bbc2a746c1803e 0x39420b46ef80d6 0x240451740e59032 0x105e0a186d50dbe))) (q (q (w 0x1bba3d2cb591a79 0x1b52377c27b087a 0x1b40a1881990de 0x20ac3e0887d109b) (w 0x1bdc447885911e6 0x4d443b47c18d82 0x209445f8c991296 0x1bdc47987c114b6)) (q (w 0x2bb41f241358d82 0x1bdc4a584e909f6 0x1f5e08687d68f83 0x4d609a87c111ad) (w 0x1dee3bd87d711e5 0x105a3e0c6c113de 0x1f5e447882b00da 0x2114415806d01c9)))) (q (q (q (w 0x144c2c98859111e 0x1f04360877b1cfe 0x39645c86f7026a 0x18545b38da9180d) (w 0x4d608982b91b46 0x213a3bdc7d711ad 0x123a3e0c85f0662 0x183430a8d9307fe)) (q (w 0x13fc08c8c1b0916 0x1dec20b885e891f 0x225220bc82b1582 0x164c20b88510fae) (w 0x204a20bc68d0d82 0x21a40d486ef087e 0x374c306848f1186 0x10fe3268abf0a26))) (q (q (w 0x27ba09ac2ef0269 0x105c09a8859087e 0x223c37b80e51172 0x26540a788f281cb) (w 0x394360869314ae 0x1f2a072c01f11a6 0x4a44b241358a4e 0x105e298849a829f)) (q (w 0xd546d58607134d 0x3d0416d443f8352 0x1b0608d8b828a4f 0x19c23bdc4630935) (w 0x16ec2d547cb866e 0x213e0e88f548faf 0x120a42dc7a1092d 0x58a1acc48b06b2)))))) (q (q (q (q (q (w 0x7d20b1c33d03b6 0xcf62d685ab00a6 0x198242fc68f1411 0x31f2435c4e50c86) (w 0xb442d648cd98da 0x24561ca849a91bf 0x3bea490c35518f9 0x14bc48a49699772)) (q (w 0x260e63d800e922b 0x110c1ca818d1df2 0x173c52649958a5e 0x256c47b866508f2) (w 0x15bc4f285b2934f 0x271e2978d0a9373 0x279624d86110b65 0xf924f7c41d07c9))) (q (q (w 0x14bc6ce4a0b889a 0x288e004812e9437 0x14f2517c06d193d 0x12de250849f096e) (w 0x29360a18013027d 0x296e18e83131db9 0xec67786e50ee9 0x2c42a740398072)) (q (w 0x393c36a87950286 0x293403781428163 0x1cb436f8bef058a 0x14441ee87530f3e) (w 0x9d438587110162 0x35941a6831d0626 0x1d4c01d8a2680df 0xb142888a4d0286)))) (q (q (q (w 0x393c36c896317de 0x1cd439c873b1212 0x3dda037cd6500de 0x190434c40b18a62) (w 0x16aa372c6650cc6 0x1272513c56f0b6a 0x297e30686311812 0xf72560c6151b51)) (q (w 0xf42ce4aed898a 0x31325a4c1430076 0x35b4129427584ea 0x1c82129c7df0c3e) (w 0x29340a1828d0076 0x1b7c12982c1058a 0x187c3f3872d17de 0x2d6630a849a8e43))) (q (q (w 0x21ca5b9c50916d1 0xaca439c875003a 0x2e1e151831f10c6 0x69a5cbc5b50b19) (w 0x26f46738eb3095a 0x1b5420788f71202 0x23e40a18ac30dae 0x4c2256c3850ad6)) (q (w 0x7c44c4131818e 0xacc4344b99803a 0x2e7e33b8868973b 0x3d1a5d7c16110a9) (w 0x30025dac43f0c06 0xfbc1eb4bb78a6e 0x2ee629887be87af 0x127a5e8c3311add))))) (q (q (q (q (w 0x118c0948f011a52 0x2f5e6d4837a97ab 0x8725eec4f71bb5 0xe242cf40e381c6) (w 0x116c23b421d83ba 0x2f962848ce897bf 0x2ed219cc339156d 0x33b42cc4ab781de)) (q (w 0x1bb438e4bb58b36 0x122a376c2870e32 0x14c4584471989e6 0x16b46dc8b448e3b) (w 0x1d0a5fbc5b51652 0xec0a04bfd89e6 0xb0402d8be29803 0x287c0a18a4d17de))) (q (q (w 0x3b43544a1f8db2 0x9ac2fd4be381be 0x2ffa603c5af0b56 0x17045154c0b8b76) (w 0xa544fa8bc29823 0x2a445098f4693eb 0x9045bd4c2b88ae 0x30f62978dba96f7)) (q (w 0xbda628c52b1b75 0x2b5217bce31038e 0x1a3c4354ad58c8e 0x319e7458a2a98a7) (w 0x31a665081e30699 0x31b630583fd0b29 0x26d263cc111090d 0x1cc00749b589ba)))) (q (q (q (w 0x320606e86a098ff 0x2fbe5f78927000d 0x32162b58f6f19c9 0x3a542b3852d1c91) (w 0x32aa645c6910ac6 0x121a648c5bb072e 0xae42c2cda90b0a 0x2f5e5eb8b669927)) (q (w 0x83a64ec4d7157d 0x134c2a846b38d66 0x75c5624c9f8872 0xce01989469947) (w 0x2ca4a3c36b1b15 0x363a211c0bd0846 0x2e440194947928e 0x27425c8c111004a))) (q (q (w 0x36aa653c511086a 0x109454b4cb38ad6 0x118c19d849f0962 0x16ac215849a997b) (w 0x109c21584a099cb 0x13e0278bfe99d3 0x5b2599c3a11665 0x119c6634ced896a)) (q (w 0x26140f18252998f 0x13cc6f141e38e1a 0xd8e1f4836284a7 0x3562659c1a91965) (w 0x33be7988f3519d6 0x2e5a679c52b1c15 0xdb463c4b978ade 0x33ee275848498f3)))))))) (q (q (q (q (q (q (q (w 0x158238cc10d0e31 0x41c2424d0389e6 0x1b241d64d0b88ce 0x3d8a364c0090106) (w 0x345e5e684870aba 0x57424280270d75 0x65427987191a6e 0x33c2c28e1a8d77)) (q (w 0x34dc0ae800f0792 0x12145b3855d02ae 0x1c6630a82b28abb 0x39cc68b455d8aba) (w 0x1cba2aec55d1722 0x10d438689851942 0xc742a88bf90872 0x1b7c39d879f0626))) (q (q (w 0xd325c8c4cf0dba 0x2e446194d179f5a 0x2cac66e870e9723 0x34a6091849e9a4b) (w 0x34e61ef83e30a09 0x324269fc5c11bf9 0x1f5c60383df0842 0x28be517854e8faf)) (q (w 0x130426b88630909 0x288434f44d788e2 0x52c20e84a090c7 0x28862978e950abe) (w 0x2482648c10902a9 0xc0a3d5c7f70f56 0x30e42a643038d22 0x10a621487268fef)))) (q (q (q (w 0x1eba4e9ce4f13a5 0x2408e4d4792c6 0x1cb43db8a3e9a93 0x33be3498cee947f) (w 0x6ae0d580ed15e5 0x35726a7c063077d 0x133c3814d55874e 0x3566146884e8e07)) (q (w 0x181c61881d51421 0x201451f88009423 0x284c494466d8cda 0x12e430b49299522) (w 0x31c065849d147f 0x32f406786168197 0x32c24284870966 0xeaa067c56f08c6))) (q (q (w 0x2a2265eccf71be2 0x8d2031c06300b6 0x23fa6b0c3890706 0x108420e8d69922e) (w 0xdac3088c109ad7 0x146c3e54c119b1e 0xdac55e83ca8f97 0x146c2a74d6d83ee)) (q (w 0x126c1bf85989adf 0x16ba6b9c4550c06 0xe6c2b785b704d6 0x217a2fbc5f70bf6) (w 0xf7c70f485f8a62 0x2a626bec5431af3 0x16e47834a9986a2 0xe9c24f4d818ade))))) (q (q (q (q (w 0xa7409582d89b0b 0x362e28d8b689b0f 0x2c226c6cd7906f5 0x3522507cdbf141e) (w 0x32425f4d49801a 0x191c34340c98906 0x36661bb8c8c9b2b 0x26426cec2370e41)) (q (w 0x368e2318bcd141e 0x33d26d5c1970ac1 0xcc46d84cf5886a 0x2ec0c9809e9b83) (w 0x9b42fd409f816e 0xdb459c86f88177 0x15bc2dc87089bb7 0xb420083788e13))) (q (q (w 0x32060758c809bdb 0x4ba5c9c5131725 0x14c424d8b7908d6 0x102626f840896f3) (w 0x235200bc01706bd 0xca435b435f803e 0x13cc62b43298666 0xe7c7ce44df832e)) (q (w 0x278623689e098af 0xb344d680bb0b59 0x37f614a844b0566 0xa5415982d10d59) (w 0x2d2c13682dc9bff 0x109c6fe426d83de 0x1834116856f0b5e 0x2d2e066846b08ce)))) (q (q (q (w 0xb3614a82cd0565 0x119c306856f0895 0x2d2c2d6444b88d6 0x15bc066844b059a) (w 0x185c53c8576859b 0x8bc2b78295059a 0xabc503444b845a 0x112c6ff80c711ce)) (q (w 0x185c1858645060e 0xa542b7822d059a 0xf8c6c1864a859b 0x1afc18f883a860f) (w 0x188c3ee87f30caa 0x301c1e0855f11a6 0x12cc25c86470d2a 0x185c318830707ca))) (q (q (w 0x41c066841111aa 0x173c15b8adf0206 0x39dc2c6858b07fe 0x15bc0f782310386) (w 0x2ea081c2cd052a 0x33416e86170d02 0x16bc2138295018e 0xc1e2b781030b5a)) (q (w 0x1972185c1c3056d 0x296445743c1928a 0x112e45088bb11b6 0x3b0c2a284951165) (w 0x22fc5d188a68967 0x1f6c480892f0966 0x22c2225c44b0c46 0x112c46c88a31c7a)))))) (q (q (q (q (q (w 0x3ad451582c70abe 0x192c0b883e10972 0xea430b83c10d2a 0x9b4171812b01a2) (w 0xc2c11880af0dc6 0xdfc21385e5060e 0xb3408185af0b5a 0xa542b7800b001a)) (q (w 0xe9413685fa81a3 0x7cc2d785ad00a2 0x344007856f052a 0x24ac20882b68207) (w 0x15bc0818171838e 0xc46d4103852a 0x5c400742c7914a 0xa542b785ad03e6))) (q (q (w 0x3540cc417181a2 0x3ab432085f1135a 0xa542b78e770206 0x315c1bc410382e2) (w 0x28ac2c581c715ea 0x185c23783e10bc6 0x34414a856f14f2 0x315c00741998206)) (q (w 0xc2c2c680310822 0x34414a856f0386 0x7cc5a285ae859b 0x34400781710ade) (w 0x178a0ccc2cd0332 0x71c2c6858b06ea 0xb34081856f0332 0x3c49583a88207)))) (q (q (q (w 0x17cc13685af00a2 0xa542b7810303de 0x3a081c17101a2 0x5c600781c714fe) (w 0x3442b785ad03e6 0x71c00741998206 0xc2c240858c83df 0x1a044d686170386)) (q (w 0x14413682dd168a 0x15bc0b881f30b5e 0x66408180d1052a 0x6661d38f9c8207) (w 0xc60078031160d 0xa5401881ef0b19 0x15bc081819901a2 0x20ac2db8c5e8063))) (q (q (w 0x21642da88d30ada 0x29b2068c0310b72 0x1d84357410388d2 0x7be14a856d05c2) (w 0x20aa136c5b511a5 0x16940f782cd9936 0x16d446985b910b2 0x7be01885b7111e)) (q (w 0x71c15b4307966e 0x10ac33f80ba8783 0x7cc25185b305ba 0x46c1e040bb825a) (w 0xf04183800e8783 0x15bc23186170176 0xada05dc1ef052a 0x119c14a83078b0a))))) (q (q (q (q (w 0xf0608380310b6e 0xa5401885b7060d 0x112e27d8662860f 0x359c237c9411161) (w 0x9b422584b3866e 0xadc2c188d707ca 0x8c42f285f10be6 0x7bc01882951372)) (q (w 0xc1c232860d0176 0x1b7c6218858860f 0x16dc41586230fce 0xc413680310b72) (w 0x12e60e185dc84db 0x26b416e812504d9 0xa540f985b30bf6 0xc1c11783df03de))) (q (q (w 0x9b62b783710972 0xf0413680d1001d 0x19244d6816881a3 0x5a614a822f0bf6) (w 0x9b65b184b31061 0x11541368669115d 0xabc50a864b0c2e 0x5a459682310dc6)) (q (w 0x3c0f985b30bca 0x36408d81130232 0xc42da829501a2 0xf7c1e080bb03de) (w 0x15bc1b884b907c2 0x235c6b388d481a3 0x9b600f88ac82d3 0x234c46b833702d2)))) (q (q (q (w 0x7bc2b785b30bca 0x7cc01885b50176 0x17bc56a83e48177 0x7cc2d980bb02d3) (w 0x15bc14a80d103de 0x3460928b7e8177 0x3c08d856d05ed 0xf0401885b50176)) (q (w 0x4a4548882a8177 0x2dfc598800e85ef 0x216414a80d905ee 0xc42db888f0b72) (w 0x3c0968b7e85ef 0xbde14a82f71706 0x16e442c82e10599 0xbdc01885b7111e))) (q (q (w 0x1f9c36f8003115a 0x2cdc05d889f0c42 0x7bc44f8003115a 0xc42da88d30176) (w 0x2ee00e88ac8063 0x7be429801d10a9 0xb365128b8f0419 0x227a17bca970b11)) (q (w 0x22ba183c8ad0006 0x67a1e0c8a1003a 0x23cc45644b3816e 0x10041fd84088973) (w 0x192a1fdc405080e 0x2f0a202cb45045e 0xa6c13145838d22 0x17765be8f8c84c7))))))) (q (q (q (q (w 0x19765ca8e11127d 0xb14526804117dd 0x1b7c3968f2f027e 0x131477146698fce) (w 0x19fe770854b0a9e 0x39f20efc1df0b3d 0x1fcc1eb8a6707da 0x186c3f2875b0fba)) (q (w 0x6fe2dc81be8d03 0x22da0d1c1930345 0x11a462846958d26 0x1b8e2358d288d7f) (w 0x35aa181c5330605 0x140419547618a6e 0x22de2748af88657 0x35a245dc3a119c9))) (q (q (w 0xa1c23048db8a6e 0x16862f385a088c3 0x2f5a4dcc56f17ed 0xe046534a078226) (w 0x19e613d8678944b 0x3a5a191c0dd0645 0x14544e94a5987d6 0x299e6cf8d1093a7)) (q (w 0x9e20d5c0610355 0xc74390427584ea 0x1c86176898084f3 0x3d6a44dc01d1135) (w 0xb4c09f49818872 0x2532536c14300b6 0x3c3253fc4cf08ae 0x17e6116822f0bf2)))) (q (q (q (w 0x2b562db836f0b19 0xb0257cc127001d 0x258217ec2ff05fa 0x28aa4b0c56f0b6e) (w 0x2c1e2b7848b0806 0x36ea598c3310cd9 0x13bc1f24b4b8a62 0x2dfe0828de696fb)) (q (w 0x213a176c2ed1be5 0x2f5e147828d063a 0x2d6c50d8a0b0acd 0x7400f889c9417) (w 0x65c27c8a0a9437 0x111c297856096b7 0x126c22483aa888f 0x18341ef855f1bb2))) (q (q (w 0x2fbe20a8f808893 0xcc41608bd70589 0x2fde09682dc97af 0x310e116822f0505) (w 0x96612c825d0b3d 0x9761de83630775 0x15921b1ce7f10d1 0x1b45754c518ec2)) (q (w 0x8b40b64aeb865e 0x317e0418c9098af 0x1182380c0670e01 0x1c944cf8efb01d6) (w 0x118639487b915e2 0x10fc3be860515f9 0x2ade07781a9156e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,139103322218702),(3,25389360799403214108672004),(11,11953868503918762827785),(12,1333091880732368901),(13,125906363785385),(14,16979255381),(15,139102516093015),(16,8117288054694513655941),(17,37478840464580176469368860),(20,66800826099900788803485832),(21,98967322140813),(24,127008962437301),(25,120960574595205),(28,51680737566727),(39,70126220951332925597876375),(42,4665444488107986224187216522969223),(46,423386197419827220),(49,1787969185918369801),(50,8449626716386238996644),(55,37782510923154717495468049),(56,207262841118745),(62,5903647236803349586053),(72,9187550532977523703905),(75,626473226154834510923420565649),(79,4219246330294658315468693994274948),(80,86441664432639502880841745),(81,123709890871453),(85,515045322516465967765447049350),(87,9408884439714383716527),(88,1148557008301646014),(93,16980295765),(97,10000211993),(98,6715317451105015078933),(100,619037123143232547231437594758),(101,8338914727846705537171),(103,69823915677937124003438724),(104,8523224525002509590663),(105,100067639189659),(106,117661972979867),(107,968373436022988947),(112,141304358772860),(113,1787975784867209222),(114,9335079439123485098071),(120,1720444884026638383),(121,83568588398613),(123,9335083938325132976273),(124,123705863905333),(129,1139534965237276850),(138,136904567095465),(143,4685936917164583174191),(152,963853893275656326),(153,117659959230615),(154,8523538487),(155,9445872500154838909088),(158,1278077),(167,8523364151435908800665),(169,2064540),(176,8412530502476195242009),(177,38387896273771052065546287),(178,9224371956933029240979),(180,77077839584555616085573810),(184,70126147164364877029589126),(185,1121500773102297223),(186,1288081176716099613),(188,8449568166842304110745),(190,1261037034399662085),(191,140204713124060),(198,999917328266616967),(199,572025877991931974),(204,8560329705974398378119),(209,990878239953133701),(210,15385039471619370270793),(211,7261414630130764430353781572075593),(213,3726625135248686653445),(214,66526963753015),(215,881501563282706316697627066372),(216,762659319474213650280250245124),(223,1040457422299537541),(230,4706083583113257596556229586518148),(236,623991905946996022877976330372),(239,7261830580099658199337906934710278),(240,1603338098971279396),(241,36573326808598356523671596),(243,8265145769249046364316),(247,1139528367697362984),(248,1040455772629491847),(251,1139528917520589001),(253,1035927981732978822),(257,636378257774015593834987724966),(258,14021056788617746849869),(259,27112415278),(261,10773389486384832880644),(266,833265998501306502),(270,13208364209364797939719),(273,136904298659966),(275,85772108210197),(276,4575053767648745979932),(282,27203967239142594794635270),(284,4575283464424686755886),(287,77380661434362020442661070),(289,7416419879479216906373),(297,8449622212786611527828),(300,1612345296145604655),(302,812186592452325402544458235908),(303,139104932921569),(304,76473081297118850762317849),(305,860288146155643045),(310,139102583955577),(314,27203819665191654587318321),(316,563016478035992601),(319,102266461036689),(324,31131795439656287464644612),(328,9445881522747390468275),(329,810733705034899477),(338,633901773896041289189075361833),(350,59243416400319521383055493),(355,1144050659022061655),(358,10921373295134076379174),(361,1842018978516606982),(374,136904701288617),(379,71335183677961896652873934),(382,20804231223),(384,463918595274367017),(385,9408961000907780808911),(387,14363033721),(388,136901546721376),(389,1031423832416952468),(390,544987237797314615),(401,29139474259987),(403,810742502202318983),(404,26105864236),(405,9445872489157440684189),(406,66524614615081),(412,1720444884026351671),(413,1040453574142902404),(414,71939646596776408078729384),(416,8560329695528098078856),(419,9408915964909225197750),(420,628948804001927862463782781063),(428,574473397349116151990498689177),(431,117106310848599),(433,140754199715892),(453,17115798362060730315556576779221401625),(454,3800452665380647936007),(465,999917328669024391),(473,123705863905308),(475,42041541452770861791971978035911262340),(480,1139547059529613432),(487,1720444885033271343),(491,1477231810236194886),(492,564564738657337360201624461447),(493,222104905981993),(494,224306412503116),(509,8449626711986783191181),(514,9372081034555299676359),(516,4787215711312213236697871265726632),(520,70126147164364328548991125),(521,9445881522747927412910),(523,1148541614467727558),(525,9335061429123893952540),(529,7637744768020833730696),(532,62871780468309880617443461),(539,792310944914547797315796959249),(541,8302034753246343700625),(543,30528992889953937791459348),(544,238052790689845),(547,8302025743298712567953),(548,633901168695811224612172914893),(549,1139548160517644493),(560,770029838001851637697752670233),(567,1135024762365378681),(583,1139536064345972893),(587,136901614051380),(596,15237452008780970213426),(598,311998672632262977016475885576),(599,1022421581367271574),(601,554660008236449403129098764424),(603,9371954913972309246102),(604,1139537713680515224),(605,122608030015634),(606,1148538315932745878),(613,207266465112117),(618,1585320400316342301),(619,64383048216109430539526196),(623,9445746392766927315089),(627,38388006850642805812437047),(643,5192920848324896149781944565596316),(659,569514685130579030131716055190),(668,1860056473280561207),(669,139653010940118),(671,900786448679247892),(672,633902075205685974649395609806),(674,1720444885033402462),(682,1139548159779528865),(685,1153061707239112815),(686,636371608423672214504722342036),(694,1031424932129742981),(698,70126184003803232857030790),(699,9371990951566763212966),(700,124830151204862002941583415),(705,1148554809278128309),(706,8597142120531425009812),(707,8744788123567038808212),(714,1139548159443837125),(720,572013784102264911),(721,633902378359536630985406341254),(723,210015244730455),(724,136904768299161),(750,14647975824962982453266),(763,9372022475663905243337),(764,77078245408419438575182007),(772,27203967239144241109311494),(791,1040442028197036164),(795,4095636594410358423596),(797,4685896367176019271718),(798,1026935627428962436),(799,101167351889972),(807,153937332576281),(808,42041541452770861791971978035911262355),(814,110629920931005530200719430),(820,113944468610484082428837913),(822,38387896273771049448300582),(825,8117490718327281189009),(827,959367887847833757),(828,34087612129297),(831,871547570167862399491385966636),(832,4686036011201268883526),(835,9445881521098660233422),(842,1139547610292166869),(846,69827377684565),(847,170432825581606),(848,216055242866692),(849,572010484828921904),(850,1121500773102297238),(851,15384953880132746117139),(852,222652312633348),(853,224851335888900),(854,7748447747163028619411),(855,7342632904285098229892),(856,38387195238940657974698025),(857,216195324518277128),(858,8560118009300698333224),(859,213858904293420),(860,3547445),(861,8301994201055535243412),(862,153941829034025),(863,123709756727431),(864,8449568153646822473861),(865,3318031),(866,3350799),(867,216057927548972),(868,4645201700444790253693602452676741),(870,29319919473868719998050324),(871,22951977047),(872,3318037),(873,16643711061),(876,3449113),(878,3514649),(879,3547417),(880,1585335794821480533),(881,118210788794515),(882,1139547061006106844),(883,3547423),(885,3252517),(886,93393320049403090404974596),(887,3579091728799552012305),(888,3350821),(890,17531416839961858464342022),(891,139104865656919),(892,1040449725718405270),(893,10920936384940078211079),(895,11437553339481138307113),(896,216195324652494865),(897,4612122919274128515092),(898,3547433),(899,216060075294796),(900,1139537714687090857),(901,217707194990636),(902,222657145061452),(903,222105241501740),(904,224854020571180),(906,1480737233094692327419541605974025),(907,37782363340203724858834988),(908,116010826244244),(909,30528070408622419048865812),(910,1148541614467752086),(911,29319587400947447055491097),(912,136902688022697),(913,1148557009911996597),(915,7674552683927042113669),(918,3547447),(919,21475229743),(920,1585336894333083677),(921,4422080338314117699579800034803847),(926,3547457),(927,14094897809210108289103),(928,53332488675413),(929,990910129817165981),(930,3252549),(931,3318085),(934,9187519006128850985095),(935,3318087),(937,1585335794821341201),(939,3579091732649990455304),(940,3481929),(941,3514697),(943,68725987008597),(944,1153061706769506511),(945,217709342736460),(946,12101501001654058950673),(947,66524010487833),(948,968391031363379333),(949,990909029164490905),(950,46732935602201),(951,4021840617514677665836),(952,3318109),(953,1139527816062607517),(954,20804198438),(955,309521886043794948981476966473),(957,122060220833990),(959,824258249356419222),(961,572017632124321840),(963,9445881507354093650080),(965,1589840494832894014),(966,1148557009912365228),(967,31133160660864922755940356),(968,107605761626495690282967060),(969,1153060607593455812),(972,1585335794821480477),(973,66526963794000),(974,75264155657681749908463764),(976,16912711733),(977,20804198450),(978,53332153073719),(980,126039925673850285035528260),(981,14056905429558061867081),(982,3481957),(985,33249260523574189116170278),(987,3449191),(988,3481959),(989,1265570875697807428),(991,1148557009174143198),(992,1144014372185038888),(997,210015244632161),(998,62871559102898836952203396),(1000,828750302635278469),(1001,1139547610426384585),(1002,1148541615004664012),(1003,5152348603593309367415021619454150),(1004,1153060607593455764),(1007,8120680496),(1008,1139534415078768788),(1009,544992186337902630),(1012,1153060607929000084),(1013,170432825581621),(1014,138001058799764),(1015,9408668240540568223894),(1016,572013784035156023),(1017,3416445),(1018,141304224751712),(1019,38386973864503723826855991),(1020,101167217918085),(1021,3137857),(1022,9445881522747390509238),(1028,1153061709319626942),(1031,900799093062967305),(1036,154487893975095),(1037,7858997604460735463448),(1050,1121523314298626201),(1062,3579060203603099983897),(1063,17531453724441157293981700),(1069,1135044007711441049),(1071,9408979014756534509774),(1072,30528513261094473547677716),(1073,210564999995430),(1074,76473819383094721889534152),(1075,12581165902558564524052),(1077,140754468741339),(1078,1148554809278111897),(1079,227055661408311),(1081,1139528367697477686),(1101,1139536064278200407),(1115,9445872504553489522901),(1117,8560329705974398599375),(1126,544994935452770372),(1133,9445881514500583710918),(1135,71939646596776408280129687),(1136,141304358969468),(1137,3579091732646768836616),(1138,3579091739243838603272),(1139,855785096552554646),(1140,1032519373351505834276999733268),(1141,1720444885033271358),(1142,1720444885033271351),(1143,188022797295701),(1144,114860497212369227316109380),(1145,1139537711398584407),(1146,110511187443849),(1147,3416421),(1148,423386198426460168),(1149,436896997308571656),(1150,188022998622278),(1151,1148536116574019782),(1152,3383639),(1153,3210102804131778953224),(1154,13209264929290070712358),(1155,5192923325111779774725656975679637),(1156,3383607),(1157,2547993),(1158,279253417023709204),(1159,140754200338633),(1160,1144052860529148088),(1161,9335097462319832473764),(1162,1013428127752904905),(1163,1153061708313116883),(1164,2810137),(1165,139102516387987),(1166,227057674731575),(1167,13209454080476500992079),(1168,13134568225872584286281),(1169,959353042293014660),(1170,5132066193989583901000432711270568),(1171,170428463505461),(1172,27808503967451399732797460),(1173,8560320698774204096645),(1174,38387195256953955764576297),(1175,3383679),(1176,188022797328471),(1177,4685896380921458180151),(1178,69824827531319),(1179,1013428127551529110),(1180,1261054626854281224),(1181,959382182840926341),(1182,959382182841196677),(1183,1612349146651205702),(1184,8523817047),(1185,990909030104211609),(1186,9335097462319832735945),(1187,574473397090807682966138028164),(1188,16980279383),(1189,140754603188444),(1190,436900847076171858),(1191,572010485097603134),(1192,210562987049040),(1193,140204712927452),(1194,140204713124072),(1195,8191322753158112985223),(1196,2941271),(1197,3416405),(1198,9445881507353221210272),(1199,8707894651363880632489),(1200,1040457422434017446),(1201,3514721),(1202,1040449725517078678),(1203,6936836653536546731024375380779012),(1204,267425577478387965482737369108),(1205,990909030104408265),(1206,140754603188460),(1207,8302003219252859027591),(1208,1044947826981871749),(1209,69827377684528),(1210,2629943),(1211,7220844859163303947979839536201764),(1212,15975119085003753037832),(1213,990909029768831124),(1214,139104932921440),(1215,6715303975492518330420),(1216,1585320400853246025),(1217,8560226109437932355718),(1218,3320765255823988736044),(1219,101167217746067),(1220,117110337872019),(1221,1950128461331185702),(1222,968384434159108228),(1223,423386195406520339),(1224,120960709206164),(1225,3449175),(1226,8560302678328783478967),(1227,21476401200),(1228,121510330744989),(1229,1044947826982305928),(1230,572025877991956535),(1231,3416373),(1232,126447528517671),(1233,25692699239112873404039188),(1234,1148554809681158351),(1235,1032519373351505834279147438100),(1236,959379434061930643),(1237,100617327526020),(1238,140200551833772),(1239,15385071001762416369684),(1240,1148557009912398008),(1241,8560320698775479427205),(1242,455616642962588512646374957085),(1243,140754199961753),(1244,9187519006130461589670),(1245,544975689837912084),(1246,3383655),(1247,1720444883154198590),(1248,8191322743814277611670),(1249,9335052421375286984858),(1250,139103053660317),(1251,9445746393866841956512),(1252,136901480063109),(1253,188022797295635),(1254,6789226069126456328324),(1255,981901830849675412),(1256,436900846740570182),(1257,436899747228794935),(1258,118207768879236),(1259,101167352160404),(1260,100615582834820),(1261,1126026365982359730),(1262,117110136283270),(1263,1031445275242299525),(1264,1017935026518900883),(1265,959379434061930644),(1266,8781690632659889864870),(1267,9371909852130196578344),(1268,959350843269759108),(1269,117108257235078),(1270,7416311777694326096017),(1271,119860794851527),(1272,136904768397465),(1273,1157563659545469103),(1274,76473745587109028571832501),(1275,34088551841830),(1276,69827108929583),(1277,1396185707164614694),(1278,707149264137011332),(1279,86321931657350),(1280,1040457422299799716),(1281,6789122481387425824901),(1282,279249567927812104),(1283,68916630976875148285780100),(1284,9445881522747927675086),(1285,77379554481079562739622033),(1286,14295916630),(1287,999917329071644804),(1288,373829008393183239),(1289,2793753),(1290,9335083949870810767524),(1291,21475876912),(1292,3579082725450735730696),(1293,1139537157682937943),(1294,1153061709319880926),(1295,127242136018327898786463769),(1296,77379554481079565893968025),(1297,819738705199775877),(1298,53332153065545),(1299,1121527164602982598),(1300,1855552871975321687),(1301,9298203974172413624516),(1302,136904701305001),(1303,3579091732649990234137),(1304,828762948898160788),(1305,12618144956902162448454),(1306,2793801),(1307,1589804757013643302),(1308,27112357917),(1309,175930383720496),(1310,136904768167988),(1311,1017936126030790834),(1312,11437445230550093045801),(1313,13825794191),(1314,13134545706772720951337),(1315,4686022487209388245054),(1316,69825498636368),(1317,1474685),(1318,18790686725),(1319,99516339626118),(1320,1126024165750956215),(1321,3514711),(1322,1400689311288639550),(1323,1139547610023633044),(1324,37480131907821365780660252),(1325,4686035996908288835630),(1326,68916889244808478203641988),(1327,14094442994028134785086),(1328,1130504673687797908),(1329,1126024165952250003),(1330,3579091739247999860806),(1331,569517405582612531626422485140),(1332,1396185707164639270),(1333,75264229494182245739954328),(1334,1842126184927272985),(1335,3579091735399373381661),(1336,119696643221686665119080477),(1337,240188478467435059386320781341),(1338,9408961004756541432034),(1339,436900847076171846),(1340,140204578291884),(1341,463918595073040425),(1342,4686017981958345646118),(1343,563003286044205141),(1344,238045945298952),(1345,12101424440460527869977),(1346,12544240884268099321929),(1347,136901614182452),(1348,218254266122244),(1349,16644038743),(1350,1531274456545517588),(1351,136901614297140),(1352,1261048030589820948),(1353,1144052860663316653),(1354,193522570109020),(1355,1031444175731146949),(1356,12544222866021097775177),(1357,153934379556881),(1358,71335183677961894102401192),(1359,12101392913613734617113),(1360,11275468849),(1361,1117009264343965780),(1362,14020088513049064480837),(1363,21476286526),(1364,101167352160420),(1365,240188175608655739887695306760),(1366,544996034964021289),(1367,131406270963909),(1368,1278005),(1369,136904768413877),(1370,9445746397716005118153),(1371,3726625148993387438105),(1372,999917328870326343),(1373,140204713124076),(1374,981902929958609095),(1375,141303955308668),(1376,117111747141780),(1377,360328107061878792),(1378,170427993727014),(1379,3579082725450735730756),(1380,12819284141),(1381,32644723813294625893433412),(1382,120960977641668),(1383,139102919499972),(1384,572003885611655193),(1385,819724956874481689),(1386,8523427210626784854149),(1387,6715430092779323318406),(1388,2693539924121657483284),(1389,8707655931444088512657),(1390,51680737665043),(1391,136901480063140),(1392,1044945623596015685),(1393,756683907134595081),(1394,3579082725447514095624),(1395,1139541013222342862),(1396,6641530511650326749316),(1397,3468379739160842674201),(1398,15053106167432971141196),(1399,4685801787734345695257),(1400,3481897),(1401,1771072098453726330888),(1402,108312969494662),(1403,154487222845510),(1404,968358042658816132),(1405,1585320401457291293),(1407,139103053717710),(1408,11474091009171993600017),(1409,414377900465397780),(1410,2629913),(1411,623993417214973532951291658388),(1412,122060220833942),(1413,1040453574143320214),(1414,12618969118932506058807),(1415,572004986129686536),(1416,141304358969440),(1417,136904768413849),(1418,118211795779732),(1419,118211661643980),(1420,11953981098307493601284),(1421,9445881507353288368288),(1422,571987391796158472),(1423,10920801280799883444249),(1424,1612349146651058246),(1425,3320765255823988760617),(1426,17047216301),(1427,1044962122512515238),(1428,1121523316177813670),(1429,175930383654953),(1430,77077544414117043620905126),(1431,1535771458297954312),(1432,4686022494356817502246),(1433,1040455223410835663),(1434,123709756727494),(1435,118210789040275),(1436,118209782145156),(1437,1819630175009447965),(1438,76170591758968490734878868),(1439,136904567234744),(1440,8560257638483815964807),(1441,53332488675383),(1442,139654017376430),(1443,38387490413869084560539692),(1444,13209129821303128399879),(1445,1148541614467727495),(1446,136904701452472),(1447,569517405582540486678446145689),(1448,3579091739247865643028),(1449,828754151395762311),(1450,6789217068524942598277),(1451,1044962122310688903),(1452,122060220711091),(1453,9445872500154502979729),(1454,136904701681848),(1455,828761848245624985),(1456,1153060607122374684),(1457,8120377364),(1458,37480131907821365579317276),(1459,959382182505652377),(1460,572025880273731646),(1461,819750800968704151),(1462,105014636109975),(1463,117661166788679),(1464,124806919266468),(1465,1004372544281583678),(1466,968391031027835033),(1467,1153060607928934560),(1468,77077323003648562936610950),(1469,1031448572636569773),(1470,1013431426824708302),(1471,120960574529683),(1472,1261037035473543173),(1473,8449437547608159715461),(1474,76473819184913246393303190),(1475,6789217068524472606804),(1476,8560329696077853819015),(1477,1148541614467727510),(1478,117659959222405),(1479,9664077865),(1480,4612122914325386305561),(1481,15238595941778422685775),(1482,1612345298226036774),(1483,1121523316177797284),(1484,1139533859148005463),(1485,7859218307238809895077),(1486,101167016345652),(1487,959367887646335028),(1488,1720444885033402430),(1489,210015244755031),(1490,8523817008),(1491,100066028134454),(1492,126454307201126),(1493,1720444885033214014),(1494,140754468577477),(1495,68916667739741308687400985),(1496,20804198453),(1497,824242854582960260),(1498,886463599641378489965073776712),(1499,140202699579596),(1500,1148557009174143191),(1501,8560221605838304977032),(1502,1445681871416770596),(1503,1720444882952609847),(1504,140204713124045),(1505,140754199961781),(1506,564567155623429272985993978004),(1507,3136320334185749331972),(1508,3394583752915957219336),(1509,3394583752916225695752),(1510,120960574963845),(1511,881516073455075025397207441476),(1512,1720444884764966967),(1513,126037305911851280644087876),(1514,69521167687169556727668870),(1515,11437553351575766114308),(1516,139104060407987),(1517,138003139313814),(1518,8302034745000006516893),(1519,1531274456545263635),(1520,193520556802139),(1521,1824004580007124998),(1522,118211593625671),(1523,153937332346899),(1524,1531277205727518788),(1525,70126110207819738898407560),(1526,544961945942654984),(1527,1720444885033148487),(1528,154489907298359),(1529,12101501001654058819601),(1530,1585336894333083733),(1531,7932955736241568268423),(1532,193520556793941),(1533,130307430523052),(1534,1013428127954018461),(1535,70126220951332925597876358),(1536,1261029337818365959),(1537,12618969110135272095799),(1538,3394583749619435642900),(1539,9371990951566763475142),(1540,1720497661725851710),(1541,616563963369035775440288284806),(1542,13208332681418425950249),(1543,13208332683067693391913),(1544,76171514145711771711250580),(1545,279245718563225617),(1546,21475287088),(1547,7674777890300112208007),(1548,990909030104211613),(1549,1139527817807437981),(1550,7674750867053080666247),(1551,1148536116574019785),(1552,1139527817807634633),(1553,990909030104211589),(1554,69825498578992),(1555,14094708658021262041135),(1556,99135643833552435346219033),(1557,30528587061584315375886356),(1558,62871559003799854209179781),(1559,1531345375045763092),(1560,153934379556871),(1561,153936527171609),(1562,3137817),(1563,210562785460250),(1564,1589840493758890039),(1565,1585335794821406800),(1566,1013428127752904839),(1567,1720444884831576111),(1568,1720444882952527919),(1569,12550807720),(1570,153941627314184),(1571,13134536697925339521029),(1572,1333088032240345093),(1573,77078319285482020820205758),(1574,3320778767723590647824),(1575,4575283472122610548780),(1576,77380661308245835431665824),(1577,140204712927451),(1578,1040453574143418569),(1579,119858378530962),(1580,8781695141208057897161),(1581,70125962683406745123029128),(1582,84627943580750642961260569),(1583,7416311779893550694533),(1584,13909417045359224873001),(1585,1878069770868924493),(1586,29319956358351318570876972),(1587,9298203974172413665476),(1588,14906410395327604817961),(1589,1261054627659587589),(1590,139103456305349),(1591,544994935452770340),(1592,1878056575655616589),(1593,13209454080476299665487),(1594,66522131365896),(1595,8120377352),(1596,959382182840967301),(1597,1044949476249747589),(1598,1603340847884836932),(1599,689131017068421252),(1600,1769943792292634630),(1601,959366236432646278),(1602,1612464595372122159),(1603,9445872497403442266260),(1604,4575283473772683313201),(1605,9408960997608910299296),(1606,990910129817288852),(1607,210015244501051),(1609,70427788251393434955718804),(1610,2302073),(1611,14094897809208564785231),(1612,77078356174455570743861416),(1613,66525352763417),(1614,9482747919469667655709),(1615,1585335794821341257),(1616,222105241526313),(1617,1396172513025105961),(1618,175930383663151),(1620,69827377766492),(1621,70126110207823587592184006),(1622,463904850171002921),(1623,968389382095954055),(1624,13208332681418425835527),(1625,31133566403653505653219348),(1626,945824576877196547209141010476),(1627,10920688686960572833809),(1628,30239120105480),(1629,1139540462862188716),(1630,77077507502626044510847176),(1631,360328106927661064),(1632,13208332683068297371689),(1633,108207052178234428346875942),(1634,8560329699926614810760),(1635,117111143178387),(1636,8412674679794329354372),(1637,1026937826452086931),(1638,923348437818286213),(1639,69826371133488),(1640,196264503443464),(1641,9187505470039859232936),(1642,8191322758107861549202),(1643,1788082989398564889),(1644,139654017458350),(1645,2941239),(1646,1824027674583752780),(1647,38386973868998523199995908),(1648,12987985061900918005828),(1649,21475221521),(1651,13134644785966536564809),(1652,131406069620886),(1653,1067478469435760772),(1654,121508518387858),(1655,76473745596118427185619144),(1656,1396172513025081391),(1657,123709756727446),(1658,193520556695625),(1659,140202431144134),(1660,12101519022649973981192),(1661,986405430476644500),(1662,1076486768202145926),(1663,1013431426489106636),(1664,123709890928846),(1665,8302034749398522790045),(1666,1585320401457192977),(1667,12986944728738600427537),(1668,828761849185149081),(1669,120960574726291),(1670,139104932864184),(1671,140204444491960),(1673,6789226075723727536263),(1674,9297915671219567656989),(1675,217724777529388),(1676,1603411766250586180),(1677,999917328870596761),(1678,6789217058628868120709),(1679,6789122481387425898629),(1680,38386973864499874327928852),(1681,7932991765588678590617),(1682,792320012116512374461324165161),(1683,53332488675410),(1685,69521167673658758919274630),(1686,1035946125218201747),(1687,6789090952341408063621),(1688,7932928701997742432391),(1689,995348850271772754),(1690,1049447026616762533),(1691,828750302635262087),(1692,1135030266232430748),(1693,62870636653085369849487496),(1694,193520556761168),(1695,9187509990133973196998),(1696,1121527164602982497),(1697,1121526065091354820),(1698,118211795796118),(1699,2924897),(1700,810733705035423879),(1701,846779399948766841137961443332),(1702,4058747620860099223622),(1703,12101424440460393521157),(1704,8560329699926614810820),(1705,120960709206212),(1706,1040449725718257799),(1707,1031445275242807497),(1708,16624611785777595736539140),(1709,227054990278726),(1710,968391031162069127),(1711,12544240884268099248148),(1712,31133160651856074234175506),(1713,436900847076204631),(1714,68725987041367),(1715,572025880273862718),(1718,626467786025530756280627101897),(1719,193522570109008),(1720,1126026915805282482),(1721,13208868674098198011987),(1722,887310293809660038),(1723,153935184896025),(1724,139653010940109),(1725,1544804497686716471),(1726,139652943683681),(1727,990909029500035205),(1728,1040457422433755271),(1729,9408884439714182586569),(1730,1040449725516660871),(1731,968375087236694163),(1732,8449545644995674964101),(1733,572025880273756222),(1734,76775202269755489650253956),(1735,1031441426750709908),(1736,8560329699926145007752),(1737,1139548160517644445),(1738,9445881510103007060174),(1739,1139548160047939789),(1740,8449599695888791535749),(1741,1139548161390157981),(1742,544969643463680025),(1743,118211594543254),(1744,572010485298987063),(1745,122060556394709),(1746,1139528917520588948),(1747,140754200355017),(1748,117112082899092),(1749,8302034753246813462673),(1750,1148544913002610895),(1751,1148536116775346326),(1752,175926021529617),(1753,9187518998432538239112),(1754,1720444884832075831),(1755,140754200355045),(1756,140204444549345),(1757,122060220809351),(1758,130307430326444),(1759,122060220833927),(1760,1441221703438245905),(1761,76775349875234927529214087),(1762,75264155684704446714396840),(1763,8560329705975069728903),(1764,118211594215559),(1765,26297162171447533185081369),(1766,153936527040529),(1767,1616862088905768998),(1768,140204712927389),(1769,1139527817807241369),(1770,1139528917520195737),(1771,120410818699412),(1773,8523364153085176357047),(1774,8449622213886123122823),(1775,66524614565905),(1776,66524144803857),(1777,1031445275242733716),(1778,8449599694788474871961),(1780,1013428127551135879),(1781,1031441426146336915),(1782,116561655931021),(1783,7674750867053080682629),(1784,122060489285767),(1786,1040449724912705683),(1787,4685968444013859700798),(1788,75264155698215245596508328),(1789,990910129816969369),(1792,64987400661665223802036359),(1793,193520556802135),(1794,69521425950599287018160262),(1795,990910129817165977),(1796,1031445275377049801),(1797,122060489285782),(1798,7416419867933875028103),(1801,140204713124024),(1805,7859141737249454194841),(1806,7932928714642126086279),(1808,1121522214787014809),(1809,139105000063069),(1810,1837521980522930254),(1811,7416419872882147139734),(1813,30829748465705265861550086),(1814,29058588725),(1817,7859249834636969386117),(1818,71637415128354257066598598),(1819,188022327394323),(1820,139654017433777),(1824,886453927976544622506294968326),(1827,959366236768223379),(1829,123709689569481),(1832,1139532205316579349),(1833,999917328065290393),(1834,1013427028241260745),(1835,16040902799),(1840,3800484194429417627686),(1841,3800466176181677662233),(1842,9408852905718818726041),(1843,13134536697925339783204),(1844,75324666880020),(1847,4685909894469320687636),(1848,9335065929424987136153),(1849,950360688592978068),(1852,1031442526463664276),(1853,1071983720276877513),(1855,140754199945369),(1858,38388006954235494054682697),(1859,1585320401322975249),(1864,1044945619904946245),(1865,1139547610023387289),(1869,968391031363108997),(1870,1139534415213011092),(1871,8301940153461960220805),(1874,1540287703248609299),(1876,572025878461734967),(1878,1148557008368713906),(1881,1540287703248683081),(1882,990909030104211590),(1885,15385147574503101579341),(1886,15717068780756244143063044),(1887,7932928713543084351635),(1888,959367887847833753),(1890,9482775003198496850098),(1891,9150287690829337993309),(1892,109957673000977),(1895,122060220457095),(1896,122060220211335),(1897,1040455223679312073),(1900,30830486416546749686530052),(1903,123709689569425),(1904,193520556818509),(1906,136904567087273),(1908,126452360929359),(1911,1288081174635388947),(1913,75566055071195379098886291),(1914,8117549279416625111173),(1916,122060220588179),(1917,11363649242107862130708),(1919,8191322730618124664967),(1920,999917329071923353),(1921,67103316016415098771914884),(1926,9408965508355497320620),(1928,990909029500002437),(1929,10920927384338698674184),(1930,1071984270166999175),(1932,7932928714643804045465),(1933,828750302635253896),(1934,1396172513494884393),(1935,7748194943148349920961368431214636),(1936,1261054628464893960),(1940,572010484829044791),(1941,5792966772360890876038),(1944,1139534415213011140),(1945,120960709206149),(1946,1139534415213011077),(1947,27203708975712865310138412),(1948,27447959598),(1949,1711436585126027349),(1951,1697926885419704361),(1952,1035941177416278183),(1954,1531339877957410836),(1955,12544240880419607224340),(1956,1540300898059345990),(1957,14093884496543895789647),(1958,12987985061900783788040),(1959,210015244632123),(1960,1842033274382549031),(1968,15385147574503235821645),(1970,170435509993527),(1971,1612356293946564646),(1972,33551012273072582468943916),(1977,5608377720136915976216),(1982,110629920931005530200457254),(1985,115465033918169381509677135),(1988,815235655193903236),(1991,100617461899412),(1992,100617461932185),(2001,824258248752439446),(2002,828762948898177174),(2003,1783494178157273166),(2004,9335079443514820132892),(2006,26575626284),(2008,8120623157),(2009,13208364209364596613161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fa430c8611345 0x26f448249a389e6 0x24163f387db0e5a 0x355a57ec1d70c42) (w 0xd32648c46509c6 0x16d45ff4ca7846e 0x1e7c5c94ce58c22 0x762688c6d50dbe)) (q (w 0x301c5ff83df0012 0xea45ff4d298ade 0xd761ae86ec9ad3 0x335a376c27b1409) (w 0x13045a14d6b8dbe 0x281c30a8ec09bb3 0x250a6f3cb4d16ba 0x377a4a1c46509c6))) (q (q (w 0x3fc3574ddf866e 0x8d26f9c295021e 0x11ec23b845908b6 0x37f60938e0c846b) (w 0x2e2a012c025001d 0xf4a6ffc12308d6 0x311c5e34e0d8732 0x2a7c3018a11081a)) (q (w 0x23dc3ac8f471852 0x1b5c36d84db12b6 0x1b41aa81451792 0x32844278b1e9423) (w 0x239603688e4909f 0xf3a54fc10d02b9 0x3d443e74b1f8a26 0x383e28486e0978f)))) (q (q (q (w 0x345a6a8c5bb1aa1 0x335c7d64d1799ae 0x174426c87769c23 0x38562898ea88eef) (w 0x300e48489011805 0x1c3a70bc3730915 0x34c30b4e1997c6 0x387e28d8a4681a7)) (q (w 0x387a2d1c6250b45 0x283c6644e1f866e 0x2247954e2988c6 0x1fec5954e2f873a) (w 0x1cec4b18b928ff7 0x3540694b938e6a 0x3563cb898081a7 0x352718ca6d07b9))) (q (q (w 0xe0c56340d598c6 0x11745324ac7886a 0x1ee40d3445d8a16 0x175479d47858f0a) (w 0x394a532c7c507ba 0x294271dc3a10a5e 0x1a6a528c23114f2 0x9cc3854a798c82)) (q (w 0x38fe21a854e9c7b 0x94412b8f670ca9 0xccc64287df0baa 0x1f0c189831d130a) (w 0x33d471845d58e1a 0x1f23e1cbf91302 0x1cf42ea407d8212 0x26f43ee87f30fce))))) (q (q (q (q (w 0x167a2eac6230fb6 0x9643ef825104ae 0x96631187db137a 0x19522cfca4d0f1d) (w 0xfb6269854707da 0x145447e89cb0b3d 0x167e3888a648a8f 0x36aa3c7c6070585)) (q (w 0xf8c6ca4dab89e6 0x153c11b8f689b2b 0x31044df8c8f1dc2 0x1f9449789630f96) (w 0x310619b87df0fb6 0xf92552c3ef1549 0x2cb261ec6bf187a 0x31240034b2d874e))) (q (q (w 0x226e00f889a9893 0x27a2721cd85001d 0x27a623187e11e6a 0x361270bc4ef1c2d) (w 0x1fb44344d85824e 0x35661478d588fdb 0x391614a82e11c35 0x3652159cf890565)) (q (w 0xd746594e498a6a 0x248a1aec2871df6 0x45c49d4e4d822e 0x393e1a78a449277) (w 0x118614384611481 0x144c4a685ff148d 0x290600f8948929b 0x191c29a81651319)))) (q (q (q (w 0x37d41cd87cc82cb 0x27ac74d800e8c8f 0x382a3e6c1270246 0x13bc4bd4e0b8a6a) (w 0x3a72cc11312f7 0x90e1218ebf1bfa 0x3b6272dcd751629 0x3b84206803d0a8e)) (q (w 0x14546b288fd0a9e 0x1f944b187db1202 0x1f9c36f8a4d0286 0x23f64cc8d7e881b) (w 0xa746fa846b169d 0x37f471387d1001e 0x290446a4b4f8252 0x2cdc6798abc9bfb))) (q (q (w 0x4b44b74e278256 0x397e6388c4c9cbb 0x22aa735cee116c9 0x2e644534a1b9436) (w 0x39d626888969cdb 0x5a44dc89b1151 0x5e63781e107e2 0x2e5c2c583710bc5)) (q (w 0x350a637c5b50ade 0x28041b582af160e 0x2a72583cb5d0b6a 0x352a73bc5fb0456) (w 0x2cac1ab84c914b6 0x1cec23c84771f06 0x256c7b08901125e 0x51436b86d50dba)))))) (q (q (q (q (q (w 0x296e319806d08ae 0x1b3251aca3508f5 0x2cac6928985086a 0xc544c08bf5061e) (w 0x1b7436f873b0f3e 0x1b3603680ef028a 0x292a6a5cb2b040d 0x35c273ec8d50062)) (q (w 0x178c54e4e8188da 0x3a2618c88d49d07 0x2162745c5b512a9 0x21a4772888f0d9a) (w 0xb4467446cd8062 0x2cfc4b085f71d1b 0x227c74588d70d9a 0xc447988ad1056))) (q (q (w 0x39f42da856f0122 0x2ec44f46cd90fa 0x16d458986cc92c3 0x26cc00746cd90fa) (w 0x2a7432b865b14c6 0x118c45d85fb0456 0xc477286270332 0x39f24d9c56f0b6a)) (q (w 0x26ca25cc0310972 0x1b3458984b912aa 0x39f42da856f0122 0x11ac6b844b990fa) (w 0x15bc0cc8af5053a 0x292c46a46cd8b6a 0x3a2e349886a9367 0x350c2ec83e51172)))) (q (q (q (w 0x126416e4e8f8742 0x3a3c73e4e958c2a 0x19ec16884a09cfb 0x16ac2d78db716ba) (w 0x2d72747c56f0b6a 0x16ac7478c071d1a 0x16d42b78e7d0b5e 0x2d141158e829cfb)) (q (w 0x12641f28ec50206 0xb2c1688b290742 0x16d42b78db716ba 0xdd45ae88df0062) (w 0x39f42da856f1672 0x40c67986968597 0xdd61ba83e491bf 0x8b432586930a79))) (q (q (w 0x11ac1ff8617153a 0xdd400783790676 0x2d7416488df152e 0x39f401881991b6e) (w 0x29d42d68c590596 0x15bc2da85ab0742 0x2f6c33a8b448593 0x162c54e86cd0456)) (q (w 0x36dc01885b50ade 0x301c1158b4486f3 0x22e43498db91d06 0x36dc674837907fe) (w 0x15bc73e82cb0592 0x21f425c80310b6a 0xb2e34989b28593 0xb2c45388f30d2d))))) (q (q (q (q (w 0xc42da8b131b6e 0x229a165cdb71622 0x35c21bcc8f30d26 0x74453453d9526) (w 0xb241654675913e 0x21f4772887d0972 0xb2e516887c8593 0x12e62f783a111b5)) (q (w 0x1d722b3c44d0acd 0x1b36035876512f2 0x126c24f814d18b5 0x236e6e2839b0c22) (w 0x2f2436b84c1134d 0x13dc0c448df828a 0x13a4bcc1970132 0x14bc59984a10c22))) (q (q (w 0xa8c17949a78742 0x1576089855c945b 0x334a549c31d0e21 0x3c4a54ec173164a) (w 0x20f25edc8e90dfa 0x33ba41dc83b003a 0x22b455b889f0fa6 0x1f4c479882b111e)) (q (w 0x26cc43488c31d26 0x46c4eb49b390b2 0x332c2c18a9d001e 0x2a764d982e3169a) (w 0x22b25e5c4dd1795 0x3645278a5b0692 0x21142c188d713ae 0x1b468688d51796)))) (q (q (q (w 0x223c461835510b2 0x227c4d982e3169a 0x34240a94349953a 0xa541a4882b1d26) (w 0xb2c16489b305c6 0x2724159434990fa 0xa54171882b01a2 0xc7c33b884481a3)) (q (w 0xace14a875f113e 0x235233bc31f11a9 0x58417188b90566 0x34442c88b91932) (w 0x26ce0b088b88567 0x34606889d790b2 0x2446171864d1221 0x7444f8b4d01c9))) (q (q (w 0x296c48888d494b7 0x34617182b301a2 0x235443e83491496 0xb241658a5b0567) (w 0x244659c8e4285c7 0xace16482cb0565 0x1bbc06c8d2f1025 0x1154007850910c2)) (q (w 0x348c24f84a103e6 0x4a41aa81a9166e 0x21120f9cab71056 0x1bbc18b88130326) (w 0x270400785090fa2 0x7cc2d283a71b0e 0x2adc41581291626 0x7ce5a6888f0352))))))) (q (q (q (q (q (q (w 0x13fc48d8bcd1221 0x227c2318317108a 0x22e446182b303e6 0xd24068886910b2) (w 0x22b416482cb10fa 0xcdc6fb41f385c6 0x14242d884330bca 0x244424d82d118f6)) (q (w 0x1f5c46b8611093e 0x16ec1cd8955166e 0x2adc479888f115a 0x21a4461889f1d12) (w 0x3a22159c2e91056 0x2f3418b884509fe 0x41455842d188c6 0x2ce448889651992))) (q (q (w 0x3a22082c46305a2 0xacc08288ad04c2 0x21a40f982e91056 0xb2445c885901a2) (w 0x3461a4887d0596 0x2b0a082c4ff1321 0x7ce0368a2f17ca 0x2182159c16110d1)) (q (w 0x2592164c43f0c06 0x6a416442cb8c22 0x26645e642c986aa 0x11c66c83d285a3) (w 0xaec5948c0b04d6 0x213a171c56f01a2 0xc7407680df17c6 0x7446a89290626)))) (q (q (q (w 0xd2636d8af1070e 0x13042198e350cc5 0xa6408382b6887f 0x1bbe03a800e8b4b) (w 0x3c44245811b05e5 0x55403e8c7e8faf 0x213e285893080fb 0x390a494cb33139d)) (q (w 0x404088893193aa 0x16a4415496588c6 0x270655783d28b53 0x23522d4c5bd0b51) (w 0xa7c6b840bb8176 0x2c511429f8c8a 0x36dc48382f28017 0x1f4c2788a571a1a))) (q (q (w 0x16f606882bb0d26 0xaec19e8b4505c5 0x19162da856f01a2 0x241e1608d590589) (w 0x28be11585fb0679 0x198252dc32f01a1 0xe8430683e509ea 0x2ac254ec4a1093a)) (q (w 0x2a740a5856309f2 0xc5c1d98b76953b 0x22b42978a9c8767 0x13c41f2889f003a) (w 0x3e41d9813709ca 0x4de34983631a1a 0xece41588b91d12 0x204c68e8d31001d))))) (q (q (q (q (w 0x23bc4568ebf1b62 0x2014400873d1326 0x23be284855911da 0x36c254ecaf90675) (w 0xa1440982c112ea 0x3afc54e8b551a3a 0x25d449a88ac92eb 0x25d60ca813c926b)) (q (w 0x216444f88ef126a 0x27c473f83090aba 0x3441d9886905de 0x296c45c813711aa) (w 0x24c209bc5a91056 0x118c4c88bcd0202 0x157672d88688767 0x27c423181131925))) (q (q (w 0x2a74091833a91df 0x18440a6849e9263 0xaec6e2839b1b66 0x2f3c434414d81a2) (w 0x3d607a82c8926b 0x2e2252dc46519f5 0x34746f34a9d96ae 0x133c6544ac385de)) (q (w 0x227c0c98ac295f3 0x10f44228a7f1026 0x2d3444787a5063e 0xc64434851505de) (w 0x344456882b026e 0x29fe7b285b08f4b 0x1e941778b4d11dd 0xaec1658dc48f4b)))) (q (q (q (w 0x27c452542cb81a2 0x2f4a477c82b0b6a 0x2fe45914a4b899e 0x1e5c189834d19c2) (w 0x35452587370eaa 0x2d3444f888f06aa 0xc6443482ef0f4a 0x20ac42c88ef1186)) (q (w 0x4dc06885a9065e 0x230c4708db68f4b 0x91c48948ef8f4a 0x9c45c780b7013e) (w 0x2ffc0238009199e 0x230c2b785b51652 0x109c21088d510b2 0x16a415d85e5085e))) (q (q (w 0x23bc46b80d10f4a 0x27e1ef882b026e 0x4dc04f8d411185 0x15bc4f88e76813f) (w 0x1a5c2ec89138b6a 0x350447785430b52 0xf944158db7026e 0x28aa04fc09f1186)) (q (w 0x24961f0836b124a 0x34c2a1853b1385 0x196c06882bb0c86 0x23546d383e31226) (w 0x15bc2da89f1124a 0x20ac47787a5013e 0x4dc4618d410b52 0x270e18b883a8a77)))))) (q (q (q (q (q (w 0x2b54017802b030e 0x196c29d846d001e 0x2354321891301a6 0x27c41cf8869124a) (w 0x16a415d8da705c6 0x20ac47780d10f4a 0x16d42b7809f07c6 0xae09b88c31a82)) (q (w 0x119411782a11ae1 0xaec32183b70bf6 0x15bc1f083e301a2 0x4d4458402f8b6a) (w 0x235c3d289f1005e 0x4dc6a0882b11de 0xac6b48009001a 0xf8c461856f0b6a))) (q (q (w 0x34415d85a9013e 0xecc32882a08057 0x40c2fd865b045e 0xf841f188ef1226) (w 0x4dc6a0856f013e 0x16a406882bb1bf2 0xac6db85b513e2 0x36dc34b88c31056)) (q (w 0x4dc2a188ef1186 0xbe3d288d48057 0x146c04fc17f11ad 0xbbc5e240d3826e) (w 0x75465089f68207 0x21a416480e3061e 0x204c26081930206 0x34142a5870d0ec6)))) (q (q (q (w 0x15cc4c08cf517f2 0x235a081c32f10b2 0x1e5c3ca87a9123a 0xd5406885a90206) (w 0xf92081c1370056 0x2afc27685010972 0x40c28d80d311ae 0x1e9409b888f113e)) (q (w 0x1b3440940d3805e 0x13543864103971e 0x1d543cb8b3b19c2 0xcc44a78bd30e6e) (w 0x21a41b182ef157e 0x21141aa84d101ea 0x4dc42c888f113e 0xac3d280d10b52))) (q (q (w 0x2dc55040d381a6 0x247439a834d04e2 0x142420f842d0662 0xe846d6877b11ae) (w 0xb427483e5004e 0x2c541d98da51992 0x3442d480d308c6 0x34e017802b0ae6)) (q (w 0x211419885091a41 0x43c0858abf1262 0x227c164886906c6 0x4dc42c888f12ca) (w 0xac3d280d10b52 0x22b2069c0d301b2 0x16a44b0857301ca 0x34e069802f0056))))) (q (q (q (q (w 0x20aa07ac4ff1079 0x64c04b40d381a6 0x4345c7860d012f 0x211435184ff1ba6) (w 0x16a409b8859062e 0x369c34688d70ae6 0x20ac4f8886901a2 0x75601580d30b76)) (q (w 0x75445687cd0595 0x235406985a91056 0x190c04b41d58f4a 0x236c4b0409789da) (w 0xbcc0ea81370a86 0x16a406882bb0c5a 0xbc06985bb0546 0x25840a683e4826f))) (q (q (w 0xac0ea8573012e 0xbcc09b80890682 0x34c2dd802f0c5a 0xa8c2d480d10576) (w 0x2fac1cf8f2a805f 0x15cc01780890292 0xbcc09b81d50056 0x16a406882bb0c5a)) (q (w 0x2ac406985bb0546 0x21a441a882a8057 0x26cc015c0d30056 0x37e42468da70d26) (w 0xbe17680d10576 0x30e42a5843f0a9d 0x1a4c01788570f82 0x16ec4aa88d71b4e)))) (q (q (q (w 0x126c284860b1bf2 0x34415d8dc50c22 0x3a02017c39b05da 0xf9400786430532) (w 0x19144a2874d0be6 0xbb42b78d411256 0xbc33a85bb12aa 0x58204bcda70d26)) (q (w 0x7bc33a80971292 0xbb40158693005e 0x3a4461d402f9b4e 0x24043cf84750926) (w 0x1b5c36a86df12b6 0x30ea04bc457099e 0x256c3ca847515c2 0x15c4b387811202))) (q (q (w 0x3b406f80970286 0x164c26784571606 0x227c01585bb075e 0x21a401788d5115a) (w 0x16ec1718a26812f 0x4de7258c7a81a7 0x22b446a899d113d 0x21a401788d701a2)) (q (w 0x16ec0698caa829b 0x7be6358bd683ab 0x300c3c486d50e5a 0xb2622b83310926) (w 0x532171cc6b120d 0x25e6d380971622 0x307c67b8db307c9 0x24740a188d700ae)))))))) (q (q (q (q (q (q (q (w 0x1b843cf87950dbe 0xac0b0885d10a6 0x14246fc848d005e 0xaec6e286110936) (w 0xbe1cd82ed01a2 0x38e42fd826f0171 0x85413480b8829b 0x2340a685b116d6)) (q (w 0xf4c0ea8401008a 0x155c2ac81371aa2 0x22e46dc8ed3134e 0xb2c308849b005e) (w 0xaec04b8dc50736 0xbb4015813901a2 0x21a42dd862d1b4e 0x2365408804805f))) (q (q (w 0x11c2d885e50a8a 0x3641cf83d300ae 0x155c6858485001e 0x25e49e85090aa6) (w 0x4de1988aa113ed 0x73c02383d3089e 0x59c11785fb0b62 0x1b520a6c39f001a)) (q (w 0x5320b3c6330a72 0x182c24284bf0232 0xe7c1f28c0709c6 0x235c17680971caa) (w 0xbc3e988d51b72 0xac43485bb1b4e 0x33fc685409781a2 0x24f472a8097001e)))) (q (q (q (w 0x4f204bc869005e 0x3c685814d89e6 0x12120eac7d311aa 0x17940b3814d188a) (w 0x15c0ea80470b62 0x25c221839707a6 0x1f4c46a802b127a 0x3442dd8db911ae)) (q (w 0x1e7204bc869005e 0x18442dd8a9d1906 0xe5c1f2416788ce 0x2a740b38c0b09de) (w 0x25c30884651c96 0x21a417680d10576 0x22b204bc02f0b76 0xf5402b88b911f6))) (q (q (w 0xdfc1cb83e507ee 0xac06882bb1816 0x119430885bb05da 0xf420b3c47d08c6) (w 0x11f40b3839f16ae 0x121a0b3c5bb0c22 0x4e409941d593ba 0x85606882bb0056)) (q (w 0x3c1f284b51c8e 0xe6c1cf81d506ca 0x7560b3893d072e 0x1f2c5df82370c6d) (w 0x7d440289f7049e 0x235c2d8872d039e 0x102c60f842b14fe 0x142425883e5065e))))) (q (q (q (q (w 0x164c0b0885518aa 0xbb401580d10576 0xdac1b2800d0b76 0xcc44a64237998e) (w 0x8562468214849f 0x2e6a134c5791451 0x16c40fa85a50456 0xf9413488d70bde)) (q (w 0x8dc10a86ad1bae 0x331c08383651172 0xbb406882bb001a 0x7540b384c10b76) (w 0x8de6ec80d0842b 0xf441fb807508a5 0x372410140758796 0x3c583816110aa))) (q (q (w 0x369c176802b0d1a 0x3642101c93d0b76 0x11425885b11382 0x3c1658c551b92) (w 0x80c069816110aa 0x16ec49e82ed0056 0x8540ea8167046e 0x22e4434802f012e)) (q (w 0xdb43eb40d3812e 0x154464e884482cf 0x1b5436f85790f3e 0x34406c8119027e) (w 0x2abc2d541d58056 0x1214245861108ca 0xac0ea8160842b 0x15443468d1483ab)))) (q (q (q (w 0x1b7c2bc879f11ae 0xac068813f0daa 0x20143738174846f 0x179461c86710a9a) (w 0x14242d888d70f82 0x118c62a8dc90406 0x754419823710aa 0x36415781191402)) (q (w 0x34415d8433042a 0x342c3168da705da 0x206409d41758b76 0xac068885902c2) (w 0x1e7402b80d905da 0x16ec0ba8d3f07a6 0x59c685800f1172 0xaec17685bb0c5a))) (q (q (w 0x342c0b3862f01a2 0x18b4017809701a6 0xbb406882bb0b76 0x372c453402f90d2) (w 0x2eba04bc8571112 0x2442d188d71e52 0xddc2128427012e 0x122c73983a9069e)) (q (w 0x183422a861108c6 0x3c611811b0066 0xbb401580d106fe 0x99c0fa40919a16) (w 0x34e2f786850b66 0x5842898d7b0921 0x235c45c885902cf 0xdcc31283e501a6)))))) (q (q (q (q (q (w 0x33942458e7317fe 0x183422a861108ca 0xaec611811b0066 0x244176802b01a2) (w 0x24ca048cd0b001e 0x59c42a87c113ce 0xaec22a84631172 0x235c2da82ed0056)) (q (w 0x2dc09b40d381a2 0x16cc0e780470096 0x192c1178c430bf6 0x185c1ef83e1175a) (w 0xab41bd83f50802 0x235c0698cc90906 0x24400482ed01a2 0x54a069c62b0b6a))) (q (q (w 0x120c08c837b1782 0x16d404880091992 0x315c69a40d381a6 0xdec2008187056e) (w 0x2468581190916 0x54c0728bae82cf 0x118c45c816702eb 0xac069861508ca)) (q (w 0x34e2da809105da 0x59e1bd867b1af1 0x1dec6e48d530b66 0xaa0c3c00908c6) (w 0x16d40bac2ed02ea 0x80e38c8cc883ab 0x4640eac1d51171 0x34c31281870406)))) (q (q (q (w 0x34e2da80910012 0x275a11bc16110b1 0xbb401581d5091a 0x34c3088cc90232) (w 0x34e2da80910012 0x28946b28f3700dd 0x214442e880b0626 0x1b6c57882cc80df)) (q (w 0x2dc037880f0286 0xadc0e582410466 0x2d5c1f381cf0096 0x18441bd84010b5e) (w 0x332424582150c2a 0x2ebc07281750232 0xac09c80d11172 0x34c048800905da))) (q (q (w 0x354c0b385b08097 0x12c231877b1b92 0x34c31380910012 0x162c32b86968097) (w 0xab41578ec51ae2 0x15bc3168627090a 0x1854240858682cf 0x122c1578b9683ab)) (q (w 0x1a5c0ea8662842b 0x185410a837102d2 0x15bc51381670c1a 0x34c31686270096) (w 0x2d7454b82148097 0x50c407806e81a7 0x72c1208233016e 0xf9c024804d056e))))) (q (q (q (q (w 0x12041f2840107ea 0x1b7c07280090c2a 0x25c5d784930f12 0xe9423280d3069e) (w 0x12c1bf8091074e 0xac06882ed08aa 0x229c57b8a9080df 0x4640ba88571112)) (q (w 0x34c037848b01b2 0xbb4015845508ca 0x12c1d383a506fe 0x2b64444406f8122) (w 0xbb4015817510ae 0x24402583a706fe 0x46406c8483069e 0x16b204bc06f090a))) (q (q (w 0x25c2b785b502ce 0x244025805300de 0x12141578c6e8097 0x2a5c4dc84650456) (w 0x15bc0b883a500a6 0x97c5ae82151a16 0x14f4637406f8b6a 0x2d7424282af055a)) (q (w 0x25e18f883c8123 0x4da069c733026d 0xc2c14180d3032e 0x158404886150902) (w 0xf8c0f88421039e 0x301c5138b291b86 0x97c6dc88d700de 0x2d7410a837116ae)))) (q (q (q (w 0x3442b785b502e2 0x1be02582ed1a16 0x15dc11581cb056d 0x243128c0700a6) (w 0xdec1ef83f50a82 0x122c52d86150c22 0x1bc08c8bfd1992 0x14e004804b05da)) (q (w 0xac09c85bd02a5 0xbc029804b05da 0x11340cd405390d2 0xcc30a82b68123) (w 0x14c0078c230236 0x2972029c8691a16 0x12c1ef8303179a 0x14c471440d380de))) (q (q (w 0x4de025806f115a 0x122c1f281190121 0x157c2b1863d159a 0x1a44037802b0272) (w 0x223a048c04b01a6 0x244284885915d6 0xbb401580d1026e 0x119470b83e48123)) (q (w 0x34c0488c230236 0x21a4017804b00a6 0x46c0198e7280a7 0x2fc409d40339846) (w 0x4f2069c80f0123 0x343446a82030232 0x12c03780530066 0x2352019c02f10d2))))))) (q (q (q (q (q (q (w 0x66a025c4f1029a 0x14e2b284310152 0x242037cbaf114d 0x1140ce802915c6) (w 0x3c284841f085a 0x367c06c811b141e 0x13ec03783e51926 0x199c34b80e509d2)) (q (w 0xbb4015804b0272 0x18ac5ae8ccb01a2 0x384c0a940918c5a 0x394231806e826f) (w 0x4dc46b86970122 0xcc02582ed0056 0x21a43158b5d005e 0x1c32048c02f111e))) (q (q (w 0x21147a68b3b1aca 0x1d6439d879f11aa 0x289436d86dd0dbe 0x22e403681610286) (w 0x2164015888f01a2 0x3640698858826f 0x240228cc90052 0x107c216819d025e)) (q (w 0x36b43bd88d70a12 0xf9423183a11b3e 0x39427484fb00de 0x12c09c8ccb026e) (w 0x34415d82ed0056 0x11f41558d708053 0x196432d8d430b16 0x36dc0a985b50ade)))) (q (q (q (w 0xbc01980910052 0x269454b402990d2 0x16d46db8a2b0d2e 0x2d0c45c40918ade) (w 0x34423e8dad00de 0x24426083e50056 0x13ac27e869705da 0x22e2069c04b09fe)) (q (w 0x121c03784551a4e 0xbb401580d3162a 0x46427584fd0122 0x34e260804b09fe) (w 0x34c25c8dd900dd 0x13ac27e809107ca 0x344176804b09fe 0x34e02588b90056))) (q (q (w 0x344037824f1171 0x288c66440e58056 0x235c07284631b3e 0x24466583e501a6) (w 0x13fc08c84eb09fa 0xcc260804b0052 0xac09c80d10576 0xa6017886905da)) (q (w 0x2842019c48d046d 0x275c434404b81d2 0xbb42da8091891a 0x50a069c02b10d2) (w 0x230c072ca851426 0x7446a8457099e 0x22e4447889f00da 0xac069806f10b2))))) (q (q (q (q (w 0xa4017886905da 0x3e9c072406f8b6a 0x240c1c083871512 0x30ac1aa80ed01be) (w 0x7446a84571186 0x227c015806d0b6a 0x34e017888f0052 0x28c2af8433197d)) (q (w 0x230c1aa804b108a 0x34425c8531113e 0x1a44015806d0b6a 0x1acc0d08c8681cb) (w 0x65c46f8b8f01b2 0x183459983e516ee 0x1a4c7458d9b09f2 0x65c2b341378056))) (q (q (w 0xcc433c88128277 0x5860cb8a0a829b 0x1d7439686df03dd 0x1b459a837f0776) (w 0x142404688ec82cf 0x11344bc856101b2 0x2360cb844707ca 0x1df439686df05c5)) (q (w 0xc74599845508ea 0x59c04684c10146 0x211409b88d5029a 0xcc403683550096) (w 0x230c01580d111ae 0x12e44f888f115a 0x16d444788ad01ca 0x21a4014802f01a6)))) (q (q (q (w 0x21a4176885900de 0x1b541a48d5a80df 0x22b426784571866 0x34401588b9113e) (w 0x235443482ed10b2 0x2584017888f0052 0xa444f408d8052 0x1ddc3048c2a81a7)) (q (w 0xdfc1c38d291186 0x139c754851d0592 0xbc42c80d10576 0x36e446b863305da) (w 0x23412f88d510d2 0x115c015802900de 0xbc44788ad01a6 0x13e02784a0811b))) (q (q (w 0x34e24c8ad71d89 0x3960e38375172d 0x4de4d28e0b0676 0x13c09b83a701a5) (w 0xac09c8a750cf6 0x189c06882bb05da 0x101419e404f8ade 0xa642358d7113e6)) (q (w 0x33cc072800f1e06 0x34415d89a70c4e 0x34e2b78dc705da 0x1014325822f0679) (w 0x76414c83e11ae2 0xaec694856f001e 0x28bc2f1413781a2 0x71c072858b07c2)))))) (q (q (q (q (q (w 0x371c0698499026e 0x13c34b8d29134e 0xbb406882bb0ade 0x12c42c404f8c4e) (w 0x189c34b848d05da 0x13c0198b11009e 0xbb40158029005e 0x234434806f0c4e)) (q (w 0xbb4048802a8067 0x21a43138693011a 0x37da025c06f0066 0x9dc692404f886a) (w 0x1cec19c8671069a 0xcc436a86dd125e 0xce4011408d9866 0x1cf4497834d1656))) (q (q (w 0xd443cf87950e3e 0x179444f808d1302 0x223c326802b1a82 0xcc401780290096) (w 0xcc4aa88d701a2 0x189c34988b900de 0xbb442c806f0066 0x2e3c502402390d2)) (q (w 0xbe39689068053 0x358a019cec91025 0x152a025c50b098e 0x1a3411f406f8f16) (w 0xc9c0fa408d8c82 0x109c2f98b290422 0x8c15180d10576 0x11943218d708123)))) (q (q (q (w 0x34c57382f681a7 0x119c14f40d38542 0x4de4ad823481cb 0x35e42d885bb06f5) (w 0x19c46e483a70bca 0x354c5e68509001e 0x53646b84631b46 0x27ec3968805115a)) (q (w 0xa1c34688d70662 0x8c151826101a2 0x150c2b9802b0272 0x18aa0b3c4ff1236) (w 0x34415d862714d6 0x8c151802b0272 0x22b20b3c16702d3 0x4e415182611aa6))) (q (q (w 0x61a0bac0230056 0xdec63688ad074e 0xa8c130800f02ea 0x150c011802b0272) (w 0x15cc0b484ff1236 0x9845068bcc82eb 0xac09c80230546 0x7320bac4ff02ea)) (q (w 0xf4c2d88cd904ca 0xbcc007807b073e 0x5d42dd8b4d1afe 0x34415d8167039e) (w 0x8c151802b0272 0x5a434684ff1236 0x35ba0b3c89f0ae6 0x5d628d833f1872))))) (q (q (q (q (w 0x59e01181671561 0x59c44c869302d1 0x5342208804830f 0xc5c41f891b09fe) (w 0x1a341bc88d70662 0x59c0c381690d26 0xac09c80d10ae6 0x2a5a0a6c0230546)) (q (w 0x33e6a9800f019e 0xbcc57f8d81037e 0x15bc2da8b5d1176 0x1a4c1bc88b508c6) (w 0x4e406882bb02d2 0x59e01182a30056 0x25140488acf07c9 0x16d42b78a0106d6))) (q (q (w 0x34a048c70916ba 0x17ec1d4822f001a 0x3a069c56f180e 0x15dc11881ed01ca) (w 0x34415d80d30be6 0x16d42b780230546 0x24604881bf0e12 0x22ec6c08aff019d)) (q (w 0xbcc0df809108c6 0x15bc2da8b5d1a82 0x59c0b4868d1186 0xac09c80d10576) (w 0x53444f80230546 0x1a3456888d68123 0x24401180d102d2 0x8a015c8d50056)))) (q (q (q (w 0x1e1a011c02b0632 0x2574051402b8276 0x141a048c6911916 0x1a1c34183df0842) (w 0x1c8443440cf9b2a 0x34646a888f0632 0x1a4c44785c70c4d 0x13cc5bf40d181a2)) (q (w 0x39612f8e8881a7 0xdac6488e4b07a9 0xf947258e0c8277 0x15d40048946829b) (w 0x170401188f513e2 0x12120b3cdeb06d6 0x32632184e90192 0x36520b4c4631229))) (q (q (w 0x354a0c3c0230a5a 0x6fe57f819d952e 0x14dc47f84271439 0x75608689e2839b) (w 0x24044e5840d0c3d 0x21a20ecc61f0fb6 0x183424341ed8ff2 0x76c0ee8e1883df)) (q (w 0x7c61ca8e0083b7 0x7620fac51b1881 0xdac1ac41d98a2a 0x8465fe88688407) (w 0x21a210ac32f04f1 0xf645bc41198232 0x131422e42378336 0x9062888e3e847f))))))))) (q (q (q (q (q (q (q (q (w 0x21a2085c10b10d1 0x14d465e424f8d4a 0xa64434426187c6 0x9a61748d1284cb) (w 0x21a2137c95b1531 0x31c5c542799392 0x7044344299819a 0x6d60da88688383)) (q (w 0x21a214fc2b110d1 0x239c43442a1856a 0x44e08988688557 0x21a2156c2b710d1) (w 0xa8c08e42af8572 0x3fe07f8868823b 0x21a2083c10710d1 0x46c434410f821e))) (q (q (w 0xac617588688237 0x21a20ddc1bb10d1 0xb8443442b585be 0xa5614a8868856f) (w 0x21a214bc29710d1 0x70c43441bd837a 0x71e0e388688387 0xbd215cc2a305f1)) (q (w 0xa8c0e442c98546 0xb2e55488688393 0x21a2166cadf10d1 0x2dd443442df96ce) (w 0xb8e5aa886885c3 0x21a2175cb8310d1 0x306c43442ed96e2 0xbce5e9886885df)))) (q (q (q (w 0x21a217acccb10d1 0x277443442f7927a 0x5ce0b9886885f3 0x21a2181c74310d1) (w 0x35d4434430b9bca 0x35e06b8868864f 0x21a219cce7110d1 0x391c434433b9c36)) (q (w 0xd063b48868867b 0x21a21a4ca3110d1 0x3ad443443599c0e 0xdd63bf886886e3) (w 0x21a21bcc56d10d1 0x3e444344387970a 0xe7e7d18868872f 0xa4a148c29110d1))) (q (q (w 0x6c43442938546 0xe965af88688037 0x21a21d4c98710d1 0x3e3c43443b38ee6) (w 0xf665c38868876f 0x21a21f0c72310d1 0xa8c47943f59786 0x10161518ae88803)) (q (w 0x21a2206c48f10d1 0x281c434442b9d82 0x10c66638868885b 0x21a221fc98910d1) (w 0x160c434444193ea 0x5c60b88868889b 0x10221fdc2a307f5 0x293c43444098546))))) (q (q (q (q (w 0x11b61518d4888bb 0x21a2240c6c110d1 0x250c43440318062 0x12667d28868891f) (w 0x21a225cca6110d1 0x26d443444bf9be6 0x13a6722886889cf 0x21a2276cab310d1)) (q (w 0x396443442438486 0x142e52588688a0f 0x80a288cc1910d1 0x21b443442038546) (w 0x2284011889c8547 0x2d4c10b81f88a3b 0x1a22296c15b05b2 0x24da29cc68b14f2))) (q (q (w 0x2584058885f059e 0x258229dcd0d0046 0x74455453d94ae 0x14f446a451d8a3a) (w 0x109c27c82368a7b 0x252c1ef8443138e 0x14ec29e885f1772 0x1a4448788d514ae)) (q (w 0x144a942378046 0x14f65dc85ef0a77 0xf341be858112d9 0x2de40048ed1029a) (w 0x110c1ef886b0a62 0x2ee4347885f084e 0xdbc13f85ca8a83 0x1fc04a83cd016e)))) (q (q (q (w 0x26541a189ad0336 0x24dc6e885411672 0x395c22189c7084e 0x2c45dc853d10be) (w 0x1a3c3f4868f0782 0x234a04ac23711b2 0x25ec04a864d1822 0x192414b8616816f)) (q (w 0x2a42fa8054846f 0x5ac19e800f00a6 0x11f41e183c9046e 0x2ad4279819b06da) (w 0x14e29984430aca 0x109c71986ef0799 0x14c2438431122e 0x8c0998a2d0336))) (q (q (w 0x189c31583af01a2 0x13cc221856502d2 0x61c1f28533156a 0x8c2b8869112f6) (w 0xfd4190884480a7 0x14cc55a84f300a6 0x234c348818707ca 0x14e04a897b016e)) (q (w 0x281202ac13d0129 0x204c0eb8067065e 0x8c5c788cb10fa 0x65c18c844d10b2) (w 0xebc06880550122 0x363a02ac0951056 0x12417c81710c22 0x25621883cb07aa)))))) (q (q (q (q (q (w 0x1f840638dbb001d 0x1c7429884631e6a 0x2de1898a928153 0x3461cd8def0c8d) (w 0x16fc4f28b6d0d15 0x18342508d830bde 0x4ce1cd849b0c22 0xaaa0b5c463183d)) (q (w 0x4444ef4171856e 0x36e06d898e8223 0x389a0cdcd7f1245 0x2aa11bc46312d6) (w 0x3952055c22b048a 0x3ccc007427f88c6 0x8de11b8463195e 0x127a19ecc1d1a89))) (q (q (w 0x30f40978cf3157a 0x4be13f823708c6 0x8de49b8cf307c9 0x31e097827f018e) (w 0x404007812712dd 0x1214063827f1e22 0x18cc78f40c788c6 0x138c0b483e48203)) (q (w 0x2af2063c0c709de 0x3032097c4e509ea 0x1cb44de82bf0c0a 0x23520b4c7e70fb6) (w 0x33cc54b427f803a 0xd0e2318f311b3e 0x39ea1e1c0310565 0x52c15043c98bee)))) (q (q (q (w 0x31421e5cb590942 0x75c0b444438a62 0xc942ad8fb282d3 0x5a63ed8169137a) (w 0x11f603c812702a9 0xc6418b80f51161 0x121e02c8bec81eb 0x152c21c850f0e19)) (q (w 0x373c7b345338aa2 0x1516198866d0c02 0x399a2a6c1d71661 0x42c5ce45538342) (w 0x156e0fa861e8aaf 0x5722b0c2651739 0x4346c745638216 0x2e3416481588acb))) (q (q (w 0x163c12580348acf 0x3c342b341c5838a 0x159e0eb89048497 0xc643d084f31179) (w 0x240407a801f1466 0x3d646b861d0fb6 0x211a2b6c31911b1 0x3d42b684ff062e)) (q (w 0x92c6f1837f08aa 0x27ac0078611038a 0x17042138399084a 0x5e41b583cd07aa) (w 0x18342318deb11ea 0x7160e382ac81eb 0xe644f5800f01ea 0x37ac47a83cd0c2a))))) (q (q (q (q (w 0x13ec0a940f586d6 0x11941f2830b09fa 0x2dec259424b81ea 0x100c0aa858f0392) (w 0x1b2423f84fd09de 0x118c1d6804d00a2 0xdac1e683d50b6e 0xf9412583fb11ea)) (q (w 0x18446f5846501ea 0x17643d0404d82f2 0x92c02684090ed6 0xdac0bc80f507ca) (w 0x1412026c4650c22 0x1704469405187ee 0x392c028820301eb 0x178a0bcc465009a))) (q (q (w 0x1944af81b907f2 0x196026861106d6 0x5e4086816711a5 0x22e2032c06508c6) (w 0x5e621984c10f36 0x194232804d1c96 0x80e2638a7280cb 0xdac032876b0f41)) (q (w 0xf441fc89ee80cb 0x18441b585c512be 0x1346f588f508ca 0xf444a289ee8497) (w 0x9b446943ad8c22 0x1941d685c108c6 0x119402688f506d6 0x5e446940659bd6)))) (q (q (q (w 0x194185811302ce 0x118c0268e4b0496 0x9b469c404d88ca 0x22c2032c3f708a6) (w 0x1e820b3c83d0642 0x1941e6839915fe 0x392c60b83e480cb 0x355c1b58c9109de)) (q (w 0x31e46f5800f00f2 0x111460b4179809a 0x59c70188b88497 0x1f944b1824b15fe) (w 0x1e426080650c3a 0x2bfc258805080cb 0xe740f884a1079a 0xb7c0328079024e))) (q (q (w 0x31e46f5800f02f2 0xdac02685651aae 0x211c19088d880cb 0x59a125c90f02cf) (w 0x1a6c125416790b6 0x107457f8167167e 0xdac2b2817905be 0x59e0268d5700ca)) (q (w 0x1e40b380f507a1 0x31e46f5800f00ca 0xf520b3c36b009a 0x1e4032816701ea) (w 0x31e41b58deb001e 0x13c4736404d809a 0xd04083800e80cb 0x1b3c2a340f59cf2))))))) (q (q (q (q (q (q (w 0x190433e866082cf 0x80414482a882f3 0x1434262854a8497 0xaa628d8c8e8513) (w 0x157a16fc1cd037d 0x10437a430b9c96 0x2cd435f83aa8083 0x157c22489ee8733)) (q (w 0xf721d6c60d0936 0x3d9a1eac5210a52 0xe62128cc3f04a2 0x17521ccc02307c6) (w 0x8d21fbc50f0a32 0x170451e40e381c6 0x100e2e0825e87f7 0x2ed2204c5c11b71))) (q (q (w 0x36415644458bda 0x17f468c86628893 0xe4c67c44538c62 0x1d2c0d78001002a) (w 0x11641ee87070de2 0xc2a000c6031cce 0x244348817b030e 0x3a4581401580aa)) (q (w 0x24613f84dd08ae 0x14c43478c530615 0x8d420583e482f7 0x6be26084f509ca) (w 0x18342978b330759 0x19845d688648617 0xeda1c9c4f10f26 0x108434143ad8226)))) (q (q (q (w 0x2fec3304465883e 0xcfc486447f8cbe 0x2e043548d4a8967 0x6e00d8858898f) (w 0x14ca26ec31f102d 0x33d463244e599ea 0x1ac37644ef8cfe 0x4c01e8ebc89eb)) (q (w 0x22ca009c3bf0772 0x23c21dfc8a5003a 0x131a27ec95b0fe6 0x1cf436f87050df6) (w 0x5cc098824e898f 0x14ce61b866e8263 0xf322a3cebb0b3d 0x2e721fcc3ff07f2))) (q (q (w 0x6f442c455f8c26 0x159630a8b9c837b 0x15b607f82650541 0x15822baccdb1819) (w 0x4a41ba456181fe 0x15de4c6849e86eb 0x127a2bcccfd0d15 0x49c0ac80490aca)) (q (w 0x45608a88588acb 0x9669b802502b9 0x34b203bc07710b1 0x21c22c0c0230246) (w 0x1aea2c1c879009a 0x87c42c4587821a 0x167e6fa800e843f 0x118c0fb80c91579))))) (q (q (q (q (w 0x2cac79c40c9873a 0x169620c86368b47 0x295449345a99b6a 0x16b622e81888b57) (w 0x16be43a801f10e5 0xa2639f82891969 0x122606c8aff0911 0x14720c3c691030d)) (q (w 0x14dc099451d9436 0x16c6370827e8267 0x12fa2d9c70304fd 0x8c62544bf856e) (w 0xf6618c83d88b6b 0x32a0b1c5e902c5 0x65c01540cb819a 0x33612b82508057))) (q (q (w 0x1f2128c0230a71 0x186402a407d8326 0x14e60638cee80ab 0x21622ddc56b1691) (w 0xa0442c42f185e2 0x6de0db88588503 0x21620dac1b510b1 0x171c42c45bd8b86)) (q (w 0x16e62dc88588b87 0x21622e2c5c510b1 0xb9c42c45bf8b7e 0x21e043885885cf) (w 0x2162045c08b10b1 0x1ec42c40818102 0x6ee0dd885880f7 0x2162172c2e510b1)))) (q (q (q (w 0x85c42c42b5856a 0x7960f28858842f 0x21620f5c1eb10b1 0x21442c41b98372) (w 0x86610c8858810b 0x2162109c21310b1 0xac442c41e983d2 0x171e54388588563)) (q (w 0x216210dc21b10b1 0x7f40fc42218442 0x72e0fe81ca83f3 0xa0a0e4c1fd0391) (w 0x7f42e6428383fa 0x23e0fe808e8b97 0x28b215cc1fd0571 0x7f416445cd83fa))) (q (q (w 0xb266ce87de83fb 0x152a2ecc4c517c1 0x9240e443f787ee 0x18b22c4c5890b1a) (w 0x28f42c4858d85e2 0x2046c3800e8bc7 0xec79045f385ca 0x17ee1728f188beb)) (q (w 0x1aa2304c1e9001d 0x3682305cbe317be 0x180c4b446258a36 0x6a443384770c0e) (w 0x18f60f48d228c5f 0x20403b82171399 0xfc052421785ca 0x2f402180b8807f)))))) (q (q (q (q (q (w 0x3c6c5d9815a8087 0x100400f851c8173 0x1dc00740bd891a 0x367c29340b98172) (w 0x27f228ec4631a8a 0x4a40ad81571c3a 0x260a321c7d10a4f 0x15bc2fb8421153a)) (q (w 0x10861cd8e7b0b6e 0x3a2dbc03d0281 0x2af22fbc3410862 0x35142b8829d147e) (w 0x2ce46ed849d001e 0x118c657836d06ca 0x33dc275816486db 0x7e20b2c16b11fa))) (q (q (w 0xa746c382d7068a 0x22c03c800f1bea 0x20e09481590106 0x3d0416d867d0c55) (w 0x4a468d82e9093e 0xbc2275cd9f0046 0x8c31586270b96 0x19f476781f88c8b)) (q (w 0xb6416b85bd068a 0x4a417489b71626 0x16f42c643458046 0x3bc73c88988b1b) (w 0x6340fc464781b2 0x1476094851c8c97 0x18542338269001d 0xb7e23182de84d3)))) (q (q (q (w 0x67a233c1bb09d1 0x19460ac8157010e 0x43c0a386150aed 0x15de2b082af053e) (w 0x351232bcd2b1a89 0x18b232cc39d008a 0x2c5232dc5c30b8e 0xdb42fb466d86ee)) (q (w 0x17de4c6863c86db 0xbaa31ec37705c1 0x10947a042eb821e 0x43c0dd82ae8ceb) (w 0x13a413485848cf7 0x3a274c4ed0226 0x18b22c2c6af1aba 0x3d41b6467f8b86))) (q (q (w 0x19fa1b6c463195e 0x18442c4468585ce 0x246c08b800e8b13 0x118c32b4689820a) (w 0x1140248d448caf 0x1a8e0f585f2808b 0xbd413281bd0541 0x99c0fc42f58562)) (q (w 0xa740958d8705ae 0x99e1bc84e883f3 0x7ee35a81fb043d 0xb6c16c82630441) (w 0xb6c0f2823084c7 0x7963f789ad0536 0x124214dc1bd0691 0x3a16cc493082a))))) (q (q (q (q (w 0x1dc04082190ada 0x3c4d681728433 0x87a0b9c1bb036a 0x17a45d0421f84c6) (w 0x3a940314335866a 0xdac2c484828693 0x68410d44158b82 0x2cdc33a8ef88923)) (q (w 0x1dc04085f3001e 0x8d414884488b13 0x130418b821d037a 0x2b2423f44499296) (w 0x23d46c4800e8be7 0xeda33ac46b12ae 0x19d42f946a5897e 0x7343b086411cca))) (q (q (w 0x14c45dc8005085e 0x4be058817b025e 0x3812217c8f71241 0x197233ac5311696) (w 0x19765ca893f178e 0xbe42428da919fd 0x209c2e789208d5b 0xa7408e8ac08d67)) (q (w 0xcc711879a8d77 0x128c1bf87e28d7f 0x12bc2fd867d039e 0xb9430986110ad2) (w 0x6e42c544af8252 0x11ac75645698bb6 0x204007429d853a 0x1ad22fdc0770b17)))) (q (q (q (w 0x2ca122c2450492 0x88412384231486 0x2ce04382810d6a 0x932123c5db0d7d) (w 0x176c32082470502 0x7940dc86190d36 0x22e46f682e50252 0x17242ed81b90b1e)) (q (w 0x4a40f286190d36 0x1822124c4af05ca 0x1afa126c263036e 0xa7412686b50502) (w 0x4a40f282450c82 0x186434d84af05ca 0x232c2c482491172 0x85c0ad424590fa))) (q (q (w 0x4244e1421785ca 0x4842fd800f02ba 0xb9410b8121824a 0x34f473a883a842f) (w 0x17ec01980fd0f36 0x7940ad81570166 0x188c3f2896305ca 0x2ce10b82e50242)) (q (w 0x4860198d3d1159 0x258c09081931385 0x2cc73686230fca 0x914059ce6d0b5e) (w 0xb2a090c6190d36 0x3fc31f4217836a 0xac417180b8848b 0x43c30440b9852a)))))))) (q (q (q (q (q (q (q (w 0xac4122863f073e 0x9360dd82a08493 0x9240928147001e 0x21f414a82450172) (w 0x223a05cc1210562 0x1b7c41581218f86 0x188c3f289630fce 0x2e4092c8b9113e)) (q (w 0x7a409684988173 0xad410b4263856a 0x11940438d3a842f 0xcac67183e51026) (w 0x2fe467a8845130a 0x8cc116822b0c82 0x91c40840879302 0x26140c9892119c6))) (q (q (w 0x21c42288cb189e 0x19344c08bf919ea 0x23dc1198e490c82 0x1f7418b87e512c6) (w 0x1cf41a68271061e 0x104c19286230fce 0x79444f888f0456 0x2e443e82e50252)) (q (w 0x21e74480b31172 0x2ce10b801b08fd 0x21f405cc1290491 0xc4564087810e) (w 0x49404383068457 0x2ce32080b2810f 0x2fe467a8f3907b9 0x1f9c396828719e2)))) (q (q (q (w 0x18743f289631302 0x21c44f888f1196 0x6f42e441259172 0x3d94110c21b0442) (w 0x19ec2b0800f00ee 0x186460a832f04e2 0x1f9c396873d0562 0x12e434142478c46)) (q (w 0x21c09282468493 0x1b7c3e1882a824b 0x188c3f289630fce 0xcbc1644247824a) (w 0x494123881f0503 0x2092123c89f010e 0x21c09282470502 0x49625384a8810f))) (q (q (w 0xc5c46a8dd11089 0x19042f980b0848f 0x21a164c68f053b 0x2122123c319048e) (w 0x51c1e542e3862e 0x110c2138ce9037a 0x1a3c42f8bb90592 0xb2629888d50172)) (q (w 0x197c40e84490d65 0x2ee4059840b0bca 0x3dcc347864110be 0x14c42a18667105e) (w 0x6f414882ac860f 0x248406c80e91f52 0x197c10e85cf035e 0x19045dc89530bca))))) (q (q (q (q (w 0x21f429885430d1e 0xc1c07088d50166 0x26f43ee88f712b6 0x232c16486230fb6) (w 0x91c0438003115a 0x3bfc2c5815c8167 0x386158810b032a 0x91c0d7cdff027a)) (q (w 0x21e04385310166 0x230c157856b0aa5 0x98c15a801b08ba 0x23dc465887d108a) (w 0x85418f86230fba 0x2cc12380871056 0x227c4478003115a 0x2ce2f2868a810f))) (q (q (w 0x3a123c60d0935 0x20c07e81090bee 0x21c18b884505ca 0x20aa148cfb110fa) (w 0x188c3f386df0c9e 0x4ba148c2910593 0xa4c7a2412f8d1e 0x5ec27c89150982)) (q (w 0xa4444f417b90be 0x1d3c3e784448523 0x321463982071e72 0xa4411542938ad6) (w 0xaf61b782bc8523 0x59a148c291113d 0x1b7c69e8e0307d6 0x258c3ed89010fce)))) (q (q (q (w 0x15da0b3c61d0fca 0x3a183c2b1037a 0x42c1d4867b0aca 0x7b459c432b8562) (w 0xa5415a82170fde 0xa441cfc87d06df 0x81428785d48797 0x133c3cd854b081e)) (q (w 0xac4183824287d7 0x104e140882a860f 0x1e6a183c8c3060e 0x13440568bf91cbe) (w 0xcac422819f18e6 0x1f741d782b10486 0x1f944b187db137a 0x104c465856b0c36))) (q (q (w 0xa4404388b9060e 0x2b600188ad0796 0x21c097836f0a81 0x4be3528e64810f) (w 0xaba183c31f1081 0xa44043432b88ba 0x14c40d7882a810f 0x6be148808711aa)) (q (w 0x3be400781bb0655 0x21f2195c263056a 0xc7c422832b042a 0x21c0d7853111aa) (w 0x158a043c0ad0522 0x21c45640ad832a 0x2b2043c89f0006 0x21f20d7c08b0562)))))) (q (q (q (q (q (w 0x1a8c10f42919f62 0x6640f5812905ca 0x66641585b90ade 0x313c13884910afd) (w 0x2fa467a89810fbe 0x223c461831906aa 0x7942fd83250466 0x4a41728d8705b6)) (q (w 0x258c3ee88f712b6 0x66441586230fca 0xa4445c808703d6 0x8ce0778b628333) (w 0x15a44d68e9514a1 0x16e459380af0ade 0x8cc0cc40af83d6 0x14f474441998456))) (q (q (w 0x6660cc80870657 0x22b21e5c76d10f9 0xf920ccc0030332 0x22c67b81331336) (w 0xb24211c39b0b7e 0x66611580870332 0x6d41098b2d001d 0xe9433d855f052e)) (q (w 0xac408585570752 0x6f420882ae8427 0x8c42f88f14888b 0x157c14b81b5001e) (w 0x155c1d483a50cf6 0xe7a224c2b10216 0x16e4222439f8332 0x338400044458ade)))) (q (q (q (w 0xd5426884d508ea 0x164c461888f108a 0x258c3ad895b091a 0x186c3ee88f70fca) (w 0x61588423088a 0x22e404381990426 0x66422480008427 0x610988b9010e)) (q (w 0x8ac0008413073d 0x429e88d48003 0x37fc0704087810e 0xe7c209813d0a62) (w 0x22b40008199010e 0x1f7a000c89f0006 0xccc103408787b6 0x260467a870d010e))) (q (q (w 0x1f944b1888f17f2 0x445c80878c46 0x26c77a803481c3 0x27fc28085f906d2) (w 0x2af41ca898d11ea 0x190477c84a1031a 0x230a01ac1291c16 0xf944e282931b2e)) (q (w 0x4a470580350a6e 0x1cf41d786410cce 0x258c3ed89bd0fce 0xd646586210fca) (w 0xc543858fad0659 0xd4415830f19ae 0x1f9c36f8317108a 0x74000887d0c42))))) (q (q (q (q (w 0x7445688b901c2 0x2684562401d9d12 0x187c3f3872d006b 0x1d8a00ec01d0002) (w 0x30ba04dc50f01c6 0x252c6b98e65018a 0x217c2f284271ba2 0x3a24298868f0f7e)) (q (w 0x14fa062c9bd1946 0x3cc41588d502f6 0x18843ee895b0632 0x1f6c396895b018a) (w 0x431087e70fba 0xc45688cb003a 0x1a3c221885e803b 0x3860c98672818b))) (q (q (w 0xfe442289c50cc5 0x23d428483e514de 0x2c2c25e813308aa 0x19041cd8df5029e) (w 0x7400080870252 0xb2414888d51172 0x347c40640878632 0x21a071c1fd106e)) (q (w 0x76115801d0656 0xadc094899705ad 0xc940594087852a 0x1f9c39682c5155a) (w 0x3a059c1d70c46 0x20c77c818d021e 0x33342cf4083856e 0xd1c341414f88fa)))) (q (q (q (w 0x5ee30782970b6a 0x17bc32483050d15 0x16b40c080a319da 0x37fc04980090a62) (w 0x183420b4199821e 0x14c457e80b306fe 0xc7c78e88428427 0xc747d64293865e)) (q (w 0xb261768410852f 0x1c342ab8a391089 0xadc14a8cf51302 0x2bec42242d797f2) (w 0x20c5a785090326 0x2e3c13982d7111e 0x21f445c82b7010e 0x258c3f3873d003a))) (q (q (w 0x20e00086210fca 0x1f9c36f81211171 0x21e31087e512c6 0x19c68b823b17d9) (w 0x4864158813171e 0x2fdc59c845d0389 0xc9410481cf05ba 0xa5468b834d0476)) (q (w 0xb720e2c48d0566 0x26b4786823104d6 0x70c2ed8ada8477 0x235407b81208387) (w 0x22e42848bb70dc2 0x71c03f82bc81ef 0x8ec0968b3908ba 0x9dc0e1870b05f6))))))) (q (w 0x4840e2827104e6 0x20ac159829519ae 0x190400088b9091a 0x21c07b8705003a) (w 0x22e4246882b0566 0x1cf436f87e512c6 0x400e86210fce 0xff)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140201960611880),(1,8120885333),(2,139103322218702),(3,25389360799403214108672004),(5,100065759912069),(9,6652828442469438759262264615936018),(10,631424683969849693662709219448),(11,7221340040619258124874819477733385),(12,1333091880732368901),(13,125906362728488),(14,1148534461332889653),(15,139102516093015),(16,8117288054694513655941),(17,2040039),(18,6789145001034830217362),(20,648552433953587208),(21,9445881507354093265041),(23,15975159621248891559940),(24,127008962437172),(25,109960827248721),(26,1396242332013469737),(28,51680737566727),(31,9961593105865477586959),(32,21460573363691889757585447),(33,7674638256168252833927),(34,118211795296391),(37,53332421566493),(38,125908377215129),(39,38387453493361538601918526),(40,9298167940976811319452),(41,77077322994643010936012920),(42,9408960997607634829460),(46,423386197419827220),(49,1787969185918369801),(50,9335047914476721348704),(55,4685968444013859799102),(56,207262841118745),(58,574471886228703599404045074567),(59,84121834545192),(61,110510113611816),(62,5792966772361092284561),(63,42374274369936042506324490480482459733),(64,84121834528808),(65,631417127814497158369207033910),(66,110510113595432),(69,110511187370024),(70,1148557009912324302),(71,7379346223155702169641),(72,47834460299289),(74,70126147105815334437290036),(75,117658214178902),(77,56494157449826894704814126735041142790),(79,139104932823166),(80,86441664432639502880841745),(81,123709890871453),(84,1148557008301646037),(85,586846450364727971847129333894),(86,8301863581822665949236),(87,77078356093391329354506280),(88,1148557008301646014),(89,77078245372335109305720873),(91,27448549422),(92,968374535466680360),(93,14362312789),(94,9334737114967692730421),(97,10000211993),(98,9408979014756534509728),(99,123709488275657),(100,9335052418626105188551),(101,1017933926738600083),(102,14094924830806597050415),(103,5192928284126414216180811918114972),(104,8523364150336397279385),(105,123709353599123),(106,4612140935321771155529),(107,968358592548855860),(109,423386195674996755),(112,8117490716677745311889),(113,41209759664067315555034271928505565200),(114,136904768757813),(120,1720444884026638383),(121,83568588398613),(122,8449577176790337634356),(124,123705863905333),(127,84122639949876),(128,945824578020953225473837973548),(129,43524908503277109692932117),(130,1139528917520195732),(131,117107988783156),(133,86321931657268),(135,84122639835188),(136,1031445275242340485),(137,117108257234996),(138,136904567095336),(140,117108525670452),(141,117107988668468),(142,5756068780064155664437),(143,4685936917164583174191),(146,1860040528415645746),(151,9408852905717811847220),(152,75263528333258758529654836),(153,1148544913002586313),(154,8523538487),(155,126033911278583508199702534),(157,8560320698225253752968),(158,1278077),(166,70125999554378543873982599),(167,4685768994625293319618095532376209),(169,2064540),(176,9445746396616157536401),(177,4686022490508392587311),(178,9408825884122061283485),(179,544992186270933017),(180,933484170282471396879815335977),(181,1148536116775346377),(184,855784544783220788),(185,77078208303230768560635944),(186,69825498578999),(188,1148557008167469247),(189,5192928284125713212882761238863924),(190,1261037034399662085),(191,140204713124060),(195,140204444491995),(198,999917328266616967),(199,572025877991931974),(204,42373828159400640329567444735154495540),(205,8117526769664288530566),(206,8449599697538193727694),(209,990878239953133701),(210,15385039471619370270793),(211,7261414630130764430353781572075593),(213,3726625135248686653445),(214,66526963753015),(215,8301940143016330559528),(216,762659319474213650280250245124),(218,95118829191208),(219,95118829854760),(220,125905692565544),(221,90718635196456),(222,125905154768936),(223,9335083945472898539726),(224,95118829854772),(227,125905155432500),(228,774709854475821097),(229,1026915284114505769),(230,9445881522746920943823),(234,959379434061930649),(236,4612231007314452742169),(237,255041339906525182220868722709),(239,7261830580099658199337906934710278),(240,1603338098971279396),(241,36573326808598356523671596),(242,9408668240540165390376),(243,8265145769249046364316),(244,100616522227752),(245,127005875298344),(246,101167016222772),(247,138003005079700),(248,7933032307332046069895),(249,64987510873690425371467801),(250,207266465652833),(251,1139528917520589001),(252,69521167556555819269013545),(253,574473698252265853157117050920),(254,1116994424627699753),(257,29319882571365127322697757),(258,14021056788617746849869),(259,27112415278),(261,10773389486384832880644),(264,1013428127953821748),(265,77077323003606226436546601),(266,68727597359129),(267,100616924201000),(268,8597011484801921089576),(269,6789194543930004275240),(270,13208364209364797939719),(271,70124486763717618589302824),(272,5030607094576765715340758775922728),(273,136904298659966),(275,85772108210197),(276,4575053767648745979932),(277,14362288213),(281,66526158168089),(282,102762089251001896586608646),(283,1013428127350202518),(284,4575283464424686755886),(287,563003285842878534),(288,1585320400987480137),(289,7933005276386017091636),(290,828762947018973236),(291,138003609215174),(292,633902377916765212727338762292),(293,6247237189592697886953732162265092),(294,6789203541231573303336),(295,1121500773102043188),(296,9408911461311812714686),(297,8449622212786611527828),(300,66527366266927),(302,812186592452325402544458235908),(303,139104932921569),(304,1148544363515273416),(305,968374534258720808),(306,12013690932),(307,75264081839173109174968372),(308,75263491534346203352432772),(310,139102583955577),(311,15385021453372368724041),(314,27203819665191654587318321),(316,136901479669812),(319,8322211925),(320,8120623129),(321,97318457409577),(324,63477776521384771730938018378058940460),(328,12214804533),(329,11438017239384513241129),(330,12282388532),(331,26576134207),(332,1148541614467227795),(333,8449437548705657290792),(334,77380661434349924204077238),(335,101167016476724),(336,828760198978109492),(337,1148554809277882420),(338,633901773896041289189075361833),(340,210015244525627),(341,855785096552300596),(342,97867541938228),(343,101166076821556),(344,101715093651496),(345,8412152194057900466201),(346,101717106917416),(347,101717107744820),(348,1116994422614433833),(355,1144050659022061655),(356,574473397053909693417846382644),(357,101167352021044),(358,136901479923764),(360,959382183176544389),(361,1842018978516606982),(364,188022327492687),(367,77380661434350473490129109),(368,968391031027605556),(369,138548935098421),(370,101717107744808),(371,136901614297128),(373,8449437545957214429236),(375,1139527817807241268),(376,136901614051368),(377,126037305551558362182221876),(378,64382679281240604087320616),(379,959382182840803380),(380,117107988676660),(382,20804231223),(384,463918595274367017),(385,990910129816969268),(387,125354795573348),(388,136901546721376),(389,77380513734292146445017295),(390,544987237797314615),(401,29139474259987),(403,887310291594952756),(404,26105864236),(410,1720444885033345071),(412,9335065929424986906676),(413,7859141735599247138868),(414,64987622054120955110260871),(416,968391031362986036),(417,9335083949321189236886),(418,77078208510423841694433433),(420,119998505633616958197014537),(428,990910129816936500),(430,31133566480215799031472148),(431,117106310848599),(433,140754199715892),(438,968391031363395636),(439,1148536114760810536),(440,990909030103826484),(442,968374536943902772),(444,1031424930250530868),(451,76473819184913245789143092),(453,17115798362060730315556576779221401625),(454,3800452665380647936007),(457,9445872501804441968840),(459,100615851286580),(460,1121520016971981000),(465,999917328669024391),(466,828752501926993972),(468,101165607051316),(470,117110270533684),(473,1139527816062410804),(475,100615582810164),(479,1144053407936053374),(480,1139547059529613432),(481,69822218027972258880102425),(484,9371986446866886279369),(485,100061262815257),(487,1720444885033271343),(490,224308895670348),(491,1477231810236194886),(492,828760198239723604),(494,224306412503116),(496,1148557009911996468),(501,940940827873364082893991452757),(502,114860939934234693262360653),(506,140754199961652),(507,106390084357097981033021516),(509,1121522214786768948),(512,1139537709519003701),(513,1139547610292166857),(514,5756068781163868618805),(516,1148554809546907849),(518,1139536064345776180),(521,10201538615),(522,616563358684819084082625814569),(525,9335061429123893952540),(528,9371986446866886238354),(532,62871780468309880617443461),(533,959367887646302260),(534,68916630976875146406559796),(535,15385071002865149583433),(536,117111142899764),(539,792310944914547797315796959249),(541,8302034753246343700625),(543,117110337593396),(544,76473745587109028571832372),(547,8302025743298712567953),(549,1139548160517644493),(550,1148554809278128180),(553,13135221312141459759172),(558,86321663098932),(560,31133566376633007601950745),(563,7859137218253643218984),(566,702645114753835061),(567,1135024762365378681),(576,8449568153646620778548),(579,4464328261162229768199),(580,9335011883480209981461),(583,1013430326977044532),(587,136901614051380),(588,828762947891413044),(598,311998672632262977016475885576),(601,571987392802791444),(603,9371954913972309246102),(605,122608030015634),(607,896316941429547060),(611,1072094461216180075045761261586),(613,207266465112117),(618,1585320400316342301),(619,64383048216109430539526196),(622,85772108537880),(623,9445746392766927315089),(626,1824151369641853001),(627,455599717853449874458806747165),(628,75263491484806607451226164),(629,631424683600860768444978765974),(630,136904768413748),(631,871547570167781334698093297708),(634,328796860410282001),(638,15385147566806989971524),(643,8301994212603360124980),(645,1032497607963850357529677168692),(648,990909030104014900),(654,569517405693293012563434856601),(659,64986552030352146531819652),(662,4726370945686250496046484801396886),(665,572024229194088474),(668,9335174022963675193557),(669,140204712927438),(670,1148557008704381143),(674,572017632728244262),(675,567654128889528428613198018008348772122668),(678,4686022494356817502249),(682,1139548159779528865),(685,8523817057),(686,7933059319580740075572),(688,101165338615860),(690,7932928698149116108852),(691,1697913689065578537),(694,828752501658509364),(698,11474338738489728098345),(700,631424986385772037510161481862),(704,1121514518138265747),(705,7859132714651801419830),(706,64987621946024667106132100),(707,1013427026496037017),(710,136904566841384),(714,1139548159443837125),(720,572013784102264911),(721,1842148177978236969),(722,4095636603756207259692),(723,210015244730455),(724,7748194942240917650448755074646060),(725,4686022485557973016629),(727,1139528365683712054),(728,1585320401457307733),(729,436900846740611092),(731,1261046930004410375),(732,128108608659496),(733,13209129821303329726471),(734,136904835899432),(735,128108608430120),(737,136904835670056),(738,128108474212392),(739,136901613223976),(741,1049465172316979241),(742,833265996822650921),(748,193522435891291),(750,14647975824962982453266),(753,75264192591709439993782404),(762,10330559516385350983687),(765,84122438541352),(773,122416283436329223074136068),(786,69825498677303),(791,32644723786275775565864980),(795,4095636594410358423596),(797,4685896367176019271718),(798,8449577176787116400692),(799,101167351889972),(801,64986552030352146531819670),(802,1153058409106964633),(803,567044245771607813137906212885),(805,569519521387268814209994252329),(807,153937332576281),(808,67706635002884023475404840),(811,8486470664937689759878),(812,968391031363018887),(813,136902686965800),(814,886403153092134323278959820844),(820,113944468610484082428837913),(822,1031442526463230085),(826,77077507516134644034158792),(827,2064413),(828,34087612129297),(829,828746453001601064),(831,136902688047144),(832,4686036011201268883526),(834,136902688038952),(835,9445881521098660233422),(836,1139528917520195718),(842,1139547610292166869),(846,69827377684565),(847,170432825581606),(848,216055242866692),(851,15384953880132746117139),(852,222652312633348),(853,224851335888900),(854,8301994215352474583092),(855,7342632904285098229892),(856,38387195238940657974698025),(859,213858904293420),(860,3547445),(861,527424420936141807935334416437),(862,153941829034025),(865,3318031),(866,3350799),(867,216057927548972),(872,3318037),(873,16643711061),(876,3449113),(878,3514649),(879,3547417),(880,1585335794821480533),(881,118210788794515),(882,1139547061006106844),(883,3547423),(885,3252517),(891,139104865656919),(892,1040449725718405270),(893,10920936384940078211079),(895,11437553339481138307113),(896,216195324652494865),(898,3547433),(901,217707194990636),(902,222657145061452),(903,222105241501740),(904,224854020571180),(906,1480737233094692327419541605974025),(907,37782363340203724858834988),(909,30528070408622419048865812),(910,1148541614467752086),(915,7674552683927042113669),(918,3547447),(919,21475229743),(920,1585336894333083677),(921,4422080338314117699579800034803847),(926,3547457),(928,53332488675413),(930,3252549),(931,3318085),(935,3318087),(937,1585335794821341201),(939,3579091732649990455304),(940,3481929),(941,3514697),(943,68725987008597),(944,1153061706769506511),(945,217709342736460),(946,12101501001654058950673),(947,66524010487833),(950,46732935602201),(951,4021840617514677665836),(952,3318109),(954,20804198438),(957,122060220833990),(961,572017632124321840),(962,6957178486075989373994572802785353),(966,1148557009912365228),(967,170429872791590),(968,107605761626495690282967060),(972,1585335794821480477),(973,66526963794000),(976,16912711733),(977,20804198450),(981,14056905429558061867081),(982,3481957),(985,33249260523574189116170278),(987,3449191),(988,3481959),(989,1265570875697807428),(991,1148557009174143198),(993,12987768889119206875161),(997,210015244632161),(1002,1148541615004664012),(1004,1153060607593455764),(1007,8120680496),(1008,1139534415078768788),(1013,170432825581621),(1014,138001058529332),(1016,572013784035156023),(1017,3416445),(1018,141304224751712),(1019,38386973864503723826855991),(1021,210564999929897),(1022,9445881522747390509238),(1028,1153061709319626942),(1037,7858997604460735463448),(1062,3579060203603099983897),(1063,188022998655063),(1072,30528513261094473681895444),(1073,210564999995430),(1079,227055661408311),(1101,1139536064412590180),(1115,9445872504553489522901),(1126,544994935452770372),(1136,141304358969468),(1137,3579091732646768836616),(1138,29319919527911915526496276),(1140,1032519373351505834276999733268),(1141,1720444885033271358),(1142,1720444885033271351),(1147,3416421),(1148,423386198426460168),(1150,959379983817744517),(1152,3383639),(1155,11437260579116341862404),(1156,3383607),(1157,2547993),(1159,140754200338633),(1160,8523364151434700537988),(1162,1013428127752904905),(1163,1153061708313116883),(1164,2810137),(1165,139102516387987),(1166,227057674731575),(1167,13209454080476500992079),(1168,13134568225872584286281),(1171,170428463505461),(1172,69823768099480934700171412),(1174,38387195256953955764576297),(1175,3383679),(1176,1040453574142926980),(1178,881516073454714732478745575476),(1180,1261054626854281224),(1181,959382182841000069),(1184,8523817047),(1191,572010485097603134),(1192,210562987049040),(1193,140204712927452),(1194,140204713124072),(1196,2941271),(1197,3416405),(1201,3514721),(1208,1044947826981871749),(1209,69827377684528),(1210,123705863905405),(1211,7220844859163303947979839536201764),(1214,139104932921440),(1215,6715303975492518330420),(1216,1585320400853246025),(1218,3320765255823988736044),(1221,1950128461331185702),(1222,968384434159108228),(1224,120960709206164),(1225,3449175),(1228,121510330744989),(1231,3416373),(1233,1013427027636887685),(1236,959379434061930643),(1237,100617327526020),(1238,140200551833772),(1239,15385071001762416369684),(1240,1148557009912398008),(1243,140754199961753),(1245,544975689837912084),(1246,3383655),(1247,1720444883154198590),(1250,139103053660317),(1253,188022797295635),(1255,981901830849675412),(1256,436900846740570182),(1257,436899747228794935),(1258,118207768879236),(1260,100615582834820),(1261,1126026365982359730),(1264,1017935026518900883),(1265,959379434061930644),(1268,9335065929424986906758),(1270,7416311777694326096017),(1275,34088551841830),(1276,69827108929583),(1277,1396185707164614694),(1281,6789122481387425824901),(1284,9445881522747927675086),(1287,999917329071644804),(1290,9335083949870810767524),(1291,21475876912),(1292,3579082725450735730696),(1293,1139537163924217958),(1294,1153061709319880926),(1295,127242136018327898786463769),(1296,77379554481079565893968025),(1298,53332153065545),(1306,1481734860644581396),(1307,1589804757013643302),(1308,27112357917),(1309,175930383720496),(1310,136904768167988),(1312,16979533911),(1314,13134545706772720951337),(1315,4686022487209388245054),(1316,69825498636368),(1318,18790686725),(1321,3514711),(1323,1139547610023633044),(1324,37480131907821365780660252),(1325,120410818715796),(1327,14094442994028134785086),(1329,1126024165952250003),(1330,1010273924621870119213886701612),(1331,569517405582612531626422485140),(1332,1396185707164639270),(1334,1842126184927272985),(1336,119696643221686665119080477),(1339,436900847076171846),(1341,463918595073040425),(1342,4686017981958345646118),(1345,12101424440460527869977),(1348,218254266122244),(1349,16644038743),(1350,1531274456545517588),(1351,136901614297140),(1354,193522570109020),(1355,1031444175731146949),(1357,153934379556881),(1359,7859141725703172726920),(1361,1117009264343965780),(1362,1711436586065436741),(1363,21476286526),(1365,240188175608655739887695306760),(1368,1278005),(1371,3726625148993387438105),(1372,999917328870326343),(1373,140204713124076),(1374,981902929958609095),(1375,141303955308668),(1378,170427993727014),(1379,3800466178930859647044),(1381,32644723813294625893433412),(1383,139102919499972),(1384,572003885611655193),(1385,819724956874481689),(1390,51680737665043),(1394,3579082725447514095624),(1395,1139541013222342862),(1398,15053106167432971141196),(1399,4685801787734345695257),(1400,3481897),(1401,1771072098453726330888),(1402,108312969494662),(1404,69827377766485),(1405,1585320401457291293),(1407,139103053717710),(1408,11474091009171993600017),(1410,2629913),(1412,122060220833942),(1413,1040453574143320214),(1414,12618969118932506058807),(1415,572004986129686536),(1417,136904768413849),(1418,118211795779732),(1419,118211661643980),(1420,11953981098307493601284),(1421,9445881507353288368288),(1422,571987391796158472),(1423,14093884498192760496175),(1424,1612349146651058246),(1426,17047216301),(1429,175930383654953),(1431,1535771458297954312),(1433,1040455223410835663),(1435,118210789040275),(1436,118209782145156),(1437,1819630175009447965),(1438,76170591758968490734878868),(1439,136904567234744),(1440,8560257638483815964807),(1441,53332488675383),(1443,38387490413869084560539692),(1445,1148541614467727495),(1447,7933005276387560652953),(1448,3579091739247865643028),(1453,9445872500154502979729),(1456,1153060607122374684),(1457,8120377364),(1458,37480131907821365579317276),(1460,572025880273731646),(1463,117661166788679),(1465,1004372544281583678),(1467,1153060607928934560),(1470,1013431426824708302),(1472,1261037035473543173),(1478,117659959222405),(1479,9664077865),(1480,4612122914325386305561),(1481,1445725305884565583),(1482,1612345298226036774),(1484,1139533859148005463),(1486,101167016345652),(1487,959367887646335028),(1489,210015244755031),(1490,8523817008),(1491,100066028134454),(1492,126454307201126),(1493,1720444885033214014),(1496,20804198453),(1499,140202699579596),(1500,1148557009174143191),(1501,8560221605838304977032),(1502,1445681871416770596),(1503,1720444882952609847),(1504,140204713124045),(1508,3394583752915957219336),(1510,120960574963845),(1512,1720444884764966967),(1514,69521167687169556727668870),(1516,139104060407987),(1517,5192923322689352590774260505673736),(1518,8302034745000006516893),(1521,1824004580007124998),(1523,153937332346899),(1527,1720444885033148487),(1529,12101501001654058819601),(1530,1585336894333083733),(1531,7932955736241568268423),(1532,193520556793941),(1536,1261029337818365959),(1538,3394583749619435642900),(1540,1720497661725851710),(1543,13208332683067693391913),(1545,279245718563225617),(1546,21475287088),(1552,1139527817807634633),(1554,69825498578992),(1555,14094708658021262041135),(1556,99135643833552435346219033),(1558,62871559003799854209179781),(1560,153934379556871),(1561,153936527171609),(1562,3137817),(1565,1585335794821406800),(1566,1013428127752880263),(1567,1720444884831576111),(1571,13134536697925339521029),(1572,6003801232325042848530973300244486),(1574,3320778767723590647824),(1578,1040453574143418569),(1582,84627943580750642961260569),(1583,7416311779893550694533),(1584,13909417045359224873001),(1585,1878069770868924493),(1587,9298203974172413665476),(1588,14906410395327604817961),(1589,1261054627659587589),(1592,1878056575655616589),(1593,13209454080476299665487),(1594,66522131365896),(1595,8120377352),(1598,1603340847884836932),(1600,1769943792292634630),(1602,1612464595372122159),(1604,4575283473772683313201),(1606,990910129817288852),(1607,210015244501051),(1608,1031448024424554697),(1610,2302073),(1611,14094897809208564785231),(1613,66525352763417),(1615,1585335794821341257),(1616,222105241526313),(1618,175930383663151),(1619,21475344429),(1622,463904850171002921),(1623,968389382095954055),(1624,13208332681418425835527),(1625,31133566403653505653219348),(1627,10920688686960572833809),(1628,30239120105480),(1629,1139540462862188716),(1632,13208332683068297371689),(1633,108207052178234428346875942),(1634,8560329699926614810760),(1636,8412674679794329354372),(1639,69826371133488),(1640,196264503443464),(1642,8191322758107861549202),(1643,1788082989398564889),(1646,1824027674583752780),(1647,38386973868998523199995908),(1651,13134644785966536564809),(1652,131406069620886),(1653,1067478469435760772),(1657,123709756727446),(1658,193520556695625),(1659,140202431144134),(1664,123709890928846),(1665,8302034749398522790045),(1667,12986944728738600427537),(1670,139104932864184),(1671,140204444491960),(1672,1265581320789745743),(1689,995348850271772754),(1691,828750302635262087),(1692,1135030266232430748),(1694,193520556761168),(1699,2924897),(1702,4058747620860099223622),(1703,12101424440460393521157),(1705,120960709206212),(1706,1040449725718257799),(1710,968391031162069127),(1711,12544240884268099248148),(1712,31133160651856074234175506),(1714,68725987041367),(1715,572025880273862718),(1717,1950276897414127641),(1718,626467786025530756280627101897),(1719,193522570109008),(1723,153935184896025),(1724,139653010940109),(1726,139652943683681),(1727,990909029500035205),(1730,1040449725516685447),(1731,968375087236694163),(1733,572025880273756222),(1734,76775202269755489650253956),(1735,1031441426750709908),(1737,1139548160517644445),(1739,1139548160047939789),(1740,8449599695888791535749),(1741,1139548161390157981),(1743,118211594543254),(1745,122060556394709),(1748,117112082899092),(1749,8302034749398522765457),(1750,1148544913002610895),(1751,1148536116775346326),(1752,175926021529617),(1756,140204444549345),(1757,122060220809351),(1758,130307430326444),(1759,122060220833927),(1760,1441221703438245905),(1766,153936527040529),(1768,140204712927389),(1769,1139527817807241369),(1770,1139528917520195737),(1773,8523364153085176357047),(1774,8449622213886123122823),(1775,69827108872209),(1776,66524144803857),(1777,1031445275242733716),(1780,1013428127551135879),(1784,122060489285767),(1786,1040449724912705683),(1787,4685968444013859700798),(1789,990910129816969369),(1790,8322490455),(1791,1148541614467260563),(1796,1031445275377049801),(1799,1585389672770314325),(1800,10330559521883244797977),(1801,140204713124024),(1802,572025878663061559),(1807,69827176439900),(1808,1121522214787014809),(1810,1837521980522930254),(1811,8302003219252859297939),(1813,30829748465705265861550086),(1814,29058588725),(1815,64987179291706597158600849),(1816,84628128169806164329570329),(1817,7859249834636969386117),(1819,188022327394323),(1821,8523409190181364228249),(1822,1783457341564616745),(1823,1585320401457242185),(1824,886453927976544622506294968326),(1828,1153061707776221399),(1829,123709689569481),(1830,117108525670534),(1831,13134969046239419998249),(1832,1139532205316579349),(1833,999917328065290393),(1835,16040902799),(1838,8302003219252859297927),(1839,1032472521461749202424032722960),(1840,3800484194429417627686),(1841,3800466176181677662233),(1844,75324666880020),(1845,7139715218935050295962471324303388),(1846,1139533865389334624),(1847,4685909894469320687636),(1852,1031442526463664276),(1858,38388006954235494054682697),(1859,1585320401322975249),(1860,2064437),(1861,139104932864219),(1865,1139547610023387289),(1870,1139534415213011092),(1871,8301940153461960220805),(1881,1540287703248683081),(1885,15385147574503101579341),(1891,9150287690829337993309),(1892,109957673000977),(1897,1040455223679312073),(1903,123709689569425),(1904,193520556818509),(1908,126452360929359),(1911,1288081174635388947),(1913,75566055071195379098886291),(1916,122060220588179),(1917,11363649242107862130708),(1919,8191322730618124664967),(1920,999917329071923353),(1928,990909029500002437),(1934,1396172513494884393),(1944,1139534415213011140),(1946,1139534415213011077),(1948,27447959598),(1951,1697926885419704361),(1952,1035941177416278183),(1956,1540300898059345990),(1957,14093884496543895789647),(1959,210015244632123),(1971,1612356293946564646),(1982,110629920931005530200457254),(2006,26575626284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e45c83eb11a9 0x21c03f822716c5 0x1fcc4b180831056 0x18843ee87e512b6) (w 0x20aa03fc87d1196 0x139472f4083872e 0x2bec51c8551081e 0x9cc041884509a2)) (q (w 0x258c1a68db117f2 0x1f743f283250e7a 0x4a431182ab0fce 0xc441588c3056e) (w 0x7443e807f0786 0x1fe00088b9091a 0x384041cde11025 0x2cc29b8bb7138a))) (q (q (w 0x91a043c10b0c82 0x383c0b480b306fe 0x186404388d50d36 0x187c3f289631172) (w 0x2fe438640879196 0x103c3c7847507d2 0x134457d8b3b0aa2 0x232c0eb8087108a)) (q (w 0x1f9c396873d1172 0x1f944b187dd12b6 0xbf44c240878c3e 0x33d413982771302) (w 0x1cb439e8c1517f2 0x187c3f289630fce 0x1fc45c80f7911e 0x64c0a741218002)))) (q (q (q (w 0x33dc1f28c15171e 0x42c090839b0266 0x21c30f87e70e7a 0x486000801d00fe) (w 0x24c467b836907c9 0x3dc1cd813301a2 0x2bec2a885090866 0x21c090884509a2)) (q (w 0x1f944b188b9003a 0x104c000807f0c3e 0xa5c3ef407f80fe 0x9c474f8b8e810f) (w 0x63477c800f010e 0x235466b8c9b111e 0x1f9c36f85311ba2 0x21e097882b0c42))) (q (q (w 0x1b7c0438227027d 0x4bc41586210fce 0x21e00e807f0002 0x20a068c2131195) (w 0x14c449881950332 0x1fc043887d01a2 0x235409e8001003a 0x21c43e80d10a7a)) (q (w 0x21f4209800100fe 0x2a22000c22b010e 0x327c277401d80b2 0x2ee4674853a80b3) (w 0x6000889e80ff 0x5c2041c36108f1 0x10d409b40878252 0x3de5f1813e81a3))))) (q (q (q (q (w 0x767d6801d18ed 0x82400781cf17ed 0x3ec0d981c7017e 0x1f9c3828019055a) (w 0x3642b982950c46 0x1b2c3748b630696 0x6624682b30652 0x3040c585190149)) (q (w 0x1bec52680fb1dde 0x2d8c06c82ad0342 0x1f9c37387050dbe 0x72052c2950c46) (w 0x645b18b8101ba 0x188c3f386df064a 0x9cc02c4019863a 0x7660a8313063a))) (q (q (w 0x16608985650ab9 0x118c3bd8dbb0af1 0x120c1ff844a817f 0xc9449340c189f6) (w 0x118c0608bb7017e 0x16205fc6410002 0x1cb443e80bf0562 0x186434d86230fce)) (q (w 0x2fc74440c18002 0x21f430f87e70e5a 0x109c57a8248817f 0x2edc1f2877b1b76) (w 0x44c15883fd05ea 0x30405f82e106b2 0x2fe000846304c2 0x7dc5db80c90ef5)))) (q (q (q (w 0xb840ea87a08183 0x1a6c72483e506ca 0x186405f816b0182 0xed40a140bf8002) (w 0x1a6034871481f7 0x2fc090c41310f9 0x3c03d83cc817f 0x10c44cc8051131a)) (q (w 0xd9423183410906 0x2ae41eb412d87ca 0x5bc08b8b651672 0x20aa097c46308e2) (w 0x4de00081339e02 0x2fa0a7c2e50a39 0x6e450a4169826e 0x43430985c90f42))) (q (q (w 0x7940ac86af043e 0x246ae804503d2 0xb9409480b9001a 0x20ac000861917aa) (w 0x11605f8169176e 0x128c4618d991671 0xf5c1f9837f119a 0x12945b2812f07de)) (q (w 0x118c238854f0f36 0x188c3f289630eb6 0x17b40ef40b9908a 0x18c64087c90de6) (w 0x32341a783bb00b6 0x9645b180d901ba 0x199c67a80b901f6 0x26f43f386df0002)))))) (q (q (q (q (q (w 0x1f944b1875b0fb6 0x13fc15d83170c46 0x232c4478317108a 0x2fc000864d06de) (w 0xad45cf405b808a 0xc7c4228319052a 0x2fc000805b11aa 0x15ac142812480b7)) (q (w 0x2a5c2b888c30c2e 0xc5c52c8b630912 0xdbc465888f086a 0x118c238864d0c82) (w 0x14d429b87db0002 0x258c284854f0a96 0x211205cc6230fca 0x23543cc83190a22))) (q (q (w 0x14242a584c10172 0x258c000846300b6 0x11405f86230fca 0xc8440b40459172) (w 0x23f406c8b63105e 0x3c043438b3903de 0x39241f283651612 0x5ac30c80c10d36)) (q (w 0x66c3d0405b8002 0x258c2a584c10916 0x118c65786230fca 0xf9402d850906ca) (w 0x186434d8e49025a 0x2fc02280c102d6 0x2202022c8b90002 0x1efc18c805b9762)))) (q (q (q (w 0x4cc000877b084e 0x431187e70e5a 0x2e600084630cea 0xddc0078dff1055) (w 0x118c5a582f9162a 0x78411e865c817f 0x2fc18340dd919a 0xd3c108866701ba)) (q (w 0x1f6c4de88f7162a 0xbe430d87dd0626 0x2ea400084631696 0x84423186750816) (w 0x93205fc8d50002 0x37659c8295056a 0xdfc3df80b9017d 0x11433a877b084e))) (q (q (w 0x88205cc00108c6 0x1261d58f410092 0x35dc4098dab1089 0x1f9c36f888f1b9a) (w 0x1dec20e80b90c46 0x11400084630cea 0x21c410a8892817f 0xbe406e812081f7)) (q (w 0x11438e8b4b017e 0x2e409c800108c6 0x21243b3882e8173 0x40638044817f) (w 0x2bfc5e640b98172 0x49623189311b5a 0x128c16e83a71355 0xa42096c1eb1672))))) (q (q (q (q (w 0xf92097c0010266 0x33ac2ef8c8d1de6 0x26b41d3800f0dca 0x186459c812d0946) (w 0x2bc3208c5508c6 0x4b60008aff0172 0x204c37280ab1b79 0xb40138bf308a2)) (q (w 0x45c646834f06e6 0x2bc57f88450012 0x223c46a8317025a 0x2e462a86191172) (w 0x4bc31187e50eb6 0x3a22004c0010522 0x15c10d40278c9a 0x1cf41a6814304e2))) (q (q (w 0x6dc31187e70dbe 0xc944d682cf1672 0x17bc1d082510946 0x118c09780270012) (w 0xa4400080b903d6 0x46808bcc8013 0x24599871d1672 0x423180b90522)) (q (w 0xb6092882a8013 0xcea055c0010172 0xac4498817b0376 0x1864055869b1056) (w 0x2ae00480b90002 0x2ae05581390241 0x1264007811b01b9 0x7ac15a82631b0e)))) (q (q (q (w 0x2d2c59986ac815f 0x2405780ab08c6 0x2af2004c0010172 0x23f40b2898d1352) (w 0x278459e40ab82d6 0x1cb401a887c8173 0xd6004861d0fce 0x401a81251d11)) (q (w 0x1c441540358242 0x47808623111e 0x37601a80718012 0x30424d80ab017d) (w 0x401a8f0108c6 0x232a013c02701ba 0x1904004887d0166 0xb446a403591aa))) (q (q (w 0x326c004402d8002 0x223c01a802d0167 0x32446a402d80e2 0x4231802d0936) (w 0xb442198428805b 0x48c00783b9101a 0xdfc1a78e87106e 0x135c18f849d1b76)) (q (w 0x118c40e877b05c2 0x743f289630eb6 0x1f9c3f2873d12c6 0xb401380010c46) (w 0x1f9a00ec0b30012 0x4430e831d005e 0x36ec1978123001e 0x240008463093a))))))) (q (q (q (q (q (q (w 0x207c32680fa805f 0x74438802d005e 0x9942b880b8803b 0x3d405582f906e2) (w 0xd046dd849b131a 0x2da017c46318aa 0x1c34650834d0666 0x17641898cf507ba)) (q (w 0x258c64f87e70e7a 0x2401ac6210fca 0x1b440524071805a 0xd341398ca10d86) (w 0x11c41898a9b0032 0xc7c3f386df0e7a 0x207c1e1888d0c46 0x4004848d1e02))) (q (q (w 0x1934017801d00e2 0x22e40138001005a 0x22044f4881c8033 0x16a00ec4631696) (w 0x7449383250162 0x1f9c39680010032 0x2464d83190c3a 0x2ccc1088292803b)) (q (w 0x1cb42718da907ca 0x1214004861d0fce 0x118c00c8b4b05f2 0x3a7446a887d0002) (w 0x742318b4b05f2 0x223200ec0010032 0x12146808b330ace 0x224c30e831905f2)))) (q (q (q (w 0x31c004801d10e2 0x1dec1bf84631696 0x4dc00080190152 0x31c44780091936) (w 0xb6a004c0010032 0xb94094814f03d6 0x2ce435d82dc8033 0x12145e68d551c9a)) (q (w 0x5e400c804503d6 0x14c4000846309f6 0x2429b853507ca 0x2a5c6464019875e) (w 0xa4400c88d4803b 0x3642ca8c8c8033 0x13ec3208c95027e 0x2429b853507ca))) (q (q (w 0x13ec1ac882b0002 0x2429b853507ca 0xc6400c88d50002 0x118c0898da88033) (w 0x1140578120804f 0xf9400c80270a62 0x400485370a6a 0xb66ea8ab08033)) (q (w 0xd4017c00111aa 0xffc6c940458032 0x235442286410912 0xd400089bb01ce) (w 0x423180451056 0x2429b853507ca 0x13ec00e40458032 0x26ec01a80d911aa))))) (q (q (q (q (w 0x114013882b0566 0x14d41f28001091a 0x22e400c80090a6e 0xba00cc0090a62) (w 0xcf200ec82b0632 0x46417c898d00a2 0xd946d484310906 0x9c40f834103ee)) (q (w 0x14c40008463003a 0x2429b853507ca 0x64447401d8032 0x1304061848a8033) (w 0x188c3f289630a96 0x641b2801d0a12 0x2429b853507ca 0x14c445c40198002))) (q (q (w 0x235a004c0190012 0x2400cc62303ea 0xbe0fc800e803b 0x11628b85a31c49) (w 0x143421c85a307b9 0x2d1c078898480a3 0x1b644b187c280b7 0x18aa038c7390e76)) (q (w 0x133c4698abf05ce 0x163446140a590fa 0x26143e18c851056 0x1cf436f87b712c6) (w 0x20144008803086a 0xc3c5a387cb1bee 0x232c28d8337062a 0x133426188d30046)))) (q (q (q (w 0x234a052c2bb014a 0x296052888f0d0a 0x1db441582f11c25 0x26145a3804e8153) (w 0x146c08f8315061e 0x232c05488d70662 0x21f446982870046 0x13e05284cd0986)) (q (w 0xbc446b8ad11055 0x234c2e1862d12aa 0x294027887d111e 0x9543738190809f) (w 0x17a402d8783100a 0x2a628d80a5844a 0x145c21a85e71bed 0x201464b8c728157))) (q (q (w 0x18da057c79f0f7a 0x13c44f40b184ae 0x2af45dd83e4809f 0x2e63338d7c8167) (w 0x18b417384b310f9 0x20ac05c837b0b7a 0x1e9c22940b99baa 0x21f4198891d0b56)) (q (w 0x2e470486851186 0x14242318bcd013e 0x3646a9834f1b46 0x1304469804f1322) (w 0xf942b880ca8173 0x195c6cf81f71c12 0x118c202846d023a 0xbc433f8d8c817f)))))) (q (q (q (q (q (w 0x2f340bf80bf0b1a 0x118c6d18d531322 0x2e44698023009e 0x227a027c5430982) (w 0x13c74440b9899e 0x2fe2de8628809f 0xc3c05580a91309 0x13342618337062a)) (q (w 0x1dc46508c248153 0x3065b284e1086a 0x30452c83ef0ead 0x18e425585328183) (w 0xcdc18780ab0182 0x1c2a060c51b00da 0x1f2c13988051ad6 0xc541878b47199e))) (q (q (w 0x3260c989ec8187 0x130c065c315168d 0xba432140dd899a 0x3c601188ca81cf) (w 0x264444f40fb91a6 0x32ca08bc4c101b2 0x2914461411d850e 0x230c08e887c823f)) (q (w 0x3044478e09195e 0x3754726834f1056 0x5bc2318d531322 0x227c26088d5013e) (w 0xc6402781171562 0x39a060c0fb11a6 0x130404f40e78252 0x247c712411791aa)))) (q (q (q (w 0x1cf44de89630b46 0x29143d887a70f5e 0x64c081411d88e6 0x40e71080e7111e) (w 0x1145df80cb0ce1 0x24243968735100a 0x21f40eb833114d2 0x4744618103008b)) (q (w 0x133426181171056 0x134442280ef08e6 0xd1430a84ea8197 0x2612081ce210252) (w 0x92c0e986b9015e 0x6a40d58af30f66 0x1ffc338411d968e 0x8e41a58cdd135e))) (q (q (w 0x2d1c08e82731942 0x333a08ec315061e 0x64c5c7830f01ba 0x21f408e882b01ce) (w 0x32c26684c306ba 0x130c06140cb822e 0x2a444740c3899a 0x30c41580451c42)) (q (w 0x130c08b80cb1186 0x3042688845099a 0x3ec4698319009e 0x32cc3038860808b) (w 0x10946ae404f8352 0x172c45b85cd037e 0x2a601186270c56 0x2a2060c0c71171))))) (q (q (q (q (w 0x264472680c10fea 0x22e2054c89f1b46 0x37ec44f40c18a72 0x16f44be40a98152) (w 0x2a444f80c18182 0x2a674480450982 0x2b9a022c0451171 0x3a2c6cd86650616)) (q (w 0x2f6c46140c38d26 0x3cc41580670186 0x1a4c0b08b8f1026 0x28845bb83e480cf) (w 0x3a2c6868067032a 0xf2c41540cb8d26 0xbc4073c2e701bb 0x13040228d0d0196))) (q (q (w 0x340fc40458152 0x11474440a98046 0x2352022c8d31562 0x1b466840b98172) (w 0x25447a540cb948a 0x14bc0ce40fb886a 0xd5c6a741178a56 0x49604089d48243)) (q (w 0x4b622d84591ac1 0x4fa097c3371cdd 0x4ce54a879f0dbe 0x267c4ad8a8d1df5) (w 0x11641a8876e826f 0x1fcc23b847b0caa 0x28d4090414f92b6 0x73457f412186ae)))) (q (q (q (w 0x3f42fd41658cc2 0x26a0b4c15b02ae 0x15241a883890706 0x1d644b18765077a) (w 0x1c94394872b12b6 0x1f204dc43d00d6 0x261203eca6708d6 0x17fc3cb85e904de)) (q (w 0x1bc18a830f0156 0xcdc70f894f0a96 0x341c02d406f8a36 0x179c4978963137e) (w 0x36c466787350e76 0x16e19b851b04f6 0x8320b8c51b0fed 0x1420bcc1d3019a))) (q (q (w 0x23940a28435160a 0x116c1c48cde80a3 0x1e7c23b8a830a92 0x1b6c36f895b0eb2) (w 0x2f240a283510dae 0x32c2090c12100da 0x26f423b82350c06 0x1b5c36a843512b6)) (q (w 0x2f240a281210762 0x2cbc23d412180da 0x26f4590847682f7 0xec436b86d512b6) (w 0x2a0a0c5cbc9028a 0x256c3ac8477025a 0x1b40bd86d70db6 0x37615d80dc825b)))))))) (q (q (q (q (q (q (q (w 0x1eb449085cf1575 0x2fc4618d5f0ef2 0x227c06e887d05ce 0x37601188cb0d1a) (w 0x4b20bdc0ef113d 0x2edc50e85e50316 0x1b434681451782 0x8c44f88cb01de)) (q (w 0x62e2de8626825b 0x2642099c0450265 0x4cc0c6c0d91ca2 0x1be037889e8267) (w 0x234c07888d70266 0x4ce4158e89008a 0x596320846302c9 0x1a340b2817b01b9))) (q (q (w 0x3a2409988d3008a 0x1a3416f40dd9056 0x1b402881f28267 0x1460c688d708c6) (w 0x1440b2c2610265 0x48446540518046 0x235a090c0ef0046 0x14444f8121025a)) (q (w 0x337417f8ca080a3 0x239438d8af306a6 0x2afc44f818d0196 0x230c31381a9156e) (w 0x193446580510b96 0x20ac744806d0046 0x223c469804501ba 0x227c0738d0c80a3)))) (q (q (q (w 0x14446980c11172 0x45c50740c19d12 0x22e43f08f3509e2 0x2df408b40cb88c6) (w 0x13e406140dd8a5e 0x97c2e58317108a 0x14406088b90046 0x5c2028ce8911a6)) (q (w 0xb402840c1867e 0x232c03788d6805b 0x234c0118045005a 0x3a22016c8b91d12) (w 0xb417880c39c26 0x3a22016c05111a6 0x234c01682f11a1a 0x367a016c88f00a2))) (q (q (w 0x1ba073c00f024e 0x235418b88451baa 0x22e401188cb0632 0x2d6c409406f91ae) (w 0x1a4c18b8db1108a 0x27ec48487350662 0xa1c01188cb03ae 0x234c46b802d1d12)) (q (w 0x21f47498e88822f 0x144022806f022e 0x2f04281406f91a6 0x3140a5807e822f) (w 0x3c72b872680ff 0x1d841d18813122e 0x271404d81cd0a6e 0x75c44f8117158a))))) (q (q (q (q (w 0x191443e817f0266 0x9842c0868d136e 0x26e45c80231196 0x8c08185cb1625) (w 0x26e04d8e88818b 0x26c687807f1d11 0x144011804500de 0xb6447802d11a6)) (q (w 0x35b455e841f0ef5 0xdac7048acf15fe 0x302028c4631842 0xe7403d83d30866) (w 0x170c18b88450d12 0xb418c88d511a6 0x2b4c44f406f808a 0x22e446b82bb00de))) (q (q (w 0x1a1443e406f9056 0x394469802d00de 0x1be01688d30b86 0x170c03789551d11) (w 0x230a037c8d3005a 0xcc441588cb08c2 0xaec2e68b3f11ae 0x3cc097407f8046)) (q (w 0x170434b8051113e 0x2ac2028c543121e 0xb42318caf0d12 0x2fd408e409b9d12) (w 0x13c09b83f10f2e 0x227c32680f30c5e 0x144461809b1d12 0x11443e882b1196)))) (q (q (q (w 0xb4037807f0046 0x19a027c8d711a6 0x227c18b884509f2 0x1bc45c8e89018e) (w 0x13e02788d3005a 0x30a028c68d1d11 0xb3c25040678b9a 0x1fe1ca85371012)) (q (w 0x384c03f808d1411 0x3a2403380230d1a 0x234c016806f009e 0x19e178867e809f) (w 0x2ca037ce2f093d 0x25c40d18181096a 0x49c0a4800f0126 0x1be0c9806f0246))) (q (q (w 0x2cc1b389710bc5 0x2cfc037861108d2 0x370440980890b82 0x21144fd89090e6a) (w 0x21f418b828703ae 0x19c0788e2111ae 0xb4027890f00a2 0x3754422405191a6)) (q (w 0xc6418b889f11aa 0x16c409406f925a 0x211418a830f0326 0x21f41748b4f062e) (w 0x2d3a02dc06700de 0x24b443e82e901f2 0x16c45c80c7113e 0x19c07888d71186)))))) (q (q (q (q (q (w 0x114469802d009e 0x1a34152404580a2 0x16e0338e890c82 0x16c43e82e90185) (w 0x14402280f11186 0xb6469802d009e 0x33244e7800b1b5d 0x2e011826108c6)) (q (w 0x1b41c2851311f1 0x13e2e18626808b 0x9a2028cd7f0829 0x16e08684851afe) (w 0x27a033ce6b0a95 0x235401188cb0fe2 0x18e440185a680df 0x274424a8a5914a6))) (q (q (w 0x9fc0b7851314ee 0x1a1404f888f144a 0x235427f806f10fa 0x1a145b7827f113e) (w 0x1bc43e80231196 0x2ac413f889f09fe 0xb445688b911aa 0x3b844bb406f91a6)) (q (w 0x1e7c3d88315109e 0xc8c2d084c70f12 0x144461856b0352 0x232c0228513111e) (w 0x227c46a84ff0046 0x235427f809f04fe 0x22b4558827f113e 0x1bc45c802d11a6)))) (q (q (q (w 0x64c0198a48808b 0xbc42fd867f02ba 0x13408f4033821a 0x1ac448e888f0f4e) (w 0x4442e540518a26 0x8c589805b04d2 0x14443e405b821a 0x2afc1a7803300b6)) (q (w 0x246c6e987d90916 0x13fc022882b021a 0x232c45c88d5113e 0x22b413f8ab10046) (w 0xe4a019c02d11a6 0x116349804f0316 0x1bf44098b8f196d 0x172c0d488e909be))) (q (q (w 0x11412f86951186 0x13e40118a5701b2 0x234c46a86931562 0x22b413f889f0066) (w 0x4344154045805a 0x11444f88d514ae 0xb4456827f0066 0x3a016cab111a6)) (q (w 0xb2019c08500f6 0x10e450c402d8632 0x2c6c051404589a6 0xae0cb802b1dbe) (w 0x3a027c51701f5 0x156c0164051806e 0x1be45c88d700b7 0x3a2200ec01d0059))))) (q (q (q (q (w 0x1bc00488ad017a 0x286c467407b805a 0x2161af88ac80ff 0xb403780090002) (w 0xd240be825c811b 0x8fc3b181a70e8a 0x1f9c36f8c9f0482 0x1d6c3ed89bd1202)) (q (w 0xb430d87e512c6 0x199c04688ad070a 0x1bc00084710012 0x20ac45c802d00f6) (w 0x1664020859a80df 0x1ee5b1802c8083 0x118c79a891b1221 0x24e74e889e811b))) (q (q (w 0x1ec04dc0d901de 0x1be18c806f11aa 0x22b403dca411d11 0xd0a037c02d00de) (w 0x20aa04fcf351672 0x24441406f80de 0x14ac1f240b390ea 0x237400488b08183)) (q (w 0x229c00488be8187 0x18e0318a7081cb 0x22f2078c0cd13f1 0x16bc44040f39732) (w 0x337471f870c81f3 0x3a086c4d50e62 0x4144524111987a 0x2272082c8b31096)))) (q (q (q (w 0x223403f88c11cf2 0x4767258cc4822f 0x2214438808d1111 0x24454408d9072) (w 0x13044c8411f9192 0x3312090c54b01b2 0x26c7698e4b1cd2 0x235445688b90b7e)) (q (w 0x16c465802d111e 0x2446b409b80de 0x26c097c8ad025b 0x31c44f409b805a) (w 0x4fa09bc88f0267 0x48662a85090242 0xb404d80bd11a9 0x2f6265861e8137))) (q (q (w 0x526016848d0186 0xb20a5c4011159 0x1bc046415d8502 0xc5c30f81f508e2) (w 0x8cc442408d805a 0xb40ae806f011a 0x106c241408d9196 0x48443b83171bb6)) (q (w 0x3172090c463018e 0xc3c44f81719656 0x1f944b181210e7a 0xb430f87e70dbe) (w 0x57404d88cb011a 0x486096802c811b 0x38ca046c315011a 0x2a6c6b788150866))))))) (q (q (q (q (q (q (w 0x1be40638b39117a 0x258c3f386df0736 0x1234061861f0fca 0x5260a48881005a) (w 0x5ee187831502e1 0x1cf436f81491146 0x233c061861f0fce 0x1bc246808d1126)) (q (w 0x1fa046c09b005a 0x2354016808d0296 0x364077810480ff 0x1cb418b87eb027e) (w 0x123430f87e70dbe 0x3a046c02d0012 0x118c49d8caf1236 0x26c32788a48137))) (q (q (w 0x225405983171096 0x1234004808d00b6 0x187c3f386df00de 0x2f4016408d805a) (w 0x2f6136802c8137 0x2f4082c001077d 0x236016808d00b6 0x3bc2db85f51729)) (q (w 0x17c13e8a16817b 0x179c1c7405f828a 0x17a020c0411c82 0x1b1c38986df0e7a) (w 0xb430e87e7061e 0x16dc600859c80bf 0x6c4302828b0d52 0x1c3c35b86e900be)))) (q (q (q (w 0xc3c3ed89bd0dbe 0xb430e87e70d72 0x1d3c020405f862a 0x10636386f30e1e) (w 0x24c44486471169 0x2e52049c05f01b2 0x1b7c2db81410076 0x1043ed89bd0fce)) (q (w 0x12344de830f062a 0x15ac016861d0fb6 0x78458c857a8077 0x15ac10382a70e8e) (w 0x24c01d80eb0283 0xb430e87dd11ee 0x1bc03f808d0136 0x24bc4de80f08077))) (q (q (w 0x24e016861d0fb6 0x2f4020c3150081 0xc3c0ae805f0ad6 0x1234049803b01de) (w 0x26f43f386df00de 0xb403f861d0fb6 0x3ae2e2813a8077 0x1f6c4de830f0081)) (q (w 0x1062b5802d0c3a 0x3c01b80eb1152 0x20f448d89a30066 0x26c4438317112e) (w 0xb44a0802d1cda 0xdc0668ca4806f 0x24bc4de87e70e7a 0xde016861d0fb6))))) (q (q (q (q (w 0x24c02f80bd0081 0xc077815d0083 0x1b7c4de803b006e 0xb430e87e70fb6) (w 0xde037807f011a 0x32bc41f893b005d 0x226443b831708c6 0x222a017c5931112)) (q (w 0xee4428871013e 0x221401d8e4f1e61 0x1f7447b802f0266 0x18743f3872d0dfe) (w 0x1cf40bd402f805a 0x18743f3802f0dbe 0x2504456402f805a 0xae4016802f00bf))) (q (q (w 0x1fc0468619006e 0x2292017c06f005a 0x2444a88bf018e 0x1944a988b2806f) (w 0xdc0828e6d003e 0x446b4037805a 0x234017803708e2 0x19aa017c02d00de)) (q (w 0xde2f481d31ece 0x22f444980c708dd 0x16c03788a3005a 0x3bc0204065805e) (w 0x1f6c4de87e70dbe 0x9fc0ae802d0c3e 0x1f9c39e86df02f6 0x1fc01680650c3e)))) (q (q (q (w 0x59c061404180de 0xb403f802f0082 0x231c642814080cb 0x4fc526805701d6) (w 0x224c03288bd0286 0x2374000827f00de 0x23dc3f386df0e7a 0x187c3ed89bd0fba)) (q (w 0x1fc01780410186 0x393c463408d805a 0x4fc06c8de30916 0x19445e82e309e6) (w 0x1f7436f88f7011a 0x2374000861f0fce 0x1fc01788930082 0xbe18c802d00de))) (q (q (w 0x10644380091129 0x19642580091079 0x2bb2037c0011149 0x174463e407f89a6) (w 0x11ac48a408d954a 0x20aa049c3c90842 0x16fc08e402f805e 0x204501408b8116)) (q (w 0xbc172816913b2 0x22e769808a8137 0x2f618c8dfd0059 0x22b2061c27f113d) (w 0x16c016812d017a 0x31e148802c817b 0x31c04d81951171 0x26e55880bd005e)))))) (q (q (q (q (q (w 0x22e205ece2d0165 0x7445f405b80b6 0x7602d802d0012 0xbc3f58ddf01c5) (w 0x2f4016809b0c32 0x1f9c091872d001e 0x7f430e81571a6e 0xb4246809b0c32)) (q (w 0xbc00e819502de 0x1e446ef881080b7 0x164479c87c50bae 0x27420380370392) (w 0x65418c81891196 0x26f43ee88f7005e 0x1ae418a87db125e 0xb404d861d0fce))) (q (q (w 0xf1c28484f707ce 0x3c59b8df5078a 0x32403c8c5f17ba 0x16c0948155046e) (w 0xde017801d032a 0x65422380e107c9 0x101c65d4079805e 0x12ec1f2822d045e)) (q (w 0x23c0068de91dfe 0x840c4818300f2 0x2e3c107400d89f2 0x15c064809b054e) (w 0x1f9c382819502aa 0xbc094802d0c3a 0x8601b801d00b6 0x1f403c8e3b0145)))) (q (q (q (w 0x26c19b8db1102a 0xbc0ca812919e6 0x33cc04d800d0632 0xbc0ca812902aa) (w 0xb430e87e70e7a 0x48400e805b0042 0x2e3c5d2802c801b 0x18640fe815b00e6)) (q (w 0x26c0078127032a 0xbc07e8109005a 0x2e92010c01d001a 0xde016809b171e) (w 0x29c0b6822d0505 0x26405a8043030a 0xf9427b80371dbe 0x842938cf302a2))) (q (q (w 0x746f481950136 0x3f4084800f024e 0x2ac4090802f001a 0x36016807b115a) (w 0x210c00ecf3f0c45 0x146c53e4021906e 0x160c08b833103ae 0xb6006811308e2)) (q (w 0x2cac017c10d1471 0x1f9c3f2873d12c6 0x8401680378c46 0x39a010c8d51baa) (w 0x118c026811305ea 0x3a016c00d0c7a 0x10e6c283a10dc6 0x22e4004802111ad))))) (q (q (q (q (w 0x10c01683390ae6 0x18f446a835915fe 0x44c1db800d08c6 0x2ef460a4021801a) (w 0x3424b80588087 0x8601088d300b3 0x134133405b810a 0x4d443e804d801a)) (q (w 0x384c46b407391a6 0x22b403988d3092e 0x2354010805b001a 0xbe414d40219056) (w 0x2d8202dc2b504c6 0xa0401040738d32 0x21f4006805a80f3 0x6c07c405b80f2))) (q (q (w 0x16e006805b00f2 0x118c07a8caf10f9 0x7d4020407b801a 0xec3118889003e) (w 0x1e403d84710ae6 0xdc039403b91aa 0x342a180090c32 0xec46a801f025e)) (q (w 0x27c45c403780b6 0x235401b807910fa 0x171c08a4037810a 0x19641e8403b801a) (w 0xdac07a839d0b82 0x2a42c2405b801a 0x1e601d88d280e7 0x1e203dc11b0cd9)))) (q (q (q (w 0x8c0b2407d806e 0x5e4017408580b6 0x26f44978af10f3e 0xbe36a86db0dbe) (w 0x223a01bc03711a5 0xbc619408f80b6 0x1b442288d71196 0x21423182ef011e)) (q (w 0xdc065800d0046 0x1f603e88d50042 0x6a042c00d0cb5 0x1fc4438401b801a) (w 0x23e011888d1112 0x240447c879500c5 0x144c06d83851e92 0x23c45c88451196))) (q (q (w 0x171c1d980850036 0x1f445680210046 0x3446a80370d2a 0x1fc4276887c80c7) (w 0x1704447408f801a 0x22e401188cb011e 0x398c465408f8d2a 0x22e404dc0230133)) (q (w 0x22b40108063011e 0x235401b869500fa 0x17044aa88d680c7 0x26c446b408f911e) (w 0x3418085c70b7a 0x26c400d8882813b 0x398c00685c70b7a 0x84031808f013a))))))))) (q (q (q (q (q (q (q (q (w 0xdc03e88ad11aa 0xc042e380be8043 0x22fc34683e110ee 0x18c04786950042) (w 0xdc03e88ad11aa 0xdc01188cb001a 0x3c2588df08043 0x9c31e856d07ca)) (q (w 0x20ac158802d06b2 0xb6456800d037a 0x6f408982b1055d 0x4d40164037801a) (w 0x24c479f88ca805b 0xcc430e8b690a12 0x234c00680210c7a 0xab2031c02d115a))) (q (q (w 0x27ec10482850342 0xc4c058863703a2 0x3cfc3968705063a 0xcc46b3861d0fce) (w 0x4d4031407d801a 0x23e1988d8a80c7 0x23c412821109b9 0x23e00688230042)) (q (w 0x148c18f881b00f9 0x23c198802116d2 0xb4031882d001a 0xb40d6812e805b) (w 0x142476f8daa80c7 0x37841868813108a 0x123c03ec31f065e 0x4bc03188b90042)))) (q (q (q (w 0x234c006802d006e 0x22b2016c2811056 0x3403d4037826e 0xc7c197866880c7) (w 0xb601688d280f7 0x2cac18985a911d9 0x34624408f8c66 0x27e00683ac813b)) (q (w 0xb443e40a79056 0x3408c8252805b 0x2f6053802c816b 0x34447836d1159) (w 0x2f4016801b1936 0x2fc0ec8020817f 0x2d445c40bf817a 0x8205ac0bf111e))) (q (q (w 0x6c64d80b5027a 0x2da016c0bd005a 0x131403f8313014a 0x146c19b8e1f09a6) (w 0xb4469407f8c66 0x20c434b8362805b 0x2edc6df40a5801a 0x342c08027001e)) (q (w 0x9c0888696816b 0x199c41583630b02 0x118c03180210c9a 0x2f6006802d00b6) (w 0x193405280b51055 0x2f402d80630042 0x160441540a5805a 0xe6406e8dbf001e))))) (q (q (q (q (w 0x22b4031805b014a 0x75c65c4063805a 0x21f444780a580da 0x16c01d80231196) (w 0xec016405b805a 0x18c02d88ac8077 0x18e18f883880b7 0x170404a8c911c95)) (q (w 0x2d6006802d06d6 0x3c69c837f00e9 0xbdc2418a7b0232 0x10c463386111b1e) (w 0xdac2e08095016a 0x3401680210c9a 0xec02d8301111e 0x8601680231196))) (q (q (w 0x17a401dc0b707b9 0x13c11f804500b7 0x18cc1c2806d1d0a 0x86010887c808b) (w 0x1ca027cb3f0059 0x1ce0068a8f052a 0xa54240801b115a 0x34010802d151e)) (q (w 0x223c04c882a80eb 0x13c03a801b0046 0x84016804d151e 0x2c3c46b4095801a) (w 0x22e45b7806d089a 0x8c41588cb111e 0x13c04a804d001a 0xa54240801b00e6)))) (q (q (q (w 0x1d40168021151e 0x2040fd4021801a 0x4469402d801e 0x18044c5879e809b) (w 0x2aaa027ce1f152a 0x127a035c06b04f6 0x1ce007898d024e 0x234c01080010031)) (q (w 0x3fc02882348033 0x14600680d9021e 0x38c203ac0210185 0x7744fb408197ea) (w 0x30141ee827505a6 0x103c1978bf90626 0x81204ac54b1876 0x1c94626895b0fe6))) (q (q (w 0x26661d877517f2 0x3dc189831d18d1 0x1e7c39e86df1862 0x2f651e882a816b) (w 0x2f205fc00d0b7a 0x31e00680bd8b82 0x92064c021113d 0x341d2810b0326)) (q (w 0x2114268804e8197 0xcc427a88130196 0x384c2c081d711ae 0x20ac465888f092e) (w 0x31c05f88d50046 0x64064827f115a 0x62027c87d001a 0x6205ec00d017a)))))) (q (q (q (q (q (w 0x32c09e40c7817e 0x204c3a088ad0b02 0x125c06381d700d6 0x227c465888f0172) (w 0x193405e882b10fa 0x640118021009e 0xb24157404f801a 0xcbc33c809880d7)) (q (w 0x2d43708c3b081e 0x1cb40578c4c8133 0x75c0ba869f0cf2 0x2cfc2e384cd0662) (w 0x8c4658331129e 0x227c4878abf075e 0x2afc312800d0042 0x171c59f40af921e))) (q (q (w 0x75c04c40b5801a 0x232c1d780af016a 0x266010889f0046 0x258c040c9810101) (w 0x2be39c873b0db2 0x6f42e385bd00d5 0x232c052800d0042 0x264052c88f0046)) (q (w 0x2b9406886d68133 0x26443e40b5828a 0x1aa00cc019009e 0xbaa027c00d0042) (w 0x49c161800f050a 0x42c012406b801a 0x702012c00d074a 0x3414f4099801a)))) (q (q (q (w 0x2f600682a08173 0xaba063c00d1739 0x3408c40cd801a 0x37600680fe81a3) (w 0x43a071c00d020d 0x3408d40e7801a 0x3be006829481d7 0x25fa078c00d0365)) (q (w 0x3416540f5801a 0x3e600682cc81ef 0x28f207ec00d049d 0x3413c40ff801a) (w 0x41e00682e0820b 0xbca084c00d1269 0x343f6410d801a 0x4460068228821f))) (q (q (w 0xaca003c00d000d 0x345cf4115801a 0x46600681ec822f 0xc9a08dc00d0605) (w 0x3406b411d801a 0x486006836281af 0xd62091c00d05ed 0x341bc4133801a)) (q (w 0x4ee0068386826f 0x18fa0a0c00d072d 0x341054149801a 0x54600683a48297) (w 0xeda0aac00d0751 0x341f0415d801a 0x59e006821082cb 0x10320b4c00d07e9))))) (q (q (q (q (w 0x34215416d801a 0x5e6006842c82eb 0x11020bdc00d087d 0x34226417d801a) (w 0x60600682f882ff 0x1262018c00d0061 0x3425f4183801a 0x62600684e6830b)) (q (w 0x90a0c6c00d09d9 0x342834199801a 0x67600683388337 0x142a0d4c00d091d) (w 0x3415b41ab801a 0x6ce0068a8e8363 0x125a0dbc00d0545 0x3408541b9801a))) (q (q (w 0x44e00681128217 0xfea0dfc00d08b9 0x342e341c1801a 0x6f600681bc8387) (w 0x4a0e2c00d0561 0x340984013801a 0x71e00685608263 0x6ea0e4c00d0ac9)) (q (w 0x3415a41bb801a 0x6d600681b4839b 0xdd20e8c00d09d1 0x342b641d3801a) (w 0x77e006821883bb 0x6ba0f0c00d0cf5 0x3405641af801a 0x7960068244815b)))) (q (q (q (w 0x5ca0f6c00d042d 0x341314173801a 0x7ce006846683df 0x9a024c00d0091) (w 0x340434027801a 0x17146ee802c801b 0xb60de81c503ba 0x21e0de81c5009d)) (q (w 0xcc40e78aa70435 0x18142848cc2839f 0x73c15f8a7d00d6 0x6f40e281dd0662) (w 0x26f43f3872d0e7a 0x21c0ef86210fb6 0x234c41581c5005a 0x6405f88ad1172))) (q (q (w 0x1ae064827f0b26 0x21e46981b91a19 0x1ac45c882b003a 0x234a00ec8d50032) (w 0x20ac46b806b836e 0x9fc00e88b9025e 0x2eaa00ec0c90032 0xa342a340bf90c6)) (q (w 0xcd45f7831d0c0e 0x18cc0eb8c6113f6 0x1f743f987e70e5a 0x73e30e87db125e) (w 0x1f743f980b714c9 0x165c3c741dd8c3a 0xc740ee86811d76 0x359c39685e91dd2))))))) (q (q (q (q (q (q (w 0x18cc19887e70fba 0x234c447812f0c3a 0x15cc246858d005a 0x22b400c88b90b26) (w 0x3242c688d30006 0x235a016c82b003a 0x842b98001039e 0x32c02b8028839f)) (q (w 0x7042c0813d015a 0x6e418483311172 0x2fc45640298032 0x6e418483310052) (w 0xb40eb81cf11a6 0x32400c801d1056 0x6600c88b8803b 0x359c189831d0b49))) (q (q (w 0x16e4027402996d2 0x24c2016c1bd038a 0x42c0d180e10182 0x6546d88813088e) (w 0x18c46cb404f89f2 0x1424295866f07ca 0x444834005800a 0xcc418d80051262)) (q (w 0x15e198804f108a 0xc6c18880b117a1 0x211402b840b174a 0x4bc198802d009e) (w 0x24bc3f3872d0e7a 0x22b4049861f0fb6 0x8400080190006 0x8c46980c91056)))) (q (q (q (w 0xb202bc01d1196 0x14244988011120e 0x15c46a88ed063a 0x1f9c3ed872d125e) (w 0xcc445680930c3e 0x234c0008003025e 0x64465882b0046 0x7601080c9003a)) (q (w 0x13242f485e70075 0x76c58e402d89b2 0xc4c18e80df00d2 0xee1988c05182a) (w 0x7202bce9f001d 0x245405140698502 0x3c284846b0876 0x113c6168b4111da))) (q (q (w 0x9c45c78805032e 0xcc43ba8cad0e5a 0x235409e88d503ae 0x2cfc20185c10386) (w 0x24e00c806911a6 0x2bba034c06900f1 0x24c447806903ae 0x104c4694069803a)) (q (w 0x4e403488cb0046 0x10240524069803a 0x1a409788d711a6 0x7600c801d091a) (w 0x1a644f869d04fd 0xc0444740798042 0x235c348818b121e 0x234c01188cb00f2))))) (q (q (q (q (w 0x227c00e88ad0006 0x4a00cc0210032 0x2a94102814f08b6 0x179c0ee84d91d76) (w 0x1fcc4ad8d67063a 0xc4c0b840138c66 0x1f9c36f873d063a 0x6443e401d8c3e)) (q (w 0x1e60e18d0c8033 0x22ca037c06f1141 0x55a049c8af0002 0x42c0ca80ad024a) (w 0x20c2052c1c50147 0x62058c82d0002 0x52400c401b8036 0x3062ad88b8817f))) (q (q (w 0x123409780cb91a6 0x326c00d40df91a6 0x394c6f4800481c3 0x7943578325001e) (w 0x3bc09b81b1001a 0x13e421d40058032 0x323c1888509108a 0x329c5c7888f02e2)) (q (w 0x1cf419b8ba501c2 0x1441587e70dbe 0x6c30e87db125e 0x234c06f88d50192) (w 0x20a002c8d3025a 0x182c4dd845b09b2 0x394a041cbe30d52 0x3bc09b81b10d5e)))) (q (q (q (w 0xc945b980df8032 0x640d8800d03ca 0x389c72e805681c3 0x9c41f3881f100e) (w 0x2e9408080131b62 0x1d6c3ed892f066e 0xc7c40b88290fca 0x1f741898573063a)) (q (w 0x18743f3873d1656 0x38400c80c90062 0x20a009c01b0182 0xa202bc01b0ae6) (w 0x15c37d84870696 0x1d14387895b0e0a 0x31ac38586eb01e2 0xc4c18e85730dbe))) (q (q (w 0x1f9c39e8b2b0fba 0x6c06480130c3e 0x15e18f80648027 0x4c0d881490216) (w 0xd32041c019091a 0x384466b83131c7a 0x1b7c04180b1063a 0x32430e87e70e7a)) (q (w 0x1400980210036 0x4e18f8846800b 0x1c2c0808c3519ad 0x2f8c0a586fa8107) (w 0x2f2427e8af101da 0x335c1a886d70db6 0x6c03685730106 0x234a041c70b0dd6)))))) (q (q (q (q (q (w 0x107c3994005800a 0x67c1ef83e30506 0x12dc59284a1008e 0x614007852d0306) (w 0x27640a0800d03a6 0x20ac05f81371626 0x2a401880ef02ca 0x11e00d80190366)) (q (w 0x40c060c6970241 0x1400c80471056 0x24bc1548110808f 0x285c36a802f04ee) (w 0x1c446b81451656 0x223c0b280d900da 0x232c46a88b9017e 0x640d98b3f0062))) (q (q (w 0x6c02380c9000a 0x22e45c8888e805f 0x2cfc064801b005e 0x11c00c80050366) (w 0x37c2ac852c805f 0x3bc09b89d903a6 0x1c3a023c0190062 0xc4c08084d90106)) (q (w 0x24bc19a8337063a 0x32403681450daa 0x11c4158b3f111e 0x6c054862b031a) (w 0xc446580bf01b2 0x343446a8d0f11ae 0x1401780190366 0xf042ad806e800b)))) (q (q (q (w 0x22b401088d504fe 0x227a017c0051172 0x2e8c40189630b62 0x22e445685150042) (w 0x841634047800a 0x16cc06c815c80e3 0xbc023806f0162 0x22b445c85150042)) (q (w 0x31a017c019000a 0x133c5a8804781b2 0x6cc44f827f08ae 0x8445c8515005e) (w 0x6400288ad01de 0x1403a88ac805f 0x20e0d883d880eb 0x6407780211042))) (q (q (w 0x1445680750da6 0x20a438b805080eb 0xe141c0895b018e 0x1ffc18e831304e6) (w 0x3bc5d18973031e 0x9fc22b801b0062 0x22b40d98b3f111e 0x64010889f000a)) (q (w 0x640d9822280a3 0xbe017807500a2 0x8446a805f0781 0x744574051800a) (w 0x7600d802f000a 0x7402fcaa3112d 0x17c34e8021000a 0x76002802100a2))))) (q (q (q (q (w 0x74049804d00e1 0x30ca00ec0050042 0x2dbc44784931232 0x640d9801b167e) (w 0x144568457005e 0xc4465801d0192 0x6ec05e40058032 0x38c0a4401981d6)) (q (w 0x7340f78019001e 0x714328401b81de 0x86093811c803b 0x7140838113003a) (w 0x26640108d9e803b 0x41c099811308c6 0x7600e8021838a 0x387c3cb85ff0349))) (q (q (w 0x6d4118402f952a 0x37406b80cd060a 0x60a018c1e1001e 0x6c40e98b0b0c96) (w 0x3dc59281ca80a3 0x17e006814901ce 0x5c2038c0050362 0x1b7c39e8337194e)) (q (w 0x323c03ac61f0fce 0x1d441c78b948153 0x15f461486ab03fe 0xd6c638856b0b76) (w 0x1f243b18f4f0bd6 0x335c03a85290a42 0x1f7447b8a1717ce 0x1d6c3ed892f137a)))) (q (q (q (w 0x2cac36f8c6b0fca 0x1d630f87e70e7a 0x3c058c1bb0199 0x3c07580b0817b) (w 0x2f60df80bc8163 0x327a058c17b0161 0x52205fcce71a8e 0x3260e181ef037e)) (q (w 0x43436b87970101 0x35e00288c28103 0x199c34b81c30c55 0x194c21740dd8196) (w 0x2b2a06fc8ed0ffe 0x194c38b8383081e 0xd542b58313063a 0x37e319816301be))) (q (q (w 0x2f346a98d8d1b45 0x70c33f84630cce 0x130431240e1800a 0x32c456887d01c2) (w 0x72200dc8ad0036 0x1eec53640e18216 0x2041aa8e251912 0x2ac4a780af1476)) (q (w 0x15ac447889f06aa 0x384415864d0662 0x6c06b8155017a 0x70c06e88ad010a) (w 0x22b4064887d0196 0x32c01188cb0196 0x2114268802e8103 0xbe042888f113e)))))))) (q (q (q (q (q (q (w 0xc600681d30061 0x32c00d802f01ad 0x7bc018401b8102 0x6e00d88b8805f) (w 0x164018c1151055 0x16600280cb0036 0x126c1bf85750589 0x75c021408183ae)) (q (w 0x64c43e81a1171e 0x6e40cc814102a2 0x8c46581151056 0x10e002801b0196) (w 0x2be00281b90061 0x26340a383a3096d 0x185408c80c7001e 0x1782040c1c70102))) (q (q (w 0x4640668bd90132 0x2c5a04cc00501ce 0x3c1be807303e2 0x2046bc81e70132) (w 0x15ac02c8667038e 0x45441581991186 0x32c01188cb0662 0x18ac34b80050036)) (q (w 0x6c02180af0cce 0x17c43e40438196 0x2bc08a882b0086 0x14065801b0cce) (w 0x172c07f4043911e 0x141d780598046 0x6a02fc0cb0036 0x14021805f0062)))) (q (q (q (w 0x75c2a2401b9172 0x6e00d88ac8087 0x17e46a8a4111a5 0x1ce0e681e90161) (w 0x8c00d87f11195 0x1a140e840818196 0x227c415887d03e6 0x1b1401f81908133)) (q (w 0x96c3c483dd0dce 0x12540258ec90872 0xe2c0558e611a9a 0x223c5b782d5064a) (w 0x3bc3428073108a 0x235443e816d0ad6 0x8c28988c31196 0x2ec04080990386))) (q (q (w 0x1400d80cb091a 0x6c24680bb113e 0x199c060882a807f 0xfc70a801a8097) (w 0x3ec11f805a80e7 0x223c5b78e85017e 0x232c43e856b0d0a 0x6c289848d1186)) (q (w 0xfc31980cb0046 0x227a01fc00500e6 0x180451b405b95f2 0xc6c1018a470a96) (w 0x10c31d85e90bce 0x34ca021c33103ae 0x1ce0918f1108aa 0x20600d86f711a9))))) (q (q (q (q (w 0x9fc03385dd0ec5 0x1b644b189bf1dc2 0x1ce439d8b93125e 0xc443858b2b0e6a) (w 0x19e18d851301b6 0x9fc040855b1141 0xc7414440818036 0xfb43ed892f163e)) (q (w 0x1fcc31987e512c6 0x6c289861f0fba 0x21fc07780828133 0x6c04c882d026a) (w 0x50a041c08108e2 0x30c44e58a8900c2 0xc4c36f89930e16 0x144c47588051002))) (q (q (w 0xf3a055c337063a 0x6c28980ab0ff6 0x20e040803f0106 0x26445084cf1c3d) (w 0x20604080830c66 0x31a041c00502d9 0x20aa04cc4850c2a 0x9a40be40ab8226)) (q (w 0x1cc465804310fa 0x15c428981b90132 0x211441580050046 0x21f2021c0ab0106) (w 0x8c2e58135031a 0x6c46a8043000a 0x522021c081007e 0x3b8462640738366)))) (q (q (q (w 0x1e7c47189bf0107 0x1b7c6888061125e 0x304c2ee8a890daa 0x364098832500ce) (w 0xe3406d887d00e6 0x23540b688450fe2 0x144c24683af1196 0x19e00281390046)) (q (w 0x10c033809b111d 0x10e040803f0036 0x10c326804b0101 0xf94205807e8097) (w 0x21ec06889e314b6 0x5a2033ce15174e 0x8c33380670d2e 0x21ea033c01b0c9a))) (q (q (w 0x1ce70a8871008a 0xc7c41c80451085 0x1fe0688148808b 0x19c03981b3008a) (w 0x8c01f801b0096 0x30a01fc0430102 0x6e00d803f00b6 0x231a01fc6151991)) (q (w 0x10e00288c51136 0x50c16c806d0721 0x116618845f1c6e 0x24a200dc01b1171) (w 0x12e23181130352 0x16e456819d1055 0x2345b480b707a9 0x18743ee88f70fe6)))))) (q (q (q (w 0x19e319833102c6 0x59c41181c50b0d 0x210c025883c80db 0x1b403384dd063e) (w 0x35c02d88d50036 0x19c06b404b8036 0x1cf4497831d011e 0x12c30e87e70fb6)) (q (w 0x12e00d805b11aa 0x2e9a02dc05b11a9 0x1372033c87502ce 0x1b600d8167013e) (w 0x19c036809f1045 0x12e00d804b00b6 0x7140aa81950049 0x12841ce8048804b))) (q (w 0x1dc52f815b0aaa 0x71c0078de9024e 0x186460a827103c2 0x24bc3f3873d0662) (w 0x6c0e2861d0fb6 0x93 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,8120885333),(2,229),(3,3099179116718851145732),(4,17114521721),(5,5172631011987444854845690914996372),(6,118210252169369),(9,136349911851128),(10,631424683969849693662709219448),(11,7221340040619258124874819477733385),(12,959367887646138408),(13,1835135),(14,1008924528326418472),(15,139102516093015),(16,968391028410359848),(17,2040039),(18,123705595469864),(19,118211795853465),(20,4686036011202946514990),(21,9445881507353959047313),(22,4686036005705455738965),(23,968375087236587560),(24,1026904284434448425),(25,110510717607976),(26,563016480384950313),(27,123700830175304),(28,51680737566727),(29,435582533688790562685583563201794988638233),(31,8412674674295361929348),(32,900789202827526216),(33,136353804157028),(34,846849524656134796579587694611),(35,12349489173),(36,626467181045819332541706330152),(37,959336547739156504),(38,17114792148),(39,6490997540652181024020465321492521),(40,67103315993887754987683881),(41,77077322994643010936012920),(42,9408960997607634829460),(43,702630819491946582),(44,1121521664963846185),(46,423386197419827220),(47,16644014167),(49,109961632784456),(50,702630819223224348),(52,14228119639),(53,140202833289336),(55,136353669955668),(56,1144032515134267433),(58,314473343711200124495546621977),(60,139104932864040),(61,13909408029364816633881),(62,557138911994466112874610090025),(63,117110337888413),(65,871539107576426622645785133072),(66,16711753768),(67,139103321661560),(69,8523409190180961329192),(70,114861087508187283341484109),(72,47834460299289),(73,1117010369560166486),(74,58488567370781722805068252762610262041),(75,117658214178902),(77,9186915445704866734105),(78,732885892211961196177545904134),(79,14295687321),(80,86441664432639502880841745),(81,8302003208254789984296),(82,1013428124195692584),(83,14295687192),(84,115457101791179046073475097),(86,1013411081765462152),(89,819724409534857270),(90,240188176051490178850107752454),(92,12349489316),(93,14362312789),(95,4612140935872332275785),(98,77078208447365200573833257),(100,1121514516997447720),(103,5192928284126414216180811918114972),(104,14295474325),(105,123709353599123),(106,4612140935321771155529),(107,100),(111,314474552710833740865614716983),(114,1008875593884500054),(119,1499315),(121,1008874494372872279),(122,819739254820864054),(123,12349530276),(124,16711606436),(126,136901949841558),(127,16712007833),(128,945824578020953225473837973548),(130,16711606405),(132,107606942560389981992034372),(133,10537345173),(135,16845832340),(137,14295441557),(138,1026874047126118425),(139,117110337847453),(140,12349489285),(141,120960709206173),(143,1026889992394014806),(144,17181909145),(151,8456708182),(153,120960709206169),(154,8523538487),(157,9335183005970855198870),(158,1278077),(166,70125999554378543873982599),(169,2064540),(170,12349317267),(176,9445746396616157536401),(177,4686022490508392587311),(178,140204713124023),(179,123709488275613),(180,17181909175),(181,1148536116775346377),(185,9408960974515474677800),(186,117110337847449),(188,8412674679794329395332),(191,140204444491959),(192,14295408774),(195,140204444491995),(196,55615199933282455378272285),(204,968384433152589977),(205,1013427027905683609),(211,7261414630130764430353781572075593),(212,123709756711065),(213,126037305659649701846884420),(214,66526963753015),(215,1013420427614298152),(216,12416639129),(217,16711622839),(218,11611185192),(219,140204444491929),(220,16711622809),(225,16711622696),(226,12416393256),(229,1026915284114505769),(230,12416639016),(234,959379434061930649),(236,4612231007314452742169),(237,255041339906525182220868722709),(239,1049439878515859496),(240,101165338501160),(241,36573326808598356523671596),(244,100616522227752),(245,127005875298344),(246,12282339368),(247,118209782013992),(266,68727597359129),(270,13208364209364797939719),(287,563003285842878534),(303,139104932921569),(304,1148544363515273416),(320,8120623129),(332,1148541614467227795),(334,77380661434349924204077238),(387,125354795573348),(390,544987237797314615),(420,119998505633616958197014537),(494,224306412503116),(507,106390084357097981033021516),(539,792310944914547797315796959249),(598,311998672632262977016475885576),(678,4686022494356817502249),(704,1121514518138265747),(707,1013427026496037017),(723,210015244730455),(735,128108608430120),(741,1049465172316979241),(748,193522435891291),(827,2064413),(831,136902688047144),(848,216055242866692),(851,15384953880132746117139),(862,153941829034025),(867,216057927548972),(878,3514649),(879,3547417),(883,3547423),(896,216195324652494865),(898,3547433),(901,217707194990636),(904,224854020571180),(918,3547447),(919,21475229743),(926,3547457),(937,1585335794821341201),(943,68725987008597),(945,217709342736460),(954,20804198438),(962,6957178486075989373994572802785353),(966,1148557009912365228),(977,20804198450),(981,14056905429558061867081),(988,3481959),(1002,1148541615004664012),(1017,3416445),(1022,9445881522747390509238),(1062,3579060203603099983897),(1079,227055661408311),(1136,141304358969468),(1147,3416421),(1152,3383639),(1155,11437260579116341862404),(1157,2547993),(1175,3383679),(1176,1040453574142926980),(1180,1261054626854281224),(1196,2941271),(1197,3416405),(1201,3514721),(1210,123705863905405),(1218,3320765255823988736044),(1228,121510330744989),(1233,1013427027636887685),(1238,140200551833772),(1245,544975689837912084),(1246,3383655),(1257,436899747228794935),(1261,1126026365982359730),(1265,959379434061930644),(1295,127242136018327898786463769),(1298,53332153065545),(1318,18790686725),(1325,120410818715796),(1329,1126024165952250003),(1334,1842126184927272985),(1348,218254266122244),(1349,16644038743),(1359,7859141725703172726920),(1379,3800466178930859647044),(1390,51680737665043),(1408,11474091009171993600017),(1414,12618969118932506058807),(1426,17047216301),(1436,118209782145156),(1441,53332488675383),(1457,8120377364),(1460,572025880273731646),(1463,117661166788679),(1478,117659959222405),(1479,9664077865),(1490,8523817008),(1499,140202699579596),(1504,140204713124045),(1538,3394583749619435642900),(1540,1720497661725851710),(1543,13208332683067693391913),(1546,21475287088),(1555,14094708658021262041135),(1560,153934379556871),(1565,1585335794821406800),(1567,1720444884831576111),(1571,13134536697925339521029),(1585,1878069770868924493),(1594,66522131365896),(1602,1612464595372122159),(1622,463904850171002921),(1632,13208332683068297371689),(1642,8191322758107861549202),(1651,13134644785966536564809),(1665,8302034749398522790045),(1670,139104932864184),(1671,140204444491960),(1694,193520556761168),(1714,68725987041367),(1715,572025880273862718),(1731,968375087236694163),(1756,140204444549345),(1801,140204713124024),(1813,30829748465705265861550086),(1829,123709689569481),(1870,1139534415213011092),(1881,1540287703248683081),(1891,9150287690829337993309),(1934,1396172513494884393),(1951,1697926885419704361),(1982,110629920931005530200457254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x136c28480a104f9 0x1b1c08489310e26 0xc6c188835503c2 0x22c60a888f184e) (w 0xcc444f8049108a 0x1f9c373872d0e7a 0x24bc3ee88f712b6 0x71406b861d0fb6)) (q (w 0x20ac025801b004a 0x17f4604402591aa 0x460088c471262 0x1cb4198831b120d) (w 0x227c008861d0fce 0x3cfc465804f108a 0x1f9c39e83310036 0x1f6c49787dd11ee))) (q (q (w 0x9441580d70c3a 0x4645688d50096 0x20ac0e2802f10f9 0x199c038887c804b) (w 0x22b400880251056 0xa404689848023 0x2da461f84190a42 0x23dc19b8ba51ace)) (q (w 0xc7418987db125e 0x18cc30e87dd0fe6 0x46008802581ae 0xa600d808711a9) (w 0x4e00d80a50025 0x3fc0ef80ad0279 0xa400d81c50026 0x1263d586548027)))) (q (q (q (w 0x6e42e589750331 0x6c469802301fe 0x20ac00280130052 0x2a2008c011115a) (w 0x7ac4ed401380ea 0x11ac0958d870276 0x7bc0f68119001e 0xa600280ef039a)) (q (w 0x21f2025c2810021 0x2354456804b0052 0x24bc06b80130053 0xebc01b861f0fb6) (w 0x12e01280110036 0x36474e8013113d 0x6c46a80291376 0x24bc008888f115a))) (q (q (w 0x35c025861d0fb6 0x17440804013804a 0xb43f988050caa 0x3c742a687250e5a) (w 0x1ce2012c3310c66 0x12401d85d3143e 0x18cc06b80df02c6 0x92014c0110662)) (q (w 0x21f2012c31d0626 0x59c064889f0052 0x1e446a80231196 0x22b4042888f0036) (w 0x235409e801311a6 0x6c00988d300f2 0x75c5808f1c8053 0x58443e8b8f1026))))) (q (q (q (q (w 0x232c34984f902d2 0x2c9407e402d8046 0x41407c8b390396 0xb446a802510fa) (w 0x35c3338167113e 0xcdc00880231196 0x22b400d801311a6 0x1a9a012c0050052)) (q (w 0x1a84147845b02be 0x24e401e838f0e96 0x1b746238cc1181e 0x1cac07488f70f72) (w 0x3c7401b87250e52 0x5a42e5887d075e 0x232c2b5869304be 0x211433b80050046))) (q (q (w 0x35c19b8029004a 0x4c469801b0022 0x2740308c748023 0x38ac3a880451512) (w 0x240438287110e16 0x1f9c36f8c310fb6 0x4d400840138c3a 0xa65458010804b)) (q (w 0xb1439688050b4d 0x21f40eb86310662 0x13c40b481c30cc2 0x232c00886931a1a) (w 0x6e00d80290046 0x235418f81171089 0x21f40d980ef0036 0x440348029004a)))) (q (q (q (w 0x6e30e882c8023 0x960e181c51059 0x6b445a8587060d 0x71408f88c90002) (w 0x240218011000a 0x4400288c51192 0x10c10a8005104e 0x231443c88c90012)) (q (w 0x20c2014c011000a 0x94016c8230012 0x3df2012c011038a 0x4bc469403b8022) (w 0x20c201ec05f0022 0x7600888b3003a 0x208c0ba82850581 0x94059801d0012))) (q (q (w 0x44016401d8022 0x5d40f0803e805b 0x17201fc005038a 0xcbc28a89d302ee) (w 0x2b7452680068087 0x10c437805d0daa 0xcbc00e40078a2a 0x7600885430166)) (q (w 0x1bc2678c6307ed 0x1cb43ee803d003a 0x18743f289630fce 0x15a00ec0110052) (w 0x10e008802d035e 0x116008858700ad 0x24c0c480a300c9 0x10c020804500de)))))) (q (q (q (q (q (w 0xf4016801d01ca 0x234c00880250052 0x4cc1308504803b 0xf2010c0270042) (w 0x44059801d042a 0x964cc811a803b 0x1cac63189630129 0x76a013c4cf0e4a)) (q (w 0xc4c0138775063a 0x9e267832f180a 0x20aa00ec01d11a5 0x740d688b9035e) (w 0x1060d688b88053 0xa440f81c50b0e 0x4400e800300de 0x24043f3872d161a))) (q (q (w 0x4f400e861d0fb6 0x1ea014c87d007a 0xa443e861d0006 0x76469801d007a) (w 0x5d2014cec71685 0x1160e6804381de 0xb4022802f0125 0x298a016c011039a)) (q (w 0xbe0c0800f021e 0x1160e680431055 0xb4022800300dd 0x2d8a001c011003a) (w 0x3bc0e68003008e 0x4446b4003803a 0x26b40da80f6803b 0x6401781e905aa)))) (q (q (q (w 0x234a00cc1cd01de 0x4409740038006 0xcc0a6800e805b 0x34c52d89e31346) (w 0x20a440b85bf01a2 0x102017c1ad1172 0x4001802f035e 0x400f88d5027a)) (q (w 0xce00f8152805f 0x21f4000802f02de 0xfa017c01d005a 0xbc00e80010226) (w 0xc7467381e2807f 0x181414685250a3e 0x235419787a3061a 0x140008827003e))) (q (q (w 0x1f9c3ee872d11ee 0xb401f881f0036 0xa0443e802f003a 0x5ac012401b90fa) (w 0x1b5401c8142803f 0x1e28a800710de 0x200dc01b11a5 0x442b888d10032)) (q (w 0x6d405c4001800a 0x7ac16a801d135a 0x73407780030002 0x562000c8d30036) (w 0x40e1889f0226 0x8c01088ac8007 0x70c709867f1a1e 0x2fc3c28eb28033))))) (q (q (q (q (w 0x11544478a251aca 0x15ac2468b8d02f2 0x22e406b80050022 0x235400c88cb1a1e) (w 0x70c011867f1c26 0xc44f8001003a 0x2354085813c8007 0x40e1801d1c26)) (q (w 0x6600081c302b2 0x160409381e1001d 0x6400080850386 0x22e43af80ba801f) (w 0xc0078019915a 0x400e81c31a1e 0xc0ef862c8007 0xe41580010386))) (q (q (w 0x2a007c8e10c55 0x3c00e400b800a 0x1ff2007c0010386 0x1e345e0822d176e) (w 0x2c06880628037 0x1c44340218272 0x19fc00188710042 0x3c00081c3003a)) (q (w 0x8468788888043 0x400e81c30cfe 0x8404288848043 0x34409e40218002) (w 0xd22005c1390016 0x12b43b181a712b2 0x22b45b7823f144a 0x232c2b580bf0016)))) (q (q (q (w 0x441d780231186 0xc00e800f000a 0x22e2005c0210002 0x74005800f9a1e) (w 0x2e44f80010386 0x14000868d0035 0x7400580bb11aa 0x174c0ed80b48037)) (q (w 0x16642cd8049076a 0xf742f68635043a 0x29b461d8c850f9e 0x1b5c3cb87b50626) (w 0x232a010c1ab0e6e 0x6c01188c3004e 0x1400180010016 0x2b1c010402590fa))) (q (q (w 0x3541aa88cb0ad6 0x21f400884cf01ae 0x70c011801b004a 0xe00580030002) (w 0xc0e1800f0039 0x5540b940038002 0xc00081c301f2 0xc00e816502a6)) (q (w 0x48441540018002 0xe00e803d11c2 0x2e004801f1121 0x2c46981ad1159) (w 0x2404b400b913e 0xa2007c01d11a6 0x2c00788b9035a 0x2e45c801d0006))))))) (q (q (q (q (q (w 0x1d4c69e85d9086d 0x1f9c39e831d0626 0x2cc30f87e512c6 0x1764041400f8022) (w 0x102c00785151a7a 0x20dc52d81d507ca 0x3d43f2831f12c6 0x2cc40e88710c3e)) (q (w 0xc45c800b10fe 0x2a7a005c011113e 0x32b45c781930112 0x21f409e8001065e) (w 0x223c41588cb0372 0x227c001800b0046 0x6c4021889e8007 0x340a001c82b0006))) (q (q (w 0x6a40cd8e4b0faa 0x22b2005c88f032a 0xc00580330012 0x74001806b003a) (w 0x1c02001c89f1056 0x452004c00104f6 0x21f2005c001000a 0x22e4001800b000e)) (q (w 0x2e642803a800f 0x1cf40058201002d 0x26f43ee88f70fce 0x2e000861f0fb6) (w 0x186408a81d900bd 0x3e00280010006 0x1c443e387490015 0x1f9c39e8c850d8e)))) (q (q (q (w 0x2e30e87db137a 0x2c00982730e5d 0x1cf418e81430626 0xc30e87e70dbe) (w 0x4e0b7800b8002 0x1c45a80f30576 0x14008800f01ca 0x5c18f883e802f)) (q (w 0x4400780e501e6 0x234c0b288d4801f 0x6cc03f813c802f 0x1c007801711a6) (w 0x85402f4007803a 0x1dd200bc619001f 0x232c0eb813f1216 0x234c029802301b2))) (q (q (w 0x4e443e8037002e 0x4003801d0006 0x1400588408007 0x234c02f8013063e) (w 0x5fc15d88c3006e 0x14003801d0006 0x234a001c89f111e 0x20ac097800780b2)) (q (w 0x2e0088001000a 0x22e400183af035a 0xc1d7882b000e 0x452003c001000a) (w 0x22e40018007109a 0x17a003c0050002 0x29c43e4013806a 0x45430c8012802f))))) (q (q (q (q (w 0x22e444f8007002e 0x4e00280010006 0x454009809b11a5 0x22e444f8007002e) (w 0x1e00280010006 0x6dc469807d00bd 0x235c415800b0352 0x2e0008011075e)) (q (w 0x2c30c800f025d 0x189a005c01110fa 0x1401186910b96 0x27c35e400f8002) (w 0x18843f386df0016 0x235c44f800f11a6 0x40038003075e 0x1e23880038022))) (q (q (w 0x32b2005c01d009a 0xcbc09e8193171e 0x2c01188cb0002 0x172c46a819910fa) (w 0x8c0dc80ff1c26 0x14000801d0016 0x462468030801f 0x3c45c80050002)) (q (w 0x3433e8050801f 0x409080c50252 0x22e400280010022 0x3600e800b001e) (w 0x33c14c860d19a9 0xa742e5801500aa 0x1a440db86190046 0x36e468781b30a62)))) (q (q (w 0x4005801d001a 0x64002c005000e 0x1445640078006 0x740db882a800b) (w 0x204a006c0070016 0x24400488450056 0x743488187001a 0x14003800b03ae)) (w 0x8c46580030002 0x5fc43e40018016 0x4003800b003a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h108 h120 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z181,Z4063,Z181,Z181⟩,Z1220,Z2152,Z3252⟩,⟨Z489,(R u30 (R u21 Z1455 21) 30),Z2375,Z3512⟩,⟨(R Z718 u94 94),Z1770,Z2579,Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,(R u101 Z1987 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u15 Z308 15),Z4121,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1282 u81 81),(R (R Z2221 u108 108) u123 123),Z3319⟩,⟨Z541,(R u30 Z1519 30),(R u15 Z2398 15),Z3570⟩,⟨Z883,Z1808,Z2623,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R Z2035 u56 56),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2329,Z3385⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u15 Z1573 15),(R Z2434 u79 79),Z3632⟩,⟨Z926,Z1845,Z2687,Z3811⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,(R u85 Z1156 85),(R u57 Z2083 57),(R (R Z3207 u94 94) u122 122)⟩,⟨Z466,Z1423,Z2354,Z3460⟩,⟨(R u15 Z621 15),(R Z1735 u33 33),(R Z2483 u108 108),Z3663⟩,⟨(R Z959 u17 17),(R u101 Z1891 101),(R (R Z2802 u117 117) u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z185,Z4105,Z185,Z185⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R Z3262 u123 123)⟩,⟨Z496,(R u85 Z1490 85),Z2382,Z3519⟩,⟨(R Z723 u94 94),Z1775,(R Z2588 u122 122),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3933,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z333,Z4125,Z333,Z333⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3325⟩,⟨Z548,(R u32 (R u15 Z1556 15) 32),(R u15 Z2402 15),Z3577⟩,⟨Z898,(R Z1813 u97 97),Z2639,Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),Z2048,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,Z2335,Z3408⟩,⟨Z594,(R (R Z1603 u79 79) u96 96),(R (R Z2457 u16 16) u44 44),Z3641⟩,⟨(R Z930 u81 81),Z1860,(R Z2694 u120 120),Z3821⟩⟩,⟨⟨⟨Z159,(R (R Z4046 u56 56) u120 120),Z159,Z159⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3227⟩,⟨Z472,Z1430,Z2361,Z3488⟩,⟨(R (R Z666 u69 69) u79 79),Z1751,Z2488,Z3670⟩,⟨Z970,(R u37 Z1906 37),Z2824,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z1017,(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z191,Z4111,Z191,Z191⟩,(R u57 Z1254 57),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3296⟩,⟨Z500,(R u32 (R u30 Z1503 30) 32),Z2387,Z3525⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),(R Z1788 u33 33),(R Z2593 u122 122),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,Z3105⟩,⟨⟨Z372,Z4131,Z372,Z372⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2304 101),Z3333⟩,⟨(R Z560 u79 79),(R u32 Z1560 32),Z2414,Z3602⟩,⟨(R Z906 u17 17),Z1819,(R Z2645 u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R Z2058 u120 120),(R u30 Z3168 30)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,Z2342,Z3418⟩,⟨Z605,Z1723,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3651⟩,⟨Z941,(R Z1868 u108 108),Z2770,Z3830⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,Z1182,Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨Z476,Z1440,Z2367,Z3496⟩,⟨(R u30 Z677 30),Z1755,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3694⟩,⟨Z981,(R u37 Z1911 37),Z2850,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1031,(R u37 Z1972 37),Z3052⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u121 Z1271 121),Z2211,(R (R Z3315 u96 96) u120 120)⟩,⟨Z504,(R u32 (R u30 Z1513 30) 32),(R u15 Z2391 15),Z3563⟩,⟨Z821,Z1798,(R (R Z2615 u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3949,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),Z2022,(R u57 Z3117 57)⟩,⟨⟨Z403,(R (R Z4137 u56 56) u120 120),Z403,Z403⟩,(R (R Z1340 u94 94) u122 122),(R u101 Z2316 101),Z3339⟩,⟨Z565,Z1566,(R Z2430 u79 79),Z3616⟩,⟨Z922,(R (R Z1839 u44 44) u52 52),Z2677,Z3789⟩⟩,⟨⟨⟨Z149,(R (R Z4030 u56 56) u120 120),Z149,Z149⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3187⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,(R Z1391 u123 123),Z2346,Z3434⟩,⟨(R Z615 u108 108),Z1728,Z2471,Z3656⟩,⟨Z946,(R u37 Z1875 37),Z2796,Z3854⟩⟩,⟨⟨⟨Z176,Z4057,Z176,Z176⟩,(R u32 Z1196 32),(R (R Z2141 u44 44) u58 58),Z3241⟩,⟨Z480,(R Z1446 u96 96),Z2371,Z3506⟩,⟨(R u30 Z691 30),(R Z1760 u97 97),(R (R Z2562 u52 52) u58 58),Z3712⟩,⟨(R Z985 u81 81),(R u101 Z1934 101),(R (R Z2855 u117 117) u120 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z182,Z4064,Z182,Z182⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2164 u108 108) u122 122),(R Z3258 u123 123)⟩,⟨Z491,(R u30 (R u21 Z1456 21) 30),Z2377,Z3514⟩,⟨(R Z720 u94 94),Z1771,Z2580,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u101 Z1988 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u15 Z309 15),Z4122,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1288,(R Z2222 u123 123),Z3321⟩,⟨Z542,(R u30 Z1525 30),Z2399,Z3572⟩,⟨Z894,Z1809,Z2626,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),Z2042,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z414 1),(R (R Z4144 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2330,Z3388⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1592,Z2435,Z3633⟩,⟨Z927,Z1847,Z2688,Z3816⟩⟩,⟨⟨⟨Z156,Z4039,Z156,Z156⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R (R Z3209 u94 94) u122 122)⟩,⟨Z469,Z1424,Z2356,Z3463⟩,⟨(R u15 Z622 15),(R Z1737 u33 33),(R Z2484 u108 108),Z3665⟩,⟨(R Z962 u17 17),(R u101 Z1895 101),(R (R Z2803 u117 117) u120 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u52 52),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z187,Z4106,Z187,Z187⟩,(R u57 Z1245 57),(R (R Z2169 u108 108) u122 122),(R Z3263 u123 123)⟩,⟨Z497,(R u85 Z1493 85),Z2383,Z3521⟩,⟨(R (R u15 (R Z745 u11 11) 15) u16 16),Z1782,(R Z2589 u122 122),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3936 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4126,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1316,(R u37 Z2285 37),Z3327⟩,⟨Z554,(R u32 Z1557 32),Z2409,Z3578⟩,⟨Z899,(R Z1814 u97 97),(R Z2641 u123 123),Z3778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),Z2050,(R Z3155 u117 117)⟩,⟨⟨(R u65 Z440 65),(R (R Z4150 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1370,Z2336,Z3412⟩,⟨Z597,(R u32 (R u30 Z1608 30) 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3644⟩,⟨(R Z932 u81 81),(R Z1865 u108 108),(R Z2695 u120 120),Z3823⟩⟩,⟨⟨⟨Z160,Z4047,Z160,Z160⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨Z473,Z1434,Z2362,Z3491⟩,⟨(R (R Z668 u69 69) u79 79),Z1752,(R u57 Z2490 57),Z3689⟩,⟨Z971,(R u37 Z1907 37),(R (R Z2829 u53 53) u56 56),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3914 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u37 Z1962 37),(R u121 Z2943 121)⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,(R Z1256 u17 17),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3302⟩,⟨Z501,(R u32 (R u30 Z1504 30) 32),Z2388,Z3546⟩,⟨Z814,(R Z1791 u33 33),Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2011,(R u57 Z3106 57)⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R (R Z1337 u94 94) u122 122),(R u101 Z2310 101),Z3335⟩,⟨(R Z561 u79 79),(R u32 (R u15 Z1561 15) 32),Z2416,Z3613⟩,⟨(R Z908 u17 17),Z1822,(R Z2646 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R Z2061 u120 120),(R u30 Z3178 30)⟩,⟨⟨(R u65 Z449 65),(R (R Z4162 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1384,Z2343,Z3420⟩,⟨Z612,Z1724,Z2464,Z3652⟩,⟨Z943,(R Z1869 u108 108),Z2771,Z3833⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R u32 Z1187 32),Z2135,(R Z3237 u59 59)⟩,⟨Z477,(R Z1441 u96 96),Z2368,Z3500⟩,⟨Z678,Z1756,Z2541,Z3707⟩,⟨Z982,(R u37 Z1913 37),Z2851,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u37 Z1974 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,(R u121 Z1274 121),(R (R Z2217 u108 108) u123 123),(R (R Z3316 u96 96) u120 120)⟩,⟨Z505,(R u32 (R u30 Z1514 30) 32),(R u15 Z2392 15),Z3564⟩,⟨(R (R Z824 u79 79) u96 96),Z1799,(R (R Z2616 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3950,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 (R u21 Z1081 21) 30),Z2026,(R u57 Z3118 57)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,Z1341,(R u101 Z2317 101),Z3341⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R u15 Z1570 15),(R Z2431 u79 79),Z3618⟩,⟨Z923,(R (R Z1842 u44 44) u52 52),Z2681,Z3791⟩⟩,⟨⟨⟨Z150,Z4031,Z150,Z150⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3198⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,(R Z1392 u123 123),Z2347,Z3436⟩,⟨(R Z616 u108 108),Z1729,Z2476,Z3658⟩,⟨Z954,(R u37 Z1879 37),Z2797,Z3858⟩⟩,⟨⟨⟨Z177,Z4058,Z177,Z177⟩,(R u32 Z1199 32),(R (R Z2143 u44 44) u58 58),Z3245⟩,⟨Z484,Z1447,Z2372,Z3508⟩,⟨Z710,(R Z1761 u97 97),(R (R Z2563 u52 52) u58 58),Z3713⟩,⟨(R Z988 u81 81),(R u101 Z1935 101),(R (R Z2856 u117 117) u120 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z183,Z4103,Z183,Z183⟩,Z1235,(R (R Z2166 u108 108) u122 122),(R Z3259 u123 123)⟩,⟨Z492,(R u85 Z1487 85),Z2379,Z3515⟩,⟨(R Z721 u94 94),Z1773,Z2583,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3931,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1995 101),Z3096⟩,⟨⟨(R Z323 u5 5),Z4123,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1296,(R u37 Z2278 37),Z3322⟩,⟨Z546,Z1553,(R u15 Z2400 15),Z3574⟩,⟨Z896,Z1810,Z2630,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3957 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2044,(R u121 Z3138 121)⟩,⟨⟨(R Z429 u11 11),Z4145,(R Z429 u11 11),(R Z429 u11 11)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2332,Z3390⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1597,Z2437,Z3635⟩,⟨Z928,Z1848,Z2689,Z3817⟩⟩,⟨⟨⟨Z157,Z4041,Z157,Z157⟩,(R u85 Z1159 85),(R u121 Z2096 121),(R (R Z3210 u94 94) u122 122)⟩,⟨Z470,Z1428,Z2358,Z3465⟩,⟨Z651,Z1749,(R Z2486 u108 108),Z3666⟩,⟨Z967,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z188,Z4107,Z188,Z188⟩,(R u57 Z1248 57),Z2170,Z3291⟩,⟨Z498,(R Z1496 u94 94),Z2385,Z3522⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),Z1785,(R Z2591 u122 122),Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3937,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z353,(R (R Z4129 u56 56) u120 120),Z353,Z353⟩,Z1317,(R u37 Z2287 37),Z3328⟩,⟨Z558,(R u32 Z1558 32),Z2411,Z3579⟩,⟨Z903,(R Z1817 u97 97),(R Z2642 u123 123),Z3780⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1128 u94 94),Z2052,Z3158⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1372,Z2340,Z3413⟩,⟨Z599,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3645⟩,⟨(R Z934 u81 81),(R Z1866 u108 108),(R Z2696 u120 120),Z3824⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z474,Z1435,Z2365,Z3493⟩,⟨(R (R Z670 u69 69) u79 79),Z1753,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3690⟩,⟨Z972,(R u37 Z1908 37),(R (R Z2830 u53 53) u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨Z285,Z4113,Z285,Z285⟩,(R u121 Z1265 121),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3312 u96 96) u120 120)⟩,⟨Z502,(R u32 (R u30 Z1511 30) 32),(R u15 Z2389 15),Z3547⟩,⟨Z816,Z1796,Z2610,Z3758⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,(R u21 Z1077 21),Z2016,(R u57 Z3111 57)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R Z1338 u122 122),(R u101 Z2311 101),Z3337⟩,⟨(R Z563 u79 79),(R u32 Z1562 32),Z2420,Z3614⟩,⟨Z920,Z1825,Z2675,Z3786⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,(R u21 Z1132 21),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),(R (R Z4163 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1389 u123 123),Z2344,Z3432⟩,⟨(R Z613 u108 108),Z1726,Z2465,Z3653⟩,⟨Z944,(R Z1870 u108 108),(R (R Z2776 u53 53) u56 56),Z3835⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,(R u32 Z1190 32),(R (R Z2138 u44 44) u58 58),Z3239⟩,⟨Z478,(R Z1442 u96 96),Z2369,Z3501⟩,⟨(R u30 Z681 30),Z1757,Z2547,Z3708⟩,⟨(R Z983 u81 81),(R u101 Z1932 101),Z2852,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z1985 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z293,Z4117,Z293,Z293⟩,(R u121 Z1277 121),(R (R Z2219 u108 108) u123 123),Z3317⟩,⟨Z506,(R u32 (R u30 Z1515 30) 32),Z2394,Z3568⟩,⟨(R (R Z826 u79 79) u96 96),Z1800,(R (R Z2618 u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),Z2029,(R u57 Z3124 57)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,Z1352,(R u101 Z2320 101),Z3352⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z1571,(R Z2432 u79 79),Z3619⟩,⟨Z924,(R (R Z1843 u44 44) u52 52),Z2682,Z3792⟩⟩,⟨⟨⟨Z151,Z4032,Z151,Z151⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R Z3205 u122 122)⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,(R Z1393 u123 123),Z2348,Z3437⟩,⟨(R Z617 u108 108),Z1732,Z2477,Z3660⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z3859⟩⟩,⟨⟨⟨Z178,(R (R Z4061 u56 56) u120 120),Z178,Z178⟩,(R Z1205 u56 56),Z2148,Z3247⟩,⟨Z486,(R u30 (R u21 Z1449 21) 30),Z2373,Z3509⟩,⟨Z712,(R Z1763 u97 97),(R (R Z2565 u52 52) u58 58),Z3715⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2923 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3895,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1010 u28 28),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z184,Z4104,Z184,Z184⟩,(R u57 Z1239 57),(R (R Z2167 u108 108) u122 122),(R Z3260 u123 123)⟩,⟨Z495,(R u85 Z1488 85),Z2380,Z3517⟩,⟨(R Z722 u94 94),Z1774,Z2586,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3932,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z332,Z4124,Z332,Z332⟩,(R u30 Z1305 30),(R u37 Z2281 37),Z3323⟩,⟨Z547,(R u32 Z1554 32),(R u15 Z2401 15),Z3575⟩,⟨Z897,Z1811,Z2636,Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),Z2046,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u11 11) u59 59),Z2333,Z3403⟩,⟨Z592,(R (R Z1600 u79 79) u96 96),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨Z929,Z1854,Z2693,Z3820⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R u85 Z1166 85),(R u121 Z2100 121),Z3211⟩,⟨Z471,Z1429,Z2359,Z3467⟩,⟨(R (R Z665 u69 69) u79 79),Z1750,(R Z2487 u108 108),Z3668⟩,⟨Z969,Z1905,Z2823,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3906,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z190,(R (R Z4110 u56 56) u120 120),Z190,Z190⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),Z3293⟩,⟨Z499,(R u32 (R u30 Z1501 30) 32),(R u15 Z2386 15),Z3524⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),(R Z1787 u33 33),(R Z2592 u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,Z1328,(R u37 Z2290 37),Z3331⟩,⟨(R Z559 u79 79),(R u32 (R u15 Z1559 15) 32),Z2413,Z3598⟩,⟨(R Z904 u17 17),Z1818,(R Z2644 u123 123),Z3782⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2055,Z3166⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1373,Z2341,Z3417⟩,⟨Z603,Z1712,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3649⟩,⟨Z936,Z1867,Z2753,Z3825⟩⟩,⟨⟨⟨Z163,Z4049,Z163,Z163⟩,(R u85 Z1171 85),(R Z2112 u97 97),(R (R Z3234 u59 59) u64 64)⟩,⟨Z475,Z1436,Z2366,Z3495⟩,⟨Z671,Z1754,(R u121 Z2516 121),Z3691⟩,⟨Z980,(R u37 Z1910 37),Z2849,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,(R u37 Z1970 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u121 Z1268 121),Z2207,(R (R Z3314 u96 96) u120 120)⟩,⟨Z503,(R u32 (R u30 Z1512 30) 32),Z2390,Z3560⟩,⟨Z818,Z1797,Z2613,Z3759⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u30 (R u21 Z1078 21) 30),Z2020,(R u57 Z3112 57)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2313 101),Z3338⟩,⟨(R Z564 u79 79),(R u32 (R u15 Z1563 15) 32),Z2425,Z3615⟩,⟨Z921,Z1831,Z2676,Z3787⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z3186⟩,⟨⟨Z455,(R (R Z4164 u56 56) u120 120),Z455,Z455⟩,(R Z1390 u123 123),Z2345,Z3433⟩,⟨(R Z614 u108 108),Z1727,Z2469,Z3654⟩,⟨Z945,(R u37 Z1873 37),(R (R Z2777 u53 53) u56 56),Z3841⟩⟩,⟨⟨⟨Z175,Z4056,Z175,Z175⟩,(R u32 Z1193 32),(R (R Z2140 u44 44) u58 58),Z3240⟩,⟨Z479,(R Z1445 u96 96),Z2370,Z3505⟩,⟨(R u30 Z690 30),Z1758,Z2560,Z3710⟩,⟨(R Z984 u81 81),(R u101 Z1933 101),(R (R Z2853 u117 117) u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨Z61,Z3928,Z61,Z61⟩,Z1039,(R u101 Z1986 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),(R (R Z4120 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),(R (R Z2220 u108 108) u123 123),Z3318⟩,⟨Z507,(R u32 (R u30 Z1516 30) 32),(R u15 Z2395 15),Z3569⟩,⟨(R (R Z827 u79 79) u96 96),Z1801,(R (R Z2619 u52 52) u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3952,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u30 (R u21 Z1085 21) 30),(R Z2034 u56 56),(R Z3129 u53 53)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3353⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u15 Z1572 15),(R Z2433 u79 79),Z3620⟩,⟨Z925,(R (R Z1844 u44 44) u52 52),Z2683,Z3810⟩⟩,⟨⟨⟨Z152,Z4033,Z152,Z152⟩,(R u21 Z1145 21),(R u57 Z2080 57),(R (R Z3206 u94 94) u122 122)⟩,⟨Z463,Z1422,Z2353,Z3439⟩,⟨(R u15 Z619 15),(R Z1734 u33 33),(R Z2482 u108 108),Z3661⟩,⟨(R Z957 u17 17),(R u101 Z1889 101),Z2799,Z3860⟩⟩,⟨⟨⟨Z180,Z4062,Z180,Z180⟩,Z1214,Z2150,Z3251⟩,⟨Z488,(R u30 (R u21 Z1452 21) 30),Z2374,Z3510⟩,⟨Z715,Z1765,(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2924 57),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
