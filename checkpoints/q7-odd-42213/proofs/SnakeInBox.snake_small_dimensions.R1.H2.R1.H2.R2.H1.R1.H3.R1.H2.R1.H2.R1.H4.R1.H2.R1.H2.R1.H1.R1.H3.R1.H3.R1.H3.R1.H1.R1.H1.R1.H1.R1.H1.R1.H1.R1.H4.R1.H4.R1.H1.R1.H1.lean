import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2695636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (lf 123705863938201) (lf 1859779) (lf 106993846205060452603936802)) (node (node (lf 1155085) (lf 10469900316) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 14832738445) (lf 62129856946225)) (node (node (lf 83418980840616371454885892) (lf 13087719478) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405043) (lf 990910679573217476) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 15301697636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95507501207548606221221916) (lf 6510321693) (lf 3408193))) (node (node (node (lf 4630585349) (lf 9663963152) (lf 4630585349) (lf 4630585349)) (lf 1859747) (lf 6912925767) (lf 131407143297191)) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 14966972615) (lf 1728691)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 103366241173668) (lf 122610110881943) (lf 3244301)) (node (node (lf 981886983818403986) (lf 16643981424) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956087) (lf 1008927826794610844) (lf 3457357))) (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 8412526040113556504708) (lf 663621) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 17046986878) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 7583965201) (lf 17114816699)) (node (node (lf 3691175943) (lf 15436636262) (lf 3691175943) (lf 3691175943)) (lf 100617260679318) (lf 136904298930389) (lf 3522845)) (node (lf 6375858209) (lf 140200551833775) (lf 8523604055) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 5436448837) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14295916691) (lf 141304358756543)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026805) (lf 14967070875) (lf 3178801)) (node (lf 6509830169) (lf 106115557105825) (lf 1585320401457348640) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 5704818693) (lf 59930162274341)) (node (node (lf 9887797121270329483268) (lf 1376419) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 5436465223) (lf 7584194609)) (node (node (lf 99516339626131) (lf 125356540198966) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 990910679573102740) (lf 3252619)) (node (node (lf 972865490711117960) (lf 139653278580836) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138605) (lf 6241755165) (lf 3547567))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 98531217821735768159698950) (lf 130857387475110)) (node (node (lf 96216999387271) (lf 15301640227) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 14966972559) (lf 17181909208)) (node (node (lf 1237015) (lf 12885819456) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 122609976533143) (lf 3358995)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 6510338139) (lf 3424597))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 10134659219) (lf 1376323) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 123159329751244) (lf 208915397443644)) (node (node (lf 100615582834835) (lf 1597552) (lf 100615582834835) (lf 100615582834835)) (lf 4228358203) (lf 1117015867454570708) (lf 3178789)) (node (lf 6375858199) (lf 1144019871287656622) (lf 123710025162959) (lf 3490145))) (node (node (node (lf 1677795333) (lf 11275567132) (lf 1677795333) (lf 1677795333)) (lf 97318121824393) (lf 7315497029) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 8043744303020015894674) (lf 1153061709118554302)) (node (node (lf 10330320810210796666888) (lf 14362173526) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124085) (lf 1810525) (lf 3391797)) (node (lf 18143888220177) (lf 1153027620231151776) (lf 141302345490649) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 117111747289221) (lf 125909249589412)) (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 5302181903) (lf 1007667)) (node (node (lf 99516339658901) (lf 12214730806) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 6107144219) (lf 136354877866086) (lf 6107144219) (lf 6107144219)) (lf 864795044787683500) (lf 121510733455517) (lf 3408201))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 963883583311200390) (lf 843877)) (node (node (lf 82209907356971112272592904) (lf 1925155) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719399) (lf 7583965263) (lf 17181909208)) (node (node (lf 1677910023) (lf 14228676692) (lf 1677910023) (lf 1677910023)) (lf 1396146124410372118) (lf 999917878962077846) (lf 3408153)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 69825498701903) (lf 3359063))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1925325) (lf 1941613)) (node (node (lf 10403111059) (lf 15033761888) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 16845873339) (lf 6376104027) (lf 3227943)) (node (lf 10551960982613844475918) (lf 1441187619047702560) (lf 140202699579599) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 792726454291169416) (lf 14027432133) (lf 69826438291503)) (node (node (lf 29138736029701) (lf 126455917625396) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 1531270608053633044) (lf 141304358969569)) (node (node (lf 1261025489527668744) (lf 125359358771296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4362575925) (lf 6241869909) (lf 3359031)) (node (lf 53328528777233) (lf 1597507) (lf 141302345441441) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 811043) (lf 1026932878448541828) (lf 61029808136231)) (node (node (lf 112710479093893) (lf 1335363) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 14027448519) (lf 2056403)) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 120409073885339) (lf 16643981419) (lf 120409073885339) (lf 120409073885339)) (lf 4362592315) (lf 121510330736797) (lf 3195211))) (node (node (node (lf 13221666949) (lf 9664593936) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 4765294601) (lf 8121098341)) (node (node (lf 7674566190327676371080) (lf 1335408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 62128917192781) (lf 1007675)) (node (node (lf 47830433718279) (lf 15033983072) (lf 47830433718279) (lf 47830433718279)) (lf 100617327796375) (lf 119311441764505) (lf 3522841)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 6376087639) (lf 3490135))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 1794243) (lf 7315693645)) (node (node (lf 14161240211) (lf 1925288) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 6107619411) (lf 141304358985967)) (node (node (lf 963853893275631750) (lf 14227955796) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550824091) (lf 16846135515) (lf 3244331)) (node (lf 4362346525) (lf 141300197744829) (lf 1843297) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 483373) (lf 14832738501) (lf 131407143362735)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 119311307530389) (lf 141304291852512)) (node (node (lf 119307280507017) (lf 15033303136) (lf 119307280507017) (lf 119307280507017)) (lf 33538661785629) (lf 6510321749) (lf 3522871)) (node (lf 53330676293657) (lf 811075) (lf 9445746397716005126304) (lf 3506553))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (lf 106113677893777) (lf 1613893) (lf 15504023779)) (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 1417379) (lf 15906480269) (lf 7584211025)) (node (node (lf 86321931657363) (lf 116560447045686) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 990910679573217428) (lf 3187075)) (node (node (lf 972865490711134356) (lf 15772450916) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557187765) (lf 6241820749) (lf 3440961))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 5839052807) (lf 130857387704518)) (node (node (lf 1140973575) (lf 14362632278) (lf 1140973575) (lf 1140973575)) (lf 12684992677) (lf 16040714439) (lf 137454121795762)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241173652) (lf 119311441649815) (lf 3293453)) (node (node (lf 119859250946194) (lf 17046683760) (lf 119859250946194) (lf 119859250946194)) (lf 4362592303) (lf 1826911) (lf 3359055))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 565257) (lf 909419)) (node (node (lf 1543675923) (lf 12080971828) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 62128917192721) (lf 1144052309766652090)) (node (node (lf 5838659591) (lf 1925187) (lf 5838659591) (lf 5838659591)) (lf 104465886920854) (lf 123709622493337) (lf 3440927)) (node (lf 4228079639) (lf 864796144299327662) (lf 8523604047) (lf 3408225))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 6241787981) (lf 130307833233612)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 14698602707) (lf 140204578824415)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026781) (lf 14698569883) (lf 3211569)) (node (lf 4362346513) (lf 141300197728433) (lf 12986944728738600452128) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 9887797121271134789636) (lf 12080021539) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 6376005711) (lf 62129722499121)) (node (node (lf 117108525670547) (lf 126456051843126) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 1761367) (lf 3260675)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3178821))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 113809185431687) (lf 15302156388) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 16040714383) (lf 2097401)) (node (node (lf 1677910035) (lf 136352327729216) (lf 1677910035) (lf 1677910035)) (lf 1499191) (lf 999917878962176198) (lf 3178773)) (node (lf 85837127663781805736230924) (lf 69823216705591) (lf 53332690001999) (lf 3473749))) (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 1695949) (lf 1958123)) (node (node (lf 10403094675) (lf 1597608) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 114912791199888) (lf 208915397312572)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 4228341787) (lf 1008925627905638552) (lf 3227941)) (node (lf 10551816850932691550222) (lf 1581121) (lf 140202833862871) (lf 3514795))) (node (node (node (lf 1677860873) (lf 98966515908636) (lf 1677860873) (lf 1677860873)) (lf 97318121808009) (lf 7315628109) (lf 69826572574799)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 1744981) (lf 1153061709118423230)) (node (node (lf 1261025489527685140) (lf 14362214486) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124061) (lf 53332555817045) (lf 3424565)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 123710025179297) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (lf 303139) (lf 125907840311429) (lf 1062975421309026468)) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 7449862223) (lf 679987)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 10404369013426366930962) (lf 139653412798566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 864795044787617948) (lf 123709890928845) (lf 3424585))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 1035941177349128326) (lf 8121098343)) (node (node (lf 82209907429036952849072136) (lf 1335403) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 62128917192783) (lf 2056315)) (node (node (lf 3691192343) (lf 14362001475) (lf 3691192343) (lf 3691192343)) (lf 1396149973036613654) (lf 999917328870719638) (lf 3424537)) (node (lf 8117288054694580748428) (lf 8523341879) (lf 6510338127) (lf 3408215))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 1695939) (lf 7584194661)) (node (node (lf 12013723795) (lf 15302197348) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715618958) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 118209782145171) (lf 123159530176596) (lf 118209782145171) (lf 118209782145171)) (lf 12819325107) (lf 6241869907) (lf 3309863)) (node (lf 1318945) (lf 11806208975238779502624) (lf 1008928926708973774) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 13087506460) (lf 84122371432581) (lf 84122371432581)) (lf 92919873962120) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 12080472116) (lf 46730922074117) (lf 46730922074117)) (lf 864788446912544912) (lf 12544200348022960848916) (lf 141304358969537)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 35738221912093) (lf 51133398294557) (lf 3408183)) (node (lf 53330676293661) (lf 565315) (lf 9445746397716005191888) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 1351843) (lf 1026937276495052932) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 1597603) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 14966989007) (lf 2056371)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 119311441748167) (lf 3547567)) (node (node (lf 102265051635858) (lf 16644923512) (lf 102265051635858) (lf 102265051635858)) (lf 69823350956091) (lf 1008927827197329612) (lf 3244363))) (node (node (node (lf 13221798021) (lf 136349106503696) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 663623) (lf 925797)) (node (node (lf 7674638247921714299016) (lf 16643981347) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 53331750395921) (lf 8523833435)) (node (node (lf 47832447000599) (lf 15301640259) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 136904298930391) (lf 3244315)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 8523604059) (lf 3539287))) (node (node (node (lf 11208417415) (lf 10201423896) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 1925339) (lf 7315693613)) (node (node (lf 7748434236364146507923) (lf 1376368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 5839151123) (lf 141304358985919)) (node (node (lf 963870386017198214) (lf 15772319828) (lf 963870386017198214) (lf 963870386017198214)) (lf 16845856923) (lf 14832853147) (lf 3260715)) (node (lf 6509830173) (lf 106115691323553) (lf 53332690051105) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 125354795368476) (lf 684626317392527492) (lf 684626317392527492)) (lf 876589) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 46732801122309) (lf 139650057355316) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 117112149942421) (lf 141304291852480)) (node (node (lf 119307817394325) (lf 136354475212896) (lf 119307817394325) (lf 119307817394325)) (lf 4094074925) (lf 53332555767837) (lf 3178813)) (node (lf 53330676293649) (lf 1614019) (lf 9445746397715736690848) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 5704884293) (lf 8634112179769926238370)) (node (node (lf 42333143965709) (lf 139648446742556) (lf 42333143965709) (lf 42333143965709)) (lf 1532077) (lf 8707854109071898083468) (lf 7584210993)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 972894631594852500) (lf 3195139)) (node (node (lf 972861642219094152) (lf 15301738596) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187741) (lf 51132995575837) (lf 3506497))) (node (node (node (lf 2483200005) (lf 11275468816) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 56630687948871) (lf 130857387704486)) (node (node (lf 3154255887) (lf 15033172003) (lf 3154255887) (lf 3154255887)) (lf 11611185293) (lf 13893165199) (lf 2039929)) (node (node (lf 7822122132367603810436) (lf 12885778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517749035156) (lf 122609976631447) (lf 3326221)) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 53332690034775) (lf 3375445))) (node (node (node (lf 2617319431) (lf 11275534360) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 663561) (lf 876643)) (node (node (lf 1812111379) (lf 12215189558) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 123709085573265) (lf 7315628093)) (node (node (lf 5838921751) (lf 1597547) (lf 5838921751) (lf 5838921751)) (lf 855784546461073558) (lf 136903762026649) (lf 3490079)) (node (lf 6375563287) (lf 1144019871287689398) (lf 123710025195735) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 10469269532) (lf 13745036271623) (lf 13745036271623)) (lf 97318121824421) (lf 7315529805) (lf 130307833036972)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 14430134419) (lf 140204578824383)) (node (node (lf 18143619751945) (lf 125358687682646) (lf 18143619751945) (lf 18143619751945)) (lf 4362575931) (lf 16846119067) (lf 3309873)) (node (lf 6509830161) (lf 141300197728417) (lf 1585320401457250336) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 123708011454617) (lf 97926681115943859833552900) (lf 129757741859012)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 12214689846) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 52232641470487) (lf 3293443)) (node (node (lf 1946378259) (lf 15772467302) (lf 1946378259) (lf 1946378259)) (lf 106115557073053) (lf 123709890978005) (lf 3227975))) (node (node (node (lf 10000343173) (lf 9664225296) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 127007486173319) (lf 7584145509)) (node (node (lf 113261375774854) (lf 15435874339) (lf 113261375774854) (lf 113261375774854)) (lf 8707709976289488437388) (lf 1712209) (lf 17181909208)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711974) (lf 999917878962176150) (lf 3277077)) (node (lf 121506840682651) (lf 8523341883) (lf 69825498701911) (lf 3490133))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 1679555) (lf 1925347)) (node (node (lf 12013707411) (lf 14228455508) (lf 12013707411) (lf 12013707411)) (lf 12819226767) (lf 123159329751184) (lf 208914457788476)) (node (node (lf 100615582834823) (lf 16644595832) (lf 100615582834823) (lf 100615582834823)) (lf 12819341499) (lf 1117012018962530456) (lf 3162407)) (node (lf 10551960966120767406094) (lf 35738356260897) (lf 140202833862863) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 100066027552796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 792726454291169416) (lf 7315496973) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 1531274456545771588) (lf 1153061708313116862)) (node (node (lf 1261021641035644936) (lf 136353804124246) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 6510321755) (lf 3506485)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 141302345474265) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 319523) (lf 125908377182341) (lf 129757741613220)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (lf 4094009381) (lf 7449731087) (lf 1666398938913718322)) (node (node (lf 99516071190661) (lf 139650191573046) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 102814874558611) (lf 917611) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 123709890928797) (lf 3457353))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1035945575395639430) (lf 925799)) (node (node (lf 97316510998665) (lf 1925283) (lf 97316510998665) (lf 97316510998665)) (lf 7449485359) (lf 53331750412305) (lf 1040507)) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (lf 11437260579116744491030) (lf 123709622509781) (lf 3473689)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 8523620447) (lf 3424599))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 1794255) (lf 7584194637)) (node (node (lf 14161207443) (lf 15436415078) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 6107603027) (lf 1720444884831944766)) (node (node (lf 118209782145159) (lf 125358553464916) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 6376087579) (lf 3162411)) (node (lf 2214830105) (lf 1441187619047604256) (lf 1144037465621479630) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 96768366002312) (lf 15906513101) (lf 140203773452495)) (node (node (lf 46732801155093) (lf 15772057652) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 1531274456545656852) (lf 141304358772929)) (node (node (lf 119307280507029) (lf 15033262176) (lf 119307280507029) (lf 119307280507029)) (lf 4362575917) (lf 6241869853) (lf 3424567)) (node (lf 35736342700049) (lf 581699) (lf 8302034753247350751392) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 1630279) (lf 131407143526567)) (node (node (lf 918828891648401540) (lf 14227767331) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 16040730831) (lf 1859795)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 99517816152213) (lf 119311441748119) (lf 3383707)) (node (node (lf 119857237680274) (lf 17046683755) (lf 119857237680274) (lf 119857237680274)) (lf 35738356211759) (lf 1008927827197329564) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 5436399625) (lf 991333)) (node (node (lf 7674638256168252850316) (lf 16644333688) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449600047) (lf 7584096337) (lf 8523833403)) (node (node (lf 3691175955) (lf 15302418532) (lf 3691175955) (lf 3691175955)) (lf 104465887019174) (lf 123709622509721) (lf 3440925)) (node (lf 4228128791) (lf 140200686117039) (lf 69825364418639) (lf 3178845))) (node (node (node (lf 13355901063) (lf 15771828248) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 1220629) (lf 16644374648) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 14430150867) (lf 141304358887647)) (node (node (lf 963870385950048390) (lf 14227996756) (lf 963870385950048390) (lf 963870385950048390)) (lf 9224227824150620029082) (lf 14967070931) (lf 3309867)) (node (lf 2214797329) (lf 141300197744817) (lf 1585320401457348688) (lf 3342703))) (node (node (node (lf 756683911430455428) (lf 126454307012636) (lf 756683911430455428) (lf 756683911430455428)) (lf 876591) (lf 13758931085) (lf 1144045712696787118)) (node (node (lf 83417800140907063963435012) (lf 105565330604086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 121510599237829) (lf 141304291655872)) (node (node (lf 119307280490633) (lf 139653010145376) (lf 119307280490633) (lf 119307280490633)) (lf 4094074909) (lf 6510321741) (lf 3350935)) (node (lf 88521223381137) (lf 1630403) (lf 9445746396616225063072) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 123708011454621) (lf 6778691653) (lf 1876069)) (node (node (lf 9887652997286160605188) (lf 1376291) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1532079) (lf 1695823) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 123157516910646) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 990909030104334484) (lf 3227907)) (node (node (lf 972865490711134344) (lf 136354743648356) (lf 972865490711134344) (lf 972865490711134344)) (lf 103916399665309) (lf 6241820701) (lf 3522881))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 56630687883271) (lf 127008761233574)) (node (node (lf 5301739535) (lf 15033720928) (lf 5301739535) (lf 5301739535)) (lf 15906218149) (lf 16040845519) (lf 3080313)) (node (node (lf 7822230218758660702340) (lf 15772155968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846776247694688404) (lf 118211661586583) (lf 3457297)) (node (lf 51131384602653) (lf 8523358271) (lf 69825498701915) (lf 3391829))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 1477224662940811272) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 12886278208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 123709085556881) (lf 208915397443676)) (node (node (lf 47832446984199) (lf 917571) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 136904298930329) (lf 3522847)) (node (lf 6375858203) (lf 1144019871287689390) (lf 140202833862875) (lf 3473761))) (node (node (node (lf 1677795335) (lf 10940022812) (lf 1677795335) (lf 1677795335)) (lf 92919941079177) (lf 5436448781) (lf 1957999)) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 14698569875) (lf 1153061709118554334)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33539064504349) (lf 9224371956933029675162) (lf 3375413)) (node (lf 6510092321) (lf 869299194305052832) (lf 1585320401323032608) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 125908377247941) (lf 129757741858980)) (node (node (lf 95117487743109) (lf 12214255651) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 6375989319) (lf 1007699)) (node (node (lf 86321931657349) (lf 15772074038) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 52232641372183) (lf 3318163)) (node (node (lf 3959660571) (lf 15435956326) (lf 3959660571) (lf 3959660571)) (lf 103915996946589) (lf 123709890977949) (lf 3375433))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 127008023044231) (lf 8121016421)) (node (node (lf 44533509398537) (lf 15436374118) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 6510223439) (lf 2040024)) (node (node (lf 47830433718291) (lf 14227767363) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036711958) (lf 972895731106496662) (lf 3375385)) (node (lf 121508719730829) (lf 4228309039) (lf 6510338135) (lf 3539285))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 1794253) (lf 2056427)) (node (node (lf 14161191059) (lf 14362673238) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 123159329734800) (lf 2089087)) (node (node (lf 118207768879239) (lf 17046683715) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 1117015867454570648) (lf 3211559)) (node (lf 10551960982613844508694) (lf 1441187619047702576) (lf 140202699612375) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 96768366002340) (lf 100344827939109294114897932) (lf 69826438291535)) (node (node (lf 46731190542357) (lf 125356405981236) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544936) (lf 1531274456545771540) (lf 1148555359906676926)) (node (node (lf 1261025489527685128) (lf 139652339056726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 53332555816989) (lf 3522869)) (node (lf 35736342732817) (lf 1153027620096835744) (lf 123709622460577) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 417827) (lf 954875284410613892) (lf 1892455)) (node (node (lf 95118293049477) (lf 1597475) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 120407060603027) (lf 1925232) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244535) (lf 123709890863261) (lf 3162443))) (node (node (node (lf 11074183301) (lf 126453501706256) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 581701) (lf 991335)) (node (node (lf 6493974569610265067656) (lf 917539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 6510223437) (lf 1007707)) (node (node (lf 30238247673863) (lf 15033172035) (lf 30238247673863) (lf 30238247673863)) (lf 105015642841255) (lf 136903762043093) (lf 3490073)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 69825364451415) (lf 3473751))) (node (node (node (lf 10134610055) (lf 125354526933016) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 1925327) (lf 7584194605)) (node (node (lf 12013756563) (lf 1376363) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 819738705199775878) (lf 126458065109076) (lf 819738705199775878) (lf 819738705199775878)) (lf 16845889723) (lf 14967087323) (lf 3195179)) (node (lf 2214830097) (lf 1441187618913386528) (lf 1144036915530088654) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 117658213859356) (lf 92919001325701) (lf 92919001325701)) (lf 96768365985928) (lf 14027432077) (lf 140203773452463)) (node (node (lf 29139004465157) (lf 12080513076) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 119311307530437) (lf 141303956119745)) (node (node (lf 119307817394327) (lf 15772418144) (lf 119307817394327) (lf 119307817394327)) (lf 4362575901) (lf 53332555767885) (lf 3506487)) (node (lf 53328528744465) (lf 680003) (lf 9445746397716005191840) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (lf 1466531) (lf 5839118407) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 14228414548) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 14027448463) (lf 1859763)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 122610110881991) (lf 3211529)) (node (node (lf 119859250954395) (lf 17047576702) (lf 119859250954395) (lf 119859250954395)) (lf 4362592311) (lf 1008927827197264028) (lf 3342667))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 581641) (lf 991345)) (node (node (lf 7674638256168252850312) (lf 17046683683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 6510223377) (lf 17114816731)) (node (node (lf 47832446984211) (lf 15435874371) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019158) (lf 136903762043033) (lf 3490077)) (node (lf 6375612439) (lf 140200551866551) (lf 6376054863) (lf 3318163))) (node (node (node (lf 13356032135) (lf 10201464856) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 15944596496403) (lf 17047027838) (lf 15944596496403) (lf 15944596496403)) (lf 11216124826914795126800) (lf 14698586323) (lf 141304358887615)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 16846151899) (lf 3326251)) (node (lf 4362346521) (lf 141300197744801) (lf 12986944728738600452128) (lf 3457393))) (node (node (node (lf 756688309476966532) (lf 10469859356) (lf 756688309476966532) (lf 756688309476966532)) (lf 10994736881380318609442) (lf 15906611405) (lf 62129856946257)) (node (node (lf 83418980732527781374738436) (lf 12214362166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405331) (lf 119311307415701) (lf 141303889002688)) (node (node (lf 720660063086346376) (lf 126459138850916) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094009373) (lf 53332555702301) (lf 3375425)) (node (lf 106113677893785) (lf 1728707) (lf 1859683) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7644d3c39f07a1 0x26ae21085109353 0x109621285ab0a21 0x178425c85a50891) (w 0x1fdc3e249ad8bce 0xc0419f49af8e66 0x26ce11883289363 0x1ad436a49b58236)) (q (w 0x144a4dcc3b3136f 0xa940d849bb89a6 0x1a3c27649bd8546 0xef414449bf8d8e) (w 0x1a3c36a43b7876e 0x1c743d885169383 0x27160b789c38e5e 0x11f404e49c78b5e))) (q (q (w 0x272e2d785169393 0x273617b80f50629 0x14aa4e7c38b0645 0x20443d849d18ba2) (w 0x2756408877093a7 0x5ac4ebc32f0e5e 0x276e07a89d985ee 0x200a4eec5b51371)) (q (w 0x27863e189df900a 0x27962f089e38d8e 0x1c0438187490451 0x1a7c31249e7800a) (w 0x27ae09d816a93d3 0x1b9a4f6c6690da5 0xd3c0d149ef8d32 0x1cba4f8c1b30376)))) (q (q (q (w 0x27d628989f393a6 0xcba4fbc06b02de 0x1ddc4fcc6d50d22 0x1ee438b8719102a) (w 0x1a4c28949fb8f6a 0xe4085801893fb 0xcba4ffc5010a06 0x280e0a28a0185ee)) (q (w 0x62502c4d309dd 0x203a503c105022a 0x282e4008a099022 0x1ad42e086cb0daa) (w 0x283e0a28514941b 0x27ec2894a1189a6 0x284e26981450b82 0xdbc50ac0ed0629))) (q (q (w 0x4d44e54a178d26 0x286611982729397 0x1a9c40788110fe1 0x1ec440887a49437) (w 0x1dac3fb873c943b 0x1c743f28694943f 0x288640287808fcb 0x1f02511c7ff0f31)) (q (w 0x289e4078a259022 0x28742784a298bca 0x28b626985111457 0x1ac2517c6f50bed) (w 0x1fdc3b54a318de2 0x28d63e085e49467 0x1e1438c87c90bc9 0x28e64ea8766946f))))) (q (q (q (q (w 0x1f0c51dc8050f4d 0x1c5c3fa86a6947b 0x1ec2520c7c5147f 0x29162ef8a43944a) (w 0x1c54523c7c30bcd 0x1c743e085e69493 0x292652487a69497 0x1f22526ca430a21)) (q (w 0x29463c28a4f8f96 0x1b42529ca210ed1 0x1fdc3d44a558d6a 0x6ac279873d14af) (w 0x296634786d08e7b 0x28a436a4a5b8a22 0x297e40287c294bb 0x1c54530c7f30d4d))) (q (q (w 0x13c4532c7a714c7 0x260c1444a6789a6 0x29a610d822b0466 0x1ad4535c3a10da9) (w 0x29be408877e94db 0xf54538ca3f0f05 0x29d63bf83d494e7 0x1dfa53bc80f0e3a)) (q (w 0x8ac1444a7993aa 0x21ac08c887494f7 0x29fe173828894fb 0xc5c531ca630ed1) (w 0xbdc18b4a8185ee 0x23e408c895e9507 0x2a1e53c83d4950b 0x1e72544c7190e7d)))) (q (q (q (w 0x9fc224875d0f7e 0x2a3612883409517 0x434547c3050645 0x2a4e08680189523) (w 0x1246248849514b5 0x1d7a24ac22b0651 0x140a3afc27f0e26 0xeec19f4a5b89ba)) (q (w 0x2a5e4e08510952b 0xfa254cc309067d 0x44c4744a9b8776 0x117253eca7d0222) (w 0xc8a54ec5910b32 0xa741444a9f8602 0x2a8e40287689543 0x253645e894d0031))) (q (q (w 0x1eb4552c7cb0ed9 0x2aa61298628954f 0x203a555c3bf0511 0x29dc36b4aad94de) (w 0x2abe52484f494ef 0x9ca558c7cb0f59 0x1b52559c21b043a 0x1a841a04ab58d76)) (q (w 0x2ae634984f0956f 0x1c3c55dc75d04fd 0x95413a4abd8516 0x139c0cb8566957f) (w 0x2b064e0851289cf 0x2b0e38e87b1101e 0x2b160ff81110311 0xf42563c5810355)))))) (q (q (q (q (q (w 0x1dc41984ac994f2 0x28cc4034acb8e3a 0xdf436583151467 0x27fa566c0ed0b02) (w 0x1fdc40349ff953a 0x2b3e51986ca953b 0x4845494ad18636 0x2b4e32986cc9527)) (q (w 0x25aa56ac5810d95 0x178a56bc6cd0ca6 0x282c3644ad983e2 0xcb44ea880095b7) (w 0x2b7635a83a10d96 0xf9a56fc3a10659 0x2582570c2c7057e 0xcb2571c91b0de6))) (q (q (w 0x215a572c3a11592 0x2b9e32886530c1e 0xf44510ca211005 0x622575c6cd15d3) (w 0x94c4664aed821e 0x2bc623d866495df 0x2bce365871b1019 0xdf42c08acf0625)) (q (w 0x16b4377886295eb 0x2be6349831495ef 0xcb4288839515ed 0x144257bc7710f62) (w 0x288c3ec4afb8b5e 0x27fa511c6730892 0x8741fe843109ba 0x1ee454b4afd80be)))) (q (q (q (w 0x1ddc38b8719102a 0xe842d6832d0eea 0x2bfe3fb87b4952f 0x29ac2888b01902a) (w 0x16b454b86910d26 0x1f143fb8792952f 0x1dd63fb87749607 0x1b541968b05902a)) (q (w 0x2c261278844960f 0x1d64585c7ef0e0d 0x203c4ee4b0d800a 0x18441538664961f) (w 0xa9c13b4b118c1a 0x6e2589c6650542 0x27241c28b15832a 0x99411780bf0512))) (q (q (w 0x111c0318b130c1e 0x74c2b48581107e 0x1e3c3e085e50bba 0x2c4420184bd043a) (w 0x1c7458749c990ba 0x105400c89c9161f 0x18ec42b8b1109fe 0x2c2442282531092)) (q (w 0x112c42e821d1096 0xff421884a50932 0x16b420e805f0c3e 0x2726357853710a6) (w 0x10741298a971091 0x214c4e488450486 0x1e6a4e4c6af0a6e 0x2a5e22480051616))))) (q (q (q (q (w 0x1a8c19f83570d85 0x272442f4b098612 0x278e4f185dc9393 0x2c2e34786550afa) (w 0x213442081430009 0x1a8c36d833e962f 0x200c3654b198612 0x5144244b1b8e2a)) (q (w 0x2c5c00d80191632 0x11243cd87090e0e 0x216c094850d1616 0x13642688863109a) (w 0x2784365450d89b6 0x1dc258bc5e71617 0x16bc19a85e5144a 0x289642481e7073e))) (q (q (w 0x134442582431632 0xcfc5124b1d8d26 0x1b2236dc69b0db6 0x1dc41af871d1002) (w 0xcd45498ae70652 0x97c424830d0462 0xe54163833706a6 0x6436d86ef0d46)) (q (w 0x212c121821d163a 0xcde349868f09a2 0x56a1a9ca7b0649 0x1054588415b8656) (w 0x289612988448db7 0x143419b815b1092 0x188402f821d07fa 0x12f443188530c3e)))) (q (q (q (w 0xbdc189415b90be 0x8cc4238371066f 0x2114589860f0446 0x1d9c3c7844700c6) (w 0x143642e8b110806 0xa2417b86c115ed 0x2174119822f108e 0x1acc40186c894f7)) (q (w 0xbdc3c88af70e2a 0x18c423844706e2 0x19941548b130652 0x93c53d8ae70c1e) (w 0x2c442018243043a 0x12f4286871d10ba 0x2894424884510be 0x188420e8b1109fe))) (q (q (w 0xc92286c85d0c3e 0x18ec42b4a258602 0x217c0ad850d14f7 0x272443186f31096) (w 0x112c24384a10d56 0x1abc29b88530862 0x14420adc05f07fa 0x20143c8450d8b5a)) (q (w 0x152c35749c98f4e 0x176458ec50b15ef 0xa22590c15b163f 0xe841ea4b238606) (w 0x2c9e1af8322964b 0x2b2594c2f70659 0x289c36a4b2b8592 0x79c2da8a5c965b))))))) (q (q (q (q (q (q (w 0x1c4c3884a5d874e 0x1c4e18280da8e23 0x9dc30882a115e1 0x2aba578c2330c1e) (w 0x36c1f380dd03a6 0xd5c1ad83510dfa 0x148c18586a30d82 0x1abc597c0190a36)) (q (w 0xa243088265046a 0xff4589866108f6 0x2cc602f821d0bb2 0x8d43578b2f0511) (w 0x2cc43078265045e 0x17c10e85d907fa 0x2cbe428857910ba 0x2cce42b863b10bd))) (q (q (w 0x2b9c42f4b2f965e 0x200c276868f0d8e 0x111c3c887150f4e 0x1074597806304ce) (w 0x291a573c8510af2 0x200c1f3871503a6 0xd5c1a886c70dfa 0xc2c35186b30d82)) (q (w 0x1abc14480190a36 0x99411782350ca2 0x101c42b86110c1a 0x17641fe8ae70806) (w 0x15e442e805f043a 0x1a4c196485d90a2 0x12f442f4a4789da 0x214c30f824f10ba)))) (q (q (q (w 0x42400c415b82b6 0x2b9e18386a290bb 0x2064597ca4f0bb9 0x2cde4ee85b5166b) (w 0x211259cc7c30bc1 0x2bea0adcb2102b6 0x1b42590c71d0f62 0x20542ee86c70cfe)) (q (w 0x1c7438b87c11002 0x2cee28887b10f6a 0x1ddc59ec7cb0f71 0x2a3e0848a8e967f) (w 0xa225a0c9b50032 0xf344db4b43860e 0x200440a85e10d96 0x1ed438e87170f82))) (q (q (w 0x1ad426985110f62 0x1ad436343cd8af2 0x2d1e1d08b28968b 0x2d262bd80f909dd) (w 0x1b2a0adc15b0d55 0xecc5834b4b8d6a 0x1da2583c6b50b6a 0x297e18a85e714be)) (q (w 0x17925a6c223062d 0x27842f34b4f897a 0xf425a9c6c716a3 0x2d5e2f08b5594a2) (w 0x2482526ca4d0bc1 0x28f42f04b59880e 0x2d761fe843096b7 0x2d7e48486531221))))) (q (q (q (q (w 0x1b2a5b0c4d30a21 0x294c1e84b6395d2 0x179a5b3c31516cb 0xdc44904b69897a) (w 0x1944329860d11de 0x17825b5c6c70d96 0x290c2f04b6d9616 0x1aa25b8c9cb16df)) (q (w 0x2bbc4814b738a6e 0x2dde360828896eb 0xf5c5bcca210d91 0x2cfc1984b7b86e2) (w 0x4ec17b851716fb 0x1b225c0c5ad16ff 0x4d44e34b838cae 0x2e1616a83d6938f))) (q (q (w 0x1ce25c3c6810d91 0xbdc58347398e36 0x2e2e26185e49713 0x13b25c6c40709e9) (w 0x3bc4354b8f880e 0x295e52b88069723 0x194420186c709ea 0x13ba5c9c60f0c22)) (q (w 0x1eb45cac6cb0d1e 0x1db438b8719100e 0x2e344844b978ed6 0x1d2420382289733) (w 0x4dc00287010e06 0x84c0148b990662 0x135c18a831706f6 0x13d427783f30d26)))) (q (q (q (w 0x1c5c3b8876b0f52 0x3d440088070e3a 0x1c2438380049737 0x2e7e1218b88973b) (w 0x1ad45cd86c716be 0x13ba5cdc5790486 0x201c34987170f52 0x2e865cb86cb062a)) (q (w 0x272627a89c9088d 0x134c2778a1d0a19 0xc5c34984ee9747 0x2e9e3b487a7174b) (w 0x291a5d4c1f70bcd 0x1c7438b87710f52 0x2e82523c801100e 0x1f725d5c0f506e2))) (q (q (w 0x101c48447dd8ebe 0x2ebe23486c6975b 0x87412c8b43067d 0x2ece20388d29763) (w 0x2c225d6cbad04a6 0x6420b844f08a2 0x2c26306860f0076 0xc825dac03b0835)) (q (w 0x3d44614bb78602 0x2eee1ab86a29773 0x8741448bb1060e 0x1c6c3bc4bbd84b2) (w 0x179c58184468ef3 0x2efe18280189607 0xa225e0c323136a 0xf2c37e4bc3849e)))))) (q (q (q (q (q (w 0x2f1636786ab0bb2 0x1c5c3d48bb909e9 0x236a5e3c6c7100e 0x2f1c5e4c8d30ca6) (w 0xa9c5dc8b92978f 0x148c5848649177a 0xff42688bc70d5e 0x1b3c30f805f043a)) (q (w 0x2ee612984eb0d6a 0x1abc291851b1611 0x19445e38b0987fa 0x1ea438b88070d8e) (w 0x17c10e8bb909da 0x13ac35a86cf0c3e 0x146c5de4bb984a6 0x1abc32482a70a46))) (q (q (w 0x100c5d6860d0c22 0x15e430f832b1772 0x12f40f085e69773 0x3d45414bc79222) (w 0x1f0c4ee8bc69797 0x200c38e8715101e 0x183432886c71002 0xcc2407c5790d6a)) (q (w 0x2f1e223869302c6 0x23dc5e6c4bd166d 0x1c6c3b74bcf8af2 0x88c3d78bcb0e37) (w 0x2f3c07a8b9309ea 0x203c20185790d6a 0x231417680c08edf 0x18c238847d1052)))) (q (q (q (w 0x272420b81d303ee 0x2e4c25e803b155e 0x23f447080f51222 0xff440784030ede) (w 0x15e427586b5083a 0x1c5c40386c68edf 0x203e5cc87a916be 0x23da586cb0d04fd)) (q (w 0x2e6c5afc8ef0c76 0x56c30f8bb90ede 0x8dc5db476f978a 0xc423d84169733) (w 0x8cc578860f0c22 0xa1c584825e9737 0xc1422786a30d86 0xec00c841709ca))) (q (q (w 0x8741fe860d0c1e 0x113c5884b0980be 0x87412f82870d86 0x54c5de4bb98d9e) (w 0x139418286a31772 0x184411b823b0032 0xa043324bb9843a 0x3745deca2504be)) (q (w 0x100c305847b09ea 0x201c38b87a91772 0x19243288b9b0d8e 0x187c02f821d07fa) (w 0x1dbc35a857909d6 0x105c2288b088c17 0x1834307803b0466 0xff4367876f0c16))))) (q (q (q (q (w 0x2c0a305c4eb0c3e 0x236c41284bd00d6 0xafc05d88c703f2 0x1b0437982890592) (w 0x11c423e86a31612 0x1fc272830508a2 0x8cc11b8019082e 0x183430784030076)) (q (w 0x17c10e841d07fa 0x179c25e88da9607 0x12f45d44b0983f2 0x2ec58489291056) (w 0x120c23a82c9057e 0x1bcc36086650512 0x1f0c46f8649043a 0x1acc36388030e2a))) (q (q (w 0x1fc27283050d46 0xff411b823b0032 0xb26328805f043a 0x11ec20b80391779) (w 0x19245cd82c90c22 0x17c10e83fd1606 0x20ae5cb83148593 0xdc407a8b038d22)) (q (w 0x231c4618b099756 0x2ea62bc88df0de6 0x100c4e480631661 0x2cc620e860f0c22) (w 0x1394360830b0d45 0x8d411780190512 0x24a425e8b311757 0x8742ec83fd0dfa)))) (q (q (q (w 0x3d4584892700be 0x1a3c5b54bb98af2 0x1e9c55784ef0806 0x179c3e187151006) (w 0xd7c58a4bbd8af2 0x120c36682890032 0x1944153823508fe 0x2c5630686111622)) (q (w 0x2c542018bc709d9 0x2ef406e80ef10d6 0x1dc43d388030f26 0x1f1438e87150e2e) (w 0x12f42f387c10f86 0x238c47081f911ee 0x8741fe8bb911ea 0x90c5d4857900be))) (q (q (w 0x74c1f34793883a 0x1f0c35185e706ae 0x6414487150616 0x994117835f174e) (w 0x2cc44158223046a 0x3d417b84bd0a36 0x23ec48a89a30d5e 0x93c3c986f3133e)) (q (w 0x182c1648ba904a6 0x187c02f821d07fa 0x1aac2bc84eb02b6 0xb2631d898884cb) (w 0x18ec494460b9346 0x182c37987939242 0xc3c584876f11eb 0x994355857902b6)))))))) (q (q (q (q (q (q (q (w 0x1d663ac827e962b 0xcb4383839d0e12 0x90c0338bad000a 0x2604454840907e6) (w 0xa641b28171080e 0x1a4c26b86c70d96 0x200c39984ef0d1e 0x1c5438b87710f4e)) (q (w 0x1f043e187c50e3a 0x15e425e8aaf0bce 0x4cc488470783f2 0x1cc40b588db04a6) (w 0x101c27a87a70e2a 0x7e42bc8707130a 0xcb41ca86ee8e0f 0x201c36386910d66))) (q (q (w 0x1ea438e87170ee2 0x295c27747098f4a 0x1b1a5d3c6c71663 0x23d25d4c4ef0d1e) (w 0x2f2436347078e0e 0x15e43d48717100e 0x1e6e3cd844891eb 0x15e447a8bb309e9)) (q (w 0xe2c5a048f58d6a 0x101c5e68984975b 0xe0c1444bb38af2 0x13d458787a49773) (w 0x23d4129880f1766 0x15e40ad87070d6a 0x2202383c2650d56 0x2422407c87b0c76)))) (q (q (q (w 0x236c31d84bd166e 0xe2c5d683230602 0x17641fe86fd101e 0x1b3c2bc805f043a) (w 0xe3c1c38288901f 0x1dba47acbc1070f 0x37413286ab101e 0x1dbe0ad870701de)) (q (w 0xca41918231177d 0x249c1c3886e901f 0x2ef651086cc9767 0x265c1ca865315d5) (w 0x2bae4cf89830dde 0xe543298a470d99 0x21b437784071102 0x2bac1c3888510f6))) (q (q (w 0x291e0fc835f0af2 0x193c34d835106a5 0x1bcc5d6888486a7 0x203c1a98a471766) (w 0x94c12786af0a3e 0x17c121821d07fa 0x1a3c3654a478c42 0x1e9c40184ed15d7)) (q (w 0x1f843ef4bad8e2a 0x2ece31d88d28fbf 0x3bc06e8a4711b6 0x2c54383876f16be) (w 0x9960ad86ab04ca 0x5aa1e1c2850785 0x198430747078266 0x105c0188b128edf))))) (q (q (q (q (w 0x291e307861108f6 0x1cc258ac57b155d 0xc8a5afc769100a 0xbc03f4bbf806e) (w 0x2f06151832280ff 0x1e525e2c0f5062d 0x3d45c847958fc2 0x35e06b830c9723)) (q (w 0x6ea5e3c69114d5 0x1ac4124bcf811a 0x2f4e4d785e697a3 0x7b44374bd582e2) (w 0x1a4436a4bd783f2 0x2f6e51d873097b3 0x1c0638187010009 0x97a381c57b09dd))) (q (q (w 0xdc42e4bdd95c2 0xc041c38bb70646 0x2f7e06a86a290bb 0x14525f0c9d30ecd) (w 0x134c09d89eb13e6 0x27ce2bd85e093d7 0xbdc5f1cb7d0a29 0x16b41e64be58276)) (q (w 0x33c0648b18879b 0x2edc19180370032 0xe544d84b198602 0x2dde3278b7697cf) (w 0x2fa626985791499 0x2fae2778bdb02d5 0x2fb610982171789 0x1c743b881330661)))) (q (q (q (w 0x2fc62ec8af697df 0x2ce2132c26509d6 0x217259cc7150b46 0x97a42ec21d04b2) (w 0x13b247ac21d11ea 0x1a3c3068bf38806 0x1b3436589650ca2 0x1e9e40187a715ae)) (q (w 0x1e9438e87b10a29 0x94c4634ad789de 0x271e0f089c697eb 0x1cca5fbc25311bd) (w 0x2fe63c187338fee 0x2ff61ea8bfb82d6 0x14325ffc39f0665 0x2faa5b7c5ad16de))) (q (q (w 0x134c2864c0189a6 0x301603481709807 0x272a537ca6f0f61 0x302638e8c078f62) (w 0x140a605c2f70661 0x25aa606c0dd0ad2 0x16bc4b74c0f897a 0x141c01880189823)) (q (w 0xc9413b86a1060a 0x2a4c407822b053e 0x8c427080189827 0x2c8c54983250d46) (w 0x115c47a859f1826 0x14dc218844b08aa 0x93c40786af06a6 0x17c549861f04a6)))))) (q (q (q (q (q (w 0x237a47ac3fd043a 0x1a8c37784d116de 0x16041448351069a 0xc8c43482a303da) (w 0x97c180885d144a 0x17c10e841d07fa 0x2c8e46c861f0c42 0x1c744008bc90d91)) (q (w 0x6435a87b10476 0x134427088df0a1a 0x10741fe86a30dde 0x1c643bb8bfe9793) (w 0x231c4e5813b0f72 0xc945e486c30de6 0x23641fe8a93083a 0x277246cc35f118a))) (q (q (w 0x145c3da8717102a 0x1a6c37788df0b5a 0x128422a841d11b2 0x231409d83fd0862) (w 0x1f042f04717919e 0x20943d881f70e3a 0x141c05d85170ad2 0x237c01d80330b5a)) (q (w 0xc1403f86ef0032 0xc8c194869b0d42 0x964462813b0e2e 0x2c8c14382c7057e) (w 0x10c425284990942 0x10743578537119e 0x56c30f86210486 0xff410e805f1526)))) (q (q (q (w 0x1fe2ec88f50d56 0x1c5e28a86930661 0x145246cc4150c21 0x1ec438b4a938d26) (w 0x1bbc37e47178ee2 0x1aac19187718d36 0xf5c5fc816e9647 0x304e09d87169793)) (q (w 0x2d8a579caf30f0d 0x2da25b1c6b50742 0x30563c287190f92 0x179c2f0848b1359) (w 0x4ec38b871d0f82 0x12f43598b16935b 0x26b44a8851f0dde 0x9fc3ae870f0f3a))) (q (q (w 0xb6c16b8395072e 0x257460a83d707a2 0x240c3578b6312c2 0x16041bb88cd04a6) (w 0x22743108243083a 0x99403f8959125e 0x2d02387c15b03f2 0x1d7610e824f070e)) (q (w 0xff43878875119a 0x99403f895b00be 0x26b612788cc8e1f 0x194c0f6858116a5) (w 0x2e6c3ae895510ea 0x1b1a5a0c4bd12b6 0x23325a9c7151006 0x187c02f83fd1682))))) (q (q (q (q (w 0x257457186b502b6 0x99403f86ab0e1e 0x88c307895480ff 0x1b2418986510ca6) (w 0xdc43b3880112ba 0x1a3c38b8ae30e3a 0xbdc5f2813b1702 0x2d0607881708e1f)) (q (w 0x90c20e870f16e9 0x1fc474815b0c3e 0x2582387c2650d56 0xc2c3518b77160e) (w 0x1abc00c82890a36 0xff45238235045e 0xbdc4ad805f043a 0x1f024adc2431206))) (q (q (w 0x168c2f28b8197de 0x30565648b2897df 0x1acc5f786ef072a 0x269a5f7c1f905ee) (w 0x1b2440187150f02 0x2b8c0fc837117de 0x25543298b0712c2 0xbdc4ae84bd12b6)) (q (w 0x2334129824f1206 0x23a4355870f12a2 0x56c30f86210486 0x21ba132c07f04ca) (w 0x1aba387c92713fe 0x269e132895b8a6e 0x231441482ed017d 0x1794031806b03a6)))) (q (q (q (w 0x2c4420184bd088e 0x107422584a50932 0x10c43e0878f121e 0x56c30f805f07fa) (w 0x241420e8c0693ff 0x301e02f8b5c97df 0x1c744ff863b1211 0x1b3c2ec86fd17de)) (q (w 0x2e7c48285ad02b6 0x269e5cf8911134e 0x272e482841d1395 0x17924ffc0910179) (w 0x1c743e08b9f8b5e 0x24140fc89cb0f62 0x1b2a4e5c911097a 0x305e18a8bef8d22))) (q (q (w 0x306638a87691006 0x272e47e842b1395 0x1c541ca878107a1 0xc5435987690dde) (w 0x3b41b881f9159a 0x20405d8828959b 0x18c05782d5095a 0x5c41eb85e7158e)) (q (w 0x1cc43c087c30e7e 0x200c40587150e32 0x1da2040c58103f2 0x7e418a8acd1672) (w 0x1c662c080ed06e2 0x1a443658b2b0101 0xdc407685810e32 0x301c29b8afc8103))))))) (q (q (q (q (q (q (w 0x272c040886d0e33 0x243c48a86f311fa 0x9940ad862100be 0x256c2184081934e) (w 0x243e02f873f87fa 0x303a4e5c3711829 0x179c6098ac78856 0x200c38e87150f86)) (q (w 0x2b3620e86cb1002 0x236c307865311a5 0x88c16a865104ee 0xc4c1eb86c900c6) (w 0x1d9c3bf880102de 0x4ec38b871d0e5e 0x2ce61b881f905ee 0x93c3ce8abd16ed))) (q (q (w 0x22844b488cf0892 0x15f42b68b391266 0xe5c37786b3159a 0x10744e58395073a) (w 0x187c3108243043a 0x121c1b8815b03f2 0x243c37e84a10856 0x243e04082650bb2)) (q (w 0x5ac39b8aa50629 0x19c2be8a96954b 0x5ac0b785e701e2 0x5945a6860e957b) (w 0x194432984471242 0x176c5b586c70806 0x1f0440084bd157a 0x1c7439787670f1e)))) (q (q (q (w 0x1a3c26d85ab0e2e 0x2f945bf813b0b4a 0x56c30f8243083a 0x245c44982f700fe) (w 0xdf452f4acd924a 0x12f45eb80ed0b02 0x14dc26e87190e1e 0x24a4566891d0856)) (q (w 0x8741fe890f124e 0xbdc132815b00be 0x1f0c5b4470f8102 0x1da438ac715121f) (w 0xbdc076837d062a 0x12f45258716924f 0x1c64215896f0276 0x90c20e8927110a))) (q (q (w 0x249e4cf826502b6 0x1c7439787c11579 0x4ec25e84db0e2e 0x121c215896f17ca) (w 0x16042b688850e32 0x56c121841d124e 0x253c45f899d04ca 0x59418b4927933e)) (q (w 0x183c2018223088e 0x194432989891622 0x1d9c3c788010d8e 0x1a3c2ed87170e3a) (w 0x2f945bf813b097a 0x1c64225842b12de 0x268c49381ed110a 0xbdc38786f3133e))))) (q (q (q (q (w 0x90c20e89a70102 0x206132815b0c3e 0x1c3e28b8a430bc9 0x16bc387471d8b5a) (w 0x107425e88cf124f 0x269c09a88ce934f 0x1abc29b81e111b6 0x204129826502b6)) (q (w 0x292e20a8508934f 0x297e27083090d45 0x269e03f89a71185 0x23dc25e81e10e39) (w 0x238409d86f311f6 0x12f44934abd91d6 0x2af447181f911ee 0x20447588e10276))) (q (q (w 0x56c20e89a704a6 0x23f203fc42b00fe 0x1fc355408197ea 0x1fe02f82650e7e) (w 0x56e405876d182d 0x2dc05f80930991 0x29442f3426583fa 0x249e25e870e8e7f)) (q (w 0x1aba4d3c0730171 0x14fc3574a518a8a 0x2dc23b84c8957b 0xecc5094acd817e) (w 0x2ce61cf8b289427 0x2d225a6c14517c5 0x2926269857b1492 0x2d325b5c3b30669)))) (q (q (q (w 0x20aa5bfc41d0486 0x268a415c37d01f2 0x12f42ee4bf58c76 0x200c40287c3181f) (w 0x2d965b283129827 0x2db260acb970631 0x1b1a60bc37d03b6 0x8643ee4c1b8ca6)) (q (w 0x123415e86950ce6 0xa6433f83690622 0x177436889b70c82 0x20543f586c70d96) (w 0x1fdc3e588010f82 0x1ec43da87b91022 0x1ad42698c031746 0x137429643118af2))) (q (q (w 0x1ee62d683108f6b 0x2e2448283111205 0x107430b824314a2 0x1b223eec5b500fe) (w 0x23325c4c65706f6 0x16d420e86170622 0x1fc3ee8a5104a6 0x2af43ee8253119e)) (q (w 0x134c5bf431180fe 0x245417b896112de 0x2dfe52185dc8fbb 0x144260ec5af1422) (w 0x79c5264c1f95fe 0x2fdc3ee4c218b5e 0xc4452886af0a7e 0x3074040431180fe)))))) (q (q (q (q (q (w 0x134c6108929097a 0x15e418886f3083a 0x79c38a87a68103 0x2044b5891d06e2) (w 0x15e418886f30c3e 0x1c5604689a68103 0x1bba3d3c34f0721 0xa1c360825f077e)) (q (w 0x1dc00c47dd843a 0x1f2c3c283d697ef 0x1452611c5e70f92 0x1ec45b04c25967e) (w 0x294448d4c279022 0xc44379807f1853 0x1a3c28843118102 0xe7c0f389ca9857))) (q (q (w 0x2dd2188c3110486 0x204188807f14a2 0xc460f385e08103 0x20603f8abd0101) (w 0x1fa4e5c63b11dd 0x16bc5f44b75957a 0x2944474841d03ce 0x2045ba88eb00fe)) (q (w 0x1ad42d68b3a97d3 0x238c37988fb11ee 0x23a42bc84d317d2 0x2dd4040841d11d6) (w 0x303a040c07f14a2 0x309c59dc5790f82 0x2d625f4c41d0b5e 0xc8c306830117ba)))) (q (q (q (w 0xd7c3288403101e 0x1e9436586c709da 0x1ec40e988111002 0x268c35a850d16de) (w 0x281c20e84d317d2 0x15e41fe805f043a 0x2d6659b89048f63 0xc8c5dcc3891771)) (q (w 0x2d64180825917bb 0x1ec44b7891d158e 0x115c10e8a070c3e 0xff403f80810862) (w 0x1ec62bc805f16ea 0x2c643ee82a30725 0x87442e8253144a 0x188430f805f07fa))) (q (q (w 0xc145fb47dd8de6 0x23f242ec32504ee 0x24a425e87dd183a 0x15e43d886f3123a) (w 0x115c10e8a07083a 0x1fc04084310942 0x1ec602f8b7507fa 0x2b840e981450e39)) (q (w 0xc8c180890304be 0x874503841d101e 0x240a38ec3fd00be 0x21d412c8581166e) (w 0xe241c583830512 0x246c4ae84bd0e3a 0x8743d8895115c6 0x204218845714a2))))) (q (q (q (q (w 0x17c5ba83fd00fe 0x202c56989548e3b 0x1f2412f87cb1736 0x12f437e85e70fba) (w 0x128450385d90c3e 0x7cc2c0835f0796 0x115c4d6838710ea 0x17c5ba83fd0862)) (q (w 0x1fc528821d0102 0x1fc528895d0e3a 0x97c1638b228f63 0x87440783230602) (w 0x13b426988ce8f93 0x1dc23d4c7f70f52 0x18ec4b247718796 0x2d82407c96b0fbb))) (q (q (w 0x20143d9880f0b5e 0x8ec35986cb1006 0x294400c84e90d46 0x200e50383250af2) (w 0x2420b8b11047d 0x93c3b883251006 0x187c20e8281058e 0x1ec41af845514a2)) (q (w 0x128438e83cb0f92 0x2dd421884570896 0x20403f821d140e 0xff402f86210bb2) (w 0x2ec406a84e88ee3 0xa241a8834d0d46 0x8741808a250546 0x21723d8c61f07fa)))) (q (q (q (w 0xd3414482a3053e 0x97c1a986fd0dde 0xf2c3e487710f62 0x115c22a84a10e3a) (w 0x29440408a070862 0x17c1fe821d16ea 0x1fe03f85d90c42 0x20635a8581182d)) (q (w 0x194c35a858113c5 0x257443a85ad097a 0x1c764a8895512c2 0x1ac203fc07f0d55) (w 0x183c4b847718a8e 0x200436486510ca6 0x4ec1b887171022 0x241c4b188ed123e))) (q (q (w 0x134c5f247b190aa 0x200e51c83148f93 0x21761ea8a790665 0x1da440287731671) (w 0x25bc3e48960935b 0x25ba3e4c53b0a82 0x140c21584d117ca 0x258444285950e32)) (q (w 0xc544e680dd01da 0xdc44cf841d0486 0x1fc4be86f7125a 0x94c48a82f70d56) (w 0x24b412189ad11be 0x1aac03f897d0dee 0x26b646f8253122a 0x281e364868f09e1))))))))) (q (q (q (q (q (q (q (q (w 0x94c48a87c91359 0x25f420e824311be 0x11ec30747c980fe 0x1aba51cc611135b) (w 0x2b4e4318ac78a8e 0x1f2603f897d0f92 0x221407781eb13d5 0x237c129875d122a)) (q (w 0x14ec2a0896f12c2 0x23ec56388630d5e 0x17c1fe841d0f92 0x25f437b892d133e) (w 0x254a3e4c6ab00fe 0x3b407a88790e32 0xf5a38cc07f12ee 0x1374282499f97f6))) (q (q (w 0xddc0f583d69633 0x20ae2c3882a9647 0x134c12182f71699 0x101c38484ec969b) (w 0x21e44b885870ca6 0x2d34476875d1736 0x90c528895309a6 0x25e4310861f083a)) (q (w 0x2344129890712ee 0x1bc44b184310942 0xff403f86ab0f92 0x88c3d8443180be) (w 0xbdc5f283130d1e 0x1d9c48f88ed06e2 0x215409d87171022 0x2bda38bc90712c6)))) (q (q (q (w 0x90c218871711ea 0x25e4379861f083a 0x1f2437888d104a6 0x13d2218c07f0d56) (w 0x147c32984070e12 0x1abc4b880ef0b0e 0x1d745cd895310f2 0x17c1fe824311ea)) (q (w 0x25dc4bc86210c3e 0x10c44688253120e 0x1fc35587c90de2 0x194c2038a068e13) (w 0x25c45d58a468e2f 0x25dc4bc89530e2e 0x26a443c47178de2 0x87438b853715fa))) (q (q (w 0x247c4bb805f07fa 0x1eb437889070de6 0x1fdc3e58781100e 0x1da43b5876d100a) (w 0xdc417b8719062a 0x247c30f870911da 0x94c483824f0de6 0x1bc4218842b11a2)) (q (w 0x187e03f86ab0f92 0x10c430f8abd10a9 0x1aac3e486f100fe 0x187e31d89708863) (w 0x1c262e083a70da9 0x161c5028a570d95 0x2ee238bc37d01f2 0x1c661f683e905ca))))) (q (q (q (q (w 0x3bc3aec5871409 0xfbc17583b68ed3 0x14ec356476b87d2 0x1ec633486d08f5b) (w 0x2a2a3e4c58709dd 0x1ab20c7c18f0322 0xa141e341918a82 0x180c31348f58502)) (q (w 0x240038158940f 0x2bf633b8288948f 0xfa4162829f05e1 0x1bdc3d64b4d87da) (w 0x2edc1a683928f5b 0x14aa5acc0370236 0x2efc5db4b758b92 0x54c4a64b9b8602))) (q (q (w 0xfbc14e83289757 0xeec2e586ea977f 0x1b2c35a89a497d3 0x28742774bf78dea) (w 0xe341444bfb9376 0x100c3094c17870a 0x2cc659886ca983b 0x30b635a8c278b0e)) (q (w 0x81c1f74c2f81de 0x17402f83409863 0x32401b894c9867 0x30d61808323176e) (w 0x2a2a61bc4a30cf9 0x1892338c66f0ce2 0x14c0c34c398c06 0x134c2108ad69877)))) (q (q (q (w 0x624017832495af 0x17044dc4c3d822a 0xfbc1dc8c16987f 0x71c0d44c4187da) (w 0x310e052818e838f 0x13b2622c6530d91 0x10743154a1d943a 0x61c0168182988f)) (q (w 0x312e15f83ec9893 0x3136121841d0c4d 0x1fd2627c2590679 0x2a7636587f5953a) (w 0xa22628c9d30fe1 0xeec19e4c53876a 0x315e29a87b498ab 0x3166016802f0651))) (q (q (w 0x259a5f4c6f517d1 0x25aa62dc95709a6 0xb045504c5d8842 0x317e02a86269543) (w 0x1842630c1190a09 0x1a5c3744c638062 0x1a7c1904c658c56 0xc92634c60f18cf)) (q (w 0x13746304c6b8d3e 0xfb416286e898db 0xecc5064c6f876e 0x1c46388800498e3) (w 0x6a40d58083031d 0xe541f4408383ae 0x312c19e418f86be 0x9741a04c738772)))))) (q (q (q (q (q (w 0x31de0a2891098eb 0x28321e3c34d078d 0xf045554a0d874e 0x31e62c386ca9557) (w 0xc9263dc2870725 0xb2c19e4c7d8476 0x26c4163834098ff 0x26c41e38c818602)) (q (w 0x2f065e08324878f 0x572641c5cb0a59 0x2832642c009000e 0x1e1a506c3770b0e) (w 0x206c1e987878f12 0x322615f8342990f 0x144a645caab1361 0x1ad42e087091602))) (q (q (w 0xbbe14e82ee991b 0xf1e18083c70645 0x1ab2647c3bb1361 0x134c6174c918dee) (w 0x3c0038124985f 0x325602d833c9927 0x2dda64bc4c11039 0x3e43e44c99858a)) (q (w 0x327634d86e89937 0xfb264fc6030c45 0x2fea644c3b91912 0xc42824bfb89a6) (w 0x328e150860e9943 0x307e40a85c1183d 0xe9c35a8c870e11 0x1d1e3c48746990f)))) (q (q (q (w 0x1c2256dcadb136d 0xe9c53947098d6a 0xcbc1ca86ea994b 0x572653c6910d66) (w 0x26da654c301060a 0xa9411f4cab8b82 0x1645954cad8066 0x2cae10d8cac80b3)) (q (w 0x1b0a186c21f0619 0x192c33d464f8c9e 0x10ce1fe84328cf7 0x13a2302c4010c09) (w 0xfec20b44e987fe 0x10661fd8418882f 0x97a20dc3fb0835 0x874131425f843a))) (q (q (w 0x98610e826084c7 0x19f221ac3fd0869 0x1924331467d8c96 0x199632486648cc7) (w 0x8f211fc21b047d 0x86c120423d8436 0x1b0e1fd8bb48483 0x31b206bc35901ad)) (q (w 0x86c55043598a72 0x2ed63258c369543 0x197a4e7c111139d 0x854124465f8c82) (w 0x10361f9840c8493 0x19ca214c3f50851 0x191430046738c86 0x8a610982288c03))))) (q (q (q (q (w 0x2ffa38ac1fd0e29 0x19245894bff828a 0x12462de84909627 0x19c25fbc6f717ed) (w 0x84c4f346718c86 0x1c36386800493cf 0x12382c7050009 0x1ca406340058e16)) (q (w 0x1c2e3aa827e818f 0x9fa394c75704fd 0x1e5c224427f8eb6 0x1d5e3cc84488eab) (w 0x11223adc79d0891 0x1e8423744498f3e 0x125e3d1849688df 0x18023cbc7cf0c01))) (q (q (w 0x1f9c34a46018fa2 0x1e763f486948f33 0x1a523cfc7ed0d29 0x204406346958fd6) (w 0x125e4088496818f 0x1c9a3ccc8050f31 0x1f8423747278fc2 0x1e763fb879c88df)) (q (w 0x1d1239bc7cb0e6d 0x1e243a047458f96 0x1d363fe874c8e83 0x1d52385c7fd0e15) (w 0x1ffc38247558ffa 0x1ca63ff87288e0b 0x1d2a3abc7ff0ead 0x1fbc3a8474b8fde)))) (q (q (q (w 0x1e263f7878c8ea3 0x123c6c7ef0f2d 0x1f6c13f40058fb6 0x1c8e3df872284ff) (w 0x1d6a386c7bf0e19 0x1df4392475b8f7e 0x114e22980188e4b 0x621ffc3ff0031)) (q (w 0x225c00c43fb87f6 0x1e5e4a280188efb 0x621f8c3f10031 0x100400c43fd87fa) (w 0x113622680188803 0x6222cc4590031 0x24f400c47a19196 0x1efe49880188f47))) (q (q (w 0x623e5c9190031 0x24d400c47cf9292 0x1f6e48080188fa3 0x623f0c9410031) (w 0x24e400c47e7909e 0x1fae47380188fd3 0x623f6c82f0031 0x5c22e401990e6)) (q (w 0x1fbe44d845c802f 0x1172006c00d08b9 0x22d43f740138026 0x1816110860488bb) (w 0x1df206bc21f01ad 0x22cc3cb477d8422 0xfc644c83f08f2f 0x1802200c2210801))))))) (q (q (q (q (q (q (w 0x8643c646018432 0x1e8644487a08f1b 0x1efa3d1c8ab0f45 0x22543e547bf913e) (w 0x1f3e45c87ce8f97 0x1f6a3e8c8a30fa1 0x22bc3f047db9122 0x1f9e42187e68fc3)) (q (w 0x1faa3f4c8a70fd1 0x208c3f647eb911a 0x6643380188fdb 0x1f2a3f7cbb10685) (w 0x2c323fbc14d0292 0x8fa3fec2fb05f2 0x8fe1928bc1005e 0x3400980171299))) (q (q (w 0x5241fd47ff9336 0x5244a64805829a 0x5141974811829a 0x94c3134823873e) (w 0x213e3bc832e905f 0xecc61f88679036 0xbca439c14505ee 0xc1419242f38582)) (q (w 0x2aac19f48898466 0x225621088f09123 0x145c26d84231739 0xe7c48a48978a26) (w 0xbdc411489b874e 0xc92459c9111157 0x232e18088b58462 0x239e48486391221)))) (q (q (q (w 0x21aa480c63d12a9 0xfea435c37106ee 0x634063491989c2 0x310c0e840c785f6) (w 0x29e0e880a7039e 0x24c617b88031405 0x94c3124935873e 0x24f614f8c989273)) (q (w 0x314a4a0c3bd07d9 0xfbc1f482e505d6 0x25260fc8b68928b 0x6ea586c0370641) (w 0x2a5a5d8c3291656 0x13d254bc4d709aa 0x3bc5574c3781de 0x2f6c27a4c438af6))) (q (q (w 0xc52629c17117b7 0x2ae65518a3b1572 0xa22581cb031741 0x2e725d0c2eb05ca) (w 0xe541f34c6d825a 0x2ad62d38ab49933 0x32b625984b90891 0x20ea657c5a90bc1)) (q (w 0x32c645e899b1742 0x4b4659c2ff065d 0x32de06e84f0996b 0x15ac65cc5a70bc1) (w 0x32f601484f49977 0x5aa2b5c56b195d 0x13ba657c0e30256 0x1f0451d8a091382))))) (q (q (q (q (w 0x1ffa65fc5e10f86 0x1a4c1974cc18b9e 0x28ec4ea84ef1987 0x4cc0b587310e5e) (w 0x16002872c998b 0xfc265cc56f1971 0x140a663c10d0242 0x37c3864cc98242)) (q (w 0x3336348832c9997 0x1b52667c091016d 0x4c40b743ad875a 0x31b609b8c6c99a3) (w 0x73a669c133065d 0x28244fc4cd58e8e 0x27e63e687c10ef2 0x1b2266bc5790bcd))) (q (q (w 0x311266cc6410c8e 0x33764aa8cdb8d6a 0x1b1a1c0c77b0701 0x1ae4365477b8c8e) (w 0x2eae0aa8baa99bf 0x338615982b50da5 0x338e1fb83f309d9 0x339615982b50dad)) (q (w 0xacc1588ccd19c1 0xacc1588332999b 0x1dee320877a99c3 0x337a673c28f0d99) (w 0x140804ce986ca 0x33ae39c87fa800b 0x1b42676c4af0f35 0x141a677c6470c86)))) (q (q (q (w 0xec1fd4cf189ba 0xd941cc83d099e7 0x5c00987a299eb 0xa4c6734cf7801a) (w 0x33ce10d8cf299cf 0x167a67cc6bd0da5 0x26fa67dc50508f2 0x197a67ec46108ca)) (q (w 0x13b267fc75b0faa 0x1e0c1e84d0189aa 0x2fe40b84d038e66 0x28245e3832e97f3) (w 0x282436a4bc793aa 0x341e58289dc9a0b 0x140c28284790831 0x2d2a684c009021a))) (q (q (w 0x1ad45b64ae995d2 0x1062686c5b51a17 0x2de41e84d0f801a 0x16c42d3875a96f3) (w 0x137429b85028b4f 0x344e25186ee9a23 0x178268ac73302cd 0x16042f04d178af2)) (q (w 0x87c10d83209a33 0x347634d83249a37 0xcba68fc38b0651 0xff2690c77f13aa) (w 0x2ef41eb4d23821a 0x2f1a5dec3750cae 0xb2c12f4bc78742 0x1812692c6270c46)))))) (q (q (q (q (q (w 0x2f1c53a46058c9a 0x28f42774a758742 0x2c341914bc78bc2 0x349e50486d2961b) (w 0x1782694c2cf0cf5 0x13941ff4d2b949e 0x178451386d09a5b 0x34c604981ba9a5f)) (q (w 0x19f2699ca27136d 0x29042f04d35893a 0x34e652085e69a6f 0x24ba69dc43d02dd) (w 0xe7c1974d3d99c6 0x26fa6a0c1331a7f 0x277c51d86590816 0x4cc1cf81d08817))) (q (q (w 0x92c1e0833c9a87 0xb6616c83d69a8b 0xcf26a3c5b30bc9 0x173c2954d498496) (w 0x353621886249a97 0x1b226a7c6cf0c46 0x341fe4d5186e2 0x14142c9858d0192)) (q (w 0x2d726a9c05d0a02 0x355602e84a10a52 0x1ab26abc0d10345 0x113c2ce4d598a7e) (w 0x12fc2f2459d8b42 0xac04f45a183ee 0xf4204fc0bd017e 0xa1c1e44d5b8742)))) (q (q (q (w 0xe245df43c5878a 0x1b5a1e4c6f5076e 0x2ac42794bbf9032 0x357e0a881829abb) (w 0x317a6b0c0730995 0x1bcc3564c5f80a6 0x35964e985129ac7 0x27842f14d678f82)) (q (w 0xd0402981849ad3 0x35b634785129ad7 0x1c3a6b3cd670bc1 0x18e446d4d6f897e) (w 0x16d40404d7191a6 0x1ad458d88128103 0x1a3c5b64d73936e 0x28ec64d837d1aeb))) (q (q (w 0x35de2bc85e10f86 0x17c165862104c1 0x35e62bd8cbe8c43 0x274c4dd4d7b81f2) (w 0x54455b852e9afb 0xe346378c169aff 0x36062d78d6698df 0x12f42d784210e1d)) (q (w 0x14b425084329b07 0x1e826c3c52f1b0b 0x16bc4dd4d8980e6 0x36360a289ba9b17) (w 0x363e0c180510311 0x36465b6868f1acd 0x26aa5a8cb510d99 0x236a50ec407143a))))) (q (q (q (q (w 0x5146be4d938c7e 0x365e3e085dc9b2b 0x18926ccc1f31491 0x2efa6cdc62300fe) (w 0x2efe4d58669167a 0x183a6cec1e7173d 0x11042ee4d9f8c06 0x274c5d687c11b43)) (q (w 0x15e426989ab0f66 0x3696301860c9b47 0x14ba63fc2cf18fd 0x9745034da789ba) (w 0xc0464a89b09b53 0x1f043478d64992b 0x30da52ec5e514ba 0x108428b4c37880e))) (q (q (w 0x19dc64e8c549acb 0x2cb42f04c9d84b2 0x36ae3018d9a965b 0x1c426d6c66b0da1) (w 0x112444b812f0272 0x124424b4daf8f36 0x28244e9866b083e 0x125e50486d08923)) (q (w 0x1b1a6d8c6f30dd5 0x14d452d47f58fea 0x349e69388009b67 0x2a826becd7d0e5d) (w 0x2f026dacbb7076a 0xe3c5cc4db781ba 0x36ee08d8c7c9b73 0x359a6dec1551b4d)))) (q (q (q (w 0x15b42d28dbf89b2 0x2da44f086cc9b83 0xf5a6e1c57d0caa 0x37161ba8ce799ce) (w 0x1ad46e3ca1b0da5 0x372e09d85149b93 0x8140b7806b1059 0x31443534dcd83a6)) (q (w 0x299653284ec98a3 0xfbc1f483551541 0x37464ea87f09b9f 0xbdc6e9c32f0d4e) (w 0x375e30186a29bab 0x253a6ecc2f70629 0x55c2964ddb8742 0x377e37b85f69bbb))) (q (q (w 0x378628080390a05 0x55a5edcbdb02d5 0x158429680d102be 0x2ba44a74de38ac6) (w 0x37926f3c6f11bcb 0xe7c1bb8de70dd6 0x379e1068dde9bcb 0x66c1aa81d91bc9)) (q (w 0x15842b281a50b0e 0x6246b085f48337 0x21c408782011ac3 0x11546f389170336) (w 0x37844978561089e 0x73a0cdc5630ab6 0x16d440d87470766 0x1dc5764de593ba)))))))) (q (q (q (q (q (q (q (w 0x76c0ab88711bd3 0x37ae06881d307e2 0x179a6f6c0d102ad 0xbb44164def83da) (w 0x20b6031806b04ea 0x73c0b787330e85 0x4cc1d985b503c2 0x14cc219807f105a)) (q (w 0x14fc49b884d1bda 0x11540c588ff0a76 0x1d0e46485610ac6 0x24dc6f5cdeb1bc9) (w 0x378c094884d1bce 0x62c47f87430a5a 0x23242ad85610ac6 0x14b40948dea8e87))) (q (q (w 0x15842b1818b0a7e 0x37926f5c8ff1192 0x37ac42681f90266 0x23fc3a189170316) (w 0x24dc29d8de28e87 0x66c4264deb8e86 0x14b406883f11bd6 0x23fc3a189370a76)) (q (w 0x24ea0cdc5610ac6 0x378c42647438c76 0x1bcc3554de3957a 0x252451e8ce29bd7) (w 0x251c6f589170af2 0x2af4426819b129e 0x14dc497853b126e 0x15e4671419b9bc6)))) (q (q (q (w 0x37b63d98a3b1bc7 0x24cc1fa83f71b96 0xc8c1828cf29be3 0x222420c4df38652) (w 0x3b40b54df58012 0x36c445589169bef 0x1e641ca86b5129e 0x15941fc82f7065e)) (q (w 0x1de43d9813b0ac2 0xfd41fb8dcb0f76 0x37ee0fc816a9bf3 0x47c1c58df30a0d) (w 0x2f8c12182729bfb 0x37d4679832505ea 0x331c0b780631192 0xfdc6e587bb0e72))) (q (q (w 0x331c283813b07ea 0x24bc6fc88e503c2 0x156c2b1844f1be2 0x331c2814df19266) (w 0x1a0c3694df58a82 0x253c4a386b50742 0x17e437b86f1122e 0xfcc1fa8447095a)) (q (w 0x37e40b284f09bf3 0x1ecc51d83f303a6 0x2cf440c87b70f2a 0x5961fa83f71b96) (w 0xe2c17a8d41122d 0xfc411889b5064a 0x5ac0778871032e 0x156c6fa892f1192))))) (q (q (q (q (w 0x24bc0b28cb70ac6 0x15842b183f31bea 0x1ce43bc813b0ab6 0x372c3d98a3b0f76) (w 0x32de49b83f507ee 0x3d449785410a05 0x376c48b4df581ba 0x376e2fb8ddf0de2)) (q (w 0x15046efc4f1125d 0x37d40b581d31bb6 0x32dc47282f7065e 0x1ce451d8df1126e) (w 0x372c3dd87b30ef2 0x158c1f983f707ea 0x24cc09d855b0ac2 0x3bc2bd84f4996f))) (q (q (w 0x37c606583f09bb7 0x37d62d683a113f5 0x283a6fccde3125d 0xfd46f187a513a6) (w 0x37846f84a0f87ee 0x156c2b185450a06 0x37fc507892e9bff 0x161c6ae815a9c03)) (q (w 0x24dc6f3891710d6 0x15841f983f71c02 0x24bc47288710ab6 0x37408a810f1bfe) (w 0x66c65b884d1266 0x2e1c3694d5d91fe 0x1e044098801079e 0xbdc1b887990fca)))) (q (q (q (w 0xe8435a83f907ee 0x28365068870970f 0x245c4a78d610402 0x24da6b0cde70de2) (w 0x1ab46b08e01941e 0x158422784551aba 0x37fc49789330ab6 0x23fc0cd8cb7109a)) (q (w 0x35863338daa9abb 0x24fc31d86d71276 0x38025dfcbbf1032 0x37fc49789330a8e) (w 0x23fc0cd8cb7109a 0x24bc50789329c03 0x66c65b884d1bfe 0x28344a74e0391fe))) (q (q (w 0x1ab41f886f109ce 0x24bc49985651aba 0x24dc6f389171bfe 0x66c65b884d1c06) (w 0x15842ad8e0111fe 0xfdc1fa8dca8337 0x28362c38ce28acb 0x37c265bcaa70629)) (q (w 0x7945c54ce3822e 0x16bc0ed8d669717 0x1a9a6f3c1451abb 0x274c5084dff8fe2) (w 0x251a700c6a70fe2 0x38164a58e038c7e 0x372c499419b8336 0x382631b893e9c0f)))))) (q (q (q (q (q (w 0x2ba61bb858715d1 0x4a4705cc510a29 0x682706c3f707ea 0x6861918303060a) (w 0x1eea707c2330651 0x2644f84cd599aa 0xfd466a85189c23 0x1734376451987ee)) (q (w 0x384e07c831499ab 0x8f270ac7f90d4d 0x373c1944e17854e 0xc1411883f09b9f) (w 0x232270cc3230652 0x4741f84e1b8466 0x1de46a040cb8196 0x213c3dd4e1d8ff6))) (q (q (w 0xbdc70e86a6909f 0x387e1aa81a29c3b 0x14ba710c4c50bf5 0x60a711c52d0942) (w 0x14b2712c547041a 0x287c0d44e278a6e 0xbdc6694a1f862a 0xdf40768a1e99a7)) (q (w 0x11e42824a1f85ee 0x344429b8cfa9c53 0x38a42814e2b89ba 0xb541eb89169c53) (w 0x18c4648275105a 0x33ec281482d82de 0x1e1c121882c99f7 0x372c3dd813b0e72)))) (q (q (q (w 0x38ac49983f507ee 0x62c50f88e5198e 0x21c449b81ed0b02 0x20b45f78be2905b) (w 0x372c3d989df0276 0x38ac49983f507ee 0x7b450f88e5198e 0x62c43889370b02)) (q (w 0x20b41af81a0905b 0x62c50f88e5198e 0x21c449b81ed0b02 0x33ec06c819c8343) (w 0x6844268ce30a8a 0x380c528894a8343 0x287e16a8276905b 0x90c11182d504e1))) (q (q (w 0xdc45f2831307ae 0x1abc4a54be585ee 0x2742663ce0317df 0x37ac4a74ce38856) (w 0x38ae17b87990d6a 0xfe44648e1911ca 0xfd41fb8dcb0f66 0x38aa70cc933109a)) (q (w 0xfdc6e587b307f2 0x2394499884d07ea 0x2f9270cce190716 0x5bc031871b0f0e) (w 0xfdc6e587bb0e72 0xe1a5f2c13b07ea 0x26d41398277057e 0x38ae4a188990462))))) (q (q (q (q (w 0x23247158be511c9 0x245c0fc816f00c6 0x372c3dd87391c32 0x331c29b89330276) (w 0xfd41f8882d109a 0x684065893707ee 0x23fc0cd8e031296 0x253c6f589169c33)) (q (w 0x78428c8de5073e 0x24cc426813b0b5e 0x146649b85370a8a 0x24ca715c5d11c4d) (w 0x37944a78e2b1b02 0x36061fb813303c2 0x62c6c081831099 0x364281856901a2))) (q (q (w 0x140c71481ad002e 0x32c70c80d90a32 0x62c47f89430342 0x24dc701894b0336) (w 0x6865b489468197 0x1bcc0d081f9122d 0x28ec3e186ab035b 0x14b429f8de3109a)) (q (w 0x37c228cc5790ba2 0x23941af8323161a 0x202c17a82f70d96 0x378c3d28ab10fca) (w 0x1ad42bc83f907ee 0x253a28cc519129e 0x23926c0c9d113ba 0xbdc6f2c35f161a)))) (q (q (q (w 0x1ad43f286cb05ea 0x55a6f8c3f907ee 0x252c28c80d10a7e 0x24bc49b88ff1c06) (w 0xd543774e198196 0x3440cd81a306b6 0x38ac6f8894e9c57 0x38646c08d550946)) (q (w 0x1e945588a091016 0x146406883f11bc6 0x24bc49b857911fe 0x1466701894b0196) (w 0x202c17b8de50d95 0x378c3d28ab10fca 0xfe41fb8d818d6a 0x13941ff86a10af2))) (q (q (w 0x34841e84de59132 0x79c6f8c3711a43 0x239448b82f7073e 0xd3c1aa83231b62) (w 0x55c0ce81a3021e 0x4a42928de5129e 0x24bc49b819b11fe 0x1a64701894b0196)) (q (w 0x146427283ff0d42 0x18d44a3419d9132 0x10ac6f2c93f0a4b 0x6b470f86ea9c33) (w 0x378c4268a3b0f86 0x174470c85310a7e 0x386627286990af2 0x67470c8d81129d))))))) (q (q (q (q (q (q (w 0x146435084e507fe 0x23fc1fc83f71132 0x15e4701894b0336 0x24cc065892f126e) (w 0x251c0f38b68833b 0xd6c1aa8db1122e 0x21340f081a086b7 0x355c06c852d0a7e)) (q (w 0x27744a7835b0346 0x1e9450489330af2 0x24dc6f18a3b0f86 0x14fc6b140d9925e) (w 0x21340f085e08343 0x175418889170342 0x378c51d87c30af2 0x24bc06c85a3126e))) (q (q (w 0x66c47f819d1266 0x283c0658e031296 0x23fc49b80cb125e 0x36631a893e8197) (w 0x252a0cdc5471921 0x6760658e03158e 0xfdc1fa853b1c0d 0x14661d98cd286b7)) (q (w 0x1aaa4eec2070bf1 0xbdc34a4a0f8dee 0x1a5635a83f907ee 0x20645368a0f122d) (w 0x17044994cd3967a 0x334e66986af0a76 0x1aba6c0c5930a11 0x6744268cd306b6)))) (q (q (q (w 0x23fc701894b0196 0x159407a8a2a833b 0x14ec2a08933125e 0xc5a1adc3f307ee) (w 0x1bc43554a2b8e36 0x32c0ce894f19a7 0x14b2065ce031296 0x68a0cec52b00ba)) (q (w 0x79c1ea45618ac2 0x14dc0ce4e07873e 0x18c449d4e1989ba 0xbd41af83210466) (w 0x1a543f286cb11ca 0x1aac0d6894f0d6a 0x1f0c2bc83f907ee 0x2324558880b1476))) (q (q (w 0x245a0d6cde30f4a 0x27344a783710de6 0x1ebc558871b0d2a 0xfcc1fb80f509e2) (w 0x1d163a287769c3f 0x4cc6a0839f039e 0x24bc0d689369c57 0x38b6357895b0a76)) (q (w 0x23fc7168abd1099 0x38be30187429c5b 0x189a718c2551191 0x38c44a3842f1c5e) (w 0x38c620b86109c5f 0x32c7168e2f127d 0x38be02d852e9c5b 0x2132719c6610479))))) (q (q (q (q (w 0x1ee449b854706b6 0x3d4278435b87ea 0x8f23dcc3f307ee 0x18440fc866117ca) (w 0x151427b884d0c1a 0x375c2b184e90026 0x180c6d586750db2 0x1bcc4a389170e86)) (q (w 0x24cc003800f1286 0x1a522b1c30f0d56 0x158c4a7850d167a 0xfdc1fa830f01ae) (w 0x32c71686af1266 0x95450c456391fe 0x18ec031893b1192 0x15144264695888e))) (q (q (w 0x179449781f91277 0x274c51d87c11bc6 0xfdc1fa85110f66 0xfcc1fa86949433) (w 0x372c49d892e8d2b 0x1e3c51d89d31bc6 0x251c25e86950f22 0xfdc1fa856311ca)) (q (w 0x23fc0658e2d1266 0x1a1c1ea45638d5e 0x20640b286950da6 0x2cf447287870f2a) (w 0xd6c1d087bb0f6e 0x251c48b85650d6a 0x17b4497884d129e 0x151c2f486f10dee)))) (q (q (q (w 0x1aac2b189370a82 0x24cc06586170d5e 0x5ba065c8ff1c5a 0x34a4375435b80d6) (w 0x32c6f245638dce 0x159635a87b08197 0x1c413a46878b5a 0x1e3e58787f08d2b)) (q (w 0x1a446e947b78d4e 0x32e0658e049277 0x1c3a587c37d0629 0x672222c9c7088a) (w 0x1d141974be58d32 0x95450341cf839e 0xbdc5874d29885e 0x374e3348dc8961f))) (q (q (w 0x1cdc70a4de58766 0x38b60358e1582de 0x38d62b485951a79 0x38de103838b0369) (w 0xf426e6c1331b99 0x38ee1cf8e3983be 0x3bc4728e3710e1 0x13c43dc856901ba)) (q (w 0x24bc1f983f71a7a 0x1ad450d8a6a8f73 0xc1427280da94d7 0x140a69ec14b020a) (w 0x29c41eb4e3789c2 0x38f6155866494e3 0x184270dce1b0649 0x7ac3834e3f8c06)))))) (q (q (q (q (w 0x390e1d083ce9c83 0x39162e386bf0acd 0x391e24d849d0dd9 0x2e0a724c20d0bf5) (w 0xe841974b8386ea 0xaa43324e4b85ee 0x393e271819c9c9b 0x17a44a781651ab5)) (q (w 0x372c3dd87870de2 0x14ec49983f507ee 0x151c4268541125e 0x28344388e350d56) (w 0xfdc6e587b31476 0x213429d893307ea 0xd7c2a0892f0a8e 0x245c06e8dcd036a))) (q (q (w 0x21c43dc84f11c6a 0x1ce406583f3141a 0x372c3d98a3b0f76 0x14ec49983f507ee) (w 0x24bc2a3884d11fe 0x380c4a58cc70a82 0x199c6d587428197 0x206434386d1127e)) (q (w 0xfdc1fa8511167a 0x1ad406589370b5a 0x59635586f3129e 0x2efa2f4c7df0d19) (w 0xfdc1fa8511167a 0x12f450c46878b5a 0x28361b883128f73 0x59448b87b90d5d)))) (q (q (w 0x24dc2d780cb126e 0x2bc446441658196 0x2394223860300c6 0x6b470f8795127e) (w 0x378c42687430f56 0x256c357892f0a7e 0x23fc1f9894307ea 0x24cc35580cb126e)) (w 0x32c49b84bd02ca 0x197 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1703885830509216145507382959587332),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(44,13825794191),(63,1121523314164293729),(64,69825498357789),(65,3166850113202627131669033295454383770093912081),(79,515044718053547161499015979150),(83,3189150858733424164177580376735061221264506897),(99,124824616379945275300675603),(101,136901412397123),(107,100067639189659),(108,15435964483),(173,1927591222076416020),(199,1153027618216861757),(200,140754200305877),(205,136904298733721),(206,999917878962176135),(208,1148554808607121561),(227,703178657696796512912180224020),(231,28412044404934395033763862),(276,1315106069726666756),(286,810742502202318980),(287,8412530547011919970441),(288,1026919682631049348),(292,1324114368627269638),(303,819750800968704134),(304,1035923583082487942),(305,1035927981531652230),(306,554659403773521579766935830664),(319,14794766160564486242338),(356,139653278580849),(364,11806208974138261110801),(375,864788446912512165),(377,864796143695265936),(390,837769598330101906),(392,1585320401457348673),(411,1387141674270367780),(425,75867068865325044331724948),(428,968391031027835033),(429,1261025489527685137),(448,117268165960611931365933084),(451,8633927506343123763357),(470,1720444884831944763),(475,9408893426020367302818),(481,864796144030826669),(482,139650863194294),(483,9371810781190369230996),(484,5172593872878760172897590335242388),(486,4685909891720541683777),(504,80273342496835),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(517,1878056576125411405),(518,11953940565911115702276),(523,116561924366468),(524,125358017388676),(525,125358554259588),(530,12618036870511105556559),(532,12027736550504854511622),(536,1121523314164293758),(537,126457663250566),(538,126458200121478),(546,29319919505392267518222358),(548,15053020595190753755202),(550,923326993851793540),(553,932334193106534532),(556,986377388634980484),(558,119860593524899),(567,128452353245149422426816524),(584,124826276857163625293021263),(586,846776247359185044),(587,1860056473280561246),(627,9224371956933029240979),(628,981902380739747986),(646,12618144956902162448454),(652,1396185707164639257),(658,843843),(688,122608030015634),(689,9445881521098660233422),(690,1720444884228038750),(693,1585320401255964704),(718,123160135106716),(720,1585320401456799761),(723,122408425186410819356295234),(756,15680241429891399680048),(768,1819510331262394434),(770,15436906723),(773,17047519358),(783,125359358877792),(784,131404995559591),(807,139654822838458),(815,13429734148748914294828),(817,15906668748),(818,15906472108),(824,2576140873485644109582156943425570),(825,13503521126143398363182),(829,131407076245678),(830,139654017433774),(835,75260318252965478397403198),(842,792726454291079303),(865,125358554259621),(877,8634107675069847797893),(896,14351864145614343290884),(897,12544222866021097381908),(898,14499438098204019703812),(899,1261038134381191188),(900,210015244443713),(901,14352044302795457003554),(902,14942159955973048942596),(903,29319919505397767626555414),(904,15089733908562725355524),(905,7748447747163028619411),(906,7674552683927042113669),(907,549486988999696413),(908,633896029395861152452834492561),(909,3547445),(910,76775202224713443108986964),(913,3318029),(914,3350797),(915,3481873),(916,14499618255385133416482),(921,3449113),(923,3514649),(924,3547417),(926,1866192158128120523177374324523020),(927,1445708812874547232),(928,3547421),(929,15301746755),(930,2547999),(931,3547423),(933,3252517),(934,3186983),(936,3252519),(938,14352044320389790793794),(939,14499618272979467206722),(940,14610298719827390726178),(941,14942340130748496445506),(942,1531271707766267924),(943,15089914065743839068194),(948,1531271707766267929),(949,633902377769060657947357741201),(951,1031448573240516772),(952,140754200305817),(954,3449143),(956,3547447),(957,25502244956),(958,80273342496803),(963,3547457),(964,3252551),(966,1787985133870800962),(967,207266465456183),(969,15302393920),(970,3481929),(971,80273342496875),(972,1878068121400131634),(973,14610298737421724516418),(974,1896082519909613618),(975,1945622115810689074),(976,92368775725188),(977,1026900988382969956),(979,864795044384964763),(980,15533122372748851191876),(982,136904298913985),(984,14093884496544566927454),(986,999917878962200726),(987,69827109330999),(991,954843394345042004),(996,1531270608053313556),(997,864771401797632064),(999,80273342496880),(1000,963850593599782998),(1005,819735405523927094),(1006,125358687789142),(1007,3481969),(1008,1035908187637710950),(1010,1860053722890649650),(1011,684627416702812184),(1012,1008886589873487968),(1013,810728206269186100),(1014,657604719426961424),(1015,8634116662475879710870),(1018,207266130002012),(1019,7084373967159050666048),(1022,2150098842092411620113824656441348),(1023,1117012568181407864),(1025,1400652473018236948),(1026,7268841412844082880644),(1031,15302574166),(1032,9150409303414520447096),(1041,1396163717603188786),(1045,46732801359901),(1046,14295441475),(1047,1040455772025577641),(1063,1544768760739938326),(1070,19647332212727234408218646),(1075,1724912745834758166),(1077,98966516015165),(1081,69824827285557),(1092,1031423831812767891),(1096,77077654900915705845399702),(1098,1035926876180766772),(1099,983027757818548724375484547076),(1101,139650191073343),(1109,1396163717603188789),(1113,11437801042410593591349),(1114,815249400431542405),(1125,824258248953725061),(1132,1031448573777313925),(1139,125356540370998),(1146,139650863194285),(1152,125358553636948),(1159,1873559573903409184),(1164,7859263343234412232836),(1171,34155733495849772264980502),(1176,3210012724991399206932),(1178,3210026235790281318420),(1180,1071983720075288745),(1181,554009278781251606),(1182,9408970012502665863330),(1184,9445881489758954578080),(1186,633896029395852146353091379345),(1188,12987016787981905698841),(1190,1116972980930379896),(1197,16711868629),(1231,19647258394216945212899348),(1235,62870046267194771252543621),(1236,1441187618913443869),(1237,1540287703718486098),(1238,1031448573240713380),(1239,2892057),(1240,104465887043734),(1241,846776247090577541),(1242,846776247090651269),(1243,210015244501054),(1244,210015244501047),(1245,1540282755446382614),(1246,6383316631413488566420),(1247,14021056779272367808580),(1248,1720444882952806462),(1249,1265563178176659478),(1250,28412966809682178847457288),(1251,436896997308571656),(1252,27808430157955459302195208),(1253,125356406087732),(1254,11363577188362450542617),(1255,869294245831483545),(1256,9408812373322977894598),(1257,3383639),(1258,3383607),(1259,1265545583842967574),(1260,18740379584583234373206036),(1261,25691961310803128658108438),(1262,77379554490089513994952861),(1263,3416445),(1264,3121505),(1265,4501491996077509541968),(1266,4501491996077509541920),(1267,30225580658762184805892100),(1268,130857387319462),(1269,26297272838392927807021076),(1270,14093884496544566927422),(1271,1153061708313116883),(1272,66498963579883003948712076),(1273,12986944728738130296861),(1274,1265563178176757782),(1275,28412966863725374375903249),(1276,13023973324872827199510),(1277,12655038443398636167190),(1278,1540282755446104086),(1279,62870636653085369849487502),(1280,1396149973036736534),(1281,1396163717401862197),(1282,1531274456680013844),(1283,127008962560166),(1284,3383679),(1285,3137917),(1286,1387144422915194916),(1287,16711950529),(1288,1540278907021344823),(1289,69824827531319),(1290,11363464594523139842073),(1291,11363568183911840456729),(1293,3137657),(1294,31133566520768538924982354),(1295,92919739514929),(1296,3121473),(1297,2271904730338006202848682145497134),(1298,100617461989524),(1299,3137889),(1300,1724931989905735712),(1301,1950087779065298964),(1302,3468379745758919294996),(1303,77077323035185857238147232),(1304,140204444491992),(1305,3121461),(1306,1855536379099480096),(1307,1445708813008764960),(1308,125909249663140),(1309,3416405),(1310,2892117),(1311,3448953),(1312,2891897),(1313,2892119),(1314,12654903335411828523040),(1315,117657945956485),(1316,29319661241973535297241117),(1317,8449599696438547349637),(1318,29319919527919614859722784),(1319,3514721),(1320,16711852185),(1321,2629941),(1322,210015244632158),(1323,3121493),(1324,1720444884026638419),(1325,990910679707459732),(1326,314466089897991987591668563990),(1327,1126024165952250003),(1328,3407993),(1329,2531449),(1330,544986138151632964),(1331,544983389372448788),(1332,6863004042621361627236),(1333,572023679438299191),(1334,1720444882952658999),(1335,2810177),(1336,544971293066657824),(1337,544971293200875552),(1338,38386863053414549262958614),(1339,38387453479834795660148768),(1340,2629943),(1341,125354527039512),(1342,689132662241525788),(1343,70729281728435107755532450),(1344,544965795038658580),(1345,1387138925356941332),(1346,9150274193224595308596),(1347,1400655222401269792),(1348,3514653),(1349,2150158270771006118241827568320546),(1350,824256599686299783),(1351,103366241001619),(1352,117110606307475),(1353,1540278906014556182),(1354,1148524020133937302),(1355,2150145892881844370974053398265860),(1356,104465886789779),(1357,9445881489759759949984),(1358,207266129870908),(1359,103366375415956),(1360,1053947328648847525),(1361,3416373),(1362,18135842874288826065534996),(1363,2793781),(1364,1071983718196240553),(1365,9408893424920318804130),(1366,3137857),(1367,29319845709414273399390228),(1368,3514709),(1369,11342733448),(1370,1720444883154198590),(1371,116010759012502),(1372,15384967400829514850324),(1373,14905446625006743552034),(1374,16711868569),(1375,1040428282288341127),(1376,115465033918152339079282710),(1377,15237582613719651172374),(1378,7969862734086948462728),(1379,16711950489),(1380,1400655222401368096),(1381,1860016886029533206),(1382,67707446749699107198189704),(1383,169882734526524),(1384,4501419918139754577940),(1385,1144051209650290712),(1386,1711434935120134173),(1387,3800443658184345960468),(1388,106389051217826614903808017),(1389,4686022493256701952060),(1390,38386789266441003673731110),(1391,11437553318590417354790),(1392,869298093920936096),(1393,9482747966750613733440),(1394,38385793119740276106379296),(1395,1126024165750956215),(1396,4685855836428841517085),(1397,208913383972924),(1398,7969714102104837128325),(1399,1040448074437419092),(1400,8634107675067700027528),(1401,176479804293180),(1402,4501442432289399406621),(1403,1121519466880598168),(1404,1387154318989631508),(1405,1540284404713799750),(1406,77077839598069161934553250),(1407,3449175),(1408,3137879),(1409,414377898989232148),(1410,3137847),(1411,572010482681397286),(1412,414377899324776473),(1413,194071990337596),(1414,103366241173637),(1415,1387138925356883988),(1416,1053968222054351044),(1417,130305819484296),(1418,29319587432472643843104788),(1419,4501442453731889610784),(1420,972895731307806868),(1421,229256362426428),(1422,1121519466745888855),(1423,1121512865649139799),(1424,1860039978257104966),(1425,1441187618107924505),(1426,11806488200064608370720),(1427,99517748903997),(1428,1396149973036736550),(1429,125355601207437),(1430,38387896215219308503482400),(1431,1932097572764876880),(1432,4501419931885596278804),(1433,15302066200),(1434,1724931989905834064),(1435,572010485164671031),(1436,1396151622304178214),(1437,1855545175393943637),(1438,3514711),(1439,2810167),(1440,10330415389651463372805),(1441,8633900483645847994530),(1442,208915732987996),(1443,11437553318590417379366),(1444,12544222866021097578525),(1445,208915732856892),(1446,77380070868302693309612176),(1447,1585329197751713824),(1448,3984933619668022165536),(1449,229256362557532),(1450,1589806406750928928),(1451,29319919527907518889558048),(1452,58035486821996606589673605),(1453,1535780805556273184),(1454,117661570228358),(1455,2531609),(1456,1540282755446382662),(1457,4685887361626099081248),(1458,19647332235247982129479712),(1459,19647332235247982129446932),(1460,1585329197751697440),(1461,11437553313092523573270),(1462,4501442454832206544928),(1463,38386973855493775927328800),(1464,29319919527919614054105113),(1465,140754200223957),(1466,8302007728900404797638),(1467,1148555905367113890),(1468,4501491978483175751712),(1469,4501491978482571673632),(1470,1544764912113598486),(1471,1544788004811014224),(1472,1589800908387303449),(1473,1711434936193916973),(1474,1441249191900184608),(1475,4685981938318121033781),(1476,1711434936193818669),(1477,1585329197751713809),(1478,1531279404817883156),(1479,1531279404817883218),(1480,810733700538114069),(1481,69219341839916252242026516),(1482,14021056770475804819476),(1483,1391662868097105940),(1484,1031427681043259565),(1485,103366375415941),(1486,14647012050793696116740),(1487,1585320400987488288),(1488,8633945523490613641361),(1489,38386973855493776128655380),(1490,102770058275970783453151252),(1491,4501491993328126410772),(1492,14021056779272367808532),(1493,9150553435095270719608),(1494,1878051627853185084),(1495,1711434934784729157),(1496,564567155771003225575670390932),(1497,15302197361),(1498,139654017376430),(1499,103366375415972),(1500,8633945525140149616802),(1501,1017928977325973682),(1502,4169378527561426247712),(1504,99517749108884),(1505,70730683680981960566825122),(1506,11363577184513824161817),(1507,29319919527918515347783700),(1508,19647258394216945212899336),(1509,11363577185613537116185),(1510,572019281593335863),(1511,66497856775238581375606917),(1512,92368640614409),(1513,1265564827779727392),(1514,29319845686869884097691656),(1515,864776896871931929),(1516,1720444882952634419),(1517,27808430103891370167156756),(1518,70729281705917659374436500),(1519,1126024163603177619),(1520,2810165),(1521,26297162157928486757777430),(1522,1130525566757953671),(1523,100617461874751),(1524,9408965501208202059959),(1525,27808430166941764950343700),(1526,1387155418031349785),(1527,14496497731),(1528,1121513969187749985),(1529,1531332181376016466),(1530,17046683749),(1531,114857435503259685390876732),(1532,1445673074249859080),(1533,3468402264857574031380),(1534,19647332181193240051105812),(1535,1396163717603188774),(1536,27808503967428858670661652),(1537,12618144956902162473030),(1538,1261025489527668741),(1539,117661570228391),(1540,1860039978257006617),(1541,1396146124611698710),(1542,972894631594008597),(1543,1585329197751713884),(1544,1144031961552789599),(1545,1715933586945458268),(1546,27808430067874119698120724),(1547,8633945525139679756445),(1548,1878051626175340564),(1549,1711434936194211932),(1550,1062975421308764229),(1551,1724948482110406726),(1552,3579082729299630407745),(1553,29319845686888028388589600),(1554,1400667318371532822),(1555,4501388405037460594708),(1556,1121501870599864384),(1557,1540298698834763846),(1558,4685855845774556110868),(1559,4685864854623078293529),(1560,9445746381770938777757),(1561,109413689344135),(1562,74960337616136971368841336),(1563,12544240884268098887705),(1564,130857387729062),(1565,7969745628951496278151),(1566,7969808689242353901701),(1567,210015244443703),(1568,633896029395829624506663829661),(1569,29319587432472643843104793),(1570,1711434936194211900),(1571,1071983720075149383),(1572,972865490711134341),(1573,9445602264932722991264),(1574,127008760193063),(1575,1040435979809603759),(1576,2809977),(1577,27808430103891370167140360),(1578,1148524020133937318),(1579,1013431976379195542),(1580,103366240837765),(1581,1035945576267300947),(1582,117655261208647),(1583,127008760733831),(1584,7969952822025031950489),(1585,1031448570488758405),(1586,77380661366797577248817318),(1587,124807187701924),(1588,1062975418758766756),(1589,124806717800596),(1590,119988322814686348131360772),(1591,5192928283521360843910157176144029),(1592,572007736049893431),(1593,9445602261084633686176),(1594,1040432131183132807),(1595,100063075033111),(1596,1711434934314827805),(1597,864795044049420444),(1598,1031423832416747653),(1599,131403921899695),(1600,100617462079638),(1601,9408852906269715611798),(1602,117659959222405),(1603,4685864843627962171424),(1604,9445602261084432236694),(1605,77077654900917355112841366),(1606,572004986935320598),(1607,1148524020133961878),(1608,136904298922177),(1609,954848893111279751),(1610,104465887043719),(1611,684626315781480472),(1612,869298093987987519),(1613,1531270608053510173),(1614,77380661335251488599367855),(1615,130857387729094),(1616,7969952822021810364549),(1617,1031448571361468580),(1618,572023677492002848),(1619,93701196901639459355156502),(1620,963869838073323654),(1621,210015244443710),(1622,123314603042287727034376258),(1623,1261054627055607827),(1624,9150454357554480742416),(1625,1396149973036482579),(1626,1396149973036507155),(1627,1535760461839351828),(1628,12987079838376621506589),(1629,12987079838376621940768),(1630,12544200348019940556805),(1631,314466089898014508338383159316),(1632,77078171589914098054824056),(1633,1396161518378606614),(1634,27808430076882417256439828),(1636,8117540287063797440645),(1637,1002751380351690879196421210116),(1638,14094708658021262041135),(1639,53199119357155448965939336),(1640,1261025489527570439),(1641,17114800353),(1642,9445881514501254799550),(1643,1585320400853270560),(1644,25502244924),(1645,1711437684973281340),(1646,114856365533520330727522364),(1647,208913383784507),(1648,1396146124343336982),(1649,9408879927867479834831),(1650,1720444882952527919),(1651,114859759193963849583009824),(1652,208913383825467),(1653,3088665),(1654,119687567288490562035482690),(1655,210015244607582),(1656,990910129817288852),(1657,108312969494662),(1658,175926223003680),(1659,8634103167071704154212),(1660,1720444884026376251),(1661,67707889651730002742575252),(1662,14021056770475804991565),(1663,2271899778577775274351287710793772),(1664,1531274456948449348),(1665,1265547233580253216),(1666,1860056473280430142),(1667,170982581739575),(1668,8412688192243150266515),(1669,4685909895569302061088),(1670,572010485164507168),(1671,8634103167071704154309),(1672,1121517267924459668),(1673,9408965499558397796542),(1674,15532302638996890222600),(1675,1585320401457291296),(1676,1585320401456857117),(1677,12617949347),(1678,138000857333908),(1679,869294244891959444),(1680,19647332235249081641074710),(1681,64382642513860942950875268),(1682,8523413684433464918150),(1683,1715941285204705342),(1684,1040457422433755271),(1685,1932097572764876832),(1686,968389929234120836),(1687,38387896273767753061204000),(1688,66498484090639526938181777),(1689,194072325898302),(1690,139654017458350),(1691,544988887534764064),(1692,544988887400448032),(1693,10330541511881976389654),(1694,968373436022988947),(1695,1396151622304153622),(1696,1396151622304153625),(1697,86441664383096057883729934),(1698,1148518522240229545),(1699,1585320400517718048),(1700,855784546461147305),(1701,9408825884671951388870),(1702,9187550532427432124542),(1703,1148554810150936802),(1704,1711434935858372661),(1705,38884482953724090928020864300525830295),(1706,14966907031),(1707,119859250946199),(1708,140754200223897),(1710,3579082729299630071830),(1711,7969961814378463568020),(1712,1121523316177100897),(1713,140204444418241),(1714,1540287703718486038),(1715,29319919527919614859411478),(1716,14056855885013754445856),(1717,65288746569245809509040263),(1718,1540298698834763798),(1719,29319919505392267518197777),(1720,15302197369),(1721,572008835897081916),(1722,3579091739247731245088),(1723,3579091735397427052573),(1724,314466089897982970494594555924),(1725,314466089897982970496003866653),(1726,1265563178176782358),(1727,7969961822626344386713),(1728,8302007727800557535380),(1729,4169428084752130506774),(1730,69521204589670402033369222),(1731,8486475169637499846790),(1732,6198795139783477764230),(1733,1540284404713824278),(1734,1540282755446382647),(1735,972865490711117959),(1736,29319919527919613383016470),(1737,1376377),(1738,1860038328989687863),(1739,1855536379099578448),(1740,29319661241973536102719517),(1741,1121527164602957921),(1742,1585320400987488321),(1743,129757876101284),(1744,1585320401457348677),(1745,3800466180030908244028),(1746,129757876101316),(1747,972895731307823254),(1748,1040457421293019271),(1749,1121527164602982497),(1750,14093884496544566853711),(1751,465523892125557326400555437714272176775172),(1752,9408965514402811355326),(1753,1013430876867567764),(1754,70729281750959153810415793),(1755,99517749108757),(1756,1031424932129906845),(1757,1031423832416821381),(1758,7969961830873688367239),(1759,29319919527921814218211350),(1760,436899197472735254),(1761,508960089374687264),(1762,14020966698481915109408),(1763,572024231006421054),(1764,69827109437502),(1765,12617964804669589348377),(1767,633896029395852145253445492884),(1768,3088695),(1769,572023680713678910),(1770,544969643463712790),(1771,1126026915805282482),(1772,1387141674270367764),(1773,12544222866020157857817),(1774,549710667370013839713260159110),(1775,12544740778328038334484),(1776,990910679573217413),(1778,572023680713678903),(1779,3579082729299630284829),(1780,7969754636151019479173),(1781,17114800321),(1782,188572754419779),(1783,12986944727638283100185),(1784,19647332212729983992594454),(1785,887312492832915590),(1786,103670074941846170930438166),(1787,10330415389651731947542),(1788,186931204595779),(1789,10330613566177009647636),(1790,66498779337642041645703302),(1791,3375225),(1792,544983389372465207),(1794,2031683),(1795,1441205211435032624),(1796,15436030019),(1797,544983389171138582),(1798,83021248782403),(1799,1031427680908943508),(1800,544759511306622050728527675525),(1801,11363577188362316300317),(1802,544953148775776264),(1803,1067452079008948356),(1804,1121518367436087431),(1805,1031423832416747587),(1806,544971292731154457),(1808,77379554490087314904318097),(1809,972895731106570390),(1810,9187491964736656031892),(1811,9187478466036428849302),(1812,972894631594926228),(1813,28412155085398837291073561),(1814,544953148775776273),(1815,7969961829224420794503),(1816,8449626715836684468356),(1817,71637304344289428509073540),(1819,990910679572709523),(1820,1441187619047702553),(1821,1441187618913443865),(1822,15906472077),(1823,127008962543780),(1824,10330469445491644112916),(1825,11806488200064943972400),(1826,9408852908469007302810),(1827,1153061706366836926),(1828,77379554490087314971697305),(1829,11437553318590417379350),(1830,15906472125),(1831,999919528296767623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695636,get4 s2695636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34420b2ca290dad 0x32c4a341ad8226 0x1eae17b8a148197 0xf42065c0cb1c09) (w 0x1dc1f847b983e6 0x10cc29548ff80e2 0x167c22a85571433 0x4440da4bbf9c52)) (q (w 0x79c1e84cc783fe 0x34fe0948d3e9ab7 0x373608c853914b5 0x377a6f1c4e30a59) (w 0xc1c5504ddf8232 0x9cc13a83410686 0x18dc49f88c904a6 0x544701c0cb1286))) (q (q (w 0x381606586af1296 0xfc270fc8ff1191 0xc240298611005e 0x32c19f83430d3e) (w 0x23fc184834087e3 0x18dc49f88c904a6 0x38d6065815111ff 0x381247fc8ff0195)) (q (w 0x3816357894b1c6a 0xfd43538b210fe1 0x24dc702893307ee 0x38d60838e1e9643) (w 0x464472836f07a1 0x1e1c51d84f1125e 0x72435387fb0fe6 0x37fc4e985150a22)))) (q (q (q (w 0x80406e891710e2 0x61c0c281d3041a 0xfcc1fb83f51c1a 0x21c65908e051266) (w 0x6fc6ffc37107a1 0x24ba1f8c3f1072a 0x60c06e84f11c6a 0x1fec3c383f09c1b)) (q (w 0x1fc44e985110a2a 0xfdc702893307ea 0x3746ef43f190e2 0xc0470d83f307ee) (w 0x28ec06583f111ca 0x83470643f18fe6 0x1fcc51d83f1122e 0x21c459083f307ee))) (q (q (w 0x52470f43f18d4e 0xfc6065887107e2 0x2fba438c25304e5 0x5346b543f187e2) (w 0x24cc1fb8e0a922f 0x32c09483f502a2 0x2fbe6fc89369643 0x2c844a585470a8a)) (q (w 0xfd428a87b31476 0x24cc1f8812907ee 0x1fba590c0cb02a2 0x32c4a188991556) (w 0x35ac11786109ad7 0x35ae46486031642 0x1fbc4a383950d0d 0x184449b8933054e))))) (q (q (q (q (w 0x250c2a3853f1b4a 0x180c0658b2107e2 0x380a343cd6b129e 0x170428848ff91fe) (w 0x1fc44e983f707ea 0x14e45f74b218d4e 0x28ec59089330a7a 0x253c1f886a70fe6)) (q (w 0x1a1e343894b1ad6 0x2bee1fb83f515f5 0x2bea343c6871c11 0x24dc499892f1bda) (w 0x252c2a3853f0a8a 0x251c3a183f10d0e 0x1a1e1dd834287e3 0x31144008a090e11))) (q (q (w 0x1a8419f47438d6a 0x2c86129834095f7 0x6125f7c1190649 0x35fa6b5c0310072) (w 0x252a6efc05300aa 0x21c446448ff91fe 0x106c36180311bdb 0x149449f83f10196)) (q (w 0xec6f6441b905a 0xa22361c0cb0062 0xd041a18307059e 0x250c44c8253045e) (w 0x11ec30788c90196 0x180c3618805082e 0x149449f841b1b56 0x22643578547126e)))) (q (q (q (w 0xfc641683f10196 0x1454499441b91fe 0x274c20d812902a2 0xfdc1fa86a70fe2) (w 0xfc61f8894b0196 0x106e11981050649 0x28920cbc19701b5 0x13fc30845258466)) (q (w 0x20b64fe83308d87 0x226608281150f7d 0x2ee41c9834d0679 0xc04194829f070e) (w 0x14b42178d2c91ff 0xb1433e49338a62 0x8cc18183209287 0x29fe1708a7e9a5b))) (q (q (w 0x15ec5a481db16b5 0x11ac2a8844896b7 0xeac1d88a8a9bdb 0x15e435a89e49bf3) (w 0x381601d823c9c07 0x34ba704c603105d 0x1c42705c5790d6a 0x2eb2706c0e901f6)) (q (w 0x4343894bad8af2 0x18fc4c7471389c2 0x27f41974e1b8c6e 0x387e4e989d50276) (w 0x9b26fbc1d51bed 0xc5271ac037005a 0x138c6a547fd8ffa 0x1ad41be8ad49a97)))))) (q (q (q (q (q (w 0x39461bd86ca95ab 0x394e25f81e50bc9 0x1b3272ac5490305 0x2a8c1bd8313052e) (w 0x1a6c639429793be 0xfa460b8c6f18e7 0xe42637c3bb0dea 0x145272bc281050e)) (q (w 0x1de44e98331009a 0x39660a387fb0fe2 0x1de445f86b50f3d 0x4ec2a583310de2) (w 0x86410b821502be 0x1e7e26984eb0a16 0x283610982171419 0x5143bb8b3d1375))) (q (q (w 0x29fc4434e5b9406 0x16bc72d888f076a 0xe541f788b10422 0x365a72ec35f07d2) (w 0x134c2d685790fca 0x1514450889d097a 0x1ad410c82170a7e 0x397e583888e9b2f)) (q (w 0x5243be8077110d 0x85c10a8b07111e 0x7fc0c1818900a2 0x1df41f28c3c9cc3) (w 0x5340a48a9f0602 0x222c10a8b07111e 0x1ad4730886515ea 0x397a583c213042e)))) (q (q (q (w 0x2c1c0c183df1362 0x39844328af51116 0x229445b86b51b2e 0x85437986f7117e) (w 0x208257ac213042e 0x179c44381fb00f2 0x1df2583c76d149e 0x397e03880771112)) (q (w 0x2c1c506888b110e 0x12f42bc863b1152 0x224c3578545113a 0x2c1e45b80dd15ea) (w 0xd7c4458e0f110d 0x1e1c38d83d7141a 0x179c31d87cd1152 0x22740e984bd0af2))) (q (q (w 0x2bd4449854502fe 0x8cc4544e61830a 0x219407c863b1116 0x15140fe8277113a) (w 0x2084443818502fe 0x2c1c73082d505ba 0x37457a8893116e 0x2c1c56388a4960f)) (q (w 0x398631a88ac960f 0x2a1a731c1790d5d 0x2832543cbff073e 0xe7c19987731546) (w 0x1a2c2f14e65842a 0x7f443285810d9a 0x22dc2d782dd1042 0xf5c45f86f1114a))))) (q (q (q (q (w 0x293c3c0880d0e12 0x1db4551871b1412 0x228450683710ece 0x74c732888f02a2) (w 0x224c0948e630312 0x34ac3b645e395ea 0x79c2d78a0d0af2 0x151445088a5113a)) (q (w 0x224c2f1853f0a8e 0x26cc44345e395ea 0x27543bf83d106be 0x223c3be839f0666) (w 0x8540a8814f0296 0x222c0948af51126 0xddc432468b8bc6 0x1dfc41083d103fa))) (q (q (w 0x2ffc54389d505ba 0x26ce0e98215073e 0x28943be8231110d 0x26cc447814d0292) (w 0x224c34588a1116e 0x74c2f1888b15ea 0x134c2bc8d668bc7 0x2274345c5af03ce)) (q (w 0x151c2a288a1114a 0x398c2f181890a7e 0x2bd44498b070252 0x149444345e381ba) (w 0x144c50d89c09367 0x2a1e2e083a718a2 0x18bc44385251151 0x16041bb8b6c960f)))) (q (q (q (w 0x34ae129833c98a3 0x31f2731c41d0a2d 0x5243be8e65822a 0x221a733c301029a) (w 0x2aac1c783210456 0x22842698c8d117e 0x22743be8c9502aa 0x22c4108811f0236)) (q (w 0x39a606481290602 0x4a4681cd0302d5 0x21941bb81df01ba 0x39ae64a83951cd2) (w 0xcec5ac829f1c69 0x2d4425e88b696b3 0x229430286150ca2 0x228428e853b0d46))) (q (q (w 0xd44456812915ae 0x1abc13b829f0726 0xc045ac833d04a6 0xddc0ef80dd0796) (w 0xb401b80391736 0x1df4090889d0b0e 0x39a443280c91cd6 0x18ec4544b59910e)) (q (w 0x2f7a4d9c8b71366 0x2d644d94bdf8c0a 0x16c6da82749367 0x3243be8c9500a2) (w 0xc044588b9b0646 0x32561dc8d4896b3 0x224c4438b591772 0xc0445882111366))))))) (q (q (q (q (q (q (w 0x22b431a88b69367 0x26cc1a0825316b3 0x13ba4d9c8870602 0x399c51d8c8b1b6e) (w 0x18ec18888a90f86 0x22842bc84d30b5e 0x8442a2853f113a 0x26cc42083011162)) (q (w 0x1aac45b86f31126 0x151c5184db78d5e 0x21046db88a51c6b 0x2b1c4204db79366) (w 0x365c45b4e699366 0x22fc4d988410d5e 0x26ce73488a51b6e 0x2a3245ac1211169))) (q (q (w 0x9443be4db782aa 0x149420d8341022a 0x1df2733c3011cce 0x22b2734c14d0292) (w 0x1dc4388e6b8c5e 0x399c4548e690462 0x39aa736c9b31176 0xc04736834104a6)) (q (w 0x26cc45d8e671152 0xa243028bba9ccf 0x22c4108822b0466 0x224c0ef8ae88c0b) (w 0x21041df83b5117e 0x5c2574c3951cce 0x7ac03186a719d6 0x2ee414f889304ee)))) (q (q (q (w 0x181457482890642 0x33c084889d10ca 0x21044588211021a 0x26c464080dd1cce) (w 0x22ec180834104a6 0xa7c58646059366 0x219413b8ae90512 0x8c408d802d113a)) (q (w 0x944302877d116a 0x8441a08c811362 0x9ca302c3011162 0x22fa016c231005a) (w 0x36d45558893150e 0x9cc13a831f0456 0x1df40aa80511142 0x22c4108833b005a))) (q (q (w 0x32409489b31176 0x22b431988b6863f 0x181418f833d04a6 0xc7e4d988bb0602) (w 0x56219dc135150d 0xcf402d825317be 0x1e1c1e88395067e 0xd7c1a986a70ff6)) (q (w 0xc7c29283010422 0x26cc45d81df0a16 0xc041918e671082 0xcec45f8d45063e) (w 0x21044d988bb0602 0x8c413743539cce 0xcf40a982c10efa 0xc046db824b1902))))) (q (q (q (q (w 0x8c447f826e8c0b 0x8441a081530efa 0xc046db831f1162 0x2c1c45646058c0a) (w 0xd4c450860504a6 0xd4e18f89b31176 0xc04458821117b9 0x32541a98893063e)) (q (w 0xc7e18083531126 0x30e21a9ca091381 0xc7c443460584b2 0x23fe52c8512863f) (w 0xc924d9cddf030d 0x4ec1984a598d42 0x2ba65be8512950f 0x22ea583c1d30bcd))) (q (q (w 0x186c2994b0d8d4e 0x8ac137461b8d46 0x2eee23d841696fb 0x2e044a44bdd8062) (w 0x14fc44e88410af2 0x85c10a86af12b6 0x2e0645b831f111e 0x1aba5efc53b1461)) (q (w 0x2e044528c398a76 0x2e046f588929703 0xd7c3288c689903 0x2e4a634c6cb0d8e) (w 0x383c6338ceb81ba 0x2da40f688650716 0x8cc634880b149e 0x22dc31d88a9110e)))) (q (q (q (w 0x14dc420889d0af2 0x1ad45c088930a7e 0x31a63578c81117e 0x224c63487ad1149) (w 0x8341f64b819702 0x15043cf889c98d3 0x1aac56386af1082 0x2e04450831f111e)) (q (w 0x85c26987988f3f 0x8545434c818432 0x31ac5784a87842e 0x37ec0b780dd00c6) (w 0x2a1c0fc87770e6e 0x1e7c45282331162 0x223c5c088a10276 0x35844564a87863e))) (q (q (w 0x1b426a2c6d10f62 0x399e35a8db58b5a 0x351440d877916d5 0x210409d863b1152) (w 0x85c10a86af1b2e 0x16b435a831f111e 0x1e7c4528b811142 0x21040be8e5e863f)) (q (w 0x2a1c30186af15e2 0x18ec44388ad1152 0x37ac44988b10c6a 0x106218fc31f117e) (w 0xc7c45b479f8466 0x2a1e2bc8a04863f 0x22da5b5c63d1151 0x365e45d8b818c7e)))))) (q (q (q (q (q (w 0x12fc2f3431f863e 0x39ae0a283309cbf 0x85435387fb0ef2 0xe0c6964e6d842e) (w 0x12f42c085dc9a5b 0xc641be88649cdf 0x84c10b80dd0226 0x2d72738c31f1116)) (q (w 0x39d63128e738946 0x39de0a6807102fd 0xd0403b83090ef9 0x39e61298e7702fe) (w 0x20840f285af1add 0x39e40948e690e2a 0x10d45ae84a50932 0x1c5673b850b083a))) (q (q (w 0x18dc4568e0916d5 0x6242a188a50e2a 0x22b473c8e6900ee 0x1ac25b5c8870c6e) (w 0x22ea358c54515ea 0x2bd644986b11cda 0x2dae44981ff16d5 0x223c5b586b11175)) (q (w 0x224c1be886515ea 0x84c7388a0d0626 0xc7c4458aa3113a 0x5842f246b1842e) (w 0x107457f8a4f0a2e 0x351470488151032 0x18d44548887115a 0x22fc25e85ad0c76)))) (q (q (q (w 0x229435586f3116e 0x84c18b86af0a82 0x85c18f888b1546 0xc7c506888a95eb) (w 0x2dac57a889296d7 0x210444e8d971546 0x16b46a24af58d62 0x1aac45486f3117e)) (q (w 0x6426a2c8b70c76 0x2c346a288a50dee 0x27543bc87f11036 0x2bd4447813b0662) (w 0x1ac44208b6b1126 0x2a8c44e8217042a 0x37ac50688928d63 0xc7c4458b811176))) (q (q (w 0x2a8c35886b5117e 0x1dc11682768d63 0x92c53f877d0512 0xd0c184830704a2) (w 0xeec4588211067e 0x2bd63588a608efb 0xe541dd8cab117d 0x32ae23a860c9703)) (q (w 0x17926a2c4d10a05 0x36744494d6f83c2 0x199c73388bf1bd6 0x18ec25e88a91b56) (w 0x1abc2a088a5116e 0x22ec35888130f86 0x1ac65ac889d15ea 0x16b473386830bb9))))) (q (q (q (q (w 0x1ac42bc88130f86 0x1a0c6f588be8d07 0x39aa341c19b114a 0x229210ac217042a) (w 0x21940cd81ff1cba 0x283407c85e31126 0x84c10b83170626 0x2a8c358831f1116)) (q (w 0x1fc458682150ee6 0xcf210ac21513aa 0x29fc1298a0d860e 0x8443198887115a) (w 0x2e041f388b71162 0x7fc35387f11412 0x224c07c835f10ca 0x85c5b583170626))) (q (q (w 0x223c18f888b0426 0x84653186b1042a 0x229443285af1aed 0x222c0e9820d03fe) (w 0x161c60a48b1863e 0x84c10b837d01f2 0x305257ac31f1116 0xc7c4458213042e)) (q (w 0x94c17682748427 0x368c0f288ad1042 0x151c45285af1ace 0x4a473480770312) (w 0x37410a888f09a6 0x22ec35888b10426 0x1df445f48218422 0x22b44528da30b5a)))) (q (q (q (w 0x3744108e791c4a 0x223c10888bb0426 0x1df635888b1042a 0x20862bc819b1149) (w 0x1ac410888bb0efa 0x22fc2f18a9a8efb 0x28ec64084ef0d6a 0xd7c41088b70d06)) (q (w 0x1ac426988b10efa 0x85444782111176 0x18ec45b45e3910e 0x22b420e8e088d07) (w 0x74c2d78da3149a 0x221c34188a909a6 0xdc42a388a50af2 0x22ec3588215111e))) (q (q (w 0x222c2f188930422 0x16bc6d1477d863e 0x1df438a8e09115a 0x15e410980dd110e) (w 0x151c57a88a510ca 0x224c18f888b06e2 0x1a0c45486b10bc6 0x84445d8215111e)) (q (w 0x84610888bb0d5e 0x13bc2bc8cd31149 0x3d4269876d1562 0x222c5f6831f1116) (w 0x2fb2109c841063e 0x85618f888b0ece 0x1f9435a8213117d 0x134c10c8217042a)))))))) (q (q (q (q (q (q (q (w 0x84e35882111082 0x84c45d8a6317d9 0x222c35882111082 0x1c6c1894211863e) (w 0x85653183128427 0xf4210bc49b0bf9 0x256c4504219874e 0x15e458145e38422)) (q (w 0x21042bc89488d07 0x1abc29d853f114a 0x227445b82111142 0x1ac63b68a4f0bc6) (w 0x13d42018da51cc1 0x1abc29f884101ea 0x1b1c32886531152 0x22fc45286b50af2))) (q (q (w 0x228435586f30dee 0x178c44e88b70422 0x1db4558831f1116 0x1ac4449871b101a) (w 0xc7c5f6888a8d63 0xc7e35885e3113a 0x228418f8abd1081 0x172c2fb42118422)) (q (w 0x178e03b8188863f 0x105a358cafb0a59 0x45c67d47158076 0x84431f88ba8efb) (w 0xfc44264211916e 0x18061fc860087e3 0x38f21fcc3f90f19 0x1374713478d8906)))) (q (q (q (w 0x210608c88989043 0x37b2426c38b198d 0x39406348658c82 0x102e2c1840a818f) (w 0x38aa443c1df1a85 0x7fc637488b83be 0x224e0f68c42911f 0x124244cc2db1779)) (q (w 0x16b452e44918b7a 0x133c22584cc913b 0x106e182841a899b 0x3272267c4e11a11) (w 0x160c67e48a18782 0x12462588490914b 0x12c610880eb1995 0x2fea454caa70635))) (q (q (w 0x274c41648ad8276 0x4bc28a482d93aa 0x22de21088b189b6 0x1fda45dcd7d02d5) (w 0x295c3e448bf822a 0x297634886930d96 0x2a6e25e865316a1 0xbc11f807107fd)) (q (w 0x5b211fc21b0d42 0x260c67b4aa78276 0x2bee097851295eb 0x2c36038825104e5) (w 0x2d66038824d04e9 0x348a5b5c4210a29 0x138c2994b818242 0x4fc17f8330977b))))) (q (q (q (q (w 0x160c5d784ec97db 0x3f25d7c9df1476 0x3f610887010e56 0x30560a581050305) (w 0x310e2a1820d0311 0x9b45dc824f177d 0x33ec1f0845b190a 0x2c0c48de1030a)) (q (w 0xe2c1808077000e 0x1a8408c82310652 0xf8413b4bbf916a 0x8c4194807718df) (w 0xb2c1364c818232 0x32763258bb914fe 0x5fc45a83011909 0x1dc5df85391902))) (q (q (w 0x167c28348b58232 0x2efe226845907f6 0x141a640c05b04e5 0x16d46084cc78832) (w 0x266c31f89969823 0x33de2c08b509997 0x261c25e865303b6 0x261267ec9a11106)) (q (w 0x33f4684c63f0c7a 0x33f62a2838b06be 0x29fc4cd86371319 0x16c02e826d0c56) (w 0x87c3508c9d177e 0x106c119832518d6 0x22d408c817919fa 0x32761c583830a8a)))) (q (q (q (w 0x2efc0388c6f02fd 0xc9410f86a118df 0x22d408c841b0466 0x31ba67ecc9d0716) (w 0xc9410f86a1060a 0x31be1c588b50232 0x260c4cdc63d1335 0x2d641ff4d238a8a)) (q (w 0x350c5ac8bbe9a87 0x348c53f8bb90716 0x31bc10d8383116a 0x2d6608c8c9d19fa) (w 0x67c227855b198d 0x2d64389c4e10e26 0xe2c1c188b50232 0x2efa5acccfd193a))) (q (q (w 0x8fe10d8119047e 0x20e2637c6d90d45 0x386a64ec4bd097e 0x1a541fe894d0c4e) (w 0xc1434f8d1b0a8a 0x33f617081190646 0x9341278e1b1299 0x46419183050a8a)) (q (w 0x33f65ac88b519fa 0x33f4144899b14d1 0x8ac19183031a36 0x151408c8b590652) (w 0x29a652185169337 0x5142e083b31581 0x33f631e897096b3 0x266c4bd81191c1e)))))) (q (q (q (q (q (w 0x9341364d238a8a 0x35f611989709a87 0x1c43f4841b0e25 0x25ca389c11902f2) (w 0x1c4c13a824f0c6e 0x29fc5dc838b116a 0x348c45389770706 0x1c4e2a2899b12f6)) (q (w 0x22d413a8695047d 0x62211fc2330716 0x8fa135c3e104d6 0x1c4c1358233099e) (w 0x350c144423f8232 0x2efc22d807114fe 0x87c350830519f6 0xc941c483830716))) (q (q (w 0x1c4c45a81190652 0x133c1ff8bbe84d7 0x2b14119821b116a 0x9ac133818500b6) (w 0x1e7a1ffc7130232 0x1c4c35085051c52 0x46413588b50646 0x8fe13583ff047e)) (q (w 0x9ae0ed81e5103d 0xffe315864b15f9 0x3f210bc2170bed 0x3f609d813f028e) (w 0x1ec222dc68f1b59 0x2a7435347139452 0xb660fa82d88f3f 0x22d60868889099d)))) (q (q (q (w 0x266e02d805f0a61 0x28a602880550a61 0x1aee35d85b70da1 0x2a7609a85c111fd) (w 0x2bf609a85b90a25 0x5ba5dfc787079d 0x118c2f04d2383be 0x84404144638bca)) (q (w 0x19c610886708107 0x1c12380c2110e01 0x84454b47058422 0x1c461088710952f) (w 0x1c325cec2111739 0x84455d470d8422 0x29e10880a69577 0x1d623afc2110ebd))) (q (q (w 0x84438547598422 0x1ca610887288e17 0x225a13fc21104fd 0x84454548978422) (w 0x1610880049517 0x36ba636c21118d9 0x8446fc4d438422 0x1ff610887fc9b2f)) (q (w 0x2a2a108c2111c19 0xe9c71c4da3895e 0x36be1b88b4a9b5b 0x37b6430853912d9) (w 0x37b429b854510a5 0x254429f88509bdb 0x217c2a2895c9bf3 0x40c087894c9c1b))))) (q (q (q (q (w 0x1c343a982489c4b 0x38ae52983129c4f 0x38e61d385b5136d 0x37e271ec70d1575) (w 0xd026fcc6a51bda 0x3d45b34e5d93d2 0x24e630189389cc3 0x1122734c24304d9)) (q (w 0x12f44d04e6d8422 0x206c3c383d09ce3 0x79c1d38e391cef 0x39e609d88ba9c73) (w 0x346273dc7110891 0x305c6184d1983e6 0x13940a9852c9863 0x9d4017826e9cfb))) (q (q (w 0x325e64b885e9cff 0x20aa740c0ed10e9 0x6ea741c7170d22 0x2f0a155c2ab0552) (w 0x3a163148bc3843a 0x3a1e3508151067d 0x162a744c1510f69 0x279a745c7550f7a)) (q (w 0x279e1898315004a 0x1cc5d0808f016d 0x8e611c86149d1b 0x954747c42f0c4d) (w 0x16ac2d2879a9d23 0x2d0e1258b429d27 0x224274ac343067e 0x1bba5a1c3431686)))) (q (q (q (w 0x29e44d44e979556 0x384a53cc39f065e 0x101473d4e1386de 0x3a6e2bc83109d33) (w 0x3a7617b813b065d 0x3a7e2e081350a25 0x1fcc38d8a3b1749 0x1c543074ba58ff6)) (q (w 0x193432484510c1a 0x192602a8b5c88a3 0x2a0a38ac7791405 0x17c3114ea181ba) (w 0x19343258ea38c4a 0x3a9e0a883409d4b 0x622754c635132d 0x27b2755c1870192))) (q (q (w 0x7740b749ed8d6a 0x3abe07a816c9d5b 0x310a758c6571515 0x45c0c44eb3822e) (w 0x2d743d689769d6b 0x192c3118ea51b36 0x3aa44c6864d08ae 0x274c5048b5888af)) (q (w 0x2d6609d882c92ef 0x105a752c13b0a2d 0x88c3074ea98072 0xcc43498dca9d6f) (w 0x183c702860c9d73 0x3aee087817e9c0b 0x2d7275ec13f0a25 0x16c61d4ebf829a))))))) (q (q (q (q (q (q (w 0x52c08381849877 0x7e409d8a749d83 0x122c73d4a758b5a 0x3b162ca85f89d87) (w 0x2d72763c371079d 0x2adc2964ec98a76 0x3b36180833c9d97 0x2632767c1510685)) (q (w 0x294c1e7498d8c6a 0x3b462bc8b0894a7 0x1b1a769c1f907a9 0xc4a76ac6b70ae2) (w 0x17c7174ed785ea 0x3b661b88a709c5f 0x1b22564cac91d39 0xb6c5454edb8d6a))) (q (q (w 0x3b7e2ec86fc9dbb 0x279a770c3711c71 0xbdc18a832f0186 0x2d1c5c18c45048e) (w 0x1c6c3bc86b506e2 0x27b440989df1036 0x353c4c64ee38742 0x192e4cb864d0c96)) (q (w 0x1bf2326c63b132d 0x1abc22b86ab0a82 0x19344c184510c96 0x16b425e8b2e88a3) (w 0x16d40f0871288af 0x19362d685dc8c97 0x15e42ee4983897a 0x3d455c498d897a)))) (q (q (q (w 0x2ae61d386d6932f 0xf5a597c1130305 0x27f44334ee597f2 0x4ec53689fb10cf) (w 0x295c5c74ee78742 0x3ba607a8b0294af 0x8f2775c40709e1 0x16b47524eed806e)) (q (w 0x16c433786d09d4b 0x3bbe1b88dac8cdf 0x340620385711a01 0x32b2778c70b0fa5) (w 0x3bce2f085e50ada 0x3bd609781390e21 0xf3a77bca091371 0x299a77cc37505b6))) (q (q (w 0x7845a74efb8806 0x3bf60fc8dfe969f 0x22b62bc80f51159 0x3ae22bbc5770bcd) (w 0x3ae609d8047008a 0xbf477fc7290e9d 0x3bfc1244f018492 0xe941cd8aba9dff)) (q (w 0xe962288cca8737 0x6ea228c11d1495 0x12345454ccb806a 0x3aee03b8eba891b) (w 0x16bc0a289fd1045 0x51c5ce4f0393a6 0x2cbe0ff8b2e9e0b 0x31e2783c0fb1739))))) (q (q (q (q (w 0x196c3644c7986ee 0x3bae2698eea8cb7 0x1b4a784c2430c4d 0x10e40b64f0b8742) (w 0x3c3626984f10a2a 0x1122787c23b0f41 0x89418d4f11883e 0xe2c5d8422586da)) (q (w 0x107c73d4f138222 0x7fc7894e7b8812 0x3c5612e86269e27 0xed41dc821d0511) (w 0x3c5e1d2833f0682 0x1f9278cc3010681 0x2d12322c6470c8a 0x1af41d647e58c82))) (q (q (w 0x1af41a486d4875b 0x160c2b8879a8d7b 0xe641d187589e37 0x10142118e7a9e3b) (w 0x14540a182109cf7 0x134c2028e7b0892 0x26c0dd4f1f81d2 0x50e0a185149e43)) (q (w 0x3c8e10f821d0679 0x1baa792c2fb0e21 0x108c0a14f278776 0x32ce09f8cb28287) (w 0xe9410683c907d1 0xede1d283b68793 0x1b6a144c3a50511 0xe943f746db874a)))) (q (q (q (w 0x2bc61d28af08fdf 0x2c421c3c3a5070d 0xe945dc4b11874a 0x305e1d28c169773) (w 0x2a82620c3a51881 0xe945554aa1874a 0x322e1d28c8a9557 0x224238cc3a50e31)) (q (w 0xe940064891874a 0x25161d28944801b 0x2e823b5c3a50ed5 0xe940094ba1874a) (w 0x5e1d280168027 0x354a687c3a51a1d 0xe946e74d53874a 0x223e1d2888e9b9f))) (q (q (w 0x3a5253fc3a514fd 0xe946184e95874a 0x3a5e1d28e969863 0x3a32742c3a51d09) (w 0xe945e14e8d874a 0xe961d28b429787 0x2aea3f5c00d0fd5 0x1c2c1c04b43873a)) (q (w 0x5c00987e08703 0x1bd44bc47e1801a 0x3cae1c483b69e53 0xfa2796c3ed07de) (w 0xb841738bb9076e 0x92c5dc4f2d9e5a 0x5c00987ea9e5f 0xfbc17383b68fd7)))))) (q (q (q (q (q (w 0x2142374f3187d2 0xedc53f83ec9e67 0xfa41da8a7e9e6b 0x3d44244f3787de) (w 0xdc43664f3991c2 0x3cf634883129e77 0xc4c4f3828d079d 0xd841b68aba9e7f)) (q (w 0x3d0e5c788569e83 0x23b27a2c37710d1 0x1b2a7a3c85501ea 0x108c28a4f499e7a) (w 0x87c10d83249e97 0x217c07a88f69e9b 0x20fc07c88469e9f 0x199c3764f519722))) (q (q (w 0x3d2e0a38f4a9ea7 0x38fa7aac0790311 0x1bd47964f578466 0x2aac1c384949eb3) (w 0xe3479a44958782 0x3cd637a8f31070a 0x3cd2032c06502dd 0x3a44f34f35840e)) (q (w 0x3d761198bb69eb7 0xe927afce091325 0x130c41443a59556 0x5c00980189ec3) (w 0xa440454f63801a 0x1f9a045c0b10166 0x2c641f81090236 0x2c82059c3011519)))) (q (q (q (w 0xed414442918612 0x3d961808b20951b 0x3d9e17b83710629 0x32cc7b4c2b70491) (w 0x12242244bed97da 0x179465d84631dea 0xfd42d6816101e6 0x2a361dc8a8c9deb)) (q (w 0x3dae126807104d9 0x1c4274cc4091d31 0xc9a7b6c0e301e6 0x19b43694f6f870e) (w 0x38245da89389ee3 0x3ec5ce8f1a9ee7 0x3dd627884ed01d2 0x305a7bbc2950451))) (q (q (w 0x3cde79b8c4105c2 0x28944464f7983fe 0x39d43134f7b8436 0x3df65da86249ceb) (w 0x3dfe44180ef10c1 0x60a7c0cc330c4d 0xf27c1c2010a8e 0x25ea01ec6150f1a)) (q (w 0x134c6464f858b5e 0x26ec77a85109f0f 0x3bd62698b3d149e 0xf1a7c4c1e71acd) (w 0x3e2e1808bc11e2e 0x3cde10386f71e6d 0x32327c6cc951771 0x309a7c7c4d3026a))))) (q (q (q (q (w 0x492613c6b506ee 0x3e460648007029a 0x2f045dc8a8d1a91 0x3e326a4c3010646) (w 0x192413a4f8d8602 0x20bc1678bb49f27 0xd0434f834313d2 0x307e60f87089f2b)) (q (w 0x23c27cbc4d3184d 0x35863d886d11ac2 0x244a7ccc58f0ffd 0x131c3ff4f9b9426) (w 0x34ec2f34f9d898a 0x34ee09d81f91b96 0x362a72fc1fb1cbd 0x16bc7c44d8b828a))) (q (q (w 0x1c44a64f89828a 0x16b46fa89ba9f3f 0x3e8e0f08d669f43 0x1cdc786cb3d1e19) (w 0x3e963b987771476 0x20ea345c1450d15 0x80c1f34fa780d6 0x295e52b86ca9f53)) (q (w 0x183a7d5c6771a9d 0xe1c1944fad9776 0x1e1c3f14faf8222 0x3ec62bd8de68fc7) (w 0x2f743074fb389a6 0x8cc3018f5715e2 0x183c01c8bba95e3 0x284c4c94bbb8c22)))) (q (q (q (w 0xc0c115828897bb 0xe1c7dac3230652 0x3ee601f870c9f6f 0x2faa7ddceb902dd) (w 0x1bcc4c94fbd8af2 0x4ec7d04fbf9246 0x3ac632a8eb09f43 0x3f062c78597002d)) (q (w 0x1b4a7d1c5af1f45 0xb5c1ea4fc38576 0x3f1e0228e269f8b 0x35aa7e4c4171621) (w 0x165c7cc4d6b990a 0x171c2e687fe9f33 0x3f3618182889f97 0x3f3e7078c671775))) (q (q (w 0x38d64bc8e351345 0x2d827e8c58710f1 0x16f420f8a6d1602 0x3f4e0ef816a9603) (w 0x18a27eac06702d9 0x94c7ca4fd78cce 0x3f6e3408d509fb3 0x3f7609d8fa51d39)) (q (w 0x9c27efc67516b9 0xc52138c22f1946 0x1c6c79f4ca393fa 0x94c73a4f3f8f0e) (w 0x19927f1c6031fc3 0x1747f14fe58556 0x16bc74d4fe39c12 0xd0c36f89e89fcf))))))))) (q (q (q (q (q (q (q (q (w 0xc427f4c2531642 0x30cc1fe43118b5e 0x28762698a1c9fd7 0x206a7f6c2bf04c5) (w 0x90c1984fef9e7e 0x3fce1cf8e5a9fe3 0x161c7098a331e75 0x3bc6778865e9feb)) (q (w 0x2dfe25e8b7f1355 0x19fc5d34ff78b5e 0x15e426986b51cce 0x2e9e50989a28cff) (w 0x28243e1867f0bb9 0x134c27787a51476 0x283233fc5ad0af2 0x3dd21eeca7f07ba))) (q (q (w 0x28ec59e8f1f0286 0x1dcc3bb85bf0b72 0x24d41cf8a031cb6 0x50e4a5837109a6) (w 0x3b9272dcb9d1e39 0x3c7e0fa806b05ba 0x28f62778a3d0bb9 0x1c527bac1dd1075)) (q (w 0x2fec5f587af0382 0x1c5607a84d309de 0x208e5088b3f1045 0x276e0ef839f13b5) (w 0xfba5f5c7c30621 0x3a4a5fdc1ff182e 0x39fc1204ff98ea2 0x15e42698ff69ff7)))) (q (q (q (w 0x3ff609a8ad69fef 0x3f5a456c5af1159 0x2d6c4414fd7883a 0x7ec16e83d49fff) (w 0xba41718288a003 0x213e42789ba85c7 0x130c0fd8a372001 0x28de16d83d69377)) (q (w 0x109e123842717c5 0x6ea5a1c3971685 0x1f046ce4be386be 0x400e3bc8e4a9b3b) (w 0x26aa7e9c1351fa5 0x51c21350058b5e 0x39ce7398d24884f 0x281a803c0c90681))) (q (q (w 0x3a62804c41d0486 0x75445d43f387e6 0x213a45dc1350b82 0xd0a427c5c10766) (w 0x2d7c0b64e998596 0xbdc0a2884ea017 0x40363368a8a909f 0x261c807c63b1341)) (q (w 0x404e02d8626a023 0x2ace5598a7f04e9 0x363280ac6770c49 0x20a6c6c50b1822) (w 0x1812041c1ab010a 0x3df43134085858a 0x405e028807a9efb 0x2f2e5e58f771399))))) (q (q (q (q (w 0x3dde4c2863312fd 0x94c04286791f25 0x3e4e4178f731272 0x40527e7c2331f9d) (w 0x2f6280ac2891786 0x7ac43c4bd9955a 0x406e1218fd6a033 0x3f4a24bc667092d)) (q (w 0x36ac485501d8e72 0x39ca80fc6670cd2 0xa8c3095021800e 0x409616b8f40a047) (w 0x1812813ce1f0e5d 0x43c5e750298cee 0x2f665ec8b66979f 0xbdc1d08a530629))) (q (q (w 0x2ef62e78bbc94a7 0x3992744c5391d11 0x14e47604e658602 0xfde1fb8a969d83) (w 0x3eda54bc4d915f9 0x16d45c54afd9e9a 0x346e68d8fb49f6f 0x297244ec1e71139)) (q (w 0x2c7464a5d8b0e 0xfd61fa8e7a9d1b 0x3ac21e4c6f50791 0x4cc4ed4e7b8c82) (w 0x2fb60018bec93b7 0x3a32053c1d7014d 0x3bc45d4e8d8412 0x3ac609a8fa29177)))) (q (q (q (w 0x5c27d1c4990c45 0x11ba7dac1f500d6 0x77c4304087810e 0x40ae0f5816a88df) (w 0xf42565cacb0e5d 0xb547344bd997b2 0x7cc0fc883e9cd3 0x130c39f9000a05b)) (q (w 0x19d46a7473f83f6 0x19b453b502f8c06 0x274c3998fba94ef 0x1dfc3c18fbb93aa) (w 0x40ce39f883aa063 0x40d616d82d70ebd 0x264a81bc67916b9 0x34ea317c9890c5e))) (q (q (w 0x1fc44e987fb0e72 0x134c35387f9149e 0x5c421c850c9a77 0x1fec3f8873913a6) (w 0x134c0fc86a714ce 0x3dde31e8f76a073 0x18e643d86391101 0xcf434f83072029)) (q (w 0x3dca81dc2531556 0xd844f34f73859e 0x40743fd427984f2 0x4d44fa501d8d4e) (w 0x27d40b5503d9fa6 0xe6c53b8abaa07f 0x136c097903e94ef 0xd841b68a76a07f)))))) (q (q (q (q (q (w 0x270e4e1816a94ef 0x89418d82270ff9 0x89e8128a76844b 0x17943fec9af02d5) (w 0x12f40f085af026a 0x29de5d080bc935f 0x40961e8902507a9 0x3e561298fe91f29)) (q (w 0x41067f0805d105d 0x24aa821c2c10511 0x199c47f50459fa6 0x1f0431489d31412) (w 0x16b438785e5083a 0x2f661d38bd8a08f 0x1cba5fcc06317f1 0x17047e9903d06a6))) (q (q (w 0x8d446c4353874e 0xff4417503d8c06 0x8b443850498802 0x3dce7b98938a097) (w 0xd8e1b183731575 0xdce1b383791575 0x413655583070689 0xcf2827c2f90629)) (q (w 0x199c1ca862b0d3e 0x145c47f89c1083a 0x41464e98a090a26 0x27043338c470a21) (w 0x136c7134c478dae 0x136c3228728a0a7 0xd241248e270e9e 0xadc00f8eb9052a)))) (q (q (q (w 0x3a741988aa71bb2 0x1de439c871b13a6 0x2a0435387fb0fe2 0x4ec19580cb05ee) (w 0x20b480d88fe852b 0xec48294a819d4a 0x274c70f882d0a26 0x2a9e09d832b0196)) (q (w 0xdb418d828d07ad 0x274c5048a809d73 0x2b22540c5ad0276 0x145a80dc39f03be) (w 0x51c1989053809a 0x175e26f85d6a0ab 0x1174009801707f5 0xd0a22ec415081e))) (q (q (w 0x108c4e2505780ba 0x40dc313505980ce 0x416e09c9058a06f 0x4ec4169053154d) (w 0x3e54355482d93a6 0x3e562738016954f 0x4410e82211ce9 0x112c22785d2a0a7)) (q (w 0x417626c85128ba7 0xfc4380872b01fd 0x1cae26d8ebc81ff 0x118c2f28cb919d9) (w 0x33b616e88249973 0x182148c1490521 0x186216862b0956 0x3e7a179c8f505e5))))) (q (q (q (q (w 0x132c2fa4ebd80ee 0x417e54687ee9f3f 0x8a260ec6511839 0x2d7c6ec40238046) (w 0xebc77f506182d6 0x7b40768aa4a0c7 0x328a832c2f70276 0x1cc43978aa313a6)) (q (w 0x1a8419e4ca382d6 0x41a625f8836a0cf 0x3c0a835c22b0641 0x137c3514f0393aa) (w 0xbfc062888aa0db 0xbfe14083c2818b 0x141a1e1cff10c4d 0x4182445c6131dda))) (q (q (w 0x7a41ad4eed8276 0x41be09a8ca283d3 0x48a838c2fd1c79 0x200c74e50738192) (w 0xe7c8138fd29007 0x236c31a88d49fa7 0x24a431a892291ab 0x21f40f68858a04f)) (q (w 0x41de2bf85e6a0eb 0x219c5605079896e 0x219e1d9814513f6 0x2d0a4fdc72b01fd) (w 0x2b061eb83d105b6 0x267225cc4b920ed 0x12dc224507799de 0xd8c1ce8fc4a0f7)))) (q (q (q (w 0x245283ec75b1582 0x18fc4944f5f9ebe 0x3c1609f8f04a0ff 0x3d7a1b1c3631581) (w 0xf0a7afc41d0842 0x41f21e1c41d0a1e 0x38438844b98972 0x10f428b450f81e2)) (q (w 0x41e4749843d8bca 0x420631e8920a0fb 0x1832841c63f1221 0x1324842c47508e2) (w 0x2164319885ea10f 0x422e31f89a2a113 0x248a846c63f1101 0xed4506508f8c6e))) (q (q (w 0x408c4454a0d9566 0x219e2e088669117 0xd8a26dc4db15f5 0xd8e0f5902b0962) (w 0x189213cc2f904f1 0x1c3257dc623180e 0x1fc2258c4b1180a 0x94c7664c059a0a)) (q (w 0x3b3606180fe980f 0x1fa2811c40f0a0d 0xb544cf509180e2 0x42561b78e38a127) (w 0x19ea4ddc3a71375 0x156c2cd467b8946 0x426631f8994a12f 0x426e3f989df1aa1))))))) (q (q (q (q (q (q (w 0x1aaa84ecfe90d55 0x427e4f483430dbe 0x24344ce909d11ad 0x25647688924a143) (w 0x25d4355895b0de6 0x428e0a8885b17be 0x4282852c63b1329 0x42864ce890d2146)) (q (w 0x1b7c637851d1361 0x180c35786ab1b56 0x2f7c4ba90a51302 0x243485088f30602) (w 0x2662850c99d12d2 0x42864c590a12132 0x31f2851cd511249 0x15e43cf50a78242))) (q (q (w 0x42ae31a8994a153 0x4c00680170f2d 0x137429a852aa15b 0x428685590a0a15f) (w 0x23ca51fca3f100d 0x16d44ba50a3a146 0x1a842d1852d0a7a 0x41da858c151067e)) (q (w 0x42c636790b11436 0x191c85883951b8d 0x2af44cc890d0c86 0x20343c38dac9b8f) (w 0x23ca858cd5106e2 0x1b246a8835f1736 0xe9c369881313be 0x10ac29881550f2e)))) (q (q (q (w 0x191c32086351316 0x266429d8e7d0c86 0x1eb449289952132 0x25a485090991332) (w 0xdc447950b3921a 0x33625cdc35f1736 0x191c5cd83a71a4e 0x32444924d278c86)) (q (w 0x266c7654d279a4e 0x349c73e879702aa 0x3740dd499b8a76 0x264492816b040e) (w 0x5543cb83a70382 0x332c28440998252 0xdf443f811d040e 0x33261af8cc911e6))) (q (q (w 0xc044da8dbb1761 0x37407a820711e6 0x25642c3816b10fe 0x7041d389251992) (w 0x4a40aa85270f2e 0xe54358856906be 0x1b243f28a550da6 0x1fc439c89df1412)) (q (w 0x190435387fb0fe6 0x266c4cc86430c8e 0x26443f45279cfa 0x29541af85690b0e) (w 0x277c50486c90fca 0x1fec3f987f10e72 0x138c85686a71b92 0x42bc295853112b2))))) (q (q (q (q (w 0x190c32386410a4e 0x26673e899b1332 0x3d40e081c902d5 0x25a48508dc710b6) (w 0x36ec4da8d708393 0x2f9c0a981550f2e 0x21fc0e488f30602 0x1f9452a835f0b0e)) (q (w 0x1ce44ef8a090d92 0x37243fd87f30fe2 0x190c32386410d4e 0x2564850890d12d2) (w 0x266c4cc80990a6a 0x25a48508dc710b6 0x33ba04cd0b3121a 0x36dc3cb41c99436))) (q (q (w 0x23cc43f8301151e 0x35441af83771736 0x235c3c389df1b5a 0xe9c36b881b1026) (w 0x191c32086f7124a 0x149e42d86ad0c86 0x149c4cc8a1b14a9 0x7244cc45278c86)) (q (w 0x2642d185270a76 0x24344b490a11b8e 0x1b3c2da90768133 0x72635387f11412) (w 0x4282293ce0312b1 0x72604c89750392 0x7842da895b0a4d 0x25d40e489990c82)))) (q (q (q (w 0x42846e3885b0132 0xdf45b6409992d2 0x19446a841c98b02 0x3c6c2ba80fe8a4f) (w 0x1ac61f88b9d0f36 0x28244068fdb0da5 0xc5452987670e36 0x2223cbc6b505ee)) (q (w 0x11a432f446d88da 0x1f9631d895c88d3 0x33724cdc5811535 0x97a529c7091416) (w 0x97e312862300be 0x2a6e39b8ab11e19 0x2e6e07c8cb71935 0x1a325d8c2c71895))) (q (q (w 0x17c1a247e38fc6 0x2f9e2e38f2680bf 0x2642035c06b1061 0x1ec13a4c4b8c6a) (w 0x4c2194cb79cfe 0x17247104cc98932 0x14bc2ae85d49997 0x8427a45318a62)) (q (w 0x1f3439c80f302e2 0x41922aec7c31476 0x10ac31145d586fa 0xdf43d54cef8cea) (w 0x29547eb85108f57 0x5bc00e816a9a4f 0x1ccc65a8711003b 0x1c463bf878313aa)))))) (q (q (q (q (q (w 0x114443874517fd 0x5bc74d80050082 0x1cbc3e080c5003a 0x4ec2d78f031fa6) (w 0x371467487588083 0x11742c98500818b 0x221e3508e288e8b 0x2ffe11d8c6b11b1)) (q (w 0xfda5c0cb810a05 0x13d427780430042 0x36ca6e3c16b02e2 0x37446704db3823e) (w 0x38f2670ca730d4e 0x740b782fd008a 0x1ce4670832f0666 0x1a9c3fd8779196a))) (q (q (w 0x286e50d8ccc99c3 0x2f02666cabd12a1 0xcf41a08aab02ea 0x2bbc4ab4dc98602) (w 0x227c6e4895d0c6a 0x18d44ae4aef8d5e 0x313c5dc4dc992ae 0x4a444e891b151a)) (q (w 0x227c5e083231f16 0x2bbc4b08ccd0602 0x254c4ae84bd1b92 0x31d4420489d958e) (w 0x1abc6e4889d02ea 0x34143bf48418602 0x2bbe55388cc913b 0x1efc01b88711199)))) (q (q (q (w 0x2bbc0a6814902e6 0x5e482587be82e7 0x2a9c148903b029a 0x23343578961113e) (w 0x210477088e895df 0x9641784c4f95de 0x2a34438904707ce 0x20c404b803303ca)) (q (w 0x25e44f8bcf0376 0x144c44b84d90f35 0x1f0432a89d30922 0x12f435a898313c6) (w 0x1a7c81b89e8912f 0xf6460b8259067a 0x21d444b8569012e 0x5dc0bc8081097a))) (q (q (w 0x256449786af0d56 0x25440948173113e 0x2bbc36781511822 0x5340a487bf0036) (w 0x21044748c4f1236 0x1fbc1678e5c812f 0x23320b9c28104b2 0x25c57786cf1fb2)) (q (w 0x25c5638952812f 0x16045ab409792ba 0x39ea1ecc1d90b5e 0x255a420c6b90d6e) (w 0x257404b88978c6a 0x249e2108926812f 0x81c497cc1707d1 0x313e064815895df))))) (q (q (q (q (w 0x2c7666980971639 0x246a58fc097163d 0x3740928f3706a6 0x142c5238851113e) (w 0xd7c5294125812e 0x227c6a48a9f1236 0x2c744b088cd12ba 0x3d94318895686a7)) (q (w 0x31d4064812498eb 0x2c744b0895506a6 0x4964668b1f12a6 0x257448d837114a5) (w 0x23a44b086ab0dee 0x2c7458f8953024a 0xd4e0188b12824b 0x88c34885270c29))) (q (q (w 0x149e1b8831b062a 0x4122401c2f71005 0x94c1398b0d00ee 0x1dc8484a538522) (w 0x274c50b8b6a963b 0x40ac398872f1546 0x161c6004a1781da 0x8561b88214963f)) (q (w 0xc047c6906b1519 0x2ee468d4c019362 0x874110862698eb 0x33360f38d82843b) (w 0x22ba682c6351171 0x22f455e8d0520a6 0x14f42fd48439086 0x341631f88b8915f)))) (q (q (q (w 0x87e10d821f17dd 0x2232421cd051085 0x78c3f6421f843e 0x2fbe0748f06911b) (w 0x22be37a85cb115d 0x28e6110821b1471 0x145a682c60f0cca 0xa0c6824d49883e)) (q (w 0x1e8a110c2210436 0x2c00a82210c76 0xeac67c40118022 0x28ec4ef8ba88443) (w 0x372a141c6a70fe6 0x165428447a397c2 0x2f862e58c569753 0x281c3128a311769))) (q (q (w 0x34162ca8db299f3 0x377425183bb0dd9 0x36ce37a85cb0866 0x19443c68be30d91) (w 0x372629d852a97c7 0x374656083751685 0x41c26eec2f71be1 0x7465a832f00ce)) (q (w 0x32d6399877502de 0x37c607180f30e19 0x189c31182cb0cf9 0x192e25e864a8597) (w 0x38861f48aa107dd 0x2dca73ec5350a01 0x24f41f44e9b8de6 0x2a2a49ec6ed07da)))))))) (q (q (q (q (q (q (q (w 0x3c1e2be856d0b56 0x100431d8b1115e9 0x1164226845307f6 0x150c5d444598022) (w 0x2ea62e2819c95eb 0x1452517c20d145d 0x1afc8364f0d8d1e 0x3e2e43389a49e6f)) (q (w 0xd8e3c3873906c5 0x2c427e9c25104d9 0x19ac52a4cab9956 0x41408a87d09faf) (w 0x2ce0a680b29fb3 0x3f6e0a4814d0fa1 0x40de03880770fa1 0x2732823c0e10e09))) (q (q (w 0x41ba3d1c4d30f46 0x1a4c598504b81ea 0x2cc65cb83190d22 0x2e5e55189df1e91) (w 0x134c5cdc37d1735 0xacc1cb8f069e93 0xf5c1e885e70bca 0x2fb47fc872a9e0f)) (q (w 0x2afe0378abe9ff3 0x419647d82330c15 0x12dc835c57d0bcd 0x419683288dea0db) (w 0x41be060849f016d 0x2d7c0b750718406 0x305a5afc13b066e 0xdc45b242e585ca)))) (q (q (q (w 0x245444d82f716cb 0x424652889a4a0ef 0x42862d584af0e1d 0x19c1238acb02dd) (w 0x2b2e2a086ae848f 0xebc71350ad92fa 0x387c5ac801d09b6 0x4d44a789152167)) (q (w 0xb2285ac9d310c6 0x108c39c90b51c12 0x1c3c3e687c1083a 0x16bc6c189930bca) (w 0x12f443181e1026a 0x360c4ad896e9b07 0x1aac37b897d1346 0x3bf453789fc9b07))) (q (q (w 0x3d7c2224a6f96ca 0xa2c74a8a470482 0x2e7453783951e3a 0x328c82c80e101e2) (w 0x256c4b78c11026a 0x267446090770656 0x77c1878223129e 0x360c496837110c6)) (q (w 0x424446f89a5215a 0xa22222c96120ca 0x11724a7cf17060e 0x24cc29785570942) (w 0x129c2954a6f89ba 0x422c2224d838c46 0x33460338cd0888b 0x3a56033804902dd))))) (q (q (q (q (w 0x327afd0131a49 0x2dd2809c5990b22 0xa4c5384b758856 0x3440d850598532) (w 0xdf418d50658192 0x156c0d1507781da 0x78421e816ea123 0x85221ec1350b5e)) (q (w 0x19416f50ad85ee 0x1ca438687630272 0xf5c1e882b31576 0x6cc3d381ba80cb) (w 0x1e9e3488af28ec7 0x7be1bb81ef07ad 0x149a579c5c51bc5 0x1fec3f9871b13be))) (q (q (w 0x42de2c88502a16b 0x327a57ac11315e9 0xff264fc6031a9a 0x2d9a6a6c037019a) (w 0x42e617b81eb01da 0x1ac453684930da5 0x9407280491412 0x2d9c69085890efe)) (q (w 0x2b945b183d116ca 0xe8485c86b505ee 0xc448c46b186ee 0x2bd46c781890a06) (w 0x34e248cc2010b2a 0x167a452c579114a 0x342a536c44b08aa 0x313428b4ae58b5a)))) (q (q (q (w 0x2bd609d89d316b2 0x1faa626c40f1b01 0x23da3f5c4c7098a 0x165c7084d0b8c6a) (w 0xb440564d39889e 0x26e45058c1a9b03 0x1a446904e118d6a 0x2d3437450b996f2)) (q (w 0x12fc5e98fb4969b 0x5cc5da8e5c97a7 0x1c0914fb58a46 0x342e68588f08247) (w 0x183c308847b06a5 0x28246b04353846a 0x18ec2ee88ef0f82 0x42ee25e86b50af2))) (q (q (w 0x1f045048d611395 0x10bc6de4d618d6a 0x15e42698bc69b7b 0x134c2bc8eb0a17b) (w 0x430658585dca17f 0x391c2fd50c38af2 0x7fc4a08bfaa18b 0x2fee6f588f89283)) (q (w 0xe061d583b10701 0x23c21d5d0bb11d1 0x1abc47c50bb8c6a 0x43262da8e0aa18f) (w 0x23ec29b85b50755 0x23e447b90c717f6 0x211c6b08b4ea197 0x23dc86383ab0a8a)))))) (q (q (q (q (q (w 0x23ec86588eb0b5a 0x29521d5c8f917f6 0x283c4764b4f8cce 0x25121d5c8f90756) (w 0x36a172cc4105ca 0x157c351430b8616 0x33606480cd0a5a 0x156453780d30d45)) (q (w 0x137406685030a0a 0x1ff42f340cd8c06 0x157e31f88f68ab3 0x10ca4a2c0d70acd) (w 0x3602537cd4b1c9e 0x19c5ce4bfb8956 0x1ad43cf4d4b80d2 0x27464f789d09ac3))) (q (q (w 0x27421c0c3a10701 0x14aa6c0c49d0932 0x2a2a863c53709ba 0x134c7c450cb884a) (w 0x2b662618ad8a19b 0x4cc353893b1809 0x16d455c493b8766 0x30162da8d6e9573)) (q (w 0x35be35083390a65 0xcfa867c39f11c1 0x16d449d451d8a3a 0x16c425785dc9277) (w 0x434e217852ea1a3 0x435618481530681 0x2a2a650c1171941 0x3241fe50d78b52)))) (q (q (q (w 0x20868638e191042 0x23e2091c00f0245 0x38664ad88f98abe 0xd6a863ca4f1809) (w 0x305c1f3435b83ee 0x436e35f8562a1b3 0x338286ec41519e1 0x1b841a14ce1851e)) (q (w 0x37844108d10a1bf 0x351a410c4dd0a6e 0xb3405650e1895e 0x34e0698c6ea1c7) (w 0x2d220e4c6b50391 0x1f3438d80f915f2 0x1bba57cc7c31476 0x37b4281451f8a3e))) (q (q (w 0x439e167867ca1cb 0x804004810f1a71 0xd423e84169a73 0xe6c235875a806b) (w 0x1b4c36486cb0b7a 0x282440686bb14aa 0xe6e35a87670e36 0x1efa35dc0f1208d)) (q (w 0x411e1488f65029a 0x410e1a6829f2085 0x8c4129802d1449 0x43a63f28954805b) (w 0x2eda652cca512bd 0x9bc44f82e3069a 0x9b2171c253180e 0x410c5db5017a02e))))) (q (q (q (q (w 0x301c44f82e3202e 0xb48238f6504a6 0x5540928950805b 0x3d9468d80c90f7e) (w 0xb0401682330462 0x329444f8c072086 0x77c555896105aa 0x246c118904710a2)) (q (w 0x227c016822b151a 0x7cc628402d980e 0x2d742508d1285c7 0x4ac0988e5a8943) (w 0x4ac0988b9c98a3 0xe8c1cc870a994b 0x181416783449a27 0xd3454f460584b2))) (q (q (w 0x396c06a89b09cb7 0x3244d840cf819e 0x1a8c1a88357153e 0x33e1808603019e) (w 0x8dc30782a9176d 0x5430182590512 0xc0480340d5819e 0xaa4193435181aa)) (q (w 0xa221abc2370c1e 0x18941a8835718fe 0x180c00a80cf01aa 0x2eec63e40cf8602) (w 0x2eec1ab40d58476 0xd461808603046e 0xc04301825d1f01 0x2edc82487a0976f)))) (q (q (q (w 0xc0430180d5019e 0x4600888b881ab 0x23641fd40d581aa 0xff411d87a18c22) (w 0x180c312862304ba 0x22e606a9053019e 0x8ec22cc4590f9d 0x13ec30847a18f42)) (q (w 0x2aac351823706ae 0x18141a28bb50dca 0x1e8412e862700ba 0x414c06783010c06) (w 0x1e8206ac8b901aa 0x8de0088603019e 0x183a1abc42f1e29 0x1f3e20984fb8cca))) (q (q (w 0x22e630183fb19e6 0xd4445c8f0f0c21 0x8dc0678e09043a 0x87630180d506ae) (w 0xff411d87cf0c21 0xd5c11b80cf06a2 0x33e06a821d0c06 0x2c10d8a391c61)) (q (w 0x3541ab8237019e 0x104c30940cf8c06 0x115433e40d58476 0x2ee45cc421d8c9e) (w 0x3cdc0094237951a 0x22441e343518cea 0x11621e3c3011782 0xd12309c1090236))))))) (q (q (q (q (q (q (w 0x20d23e7c6a30dca 0x36a422c48b983c6 0x20ac07c8a5c9733 0x2ede22e860c94bb) (w 0x40a4117904d0511 0x17bc2424e319c7e 0x48c445809b036e 0x2aac28381a30cc2)) (q (w 0x30cc1a18ab7060e 0x153422e85931c62 0x10bc02e80cf0c06 0x21da04dc25d0026) (w 0x17be4a888eb1056 0x222e466882b10d1 0x25744408f4912d5 0x44669809a9cb7))) (q (q (w 0x369204dc4591732 0x2a9c22e8e3f1c2e 0x33c04d854f0a96 0x11645cc805d085e) (w 0x97484f8c328137 0x364c46e4c3380ba 0x11645cc8c331b27 0xe941178b0c9c2f)) (q (w 0x2e6402e809b1c2e 0x364a1d2c4590022 0x38c21d2c3a50d5e 0x8bc80a4b0d88ba) (w 0x1f3c23d83070c1e 0x13a449c86031c62 0x10bc02e83a5161a 0x1164009825d0022)))) (q (q (q (w 0x2edc7198e3e874b 0x3692586c60308ba 0x193a23ec48308fa 0x288a241cbb5050e) (w 0xad434084930aa2 0x1e1c1e786d50da6 0x33643f88a090ff6 0x2d2c35a8d5108d6)) (q (w 0xad63f989df06e2 0x2a2a5ccc3071541 0xf4436682b308ca 0x385e6e28ce907ae) (w 0x4052665c20f1995 0xeda718c6970d82 0x15b46d14e338022 0x178623185e10bca))) (q (q (w 0x368e1978f690661 0x36dc59084330a5d 0x38c0798b9c8867 0xa4c364452f9e36) (w 0x2952149c375079e 0x3c564db8f0f857a 0x1ffa454c8a909e1 0xcca79bc58d0b26)) (q (w 0x3096269813b184a 0x3f6a14dc29b08d9 0x86c6a6446d82a2 0x3a361428e8c9a9b) (w 0x2ffa5e7c1fd179d 0x8344574bff8242 0x2f9e35f8be6915f 0x36025d4c4e31751))))) (q (q (q (q (w 0xee411b4d818ba2 0xee65c38ee2846f 0x26ca5c3c42b1b05 0x17444e849b3829a) (w 0x29761be8a5c93a3 0x428267cc60319f1 0x3d341e34d83883e 0xf661bb83d8878f)) (q (w 0x2c7a0fbc1f717a5 0x4dc1234b1f81de 0x20e0eb8082848f 0x10d2062c77b0189) (w 0x7cc25c41d79b66 0x12e63bd8e16886b 0x30405c82c30159 0x2a3453f8b7c8587))) (q (q (w 0x441298c07076a 0xeec11b862e876b 0x42d211bc011076a 0x1d8a3bdc6a71df6) (w 0x34aa5bec78d0556 0x19048514bd3951a 0x168c6ca87f09a57 0xdd416c4d958d4e)) (q (w 0x88c5d286a685b3 0x11fc846861501f2 0x3d5c2af85690b2e 0x1a946c98d091c36) (w 0x3c00383a4974b 0x112c3018e091fc2 0x2e6c8464db3889e 0x3ca41db86ea9c2f)))) (q (q (q (w 0x3d3c1008b7c9dc7 0x3b8c494877b01ba 0x176430686611c62 0x385c5d286030022) (w 0x157c6d9908305ee 0x364c6848e1b1eae 0x18fc28584d30d4a 0x277637a89dc8ef7)) (q (w 0xe3c2af82f71eb5 0xd7c1a790150516 0x364c00881b30376 0x342430186070d4a) (w 0x37484180cb1c36 0x31dc716885e869f 0x74c10282011072 0x1c6c4e98f4b069e))) (q (q (w 0x1a9c53387fb0fe2 0xd3e31f908309a6 0xd3c846858714c9 0x1dec201803508f2) (w 0x386c6d984d309d6 0x142c3528d931a12 0x28ec5f98f56869f 0x1a9c52e87f30abe)) (q (w 0x386c68486a51b26 0x36541a7477b8b0e 0x364c2858db32106 0xd3e70d8d090d4a) (w 0x3f84533c0071f91 0x10747004ba58c06 0x386c1a78ba52106 0x142c2758d931a12)))))) (q (q (q (q (q (w 0x3422c4bf38d4a 0x8cc3098f6e98ef 0x364c17a82f70abe 0x93c7358d090d4a) (w 0x2fcc313824304aa 0x42343bc8ba52106 0xd3c353877b0ff6 0x364c6848e1b0c06)) (q (w 0x1a94275850b0022 0x284c841434f89a6 0x1a946c9850b1fc2 0x157e70d8d090c06) (w 0x180c7ab82331f59 0x9542e08d268ef7 0x1fc44e98a090abe 0x364c70d908b0d4e))) (q (q (w 0xd3e1a784d30d4a 0x1b2a2afc28118f5 0x36b25d2c6b70aa2 0x144a384c709155a) (w 0x34bc40a816115fe 0x2fce2d686690f62 0x5c40b781371ed9 0x15de25b857698f7)) (q (w 0xbdc14b8b4316ad 0x9c07e870d06e2 0x51c09f8a3b09da 0x345c5e38d670f86) (w 0x193207ec57909a6 0x1f643ab857d096e 0x399c4058a4f0ce6 0x16b44008a091e2a)))) (q (q (q (w 0x2a3419e413f89b2 0x246c1a7891c8ce7 0x4542f147579256 0x28561be8a148fb3) (w 0x6da5abc1150651 0x172c0ce41b78122 0xe8473b8f0a9a4f 0x42c71b4d9583d6)) (q (w 0x380631689089b67 0x385e26285c90be9 0x1a642258be51431 0x227644e821897cb) (w 0xbdc197818f0629 0x34fe17b8d3e831f 0x3d52716cd810bf5 0xbdc5b34e318416))) (q (q (w 0x39ae5ae82ca9c6f 0x8cc6968a7f04dd 0x186630c88fe9cef 0x2acc2518fb50c91) (w 0xc1c4f486af105e 0x23fe1298deb0d3e 0xb2c692844b14cd 0x31cc1784a678c06)) (q (w 0xfb41f4829f169a 0x8bc3b142f18776 0x2df46d2860f006a 0x10ec2ef47638c06) (w 0x28ec4e987c31806 0x300a2efc5ad0f4a 0x13b421b8441148a 0x177e2d684d30bbe))))) (q (q (q (q (w 0x3e944f583c31cf1 0x32840178a5893d7 0x135c1f94a458232 0x2d3627a84ef09aa) (w 0x14f40a584e51905 0x28361298a0c96fb 0x16942248cad20d5 0x3c52601cef30b56)) (q (w 0x7942f34c738b5a 0x7be16e81ee9907 0x32862bc8e1911d1 0x3482692c5ad1dcd) (w 0x300a1b2c36505fa 0x91470cca4f0e22 0xb5c769885d0f0a 0x1e12122c1f90276))) (q (q (w 0x1f1270cc13b1c32 0x3be43af8c03196a 0x91409d81f906ca 0x1a941d588e311c2) (w 0x3862122c8f311ca 0x9143bf87831f76 0x238c47288f303f2 0x238409d86a50756)) (q (w 0x386609d9030848b 0x1140238c250201 0xc09d816f02d6 0x13454940038002) (w 0x27544e98333065e 0x9fc39680030e5e 0xf541e882d706ee 0x4ec1b28e191df2)))) (q (q (q (w 0x92430b88948007 0xb5c28a87590ea2 0xcbc77c83d50d26 0x27544e987850666) (w 0xd94479872f0e6e 0x11e35283ab11c6 0xc023843f02dd 0x238c470813b11e6)) (q (w 0xcba080c6a50756 0x9fe4ea89d31526 0x92445b8b3f1965 0xb5c3ac8751173a) (w 0x40413f877f07aa 0x11c00e836511ca 0x238409d88f30006 0x1a941d588e306ea))) (q (q (w 0x17d426f87ea8203 0x168c2a085950a06 0x2e746f884db11d2 0x1d6455d8b3d040a) (w 0xb7416b8777104e 0xdd4080885d0666 0x741b288e510d6 0xc023816b01ba)) (w 0x4ec12288ed11e6 0x1a941d588e311c2 0x8f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18777495591301137949700110400572563463),(2,207993875794555023565875363844),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1261025489527685125),(17,1315106069726666765),(22,69823288326490337179934804),(26,14228693133),(30,8449491581455825961093),(32,1967609153070722035388248402133017),(35,41375913213045940655301890929783472153),(44,13825794191),(47,7342659925882862485639),(48,69823804943402543954854023),(50,239478005787934450217542915456459301486157282133819396),(53,954842291477094409),(63,1121523314164293729),(64,69825498357789),(65,47189744013587044282383003896950980625),(66,1040457420286337199),(67,578524555094182224912445523076310490021892),(69,45199187740554295383354310704821764100),(75,1121512867729973332),(76,7181353014),(77,42373828169305069441364715184002842756),(79,515044718053547161499015979150),(83,47522051017484428944849675546773340177),(88,6678405983748827086872),(89,824258248953766023),(98,119697677108546770211029024),(99,15237379929192538488851),(101,1491011),(102,4685803661178187157829537433280644),(103,127008962437301),(105,77682892826202086195781779),(106,8707894651364148945029),(107,100067639189659),(108,15435964483),(126,17614238570640714186478442141523902492),(127,25388475337673277540712452),(145,810733705035423879),(146,9187505485982911357012),(159,63307059442606891306905309832228225090),(161,614054531171238658752819683381),(173,1927591222076416020),(178,38387453493361538668937248),(185,127005875363990),(199,6288309625574591244827885333299220),(200,140754200305877),(203,66196437058138960729112723),(205,136904298733721),(206,999917878962176135),(208,1148554808607121561),(214,9187469458837173674137),(219,66497856833787026402918545),(227,703178657696796512912180224020),(228,4685909895566684586013),(231,28412044404934395033763862),(235,42373807876991340754215504991204032646),(244,1261023840260243473),(247,1441214007527841809),(251,3579082717201176887313),(264,15089819494550180372486),(265,1950091627557437476),(266,544971292596912164),(267,9445746396616225054880),(268,1441221704109490208),(270,1144052310101934254),(271,117108928356404),(272,1720444884026351671),(274,51177428023221085793878941840464576518),(275,8194407950801318875095517702299680),(276,1315106069726666756),(283,58337718276900263681835129),(284,1062975419295572101),(286,810742502202318980),(287,8265100717857529208985),(288,1026919682631049348),(290,5050770655889397097698896843800601),(291,3800277004653611393031),(303,8781690634856698331304),(304,1035923583082487942),(305,1035927981531652230),(306,554659403773521579766935830664),(309,85771571437601),(312,8449626694393858932872),(316,762601289780547599211818008582),(319,15237402456538739040278),(321,544994934714441748),(324,102266259734690),(328,1040432130579177619),(329,14020966714974589665325),(330,36573769570976976991363092),(331,1878051625705553965),(333,1207024624592855044),(341,8744747577974843482260),(346,113945944431076972180258869),(353,62871743399174749788635270),(356,139653278580849),(357,1144041314113405126),(364,1441187617906565137),(369,549492487161913373),(370,77378373722796522057474193),(375,864788446912512165),(376,77380661164109203724566672),(377,1144019871287615632),(383,105565935550637),(389,7748474768760792842387),(390,837769598330101906),(392,1585320401323089985),(399,77380661308244735987212448),(411,1387141674270367780),(413,572023678968537113),(423,123703179010133),(424,631421661876679606973020651655),(425,125909249368197),(427,1040455773166428295),(428,968391031027835033),(429,1261061223655587857),(433,589387837002604726374606239248603918024710),(434,2398355985198422949910),(441,14905446626656480772125),(448,314468808837270880602240155676),(451,851279847053607069),(461,6267579037547715788584909581811756),(466,5172586446448372684998147017162884),(469,106114952658996),(470,210015244501051),(474,1040437629077069993),(475,1148524020670759074),(476,4685981958109330333749),(481,767592648161374726387134816306),(482,139650863194294),(483,864791745917010068),(484,631417429234187251788138356884),(486,4685909891720541683777),(492,436896996973330461),(494,77680605177708426292412578),(504,548888),(505,32039855016569794759639046),(506,32039855025580842439712786),(507,32039670540121858879045636),(508,218259904036963),(509,887298196832829572),(510,896305396087570564),(511,631419243840446821342454792354),(512,124804368744580),(517,229254953082957),(518,11953940565911115702276),(523,116561924366468),(524,125358017388676),(525,1031423831812808851),(530,12618036870511105556559),(531,3800421137435417001991),(532,12027736550504854511622),(536,1121523314164293758),(537,534855084482648918173072826518),(538,479170744036687511012086748975743252226077),(542,12988048212902223208473),(546,139649050722388),(548,15053020595190753755202),(550,923326993851793540),(552,8449599696438547423365),(553,932334193106534532),(555,15827878434524388622423),(556,9798992004),(557,14093884491595489370191),(558,1031444175731146949),(561,1585320401457225760),(564,13429734148748914237484),(566,824242854582845526),(567,1116976278525190177),(574,127008962617485),(577,1144052310102196423),(582,2251609936497483573855380341899308),(584,1860056472676393039),(586,631407152995754114171500994708),(587,1860118046267359326),(592,9408965495159814340742),(600,1002816059063645395572853194758),(604,63144820398664843545641655221726183456),(614,15034097808),(615,1026939476591943827),(627,9224371956933029240979),(628,981902380739747986),(637,1031448573173399716),(646,12618144956902162448454),(647,15089733919008555704326),(652,1396185707164639257),(654,8006855317921058971826),(655,77078245444445487419154622),(658,1031424932129874068),(659,114859317089171247850758164),(663,262471398990104467994046537734),(664,76775054659769705311027350),(684,29319845686869884097708052),(686,13023815693936053395461),(687,105565801275548),(688,122608030015634),(689,9445881521098660233422),(690,1720444884228038750),(693,1585320401255964704),(699,1585320400853245984),(718,123160135106716),(720,1585320401456799761),(723,122408425186410819356295234),(745,123160269340877),(746,3579060193707361017881),(747,9371950409823395930318),(751,4685909894469455093792),(752,7139670653093635900657790280368160),(753,7969754636150751002757),(756,15680241429891399680048),(759,7896161325635206823986),(768,222108194734179),(770,8523427186985741443222),(773,17047519358),(777,99516339626118),(780,7748727257969004527485739950465046),(781,619042261483807790925434208406),(783,125359358877792),(784,131404995559591),(791,1144040764491153529),(796,125354795540508),(802,227056332455986),(804,117661570228361),(805,4686022496006085287961),(806,12987079838376689066064),(807,139654822838458),(813,1711434935388569645),(815,13429734148748914294828),(817,15906668748),(818,15906472108),(823,14093884496543895789647),(824,314470321470415540720478142508),(825,7121267469051774681250),(829,131407076188334),(830,139654017433774),(831,4685981954812272091156),(833,436895897126084628),(835,1148524020133838998),(837,436896998315532343),(842,792726454291079303),(856,38387305775272318627741725),(861,14499438108649850052614),(862,1720444882952626235),(865,8449626718586067517589),(877,1031448573777641605),(896,1751936540138848260),(897,12544222866021097381908),(898,1769950938648330244),(899,1261038134381191188),(900,572004985794428953),(901,1751958533056086060),(902,1823994134176776196),(903,29319919505397767626555414),(904,8296300305348318085153005750108166),(905,314473646385412920766806753312),(906,27808503967441504933453846),(907,549486988999696413),(908,77378373754332164943773841),(909,3547445),(910,76775202224713443108986964),(913,3318029),(914,3350797),(915,3481873),(916,1769972931565568044),(917,1540282755446136851),(921,3449113),(923,3514649),(924,3547417),(926,1866192158128120523177374324523020),(927,4169401060404111065105),(928,3547421),(929,4685981957011295182908),(930,567044548113810799563835556045),(931,3547423),(933,3252517),(934,3186983),(936,3252519),(938,14352044320389790793794),(939,9150598488138068787264),(940,1783483730447679532),(941,14942340130748496445506),(942,1531271707766267924),(943,1842030525603495980),(945,38386103594846379500991874244879294612),(948,1531271707766267929),(949,77380661164111952100982929),(951,1031448573240516772),(952,140754200305817),(954,3449143),(956,3547447),(957,8523427202928861323396),(958,554663032026972182467176505477),(963,3547457),(964,3252551),(966,1941645),(967,207266465456183),(969,15302393920),(970,3481929),(971,314470924531246688846741938196),(972,1878068121400131634),(973,14610298737421724516418),(974,1896082519909613618),(975,67078330220604),(976,69219342060625074274320518),(977,26297272838395678129823769),(979,176477790765107),(980,15533122372748851191876),(981,1387138925356883993),(982,136904298913985),(984,14093884496544566927454),(986,999917878962200726),(987,69827109330999),(988,11806353092076257116189),(991,954843394345042004),(996,1531270608053313556),(997,864771401797632064),(999,631421661692140092147467862166),(1000,963850593599782998),(1004,7969808684294551576709),(1005,819735405523927094),(1006,125358687789142),(1007,3481969),(1008,1035947774888738918),(1009,11843318662559812943920),(1010,14227906644),(1011,684627416702812184),(1012,1008886589873487968),(1014,657604719426961424),(1015,1040435979809554582),(1018,207266130002012),(1019,7084373967159050666048),(1022,1589788262325731348),(1023,1117012568181407864),(1025,26296424243129542303227924),(1026,7268841412844082880644),(1031,15302574166),(1032,9150409303414520447096),(1040,9187478468785342161058),(1041,3210116313281057972274),(1045,46732801359901),(1046,1022576859608056048777141886980),(1047,1040455772025577641),(1056,4538408008819061309486),(1057,1335320),(1062,8117436686676624883865),(1063,572004987136565301),(1074,15053034108739421585474),(1075,8523538487),(1080,1040432130579267720),(1081,69824827285557),(1091,972894631259168916),(1092,1031423831812767891),(1093,954855490448695346),(1094,5387097861545668386849),(1095,77077322904561123455115417),(1096,9408663734191759048854),(1097,3579051200253008257049),(1099,126458065199188),(1100,508957339790188576),(1101,139650191073343),(1102,38387896201692564689485856),(1104,9445881510650816422063),(1106,114860497194348781022847008),(1108,25692699239116721896062996),(1109,1396163717603188789),(1110,3579060210200169848857),(1111,9408852905719489896601),(1112,1540278906014343187),(1113,11437801042410593591349),(1114,972894629648474259),(1116,1008885487811174433),(1117,572004987136352281),(1119,58035191665068833410031680),(1125,824258248953725061),(1130,1884328),(1132,1031448573777313925),(1139,125356540370998),(1146,139650863194285),(1148,16644472884),(1151,9187518986336433758377),(1152,125358553636948),(1159,1873559573903409184),(1163,7969817696441138839687),(1164,68010047306118525212631188),(1171,34155954870293305093259286),(1175,77378373754328316653076637),(1176,3210012724991399206932),(1177,69823657410009289765077124),(1178,3210026235790281318420),(1180,1071983720276615337),(1181,572023679639543833),(1182,633902378396380563593334374560),(1184,77380661164105355031191705),(1185,139654017433777),(1186,619037123143232545580291358899),(1188,12987016787981905698841),(1190,1116972980930379896),(1191,7121267466852751392918),(1197,16711868629),(1211,227057674674231),(1217,12987079847173117673559),(1222,1585329197751713877),(1227,15384967400829514850329),(1229,4169419077551063826461),(1231,19647258394216945212899348),(1235,62870046267194771252543621),(1236,1441187618913443869),(1237,1540287703718486098),(1238,1031448573240713380),(1239,508960090045489172),(1240,104465887043734),(1241,7969961814378463568007),(1242,846776247090651269),(1243,210015244501054),(1244,210015244501047),(1245,4685981954812741689361),(1246,6383316631413488566420),(1247,14021056779272367808580),(1248,1720444882952806462),(1249,28412966809682178847457300),(1250,28412966809682178847457288),(1251,436896997308571656),(1252,27808430157955459302195208),(1253,125356406087732),(1254,11363577188362450542617),(1255,869294245831483545),(1256,77380661366789332052598982),(1257,3383639),(1258,3383607),(1259,1265545583842967574),(1260,18740379584583234373206036),(1261,382841706145816601),(1262,77077323035185856701276317),(1263,3416445),(1264,3121505),(1265,4501491996077509541968),(1266,4501491996077509541920),(1267,6247229765882061438279230744051718),(1268,130857387319462),(1269,38386042418287129646303265330078859284),(1270,1720444884228038718),(1271,1153061708313116883),(1272,66498963579883003948712076),(1273,12986944728738130296861),(1274,1265563178176757782),(1275,28412966863725374375903249),(1276,13023973324872827199510),(1277,56826403581734853130793640006887981060),(1278,1540282755446104086),(1279,62870636653085369849487502),(1280,1396149973036736534),(1281,1396163717401862197),(1282,1531274456680013844),(1283,127008962560166),(1284,3383679),(1285,3137917),(1286,1040437629076971656),(1287,16711950529),(1288,1540278907021344823),(1289,69824827531319),(1290,1387137825643929625),(1291,31133049881308641494245398),(1292,69521425955105635693084806),(1293,11437553349376742924335),(1294,3800484194429753286741),(1295,92919739514929),(1296,3121473),(1297,2271904730338006202848682145497134),(1298,100617461989524),(1299,3137889),(1300,999917878961578119),(1301,1950087779065298964),(1302,3468379745758919294996),(1303,77077323035185857238147225),(1304,140204444491992),(1305,3121461),(1306,1855536379099480096),(1307,11806425149670160703520),(1308,15369609379),(1309,3416405),(1310,29319919527918515348176916),(1311,3121273),(1312,2891897),(1313,2892119),(1314,7969952806079227306117),(1315,117657945956485),(1316,29319661241973535297241117),(1317,8449599696438547349637),(1318,29319919527919614859722784),(1319,3514721),(1320,16711852185),(1321,8523220013705361375385),(1322,210015244632158),(1323,4501460468130734817340),(1324,116010624778388),(1325,990910679707459732),(1326,5704687645),(1327,1126024165952250003),(1328,3407993),(1329,2531449),(1330,544986138151632964),(1331,76775312972731882596122792),(1332,1589822351347335190),(1333,572023679438299191),(1334,123160135065756),(1335,77077507502626044578029774),(1336,544971293066657824),(1337,544971293200875552),(1338,38386973832963681350451225),(1339,515041393876433066745964642444),(1340,2398346975799809384470),(1341,125354527039512),(1342,689132662241525788),(1343,869296994543542434),(1344,124830113842983000930181145),(1345,1387138925356941332),(1346,9150274193224595308596),(1347,1531277205459083284),(1348,3514653),(1349,262470492037476332793191841836),(1350,869299743725289634),(1351,103366241001619),(1352,117110606307475),(1354,1148524020133937302),(1355,188022595969049),(1356,104465886789779),(1357,15827698275141298602004),(1358,14094852773213029195801),(1359,103366375415956),(1360,105015844151461),(1361,3416373),(1362,18135842874288826065534996),(1363,1121523313090568342),(1364,1071983718196240553),(1365,1148522920622260386),(1366,3137857),(1367,29319845709414273399390228),(1368,3514709),(1369,869296994006646920),(1370,1720444883154198590),(1371,116010759012502),(1372,1720444884026662977),(1373,1819512527466643500),(1374,16711868569),(1375,1040428282288414855),(1376,1000352269977598010409483690016),(1377,15237582613719651172374),(1378,7969862734086948462728),(1379,16711950489),(1380,215421214167891416914290016281),(1381,16711950549),(1382,67707446749699107198189704),(1383,169882734526524),(1384,4501419918139754577940),(1385,1144051209650290712),(1386,1711437683899146269),(1387,3800443658184345960468),(1388,106389641527148872808505361),(1389,4686022493256701952060),(1390,38386789266441003673731110),(1391,11437553318590417354790),(1392,869298093920936096),(1393,9482747966750613733440),(1394,4685909894469454888992),(1395,1126024165750956215),(1396,28412966863738020437475350),(1397,208913383972924),(1398,7969714102104837128325),(1399,77379554359468629844836509),(1400,1040457422232527017),(1401,1013430327178879126),(1402,124830114288837714772418585),(1403,1121519466880598168),(1404,13023838211936069525533),(1405,1071983720075542734),(1406,815247201408360596),(1407,3449175),(1408,4685864854624353656887),(1409,414377898989232148),(1410,3137847),(1411,1585355586030764112),(1412,414377899324776473),(1413,194071990337596),(1414,4685803660875844981924644397580420),(1415,1387138925356883988),(1416,125909249654980),(1417,130305819484296),(1418,29319587432472643843104788),(1419,4501442453731889610784),(1420,972895731307806868),(1421,229256362426428),(1422,8264902537481343279200),(1423,3210116292387920879638),(1424,1040432131183288470),(1425,1441187618107924505),(1426,11806488200064608370720),(1427,99517748903997),(1428,1396149973036736550),(1429,125355601207437),(1430,38387896215219308503482400),(1431,7969952812676565639318),(1432,3394583748519789887508),(1433,15302066200),(1434,1724931989905834064),(1435,572010485164671031),(1436,1396151622304178214),(1437,1855545175393943637),(1438,3514711),(1440,10330415389651463372805),(1441,14905446628856175190060),(1442,208915732987996),(1443,11437553318590417379366),(1444,12544222866021097578525),(1445,208915732856892),(1446,102762605791365006471888902),(1447,210022760964190),(1448,3984933619668022165536),(1449,229256362557532),(1450,1589806406750928928),(1451,846776246755074181),(1452,15237433991081509568537),(1453,3579091735399373381661),(1454,117661570228358),(1455,215419702752330945951726510088),(1456,1540282755446382662),(1457,4685887361626099081248),(1458,2398355981899552555040),(1459,19647332235247982129446932),(1460,1585329197751697440),(1461,1540287703248683030),(1462,4501442454832206544928),(1463,38386973855493775927328800),(1464,29319919527919614054105113),(1465,140754200223957),(1466,8523409190731657134287),(1467,1148555905367113890),(1468,4501491978483175751712),(1469,4501491978482571673632),(1470,1148541614467260563),(1471,34155954870293305429254226),(1472,544758907139085351666620579974),(1473,1711434936193916973),(1474,1441249191900184608),(1475,8523413694331284504783),(1476,1711434936193818669),(1477,1585329197751713809),(1478,1531279404817883156),(1479,1531279404817883218),(1480,810733700538114069),(1481,69219341839916252242026516),(1482,14021056770475804819476),(1483,1878051626175340580),(1484,860288146155643045),(1485,382851051860410397),(1486,1787965337157812228),(1487,1585320400987488288),(1488,869296994543485073),(1489,38386973855493776128655380),(1490,208913585365052),(1491,1143975883842428983),(1492,1013430327178879111),(1493,9150553435095270719608),(1494,1878054376632254524),(1495,1878068120527716429),(1496,1153027619224346784),(1497,15302197361),(1498,139654017376430),(1499,8707894651365021622478),(1500,869298644079460514),(1501,1031448573710205077),(1502,1148538315932745878),(1503,1950094376940568624),(1504,99517749108884),(1505,1040433780048076967),(1506,11363577184513824161817),(1507,29319919527918515347783700),(1508,19647258394216945212899336),(1509,762659319474357768217977626628),(1510,572019281593335863),(1511,8117414155484079988869),(1512,92368640614409),(1513,69822587350213886613987490),(1514,29319845686869884097691656),(1515,864776896871931929),(1516,38386863053417298377572372),(1517,27808430103891370167156756),(1518,9371981873439679619127),(1519,140204444491991),(1520,1148541614467752086),(1521,114856697610960599413588090),(1522,9261301474976778084557),(1523,9445881507354026451127),(1524,9408965501208202059959),(1525,1873550777474801729),(1526,11438305440071300866067),(1527,14647097636781151133702),(1528,1121513969187749985),(1529,21103969166862767283573406774688161813),(1530,17046683749),(1531,114857435503259685390876732),(1532,1445730799080120340),(1533,16040190086),(1534,19647332181193240051105812),(1535,125908377051269),(1536,7121267470700840763542),(1537,1010265461698437987236072407072),(1538,1585336894332993561),(1539,1040435979809628329),(1540,1860039978257006617),(1541,1396146124611698710),(1542,972894631594008597),(1543,1585329197751713884),(1544,139652338819167),(1545,1715933586945458268),(1546,7969961813278951940243),(1547,869298643609600157),(1548,1878051626175340564),(1549,1711434936194211932),(1550,1031448570488528965),(1551,572004986935361601),(1552,3579082729299630407745),(1553,29319845686888028388589600),(1555,4685855845774891655188),(1556,1121501870599864384),(1557,1540298698834763846),(1558,4685855845774556110868),(1559,4685864854623078293529),(1560,77379554359460933263442077),(1561,9408961000906035748999),(1562,74960337616136971368841336),(1563,12544240884268098887705),(1564,16711950551),(1565,972869339471618183),(1566,7969808689242353901701),(1567,210015244443703),(1568,77378373722804218773110941),(1569,8301994206003069091976),(1570,1711434936194211900),(1571,7748727289405614060789395989651518),(1572,972865490711134341),(1573,136354877866097),(1574,8449622214436684669076),(1575,963853893275656326),(1576,262463238002884740209696759812),(1577,27808430103891370167140360),(1578,1148524020133937318),(1579,1013431976379195542),(1580,103366240837765),(1581,1035945576267300947),(1582,117655261208647),(1583,127008760733831),(1584,7969952822025031950489),(1585,1031448570488758405),(1586,77380661366797577248817318),(1587,124807187701924),(1588,9445746381771072995481),(1589,124806717800596),(1590,14647012062339038109700),(1591,9482775003198496850098),(1592,572007736049893431),(1593,1720444883154165807),(1594,7121258459653295325332),(1595,981897982155833478),(1596,1711434934314868765),(1597,1012719580079057849254460727304),(1598,1031423832416747653),(1599,131403921899695),(1600,761198507113644167),(1601,1585320401323032593),(1602,117659959222405),(1603,4685864843627962171424),(1604,9445602261084432236694),(1605,9408663735841026490518),(1606,572004986935320598),(1607,1148524020133961878),(1608,136904298922177),(1609,954848893111279751),(1610,869295345343258793),(1611,83572548050968),(1612,869298093987987519),(1613,1531270608053510173),(1614,9664471121),(1615,1121527164602982526),(1616,968372882441478196),(1617,232759023736076107084845989908),(1618,1787965337627713540),(1619,93701196901639459355156502),(1620,963869838073323654),(1621,125909249695940),(1622,123314603042287727034376258),(1623,1261054627055607827),(1624,9150454357554480742416),(1626,69952773377026010453851045877095014422),(1627,6494015113552454615174),(1628,8032705751221024315005588545470493),(1629,12987079838376621940768),(1630,12544200348019940556805),(1631,314466089898014508338383159316),(1632,77078171589914098054824056),(1633,1396161518378606614),(1634,27808430076882417256439828),(1635,68916889244808478203216004),(1636,1035947775090065607),(1637,77379554463065167384551569),(1638,4169428084752130777110),(1639,53199119357155448965939336),(1640,153933775577095),(1641,17114800353),(1642,9445881514501254799550),(1643,1585320400853270560),(1644,25502244924),(1645,1711437684973281340),(1646,114856365533520330727522364),(1647,208913383784507),(1648,164714279199478351238307587385444461125654),(1649,9408879927867479834831),(1650,1720444882952527919),(1651,114859759193963849583009824),(1652,208913383825467),(1653,69219341839931097662324821),(1654,756683909819277361),(1655,1148544913740849359),(1656,990910129817288852),(1657,108312969494662),(1658,175926223003680),(1659,3984933613069609992221),(1660,75264155698220744161214630),(1661,67707889651730002742575252),(1662,125359358943328),(1663,2271899778577775274351287710793772),(1664,186923755462741),(1665,19647332235236435579551764),(1666,1013428127954018461),(1667,170982581739575),(1668,1867897),(1669,15436513332),(1670,572010485164507168),(1671,1026940575633998021),(1672,1121517267924459668),(1673,1751958533525987372),(1674,15532302638996890222600),(1675,1585320401457291296),(1676,1585320401457127453),(1677,846776247426293908),(1678,138000857333908),(1679,869294244891959444),(1680,19647332235249081641074710),(1681,1261043631469543432),(1682,4685909891719199383577),(1683,9408852906269715611783),(1684,1040457422433755271),(1685,1711473423597650027),(1686,1031430430090764457),(1687,38387896273767753061204000),(1688,66498484090639526938181777),(1689,194072325898302),(1690,139654017458350),(1691,544988887534764064),(1692,1013422626637553797),(1693,299610809352780450746820124697),(1694,968373436022988947),(1695,1396198901975277621),(1696,1396151622304153625),(1697,56826646987983072070380302455355416580),(1698,990910679572709459),(1699,1585320400517718048),(1700,1540282755446333462),(1701,1787965337627672585),(1702,896314743211597958),(1703,1148554810150936802),(1704,1711434935858372661),(1705,4564077015301645584507787325751447),(1706,14966907031),(1707,119859250946199),(1708,140754200223897),(1709,1441205211435089980),(1710,3579082729299630071830),(1711,7969961814378463568020),(1712,69827109290044),(1713,140204444418241),(1714,1540287703718486038),(1715,29319919527919614859411478),(1716,14056855885013754445856),(1717,7969957318476893986949),(1718,1540298698834763798),(1719,8191322751510859112615),(1720,15302197369),(1721,572008835897081916),(1722,3579091739247731245088),(1723,3579091735397427052573),(1724,314466089897982970494594555924),(1725,314466089897982970496003866653),(1726,8264956589474239512672),(1727,7969961822626344386713),(1728,9445881502405955821775),(1729,436896997912608790),(1730,69521204589670402033369222),(1731,8486475169637499846790),(1732,6198795139783477764230),(1733,1540284404713824311),(1734,12618716914054838526007),(1735,972865490711117959),(1736,29319919527919613383016470),(1737,2031784),(1738,314473646274561299195126587417),(1739,2576128490155799620174094440783916),(1740,29319661241973536102719517),(1741,1121527164602957921),(1742,1855536378629718081),(1743,129757876101284),(1744,1585320401457348677),(1745,93702598165046504173256710),(1746,129757876101316),(1747,972895731307823254),(1748,1040457421293019271),(1749,1121527164602982497),(1750,1441221704109490201),(1751,1711437683563700277),(1752,9408965514402811355326),(1753,990910679572783251),(1754,14093884496544365551703),(1755,968374537145360519),(1756,1031424932129906845),(1757,1031423832416821381),(1758,8523368657785120546951),(1759,29319919527921814218211350),(1760,436899197472735254),(1761,508960089374687264),(1762,14020966698481915109408),(1763,56497869158019043824780075127055523860),(1764,9187491980683735875782),(1765,12617964804669589348377),(1766,990910129817165977),(1767,77378373745324965554774164),(1768,1000352269977598010409685016608),(1769,572023680713678910),(1770,544969643463712790),(1771,1126026915805282482),(1772,1387141674270367764),(1773,12544222866020157857817),(1774,2398355982999265476630),(1775,7969961814377993674887),(1776,990910679573217413),(1777,999919528296767638),(1778,572023680713678903),(1779,3579082729299630284829),(1780,7969754636151019479173),(1781,17114800321),(1782,977398225181523992),(1783,12986944727638283100185),(1784,14942245541958624911366),(1785,887312492832915590),(1786,103670074941846170930438166),(1787,1261037034668236822),(1788,1121515609998917656),(1789,10330613566177009647636),(1790,66498779337642041645703302),(1791,1441187619047645216),(1792,1026920778182746166),(1793,4685959436814605000736),(1794,8707894651362471149736),(1795,1441205211435032624),(1796,1040457421293019305),(1797,4685968444013859741728),(1798,1121515611743748120),(1799,1031427680908943508),(1800,4685981957011765166135),(1801,11363577191111095369757),(1802,544953148775776264),(1803,68010194893611054184792209),(1804,11843201538727830822919),(1805,1884281),(1806,544971292731154457),(1807,15237433991081979469849),(1808,9445602263833949544608),(1809,972895731106570390),(1810,9150292209824074612856),(1811,30830043577577798159613956),(1812,972894631594926228),(1813,1445688469291941924),(1814,633902377437149884406499500192),(1815,972895731106242695),(1816,8302007703607811670161),(1817,140200686117036),(1818,1121480428311412832),(1819,19647332235249081842401300),(1820,69825498456124),(1821,1441187618913443865),(1822,262463237744553761983627837444),(1823,127008962543780),(1824,10330469445491644112916),(1825,11806488200064943972400),(1826,9408852908469007302810),(1827,1153061706366836926),(1828,77379554490087314971697305),(1829,11437553318590417379350),(1830,15906472125),(1831,999919528296767623),(1832,1711434934784532525),(1833,193520556818449),(1834,614085967227608350223638904980),(1835,105565801316527),(1836,13909236889828251287559),(1837,7896161312438114230322),(1838,1071983717189468310),(1839,1585320401322909713),(1840,210469454010749894714980565017),(1841,1540340480276619286),(1842,1031424932129742981),(1843,1720444884026662999),(1844,761198506106298407),(1845,9371986445217551728774),(1846,2150158272886700134584118252052486),(1847,1585329197751713821),(1848,136347495702609),(1849,72241841135667322746634374),(1850,1040455773099180166),(1851,8449478080004202217634),(1853,34156176199688194714189870),(1854,8302025743299115630788),(1855,96768366002309),(1856,7822122094977765023765),(1857,47834460495901),(1858,8781690619463803961513),(1859,968389931113570457),(1860,999917329071923353),(1861,2150173130585465956269840052797468),(1862,7121222419309793493125),(1863,1040455773166289031),(1864,1040455773166313607),(1865,119687567288493311217205314),(1866,1261029338288168967),(1867,77078245444448234050519202),(1868,1076464776828543126),(1869,1148554808607285441),(1870,11437373172956055117849),(1871,1540300897388216345),(1872,1387190602537803812),(1873,130857387704455),(1874,103367843486942513972305945),(1875,968374537145335961),(1876,116561924366485),(1877,972865490711109768),(1878,1261021641035620360),(1879,10330559516384411435016),(1880,436899747228958745),(1881,8301994206003068993669),(1882,7969952794534355206277),(1883,129757741858853),(1884,96725429056282854917668884),(1885,6235720159176139391109),(1886,9150346253019401756792),(1887,7896134314484615553175),(1888,968391028141875336),(1889,2150170653798360943369593620054020),(1890,77379554490085665703985309),(1891,1441187619047645232),(1892,9187491977934352736390),(1893,8191327264456335212694),(1894,25388475337674377253666820),(1895,968378385771577497),(1896,436895897461628953),(1897,11806353092076257017881),(1898,208914457780309),(1899,1387207095547764772),(1900,544971292596895776),(1901,208915732987964),(1902,18777495598732707710884520403124232238),(1903,141304291393633),(1904,69825498456117),(1906,19647258394216945212882952),(1907,4685896380920317272089),(1908,414377898989232153),(1909,1531279404482338836),(1910,26296350433634148407255060),(1911,1441221704109432857),(1912,277331515939669825596911108140),(1914,8701468188776658409987367395074069),(1915,227057674731575),(1916,1441214007528112173),(1918,11806353092076257058841),(1919,32040297616812779986280454),(1920,262474117966272348303336464390),(1921,1860039978256965687),(1922,14647106643980540108804),(1923,3925366733985287027450956850801635830874341408),(1924,127008761233447),(1925,14093884496544365289527),(1926,1540298698364862486),(1927,1720444882952642607),(1928,123314344715807602564980802),(1929,68916889154720540321357977),(1930,210015244501039),(1931,869295345343234198),(1932,100617462005910),(1933,14610298739071461736514),(1934,1783483730917580844),(1935,4169256927621164466193),(1936,66498484090646673965162644),(1937,12752183459),(1938,15089733919010300411908),(1939,9445881521098123124919),(1940,1157565304919687264),(1941,9408708777335999340706),(1942,77380661164108104280064160),(1943,58337644489923968843964578),(1944,77380661164111952570761376),(1945,1052281677784264068520481103889),(1946,9408852893622244491421),(1947,9150598491986426708088),(1948,6715425574331791884309),(1949,1711427238203236405),(1950,1387176309222187044),(1951,71946493676246669305866396131615981574),(1952,14905446628856040955950),(1953,102767107067138818005680152),(1954,92369446248509),(1955,8264952076524132671509),(1956,391859900382593053),(1957,1540278906819895303),(1959,810731503327289365),(1960,810733705034899477),(1961,1153061707239112815),(1964,77077322904560024413290656),(1966,1031427681043259561),(1967,8523413684433464918167),(1968,6715263423305535332406),(1969,981897982155915292),(1971,1387144423049437204),(1973,6494042136800291659911),(1974,15089819494548301324294),(1976,14093884496544566591535),(1977,9371986446865275478185),(1978,1116971880478416921),(1979,15436906617),(1980,77378373722800370482389145),(1981,100616253898804),(1982,1144041314113142950),(1983,9150287705672744869909),(1985,9187491944945446731924),(1986,1117015860944035927),(1987,572004987136647190),(1988,3579082729299630366775),(1989,1144050652847726647),(1990,7121294493398921978018),(1991,572004987136647193),(1992,7822243731756700311687),(1993,76775312972739580251267241),(1994,75566055071188231870718099),(1995,4685864854623413837844),(1996,9150598491985956544632),(1997,9150404785519161172053),(1998,9150598490336890331256),(1999,557140121178950018838906011792),(2000,38386973832974677137874969),(2001,1071983720075501775),(2002,11474266673745844420628),(2003,1116971880478351369),(2004,7121298999746992775313),(2005,1148554809681133743),(2007,6678505071188846551193),(2008,3579060210201981804573),(2009,436896998315450397),(2010,76775312918690336402235558),(2011,1585336895406874641),(2012,1824032070549258244),(2014,29319587441460051418726420),(2015,9482747976646218530880),(2016,1013431426018943123),(2017,14093884496541143916583),(2018,11806425149670294937632),(2019,30830043577577798159638532),(2020,1031448573710532740),(2021,9408956494009484279928),(2022,815249950523097250),(2023,1031440875518337193),(2024,1008892084881170517),(2025,6752301057431852613767),(2026,1261021641035644935),(2027,1720444884227965007),(2028,7896021699202881994838),(2030,26297272802364132197343252),(2031,9408915964910768808070),(2033,8523427204028507168919),(2034,8744747595017273712788),(2035,1585320400987529281),(2036,9482774998797564321942),(2037,7342628397935618048132),(2038,1035927981732978822),(2039,63638818702590945100217602004863827974),(2040,1396207697397170198),(2041,3468379745758583644213),(2042,3984879561627274723357),(2043,508963389251969109),(2044,56830784629256405100430172050558476307),(2045,68915413338628502156787877),(2046,3800443658184345985044),(2047,614065412020169065424677912629),(2048,11806425167262682431505),(2049,15975452360722967076886),(2050,1540287703919812690),(2052,127008961519655),(2053,1391626030229389320),(2054,21103786620225480697445307646606786604),(2055,16643981413),(2056,16644866168),(2057,995412629462950021),(2060,8264843959344669401113),(2061,3210026235790281318425),(2062,544983388029919252),(2063,616563357282479176532825481270),(2064,72241841135667322746634373),(2065,8449599694789079048340),(2066,1000352269977598010409617891360),(2067,15436611648),(2068,1148544913941913775),(2069,10330469431197724491796),(2070,702645111263600673),(2071,1148554809681158351),(2073,614061785242782280780928786494),(2074,15089945617330784911409),(2075,7895967656007152246870),(2076,314473343563590142557753122836),(2077,9408879909722651959458),(2078,1040457422299537541),(2079,3468379716618840866835),(2080,8523413693229625057431),(2081,105016045478050),(2082,84633957822841707158511636),(2084,69822218352273219801628804),(2085,28412966877251568299933721),(2087,1387141674538803220),(2088,1022608294668062850242652594198),(2090,103374594981762691779411975),(2091,896320791733649543),(2092,544995482657988640),(2093,423386195876323335),(2094,1540282755714834454),(2095,8523265057398753345686),(2096,18135916674775919785852948),(2097,262474118261451783627883208710),(2098,6936696433976968110220),(2099,116011228913830),(2100,1035907085978312785),(2102,193520556679200),(2103,7637744768020833730696),(2104,62569032400989367489888392),(2105,6641530511650326749316),(2106,8486204919017993150497),(2107,1387137824704405529),(2108,1585320400316006429),(2109,123314344747334449559617602),(2110,539065762171427619481254087669564223701001),(2111,12885893184),(2112,125357211459648),(2113,12214804534),(2114,125909249695949),(2115,1031448574515880142),(2116,126454038732824),(2117,17046683769),(2118,10469974044),(2119,126456723087424),(2120,121508518387858),(2121,53497365864910494728634388),(2122,572010483352510493),(2123,1008927826794610843),(2124,991339),(2125,1697924136976261173),(2126,9408961000904961892502),(2130,876645),(2131,1031441424804364421),(2132,549505681502937148),(2133,876647),(2134,544971292731154468),(2135,1013431976379195590),(2136,4686022493254755721241),(2137,4605569436299570413555795699227386207956811782),(2139,8080646798916378140820),(2140,32643395485580735895830550),(2141,126455917715508),(2142,3579091736499086163988),(2143,53332153114649),(2144,4501442454832206708796),(2145,4501442454831736946748),(2146,633902377437149884405962490016),(2147,1932114065640521753),(2148,572017632325836832),(2149,3813571725788089097428966604677465285943738412),(2150,3579082729299831693367),(2151,819754092590522420),(2152,1585336894333091919),(2153,8523368657784918950023),(2154,118209782268051),(2155,2150175607069564678944540112306220),(2156,58337681351883070110957725),(2157,9445881510103007060174),(2158,8449599695888791535749),(2159,9482774994399517786262),(2160,193520556695584),(2161,113262516625542),(2162,66498779337617298539855896),(2163,139654017433791),(2164,15302557780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19542478ba50891 0x2de470f827f13be 0x1a443bf87810e22 0xc0238d2107a2) (w 0xeac47188e511e6 0x77c470813b0d4a 0xe35283ab11c6 0x272a023c4110a11)) (q (w 0x42ec080caa71fc6 0x2b1c42380031186 0x40486740038a16 0x1a941d588e32176) (w 0x23dc46180030a16 0xc61c88ea8007 0x40623a86148007 0x9260f385b51659))) (q (q (w 0x1c340628dd11f89 0x5bc07180671a96 0x1e1c39c89df1bf6 0x3165b487cd0f86) (w 0x9fe0018ca111d9 0x92635a83a70491 0x6c2247c1410e19 0x110c0b744818902)) (q (w 0x7e45b487cd0e72 0x1d6c1ba808689b7 0x277c6e886cd0e46 0x1f0c3e3878706c6) (w 0x39ec25e8b690f9a 0x741ad839d072e 0x21e0fc816f00ce 0x16042bc8ff90009)))) (q (q (q (w 0x7403380870afa 0x1ccc3ba8dfb02de 0x360c47288f315fe 0x23b40fc813b1b82) (w 0x1a941d588e30006 0x25242be875a810f 0x7e43c187c51ba2 0xeac12488e286c7)) (q (w 0x23b447485790d4a 0xddc4cd42498006 0x1604611471183e6 0xc42396c1f306ee) (w 0x2c6a188c5af14d2 0x9223bac7c30d1e 0x4272124c6af0a8a 0x1f1647d88e12082))) (q (q (w 0x274c276843716c1 0x17743e187c11476 0x3e243e2443789a6 0x18d447788f10c06) (w 0x92446188f70c76 0x23ac474857909a6 0xc476853f0a8a 0x1abc35283ab11c6)) (q (w 0x160445880048493 0x5bc26d843900ce 0x1ccc0438dfb003a 0x360c6e0836315fe) (w 0x23cc195813b048a 0xc47681f911ca 0x1635283ab11c6 0x23dc00287c51185))))) (q (q (q (q (w 0x23ac30b88470d9e 0x1abc001854b09d6 0x21e8208aa6800b 0x23ec69288e11186) (w 0x23b442388eb000a 0x1a941d588e30006 0x28245a78d9a800b 0x23b40fc8d170f82)) (q (w 0x1a941d588e30006 0x1f0c2bb424591d2 0x14dc2da824486c7 0xc47688470d5e) (w 0x3822122c00511f6 0x3b4a21cd09d0a46 0x31b43ac82d7073a 0x1e1c44c855d018a))) (q (q (w 0x1f0c4ef8ce90f9a 0x2384062c1f916d2 0x18ec47788c30872 0x9fc474824511ee) (w 0x239447980050a6e 0xc47688470d5e 0xe35283ab11c6 0x92400186031395)) (q (w 0x102c1b1400391ee 0x169426c8a4c800b 0xe0018d0a848b 0x1f5c224865f1da9) (w 0x9fe1178a528493 0xa8403d80310471 0x9fc137887105d2 0x382402e903b045e)))) (q (q (q (w 0x1bd45f3423984a6 0xd8e2c08dee84ff 0xeae1448b7715cd 0x5c40b781311ed9) (w 0x32bc224879b1a96 0x157625785e489b7 0x15ac2bb90e109b5 0x12e625c85e689b7)) (q (w 0x1b1a2b5c9d32009 0x11962be85dd08ca 0x92226dc1e109b5 0xb9417842498ebe) (w 0x29aa178c6f51e6a 0x293c26d45778b5a 0x1f161cf900089b7 0x3f523e3c05304c5))) (q (q (w 0xc47c47eb826e 0x209e22a90da8007 0x211e44080ef10bd 0x217618281050645) (w 0x1232435d03704ed 0xeb423185e5051e 0x86455c8ce5156a 0x1fe43c38a09149e)) (q (w 0x79c53987fb0fe2 0x171c5174219874e 0x22565dc8002891b 0x1baa458cd2d0005) (w 0x1b0c19448b78d7e 0x15e443a46c398ce 0x50407f48c38b02 0x2d9c6908025027a)))))) (q (q (q (q (q (w 0x3fe1cf82f716ca 0x348209eca631399 0x7e46fa85ad13fa 0x2a2c7b88cfe91c3) (w 0x238e4db86d30926 0x3544249868119fd 0x20344db86d3079e 0x2a8c38d8a090f02)) (q (w 0x2d544a444938ece 0x116c6cb468183f2 0x1744660445b9382 0x2c8411c8f7291cb) (w 0x1162474c253067a 0x164c02348eba1a6 0x23be0a790d291db 0xdf45a4868f162d))) (q (q (w 0x15e42f387c31476 0x23ce2e7882691e3 0x13ba0c7c13b031d 0x42c22c48f78af2) (w 0x1ad456d48f9823a 0x1a0e07a868291f7 0x98a4cdc5b11b2d 0x16d465f4263858e)) (q (w 0x272e6838518858f 0x38f2534c5ad2179 0xdec1b482bd0096 0x359c07480fb165a) (w 0x2dbc35a8ae51c16 0x15e426985ad14d2 0xaf626a86708097 0x17da535c2231d41)))) (q (q (q (w 0x26e2549c2070b2a 0x2802553c519160a 0x378a55cc1290766 0x161c5674adb8b9e) (w 0x363c22c4ae586fa 0x2c163bc8cc295cf 0x8423081371d85 0x179c0b884d709aa)) (q (w 0x1c0c6ed89f302d6 0x1ce40f6857b01de 0x293c3f98a3b0ff6 0x2c62381c6a70ff2) (w 0x160444049f39be6 0x2c6e56d8cfa9633 0x42f259fcf2f1ced 0x16cc6e34b498b5e))) (q (q (w 0x3d42bc8d17114a 0x28ec3fd873903c2 0x1fe452787f313be 0x35c41da8f76914b) (w 0x5540a98458876b 0x2d3e0a4845882a7 0x2d560018b911d01 0x2d864b7834f12c1)) (q (w 0x2d9643b834f10e9 0x2dbe02980510685 0x2e464b3834f12ad 0x2a612b80a905a5) (w 0x3d720cbc309032d 0x76c6ba4257967e 0x8dc46f4b3f9aba 0x18bc12b88de846f))))) (q (q (q (q (w 0x301c46f42579182 0x375a11bc23704ae 0xb2c27c8d9b0906 0x1bdc379854b120e) (w 0xbd447e86ab0d5e 0x37418d831706e2 0x2c44225844f0c06 0x2a1c481854509fe)) (q (w 0x37411182330006 0x240a12bc9050c06 0x95c71f84ff150e 0x206c409871b1476) (w 0x245435a901f1b6a 0x1bdc3798911120e 0x1abc355890501ba 0x38fc27f8bba84af))) (q (q (w 0x22a227cc6af0c06 0x100c27f890309a6 0x3b22317c37101ba 0x151c1658127001e) (w 0x2cc42bc890719a6 0x1abc30180dd1206 0x26bc48348a98006 0x22a42a285411092)) (q (w 0x24443178b110896 0x241430180dd06e2 0x88c12b88fd0d5e 0x13e41198003006e) (w 0x13e6379867c84af 0x38fc307840f0cc9 0x22a611e862f8c06 0x26be2178f5f21a5)))) (q (q (q (w 0x28867638a211aa1 0x105c307823b1c09 0x2d742258b110cca 0x1894311828104b6) (w 0x21b212dc60304be 0x1dec001876314ba 0x17c42f6835304ae 0x240c29d86030dee)) (q (w 0x231435789070a82 0x2c1c3b14b318d56 0x105c5d684790f86 0x2c1e3bd85790806) (w 0x11fc5a881d30ec5 0x2c1c6d28b110ca2 0xc6cc837110da 0x241412b877b097a))) (q (q (w 0xd4c5988579157a 0x23f448189110c06 0x272429f8f389773 0x107455980630c92) (w 0x13e41658287049e 0x244425e85790de6 0x1dec20b844b0806 0x1aac1a98b311b36)) (q (w 0x272630189030d5e 0x23f45dc8ed11091 0xd4c3bd80031662 0x278a5dcc9030c06) (w 0x1ad45f3c6510b6a 0x1bcc4e489151b4a 0x1aac48884bd1772 0x272659889030af2))))))) (q (q (q (q (q (q (w 0x399c25e90c71031 0x1aac37989151222 0x180c5988d9b0cce 0x14dc48285451092) (w 0x2cc25dcc6af1392 0xf5a603cbb91dbe 0x408c7ca47e38fc6 0x20a455f87db09c2)) (q (w 0x21b43f182d505ba 0x40f45a885690b02 0x13dc4a28c6e8fb7 0x19443068bb709fa) (w 0x199c00183710fb6 0x21245dc88fd03f2 0x40bc29b82570a8a 0x180c6cd86d90dba))) (q (q (w 0x2cc46038911097a 0x18ba27bc6af1392 0x8cc68d860f0552 0x95c6038fab09ee) (w 0x1abc4e485370c06 0x112c33e42578d56 0x381401d8281082e 0x95c46244f78c1a)) (q (w 0x97482b8da884af 0x1f6e2a288448db3 0x2332414c09710a1 0xd5c46748c5882a) (w 0x11fc6d249458c06 0xc5407089e69393 0x2cc460487669663 0x23261b886071192)))) (q (q (q (w 0x30cc5dcc6fd0d55 0x301e1e585d91b52 0x1aac19f86df0df9 0x180c6cd85d90292) (w 0x1f6c2a54c098612 0x176460384591812 0x180c04386af0796 0x40bc58680168fb7)) (q (w 0x180c52f821d0d7e 0x33c45482850502 0xd4417a88c894bf 0x10745da809b089e) (w 0xfc6d4842d128a 0xa041458a5f08b2 0x1f6c0af854b1152 0x17640678003010e))) (q (q (w 0x26e35786031b36 0x14ca216c6651c09 0x19f43e786e300fe 0x18143518fc90896) (w 0x54c22c830909ca 0x366c04d853706ae 0x147203fc6af0c06 0x40a41d58aab0d42)) (q (w 0x3b444ae409b8c06 0x2dec35a89608a3b 0x147467681f91da2 0x250c16880bb108a) (w 0x14fc29b809b0cfa 0x11f435780111b36 0x180c2ec844b210e 0xbc6d286610ca2))))) (q (q (q (q (w 0x1fc2098e3f046a 0x38aa04dc0cf0006 0xdc45bd83d70d22 0x7ec3f142d183f2) (w 0xb4440e8c9706e2 0x19446cd866719da 0xc71f82350446 0xeac2748545019e)) (q (w 0x104c6d286610596 0x112c5ae862704b2 0x113c0088603000e 0x1abc03f80090136) (w 0x104c71f823511b6 0x16405d42d180fe 0x189c12c82ef05a2 0x8d4017809b16ba))) (q (q (w 0x11f420990871c7e 0xf2c2ec86030896 0x366a04dc07f000e 0xb46003860317f6) (w 0x2ea177c49d0991 0x180c6cd82ef05a2 0x147442f40bb8bb2 0x211476888c485a3)) (q (w 0x2c44679803110e2 0x1c00486030136 0xbbe067800300fe 0x15e479d87a9100d) (w 0x1944177853f012e 0x33cc018860f10e2 0x26c58886db0806 0x1abc30180cf0006)))) (q (q (q (w 0x1fe03f80070012 0x382404384391f69 0x26e30182530d5e 0x95a177c6211f69) (w 0x13946eb407f80fe 0x180c1ab8cf30612 0x95c04d88c68873 0x297c229407f80fe)) (q (w 0x2ed42258da90db6 0x1bcc008860309f2 0x1b645ae451d8d56 0x96433c82cf140e) (w 0x147635785370a3a 0x281c36c8fb516b9 0x1abc12c8679059e 0x180c6cd86ab0de6))) (q (q (w 0x18860af8bf08c0b 0x1ebc39c8bd102e1 0x9ac5aa88cd09e2 0xaa415080bb0372) (w 0x2401881a309a2 0xd475486a30c1e 0x18846b784391f92 0x166c1428403043a)) (q (w 0x129c313842d1622 0x13e45da844b08aa 0x1764067851d0c0a 0x1aac37986031b36) (w 0x23a205dc07f04ae 0x2f9a0dcc01111fe 0x183c2bc86b5097a 0x10e46fc885f10c6)))))) (q (q (q (q (q (w 0x2c44357850b157a 0x112c2168285043a 0x31fc06781b909f2 0x1aac37986031b36) (w 0x13a40048fc88553 0xa1410e86a30552 0x13e42258455085a 0x147437980cf18fe)) (q (w 0x1aac3018d9b0372 0x112c0038e6a8553 0x38fc58882a7047a 0x221211ec6031b4a) (w 0x7fc6088e031aee 0x189c19c817f03a6 0x183c1408651176a 0xec01c8031085a))) (q (q (w 0x366c06780030826 0x6e435586f30c06 0x112c0b9867c8073 0x8f401c8fc9100a) (w 0x442ec80cf0a96 0x6e428e86f30d5e 0xaa435586031b36 0xb2c2538d6e8073)) (q (w 0x20a401c82ef0c4e 0x6e428e80bb0552 0x1fc35786ab0de6 0xe612b86031b36) (w 0xee35586f711a1 0x1fe357853b11a1 0x1fa05dc4130019 0x1a446a8407f8072)))) (q (q (q (w 0xdc4384884482e7 0x23344f88a5d10de 0x2435585f10bda 0x115420b8ea9006a) (w 0x1504764823d0896 0x327c31180cf0006 0x2344301862504ba 0x3b2201dc03b0d5e)) (q (w 0x27c444541b98946 0xbd435585f10bda 0x2410e84e91bae 0x10b47e48ea9050a) (w 0xb2c12c844b08aa 0xd400186030c4e 0x8762a080cf047a 0xa04702847b0859))) (q (q (w 0x180c11e821d176a 0x1abc01d88d1019e 0x8762e388b68077 0x234211ec00d1f91) (w 0xe403f803b19a6 0xee03f88cf04ae 0x1abc01d854711a1 0x1ad485840398072)) (q (w 0x1fe5198d508077 0x246c48e88bb10dd 0x26c01c42599096 0x148c043403984ae) (w 0xcf4043c69f105e 0x1abc1298fe90dbe 0x21c1a1409b8d56 0x21e3578253067a))))) (q (q (q (q (w 0x54c73f83dd0df9 0x1aac12980111b92 0x2c8434e90e7094e 0xb3c5da882f0d3e) (w 0x25aa12bc09b010e 0x3e3c4c4425d8c76 0x2a744d142a792ca 0x1e9431d89d31412)) (q (w 0xaa6153825d1dd6 0x2cca177c63b1241 0x346c06e87930552 0x410c37e8541005a) (w 0x95c129801107ba 0x21c333809b059e 0xb601c86ab0d5e 0x3d447758bbf0f5d))) (q (q (w 0x14405a904920ca 0xbcc47a824110e2 0xf7416a8395148e 0x21c008904304a6) (w 0xc1b886af0be2 0x49434f8b210d56 0x288205ac6af0a82 0x25ac4b786530d6a)) (q (w 0xb540438395016a 0xa9c42b40b58006 0x150405a8955054f 0xb43c980b58d5e) (w 0x94c00883dd0dfa 0xb3c5da882f0d56 0x95c01c809b010e 0xa941ef80bc805b)))) (q (q (q (w 0xd3468d425791ea 0x32412b82890482 0x9d4028807b2092 0x440168e7f04de) (w 0x12ac69a86ab04a6 0x20bc34f8b2121ce 0x26c04382cf176a 0xcc4d3402d8072)) (q (w 0x283413a904905e6 0xa440bb8179029a 0x1a7c590802d14a6 0x2ed469a84ab105e) (w 0x4404d82cf21ce 0xb604386af04a6 0x9d401980b905e5 0x5dc0bc8feb141a))) (q (q (w 0x94c0088a530522 0xf7405a86fc8137 0x1e4c12986ab0022 0xf740ac80c9153e) (w 0x4482182530d56 0x1264252809b010e 0x21c02e852316ba 0x32345fa40b58d5e)) (q (w 0x2e6407812509a6 0x203c05c82a70249 0x2f40d78cc70f26 0x17c437e409f813e) (w 0x2f4c1208323013e 0x32dc1fe80c904ae 0x26c05a8e7f04de 0x21c35582530022)))))))) (q (q (q (q (q (q (q (w 0x126422581290d3a 0x1abc2918b5d094a 0xa8c137409b80ba 0xba403d409f853e) (w 0x2d6129887104de 0xdc40b78b970e61 0xc444b540b990aa 0x18ec1888964824b)) (q (w 0x88c05c4125824a 0x74c0318793024a 0x2d414e89bd04ea 0x152c283856914da) (w 0x441fe84190522 0x112c20e86af04a6 0x8b452940b596ba 0x2d400140b9948e))) (q (q (w 0x2e41fe80c91782 0x3a5c66983bf1aae 0x2d7422a809b1bd6 0x148c34b869d0252) (w 0x39744f48d5500ba 0x21c0168aa90c4a 0x4401c82530d5e 0x242431d8910805b)) (q (w 0x2742016c02d0072 0x17f2043c6750856 0xe45d9409b898e 0x1fc18a4039805a) (w 0x1fe1b886930d1e 0xbc205ac1730629 0x3db478840b9840e 0xb401c88da8193)))) (q (q (q (w 0xe61af8d0c805b 0x1e6a092c15311d5 0x3840b18d4b1b06 0x5ce0e98b9e82c7) (w 0x1c220bbd0910361 0x77c5ec41af86e2 0x95e04088768483 0x2622148d0131bc1)) (q (w 0x13ac4d1863b15e2 0x1bdc103818e853b 0x1db44e68371125a 0x3d2454d88850eee) (w 0x151c431813b01ea 0x304421b418f85ee 0x25f42bc89a3097a 0xb414e8003031e))) (q (q (w 0x10fc0b6418f92de 0x63e0c786ae853b 0x237a153d0970361 0xaa661c818f831e) (w 0xb3e55187811c75 0xf9c2188203196d 0x112c87382cb1286 0x327c69483531f92)) (q (w 0xb240c784eb0c06 0x20ac496835f110a 0x14fc4318ed10d06 0xb417b818f0d5e) (w 0xb2e154897d11be 0x268a167c2cf1399 0x2af40c742cb8596 0x268c7e782c8831f))))) (q (q (q (q (w 0xc275892d0716 0x2ee2164c8df0596 0xb2615482c90796 0xc2758af111bd) (w 0x2da44d142cb8596 0x262461b8a3b0f86 0x22140f6857b0596 0x25f40c788630592)) (q (w 0x434193418f8552 0x169482e42a9860a 0x25845658bb88593 0x80c03d42cb831e) (w 0x18bc58982ab18be 0x180c81e860f081e 0xbc635784ff14a2 0x22140f6837d19ed))) (q (q (w 0x180c30782f10ca2 0x218c222863b1312 0x1bdc4be84bd14a2 0xb2c0c789610d56) (w 0xb8413742f19346 0xc63a8311849e 0x237c35784ff05e2 0x63c4b084451182)) (q (w 0x13f435742cb8596 0xb2e0c789610596 0xbc626e85370a01 0xc9e001811f1a3d) (w 0x182a19cc13b2055 0x63c22282cb1c7e 0x2bf46358faa831f 0x393436142cb823e)))) (q (q (q (w 0x180c3078e3f081e 0xefe6a48d42869b 0x1f0439c89d32165 0x4ec19580cb0f9a) (w 0x179425e892887bb 0x185c2d7905b07ba 0x2c7a1eec1e1005a 0x11a1efc86f17ae)) (q (w 0x192006c00d2026 0xf5c146875f1806 0x293c3bf831319b2 0x275455189df0e6e) (w 0x3840fc87730eee 0x1b2a023c37101e2 0x3c343af8d5110ca 0x16ac4ef89d319b2))) (q (q (w 0x2714398872f051a 0x1340b78b5f1792 0x11c1988e27008a 0xdc4564839d072e) (w 0x7e409d832b0196 0xf7407880e105ee 0x1cba023c617005a 0xb409d8dfb1e06)) (q (w 0x11e1ee804707fb 0x1d8460184bf05bd 0x32c385875f1e0e 0xe7439c87cd0656) (w 0x1cdc3c283d1072e 0x104e119834c873b 0x191c4ca8c451302 0x277c357802d073a)))))) (q (q (q (q (q (w 0x1a7c7d5439d8e62 0x105e08f8afd0646 0x1cdc4ef878519cd 0x41e220cc3750e62) (w 0x1e6c32e86cd13c2 0x37c20c816f1a96 0xdd413d81f90b02 0xcac0658d830082)) (q (w 0x7e4016813b1b82 0xd961cb836484f7 0x1a021bac39f0059 0x32c020858106ee) (w 0xdd40fc802d0656 0x157c34f8322872f 0xe7403244199f56 0xd9419580cb07ae))) (q (q (w 0x2654016813b03f2 0x2e7483e816e86cb 0x38644e98733149e 0xd943bf87830f0a) (w 0x32c1bb80eb01be 0x7e4016813b0656 0xe5c2a58041132a 0xcac06583fd04f6)) (q (w 0xb40af850b0bb2 0x3ae00186af03f2 0x3aa13dcf031b39 0x3f1a023c3dd008e) (w 0x37ac02340eb856e 0x3e244944047831e 0x37ac01684d30af2 0xe5e528895c86cb)))) (q (q (q (w 0xd961b2839d90be 0x51e0a384230a2d 0xf762b686b72181 0x37ac425827b0059) (w 0x17645dc43fd897a 0x1b44109881a885b 0x36ac30786670446 0x194432988570c06)) (q (w 0x16b401682f70d6a 0x10e61d988fa8427 0x84e2d6802d0426 0x215c1f390e71b55) (w 0x19ac346863b05aa 0x10fe25e818f090e 0x1a3415881450669 0x5cc21f8a8b0cda))) (q (q (w 0x20643bc87df149e 0xecc4db881b102e 0x32c4f1856d0afa 0x16b442d802d0656) (w 0x5ce25e818f0d6a 0x17746d584970f81 0x5cc32986c510ae 0x84c1af837b06d2)) (q (w 0x1ad42d6802d05ee 0x20620b9c4bd031e 0x36ac33386d108ae 0x16b432986c510ae) (w 0x317c55942138d6a 0xa1c12787e70d3e 0x47c57e89b50646 0x2a444f18581107e))))) (q (q (q (q (w 0x214421681730006 0xd7c1098a13097a 0x63c35a85ad005a 0x16b432984388427) (w 0x214c6f5818f10be 0x150442a802d12b6 0xff421644398d5e 0x150442a895b10a6)) (q (w 0x10e4216c8510d5e 0x183a21cc85f10a2 0x215a21fc40f1c9a 0x214435784390826) (w 0x10b41fe81728873 0x150442a895b10a6 0xc42f88510d5e 0x79c07f41738872))) (q (q (w 0x199c78540ff86e2 0x20041218a090c4a 0xff635a8b4b15ba 0x5cc1e58ac70df9) (w 0x10e635586cf06e2 0x37e413dc4bd04f5 0x1bc44a9839d005a 0x294421c818f0d56)) (q (w 0x348221cc37102e6 0x1aba22bc1d3073e 0x18ec1ce44398872 0xc578839d92aa) (w 0x10b442f44398872 0x10b61e5843914a2 0x90c1ce8e63140d 0x20543bc8aff066a)))) (q (q (q (w 0x26e40a283b31036 0x25446f5818f0b5a 0x10b448d819b12a6 0xb400182f710a2) (w 0xb8434a87be873b 0x2bf454789b5049e 0x2af41ce81110716 0xe76216891b10a2)) (q (w 0x66c4a98af10e39 0x1e74868813e8873 0x366c4aa85ff0c76 0x293c73386671b56) (w 0x2004403880b1412 0x10e400182f715aa 0x25446f5818f0d6a 0xb419580cb0c2e))) (q (q (w 0xe74461887512b2 0x10b448d819b12a6 0x4fe4288abd10a2 0x1bcc42a821310bd) (w 0x5cc42588530dee 0x4fc528895b0d56 0x2f340c7413f885a 0x4fc6f58579005a)) (q (w 0x63c509896a82e7 0x4fc01681731bd6 0x214c0cd896282e7 0xb4509813e8427) (w 0x37ac0b98213031e 0x1dc43788ba682e7 0x25ac09f885f005a 0x51422b421392f2))))))) (q (q (q (q (q (q (w 0x16fc2118e6c873b 0x3fcc41189350b72 0xdc417b832b0196 0x2bc47e4800308be) (w 0x18ec4b8860306a6 0x25d409f84eb005a 0x84c0b98963123e 0x10e631d8212885b)) (q (w 0xb222bcac7107d 0x4fc001818f109e 0x12665638852892f 0x24d40164497892e) (w 0x8f2252c00306e2 0x1d8a11ec58f0b2e 0x129406e823d073a 0x180c817882b08ae))) (q (q (w 0x125c378877110ae 0xbdc1b884390932 0x4fc275802d0006 0x29ea11ec42d02e6) (w 0x13ac11e8ac715e2 0x84e2168213027e 0x10b41098ac71095 0x16bc21b421382e6)) (q (w 0x284c0c78365097a 0x84c09f8579005a 0xf5c16e896a847b 0x7ec72f87cd0f0e) (w 0x180c1a941fb86e2 0x27221b2c63b12ca 0x180c7e48763160e 0x17bc31d836512ca)))) (q (q (q (w 0x2c0c06e84eb05ee 0x24740018371005a 0x7f44b584bd0af2 0xbdc2f781fb1066) (w 0x15e4275802d0006 0x2bc43ee41fb923a 0x8f40fd84eb12d6 0x7ee1098173027e)) (q (w 0xb40b9868b1095 0x7ec4298213027e 0x13ac5788b3282e7 0x7ee09f8173157a) (w 0x5ca109c579027d 0x84e10988551872 0x3c2a11ecbdf02e5 0x282442f83cf0d0a))) (q (q (w 0x2d2c40688010f0e 0x8f40c786b50742 0xb40fd800306e2 0x1e1c6ad423d8426) (w 0x8f442a880d06cb 0xe760fd800306e2 0x13b42018da51e85 0x194434783650f5e)) (q (w 0x21541ce8f3b0d96 0xc1098371047a 0xb41cf813f03f6 0x63a0fdc173157a) (w 0x217c25e8deb166e 0x1eb442a8579005a 0x5cc0fd884b027e 0x25e209fc173157a))))) (q (q (q (q (w 0x53c22c41738c76 0x84e09f88d083f7 0x335211ec13f1089 0x7ec49943658cea) (w 0x8f4563821283f7 0xe764f980028427 0x7ee0fd814b1265 0x2b9a1e7c13f118d)) (q (w 0x4441c58c1518b2 0x2cb2216c1ff158a 0x10de2da83b303b6 0x2af421cc13f119d) (w 0x63c50988cc88af 0x1dac7958718892f 0x1aac37984968933 0xf3c09f802d08ae))) (q (q (w 0xb21e7c6af0a8a 0x113c586445790ce 0xf3c422435186a2 0x137c85b43cf827e) (w 0x19dc7e68c6e892f 0x12ae4d68e3e894b 0x10e2278c3230005 0xb410983cf04f6)) (q (w 0xf6407e839689f3 0x32c4ca85af073e 0x8f41e782130656 0x79c27c802d0872) (w 0x211455e83cf0426 0x7cc58a40fd827e 0x84e1bb8c2e827f 0x236a11ec3771b29)))) (q (q (q (w 0x24721cbc8d71582 0x8f635a8877047a 0x231a1e7c42f0c51 0x4c63b43d99e8a) (w 0x165c7e0858f0027 0x4e00b80128873 0x3f2204dc2050135 0x13e6301825b2042)) (q (w 0x97a062c5790189 0x375c241864f050e 0x11647e48305089e 0xb41958a670c06) (w 0x13f6335816484bf 0x372a28ec1331a45 0x1de457f83332012 0xe84785881b102a))) (q (q (w 0x163e01680fd0276 0x3c2c2c78b051035 0xb407e813b0742 0x12ae30184aa8b1f) (w 0x27c411e858f04b1 0x120c2748dd7063a 0x113c23e84ab001e 0x96c27c81b90cce)) (q (w 0x63c57886b514ce 0x1aac66985f10bda 0x57c016832b0a96 0x6e6357800301fa) (w 0x6e429d8af111a1 0x25c20dcc6af0006 0x1abc29d823d82e6 0x57c2a542598372)))))) (q (q (q (q (q (w 0x96e12c86af01fa 0x3bac6e58f4b0191 0x28ec20589d31a02 0xcac06587310e5e) (w 0x14bc5c740c989a6 0x108c20f84d31dd6 0x1a445938a56863b 0x1d4c78d8da305ea)) (q (w 0x3cc0718df1173a 0x4ec001861701ba 0x1de4211841f09a6 0x32c07e831d0f5e) (w 0x32414e802d0656 0x32601680fd0276 0x3b9c2de8a231e15 0x334c157818f0d6a))) (q (q (w 0x185c46d884715fa 0x57c016832b0196 0x18ec06e800301fa 0x102c40c8d011dd6) (w 0x14543d98b3d1476 0x3f4269813b0192 0x9743c990a5005a 0x3d2c7b88f008193)) (q (w 0x204c77c8333065e 0x1ad43c087730f66 0x37454d40e38742 0xabc7b88afd1032) (w 0x18043cc82fd0ebe 0x2ebc5c1875b0892 0x16dc43d80e313be 0xe8477382131602)))) (q (q (q (w 0x334c4c2818f0d6a 0xc19580cb0c2e 0xb407e813b1302 0x24844b288d309a6) (w 0x9640dc825b0192 0x2472064c1b921d2 0x25e2071c91f0a76 0x3ce35780c90a82)) (q (w 0x35f20dcca070c3d 0xbd43488325188a 0x1cbc4ef89d50662 0x8cc30f42598e62) (w 0x5bc031827704b7 0xc0dc824304b2 0xb429b89630276 0xddc07e81eb01e6))) (q (q (w 0x1abc0648541123e 0xddc20b88788373 0x96c165425986be 0x150407986ab0dfa) (w 0x97600180c90d5e 0x27c14f84310371 0x31ac52c8d4f094a 0x21e420c8d1b04b6)) (q (w 0x1bf436788a704ba 0x1abc2a080f30d56 0x424a04fc0030192 0x21e441a8abf03d6) (w 0x43408f8f1f08b2 0x96404f80dd0242 0x247c00186ab0dfa 0x150429b89630276))))) (q (q (q (q (w 0xb407e86af0192 0x3242a088d101e6 0x104c357409f8d5e 0x234430f80c98006) (w 0x57c285854b12f2 0xca2079c6af01fa 0x2eec255860f1c9a 0x146c217825f0476)) (q (w 0x2bc437981b994ce 0x5cc4b886ab0c06 0xcac07989630a6e 0xc04f86af005a) (w 0x152a04fc09f141e 0x57c016832b0372 0x27c2ec86af01fa 0x2ecc0018deb0c06))) (q (q (w 0x1abc46788db0a6e 0x18ec21b888081e7 0x63c04f86b50af2 0x116a0b9c02d1bd6) (w 0x1b1c26a88e31336 0x28ec4ef8a0909de 0x1f0c3e0837f06d6 0x224c66b8b17080a)) (q (w 0x1ad42bc81ed01de 0x26044c2887b097a 0xb419580cb02e6 0x37ac0c78af121d2) (w 0x5ce07e8003013e 0x18a433381e12191 0x26d422c8255085e 0x43a40b9838b151e)))) (q (q (q (w 0x3f40af854b15e2 0x63c04f85d90d5e 0x203a0b9c0031bd6 0x3cc0b985370192) (w 0x219c0c740c98d5e 0xb40648deb01e7 0x32c02088c68193 0xb40d280c90656)) (q (w 0x231a0b9c09f01fa 0x3f404f817303f2 0x1b3c37e41738192 0x3f406486ab008e) (w 0x5cc0dcc09f0bb2 0xcac06580c482e7 0x14dc12cc8cd018b 0x1abc46788d711b6))) (q (q (w 0x5cc01680fd013e 0x147212dc0c9118e 0xf3a12ec7830e66 0x97e6cd840104aa) (w 0x47c3098e910a95 0x2bf433b86fc853b 0x2ff214ec29d0597 0x14413a82d5073e)) (q (w 0x1bf436e861b0252 0x184c2a581f90bb2 0x187416580dd023e 0xa7434b869f0d3a) (w 0x1764357815f005a 0x96c00186ab0192 0x152a028c0fd013e 0x47c08d810904be))))))))) (q (q (q (q (q (q (q (q (w 0x1abc00180fd02be 0x203a08dc09f0bb2 0xa1c74286fd0a3e 0x1a7c08d8afd1782) (w 0x1abc0288d9b0d2e 0x5cc064809f0bb2 0x1e4c12d80030d56 0xa746d540518192)) (q (w 0x1abc07e815f0c06 0x1aac064809f0bb2 0x146028825b0006 0xbba0b9c6df0789) (w 0xc357853715e2 0x32449481b9123a 0xf44031825c8373 0x93c160835f04ea))) (q (q (w 0x46c34f8afd0646 0x6e40fc81731b36 0x3f4016832b0d56 0xe54064809f0006) (w 0x96446d405180a2 0x14404f88c711ae 0x46e01680c901fa 0x233c46381f90081)) (q (w 0x1abc065811b0a6e 0x3f402881a5013e 0x106016832b0192 0xcac065843511b5) (w 0x1cdc3c288d7118e 0x352c0b787390f9a 0x32c30b89d517da 0x4ec04f8bd70656)))) (q (q (q (w 0x21a4064802d01fa 0x352a028c7510082 0x1cbc19c816f01be 0xcac065879b00a2) (w 0x3f409d809f17ae 0x235c06488c7005a 0x36fa028c04110d2 0xe5a08dc5a50ade)) (q (w 0x37c03384b107b2 0x1e1c39c833902de 0x46c02890790f9a 0x4ec46388691b06) (w 0x2f5c016832b0196 0x27c07e80c90082 0x110c27a4051919e 0x1f0c39c8a3b02e2))) (q (q (w 0x236c08dcb690f9a 0x27c2bd80c917ae 0x3f4020886901de 0x1abc0288537119a) (w 0x32476f809e80a3 0xd3457841738d56 0x6e600186af0466 0x24744b5871112c9)) (q (w 0x3144aa425990ee 0x1cf212dc7111302 0x1c844058dc50112 0x2ac4257878107ee) (w 0x4b409b80691a96 0x7dc5c6813f175a 0xddc0028bdb18a6 0x2574423857b080e))))) (q (q (q (q (w 0x32c12d8995130a 0x2f5c0af802d0656 0x11c0dc82590a6e 0x1440b980fd0d9e) (w 0x1abc04f80c90082 0x220443f80c4800b 0x14dc016800510ea 0x1b3c02381b904b2)) (q (w 0x104028817301fa 0x1e4c357809f0192 0x1606480510372 0x63a020c66b1cf5) (w 0xd1c11082890cee 0x1462028c667005a 0x2d32044c76713aa 0xd8477f409f9476))) (q (q (w 0xecc4fc8c048193 0x4fe25e81330b6a 0x2a9a0b9c1eb0d61 0x2bd20dcc9630b82) (w 0x27343b389d50786 0x1c1a0fbc2f70f46 0xbdc50a876d0e6e 0x7b400280ed005a)) (q (w 0x4cc0b6422181fa 0x28543b6873701da 0x3f4016800505ee 0xcc40758a0084b3) (w 0x13d426b80210266 0x32c30b85871736 0x1d9c4ea80ed0656 0xbdc50a876d1562)))) (q (q (q (w 0x8607e802d000a 0x25443d68e411235 0x3b412c802112a6 0x88450a876d0e6e) (w 0x3f4016800505ee 0x164c22e8d0e8043 0x315c4108d530b1a 0x13745ba8011215e)) (q (w 0x96628c818e81d7 0x3f401680eb0b96 0x19ac6cb425b800a 0x1bdc0b9891c84bb) (w 0x275412d89690d52 0xb417b8a150ece 0x5ce010800501fa 0x5cc12dca31031d))) (q (q (w 0x1bcc4d4891e82e7 0x2a8c3c0837d0d52 0xb400282f7142a 0x1d9c4ea825901fa) (w 0x1401682f7142a 0x258a0b9c17301fa 0x840b985410a6e 0x55c71140218442)) (q (w 0xcac00480070522 0x14dc07e815f005a 0x1ff466b415789ba 0x12f407a81e102e7) (w 0xb4099800501fa 0x3f4768892901fa 0x256c48d4221800a 0x166400b42218442)))))) (q (q (q (q (q (w 0x5e22c80cd1b66 0x3d8c5db847f05e1 0x5c00c80cd08ba 0x137481e8b870022) (w 0x33669486030a6e 0x9660b780e11a95 0x1417b8d4101f9 0x3bf43bf89d5005a)) (q (w 0x97e1ba800501fa 0x3fec18842218442 0xa46140824f05c2 0x3f400289cb031d) (w 0x4cc0b9429d805a 0x261479884bd03a6 0x3d44698291182e 0x14187895510f6))) (q (q (w 0x4407e895b005a 0x1c1a148c29d0de6 0x1bcc798429d83a6 0x4cc0f08bda8583) (w 0x1407a8579080e 0x1f9414880fd005a 0x183a148c29112b6 0x180c002830f09ee)) (q (w 0x88c515880c8597 0x1ad43288b930d8e 0xb417b818f0596 0x3f407a8dab0c06) (w 0xf9a165c579000a 0x439c4a18737053a 0x3f2418b844b0eda 0x1a0c1a9822306be)))) (q (q (q (w 0x63c16586b51726 0xbdc07a85791bd6 0x3f44ad8005005a 0xa461488dab0c06) (w 0xa4435589cb15c5 0xf2c00280fd005a 0x886010822112b6 0xc5a148c7ad0479)) (q (w 0x3f2425582230112 0xbdc6f58353031e 0x1407a84eb005a 0x2344148860301fa) (w 0x256c4a940898f5a 0x63a044c0890523 0x3ac2d185cb154e 0x2263d6808881d7))) (q (q (w 0xdc417b81df1cc1 0x584801429d8742 0x33740b0cb79101a 0x25544ae86530f2e) (w 0x1e4c1b883a1053a 0x1407e802d0d6a 0x3ac29d825b0112 0x3f401680050a76)) (q (w 0x26bc00b40eb847a 0x14dc26e8157019a 0x5e301802d0656 0x40bc00b82cf12a5) (w 0x229c07580fd005a 0x22448f837110f2 0x20341494017800a 0x2a8c38d84930f02))))) (q (q (q (q (w 0x32c4e685830ae2 0xe8435a83710656 0x5c0c783fd0522 0xbdc4ba891f06e2) (w 0x22400280fd005a 0x30e407586030c0e 0xb200bc0210442 0x254407e800513b6)) (q (w 0x22600b8a0f123a 0xe8466d81610f2d 0x194c518818f0d6a 0x141b880fd005a) (w 0x2474044854112d6 0x3fba066c017141e 0x199c3cb86d301c2 0xfc75186b50742))) (q (q (w 0x114451887d1031e 0x25ac06689650c06 0x2242ca85411b66 0x32c507891d06e2) (w 0x3f401682f70656 0x1400b802110ee 0x8412f89628043 0x37ac0c74089802e)) (q (w 0xb400289cb019b 0x247407e802112c6 0x376200bc0170112 0x5ba010c6c91466) (w 0xb0407940899a96 0xdf4492887f040e 0xb4002835f06e2 0x3a5471340eb802e)))) (q (q (q (w 0x3843bc87390662 0x3ac66c8021101a 0x191c13e897511ae 0xbdc19580cb0c2e) (w 0x5c002802d0276 0xe84690415781fa 0x3df4251835082c3 0xa141868281140e)) (q (w 0x1418780071152 0x5c2858e73001e 0x886016832b0c06 0x11c54085ad1469) (w 0x8f600b80fd005a 0x5ac5b4857d02c5 0x1ddc39b8a4f02de 0x36ac11082430662))) (q (q (w 0x8f446988d7119a 0x32c25e8dc1115a 0x4ec00282f70656 0x3f400b863b005a) (w 0x8f607a89ea8443 0x23443018acb119a 0x4ec00282f711a6 0x96e01680fd002e)) (q (w 0x8f609d82f70479 0x3764028837b0e51 0x1cc43978aa31412 0x9c43a786bb02d6) (w 0x189401f8c5f1b46 0xcc412182b71cea 0xcac06586171d3a 0x4ec285800505ee))))))) (q (q (q (q (q (q (w 0x180c01680fd002e 0x246c2a08cf884bf 0xdc47be8deb123e 0x2e243ac8b31055e) (w 0x9c420e80511e1a 0x8f417b8a070c4a 0x1dcc4ef8aa30c06 0x18c3bc881b167a)) (q (w 0x19c0b580e1173a 0x7419580cb02de 0x96c12f87770e6e 0x14008863b0442) (w 0x3f400b802d0276 0x140c2ca886e80a3 0x63a138c5411922 0xb448f8deb0372))) (q (q (w 0xdc400b850b01fa 0x138422c41b9800a 0x246a138d03d04e2 0xdc40dc8271141e) (w 0x12ac27d41b9800a 0x279c19b828b0446 0x38402882550372 0x5bc0b5806701ba)) (q (w 0x1ddc5518737142a 0x32c11e825f0ee6 0xb409d82f70656 0x96c07e80170022) (w 0x180c002863b0442 0x3ac078802080a3 0x1904323897502ae 0x55e07e8005005a)))) (q (q (q (w 0x28c44908161031d 0x3d44aa85411922 0x4ec00282f720c2 0x58601680fd002e) (w 0x248443d8f3501e5 0x25c40b0837106fa 0x88412d815700a2 0x18ec0028011005a)) (q (w 0x402c50a4051802e 0x16546a240f381da 0x2564322887f0a82 0x7dc40080dd01da) (w 0x3f40758cd90042 0x14016801705ee 0x25d2075c6470c82 0x235c30180eb03c2))) (q (q (w 0x3ae00880fd1302 0x55e07e81e100a1 0x24820b0c457002d 0x27341af83710582) (w 0x255407a8a9b0eda 0x5840c786f10322 0xb409d88d312e2 0x5c0e980050022)) (q (w 0x6e60ab805101fa 0x90c77f803f1ce9 0xcc41bd8369075e 0x3d47d281f71fba) (w 0x63c37881911236 0x4ec28582f70c2e 0x1401680fd002e 0x5c016891f10ce))))) (q (q (q (q (w 0x58406641f78c06 0x7dc1b8901a819b 0x3ac0ab81b9019a 0x5c0288005005a) (w 0x82028c63b01fa 0x171c009402186fa 0x26e04d85f7042e 0x63a010c0ed0041)) (q (w 0x11c46d40cd82c2 0x5c07e80cd0d9e 0x3cd4494404780a2 0x236c3b689cd06e2) (w 0x257472d80f51536 0x11c4bc86f10322 0x5c09d850b05ee 0x14028802d01fa))) (q (q (w 0x336a002c0cd0022 0x149a00bc5651416 0x16546d9402d8806 0x36b455689ec808f) (w 0x3361b88051874e 0xecc3bc881b13d9 0x2fcc33f40eb8a32 0x3f635a857909a6)) (q (w 0x55e269857909d9 0xa0b0c00511a9 0x1264001418f8716 0x6e622e85008323) (w 0x7de00285c7104d 0x1592110c3951261 0x34ba11ec5b5166a 0x19643cd425b8d1e)))) (q (q (q (w 0x3dc72c8b9d13ce 0x1b3434786b701ca 0xdf414b879f1bb2 0x277c3fd871b05ee) (w 0x122461540e58fe6 0x274c1be80e50f3e 0x12fc64140f78fe2 0xe2c09e800284bf)) (q (w 0x5846c9413d86be 0x9c61848a9482c3 0x9f603480f102d9 0xa10cc5b50431) (w 0x47c00142919a0a 0x9162b68244823f 0x1572149cd4b1681 0xacc865429d8b56))) (q (q (w 0x3bf41eb869305f2 0x1e1418a8eb90ada 0x1cdc5518c1913a6 0x7e41b887310e5e) (w 0x44608880028583 0x29ba165c3711605 0xa167c4550b9e 0x35d452642ef860a)) (q (w 0x4d40b18ca285fb 0xb040b84163938e 0x15f40b142c183f2 0x15b45b6416385fa) (w 0x45c47643058d6e 0xa3479e430d8a86 0xdb482c83d71aa2 0x22bc37a8d808623)))))) (q (q (q (q (q (w 0x1ebc4068b94863b 0xc8c3a081aa8647 0xe3c00143398b0e 0x8ae1158002868f) (w 0xa190c3210005 0x26c40014325864a 0xd461c18002869b 0xa1a9c3890005)) (q (w 0xca400141198232 0xdae4da80028653 0xa093c30f024d 0x41400141098212) (w 0x4360868002820b 0xa08ac1150005 0x8c400141218242 0xc0618080028463))) (q (q (w 0xa181c3030005 0x8ec00142338466 0xdd618783908477 0xa1bfc3870005) (w 0xc3c06b4383944a 0xe1e647800281af 0xa1c4cc610005 0x30d4001435986b2)) (q (w 0xe3e64580028717 0xa1c8cc3d0005 0x1c64001439798fa 0xf1663380028787) (w 0xa1e7cc6b0005 0x222400143d99952 0xff654f800287ef 0xa200c4cf0005)))) (q (q (q (w 0x383c001440b9b72 0x105e6f980028827 0xa20ccdcf0005 0x36ec00144239a7a) (w 0x10d66fe80028863 0xa221c30f1cad 0x14940014451909a 0x116e6e6800288af)) (q (w 0xa20dc41b0005 0x3054001423f847e 0x120e45a800288fb 0xa244c8bf0005) (w 0xf2400144939cca 0x126678980028793 0x3d1a252cf190005 0x3e3400144ab861e))) (q (q (w 0x12c64e78002895f 0x3d3a058c0b10005 0x3d7400144cf861e 0x13a67ac800289af) (w 0xa276cf2d0005 0x3ebc0014495892a 0x13e668d800289ef 0xa27dcfcf0005)) (q (w 0x3004001451597fe 0x14765c080028a37 0xa292c30f20e5 0x2a4400140b38166) (w 0x14be1878d2a8a4f 0xa1e3c3c70005 0x1e8400140d581aa 0x15763bd80028a97))))) (q (q (q (q (w 0x48a2bdc6130005 0x429c0014123861e 0x33e0678002861f 0xa2c7c7d90005) (w 0x347400145979cee 0x16de52c80028b37 0xa2decb570005 0x291400145ed9196)) (q (w 0x17c67ec80028bdf 0xa11bc2370005 0x1b0c00143b5876a 0xaa615480028bff) (w 0xa300c85d0005 0x144ab4003885a 0x14f4167442d92be 0x25b47cd89a48c0b))) (q (q (w 0x184e31e89648c17 0x24ba30ec63f12d5 0x180c7c9461f9912 0x16442cc80128c43) (w 0xeec37a90c48b23 0x394353462f8b9a 0x3dc2ee40e58b02 0x191c52780e50b56)) (q (w 0x1604353879f0ff2 0x3961be832b0196 0x67a07bc0ed0441 0x13740dc42218ab6) (w 0x161c4af81b98a6a 0x113c22586cb0ad2 0x156c737897a8ab7 0x261c40c8a4f0d6a)))) (q (q (q (w 0x26dc40989df19b6 0x19161e786108ab7 0x1ffa327c5431231 0x35a456a465988e6) (w 0x45c525465d8b02 0x37e06f903e8cd7 0x2d2171c68f05c5 0x352a05acaa313be)) (q (w 0x2f840948167018e 0xb6c78e904512da 0x2c8c398807f0796 0x3b405a878107a2) (w 0x252c3b3864703d6 0x16044bd86b5134a 0x285438d880d0d9a 0x1a447fa895f06de))) (q (q (w 0x18d44d0407f9342 0x1a9c03f40c79322 0xdbc07680b50fe6 0x2694120886080ff) (w 0x1a0643389508cfb 0x1a0e002907f1255 0x220a342c5cb1c59 0x1e46c4468b96ca)) (q (w 0x39540c48d8f0292 0x110421d8a2c8d1b 0x10ee2bc84d3147a 0x7943f68de91049) (w 0x1a3409481491ace 0x142c0ff81831b1e 0xe1c11b44418b5e 0x35740ed81290bbe)))))))) (q (q (q (q (q (q (w 0x15e42d784d316b6 0x217c2208880846f 0x15e421d80dd046e 0x152426990bf0b5e) (w 0x18fc275850b069e 0x420c31f834f12f2 0x1f046d08156846f 0x26ac3d989d31476)) (q (w 0x1a1a0abc57909a6 0x18ec4c386210472 0x55c4c882531342 0x16bc46e88bd0a16) (w 0x264431088dc82af 0x142c44789a10c6a 0x8e60ab897b117a 0x134c07c8c2d1349))) (q (q (w 0x27f45cd438786fa 0xfa414f894f0252 0xe1c1dd88a107da 0x83445e89ab1322) (w 0x202c5fb87a513a6 0x161c2698c9b1562 0x220c1be815712f6 0x24f479343878472)) (q (w 0x168c2e089a50776 0x2ac44058bf7070e 0x220c2c38c9b06fa 0x83445e84d30472) (w 0x31a0abc15712f6 0x55e8088157019e 0x188450686750c91 0x18d44c889391c12)))) (q (q (q (w 0x403c4c389a111ba 0x8de11b89130a16 0xc046db838b0a35 0x29da11cc8bd095e) (w 0x1ffc03e84c7012a 0x61c71180ad0866 0x22f4106853d15e6 0x3c5c142828109ca)) (q (w 0x2560a8894d0612 0x220c1c3c1db1af1 0xe540c180dd1c4a 0x2544bd85b5067e) (w 0x25341848a95134a 0x3e41c3438b82a2 0x19644ff43878b6a 0x27fa219c281015a))) (q (q (w 0x10ac299849b0952 0x65c04881bb0866 0x13940a8817d00fa 0x38940bf417d929a) (w 0x220c1c6817d032f 0xe5454a89a5070e 0xe2c04a897b067e 0x3c5c14090d504c2)) (q (w 0x5f60a8894d0612 0x282471289c11ffd 0x394c03e87c102fe 0xa140be8cb105d6) (w 0x16d419f83951e2e 0x2a544d2809512f6 0x1f60a8894d0612 0x1e441d8d331ca5))))) (q (q (q (q (w 0xe1c4418e2502fe 0x16d419f839500fa 0x2a544d2809512f6 0x1f60a8894d0612) (w 0x74c0ff8d7b1105 0x2544bd85b500fa 0x2a5419f89a5072a 0x1f60a8894d0612)) (q (w 0xa1441d8cb1199d 0x3af41838ab2812b 0x3c46e8db704a2 0x5dc0dd407d80fa) (w 0x5f6142838d02ef 0x23c2130cebb11b9 0x98444181db1ce2 0x544624853d12f6))) (q (q (w 0x74c478407d80fa 0x20ec25f81ff1106 0x1f4106897b0412 0x1f611b891312da) (w 0x172c4578473145d 0xce019809c846f 0x27617b836f1a41 0x144b3863512d5)) (q (w 0x1431a896684c3 0x986130896c870f 0x115422784c90585 0x1c087808d13e2) (w 0x982161c1fd0012 0xc0c1ff438b8c3a 0x10ee20988ce8867 0xe7c1968e6914e5)))) (q (q (q (w 0x1c4190890505ea 0x1fec3bc823309ae 0x7642f882610d4e 0x233c21d811110ee) (w 0x864353432d86be 0x5fc08888768433 0x98221dc1d303b2 0x40dc21d832d14e2)) (q (w 0x40dc1198a1f0836 0xe0c0ae432d8836 0x40dc1968c810be2 0xcb646782330836) (w 0x8cc20d8a7f10d5 0x247445188cf1162 0x160460c432d865a 0x28fc5a2438386fa))) (q (q (w 0x10ee2da865c8837 0x17a0b3c1c302cd 0x1864416405f80ba 0x16b409d8b591d4a) (w 0xc92220ca0913a6 0x16bc4b6410d821a 0x126e726832888e7 0x12a67e586f50bf5)) (q (w 0x1954363868f1d61 0x16bc23189e10afa 0x16ec2e18e8a8993 0x169c7878ab48a37) (w 0x1f4c3ea8cff0e16 0x169e362865f21a2 0x29e21d6c5b50759 0x166469845bb8252)))))) (q (q (q (w 0xe6c4068b888bbf 0x2721cdc6b50e36 0x169a04ec39f028a 0x106c23283490532) (w 0x1ad44db90a90af2 0x3d401689968533 0xcda016c9df06e2 0x307427a428d851a)) (q (w 0x17cc5f28cc88693 0x2802232c6990a56 0xa9a024cb290092 0xa9e2ce803508f2) (w 0x371a295c3a10f71 0x2e5a230c4f508c2 0xdc479d8bad0c12 0xca22d3c9df0af2))) (q (q (w 0xd7c19445f1831e 0x1a3c5728e128bf7 0x56c55884f30d26 0x1826170816089e7) (w 0x25b230ccf8b12d9 0x143f046219aca 0x17143ff46598ffe 0x58427d89008cbb)) (q (w 0x1a3624e8fa28cbf 0x270a349c2310651 0x12477f46978276 0x584718883a8d47) (w 0x76404e46a985ba 0x28247e18b288d77 0xcf2361c3b113aa 0x362c301092a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7969961819875820380212),(2,2040039),(6,65894427121817113412665477),(8,163),(9,14631420108),(11,4685981958111746572348),(12,702641815212294172),(14,1261025489527685125),(16,4501491972985013379097),(17,1315106069726666765),(22,126041880920545544821448729),(25,918828893057712269),(26,14228693133),(28,851250155071701024),(29,572016530666463257),(30,8449491581455825961093),(32,314470926228558829303919755310),(35,1013428677709635731),(36,1396149973036736519),(37,314468810091766587698415312928),(40,4685981958109330374681),(44,13825794191),(47,896320791733747847),(48,69823804943402543954854023),(50,239478005787934450217542915456459301486157282133819396),(53,954842291477094409),(62,74960521948436180108754997),(63,74957939201573638822404121),(64,69825498357789),(65,47189744013587044282383003896950980625),(66,1040457420286337199),(67,9445881510652360188111),(68,119996218070688392208891922),(69,45199187740554295383354310704821764100),(74,5030515478852723785504544193970192),(75,1121512867729973332),(76,7181353014),(77,633902377437140877203553362065),(78,3210026233041367859229),(79,126034427818946618084982790),(83,47522051017484428944849675546773340177),(84,71938096854073946101915783),(88,5608481308422950846488),(89,824251650810110004),(90,15385070981971676930068),(92,9408852893623184015517),(93,1031444175261311109),(98,34156065550752798072037401),(99,16644882552),(100,2150187977402386592745276683116550),(101,1491011),(102,4685981958109330317337),(103,127008962437172),(105,77682892826202086195781779),(106,8707894651364148551732),(107,100067571884085),(108,15435964483),(111,3468379716619109343251),(113,9187455935386055524416),(114,4464548962834013659165),(117,4685981958108659228697),(121,1955580067739177500680),(123,57729417890313586323202073),(126,38387564200849228427862041),(127,29319550471423356597141528),(128,1031439227391869092),(130,84122639949876),(132,86321663205428),(134,959364588171845684),(136,86321931657268),(138,84122639835188),(140,117108257234996),(141,34155733486841470948417556),(143,117108525670452),(144,117107988668468),(145,702645114753835061),(146,69823436044574058253271172),(147,7822104116319625445429),(158,58337644372797387545436185),(159,572019281593032729),(161,614054531171238658752819683381),(163,1540282755446136839),(169,118209782145156),(171,74960522083562313220808789),(173,1927591222076416020),(176,168),(177,144295842370696158860477598571267283484697),(178,38387453493361538668937248),(179,84627131806907362793652232),(185,29319587432452852163985428),(187,56826376431345253139759244),(190,58337054090517623159799948),(199,106115556941876),(200,77380661164097658315481140),(203,614066622311299973877240742008),(205,136904298733721),(206,999917878962176135),(208,1148554808607121561),(214,9187469458837173674137),(215,572004985794371609),(219,66497856833787026402918545),(220,69219305198682468769243342),(227,703178657696796512912180224020),(228,4685909895566684586013),(231,28412044404934395033763862),(235,42373807876991340754215504991204032646),(244,1261023840260243473),(247,1441214007527841809),(251,1153061709051338971),(253,69823657410009289765101700),(264,15089819494550180372486),(265,4685864854623413837849),(266,544971292596912164),(267,9445746396616225054880),(268,4686017988557764313153),(270,1153061707440677054),(271,117108928356404),(272,121508518396059),(274,51177428023221085793878941840464576518),(275,8194407950801318875095517702299680),(276,1315106069726666756),(277,95119098552372),(280,92919806599220),(281,125905424130100),(283,77077323008161509956657305),(284,74961333785354048677806132),(285,125905155432500),(286,4685981958111478120528),(287,8265100717856723771444),(288,38386863053417298377515028),(290,436899197473046560),(291,3800277004653611393031),(292,517247809061950484974035898784748176523308),(299,7895909094915056517173),(300,983009018435173888415909462037),(301,38387453493361539474415648),(302,21103786620225480697436294949592555564),(303,193520556802065),(304,14362280022),(305,1035932929870848134),(306,554659403773521579766935830664),(309,85771571437601),(312,1148524020133707923),(316,762601289780547599211818008582),(317,508960090045816887),(318,1261037034399776773),(319,1148541614736023735),(321,544994934714441748),(324,102266259734690),(326,11363464595622852960301),(328,1013428127953821748),(329,983009018435173888415909429253),(330,36573769570976976991363092),(331,1878051625705553965),(332,4259959620605676826669092030561878352836862018),(333,1207024624592855044),(334,1585320400987480096),(339,67708000314171248921018516),(340,959370085729984564),(341,8744747577974843482260),(346,113945944431076972180258869),(350,2576140873485459673672115334627372),(352,144296839352532795393407993016485148786696),(353,67707963172960929854849157),(355,38386973855492675073212436),(356,1540284404982276118),(357,414377899324776468),(359,1148544363515281623),(360,7822104095975371448373),(364,1441187617906565137),(369,436900846472011805),(370,77378373722796522057474193),(375,12013690932),(376,1121517267924459716),(377,1144019871287615632),(382,29319919527919614054334496),(383,105565935550637),(384,12282388532),(385,12550823988),(386,436900847008841760),(389,7748474768760792842387),(390,1013427027905290373),(391,1031441424602669108),(392,940931155286197499954991570976),(398,77077323008161510090875033),(399,77380661308244735987212448),(400,103366039732276),(401,1945605622263676948),(402,97867541938228),(403,959372834509135924),(404,103365100077108),(406,1031441972680376372),(411,1387141674270367780),(412,3136216726102398369804),(413,572023678968537113),(419,103915459944500),(420,841868446055898496036820918292),(422,104465886789684),(423,123703179010133),(424,106115557187636),(425,106115557072948),(427,1040455773166428295),(428,968391031027605556),(429,1261061223655587857),(433,1585320400517308441),(434,9445881510652964102334),(437,846769649215381556),(441,14905446626656480772125),(442,864795044787617845),(447,851275997957562420),(448,314468808837270880602240155676),(449,1878054374484451348),(451,136903559880790),(452,7969952822025031721012),(453,1753174),(455,9408663730892552978484),(456,7969795168547397214260),(459,1031422181135917108),(461,51344007483019737602690326516000587829),(462,65289927318511755197464628),(466,5172586446448372684998147017162884),(469,77077359874610465344946338),(470,210015244525627),(474,1026926830194466868),(475,1148524020670759074),(476,4685981958109330333749),(479,56826646987983072070371289755791048708),(481,77378373754321719448969268),(482,124807187562548),(483,864791743836618804),(484,631417429234187241342173872180),(486,4685909891720541683777),(487,124805576818740),(492,963868736682508340),(494,436900847009005628),(495,475416126771611206299850842134),(504,548888),(505,32039855016569794759639046),(506,32039855025580842439712786),(507,1031417233333706804),(508,218259904036963),(509,887298196832829572),(510,103366375145524),(511,631419243840446821342454792354),(512,1026939476591665204),(517,1031424931592904756),(518,11953940565911115702276),(521,1031427680103465012),(523,887312490618208308),(524,77378373745313420347080756),(525,69827109421148),(529,968358592548855860),(530,12618036870511105556559),(531,3800421137435417001991),(532,12027736550504854511622),(534,116556286443604),(536,1031422181739896884),(537,5172586445540940328912192267370548),(538,66498779337642040034902068),(539,4686022487209253724189),(540,123709890871453),(541,4685909887870103191581),(542,12988048212902223208473),(543,8449626716385970725028),(544,124826276785102180816461828),(545,105565801275445),(546,139649050722388),(548,15053020595190753755202),(550,923326993851793540),(552,8117436673482284015668),(553,932334193106534532),(555,1031424931324395572),(556,9798992004),(557,990910129816936500),(558,1031444175731146949),(560,56497869158019043824793587025449263124),(561,1585320401457225760),(562,5192918373956085552022920720220375),(564,13429734148748914237484),(566,824242854582845526),(567,1116976278525190177),(569,1117010363385913439),(574,7969961801733610037300),(576,66800715545543184231907476),(577,972894628842987572),(580,58035191538966944197115956),(582,77077323026178108227592345),(583,14942159967518256676868),(584,1860056472676393039),(585,1031424930250530868),(586,631407152995700067127346233396),(587,986407079945412756),(588,68916889154713392757547060),(589,1067465272879906868),(592,9408965495159814340742),(594,100616455241780),(596,5172628535200708790346518279487608),(597,8264825944947502260245),(599,7121294493398116614196),(600,869292595154722868),(604,517287690242252262107507686630188776914976),(612,4169401057656137056281),(614,15034097808),(615,684608721716158485),(619,1031427681043161140),(621,129667624807785148856156185),(627,9224371956933029240979),(628,77077322904553426873745460),(630,77380661164101506740518964),(632,103366039601204),(633,227806659411226742440585306132),(635,6420205617060791918644),(636,846772398799880244),(637,1031440875518238772),(638,314470925711982435748956061728),(646,12618144956902162448454),(647,15089733919008555704326),(650,125908376657972),(652,1396185707164639257),(653,2576128491969815615465634470051868),(654,544758907139085351665345282100),(655,77078245444445487419154622),(658,5756068781163868618805),(659,117110606028852),(661,96718751479049958212427805),(663,1711473419705212981),(664,76775054659769705311027350),(677,69219342060614627840016436),(684,29319845686869884097708052),(685,41210429094990981098665380842048028701),(686,8523427202928055713844),(687,105565801275548),(688,122608030015634),(689,9445881521098660233422),(690,1720444884228038750),(693,1860043277463117906),(699,4686017983609290891319),(701,86321663098932),(711,7969754636150750879796),(712,121510330744989),(715,8449478073406931091508),(717,137999716352052),(718,123160135106716),(720,1585320401456799761),(723,15385039474368149200949),(731,116009483796532),(733,5571209477225103900701),(734,846766900167876660),(745,123160269340877),(746,3579060193707361017881),(747,9371950409823395930318),(751,64382863906313925882445969),(752,7139670653093635900657790280368160),(753,7969754636150751002757),(756,15680241429891399680048),(758,824251650474549300),(759,7969952790684990742580),(760,869284898573287476),(765,90169886089268),(767,8449586183988720205876),(768,103364361871412),(770,9408875429215923265689),(772,12953460911),(773,9372062999811999072341),(777,125358687854678),(780,1144050659156230199),(781,619042261483807790925434208406),(782,14362288214),(783,633883637795498102418650144918),(784,103372308125947652242915350),(791,77077323008157111104757920),(796,125354795540508),(802,1031432077814431796),(804,117661570228361),(805,4686022496006085287961),(806,12987079838376689066064),(807,8301994188960907337876),(812,981897982155620454),(813,1711434935388569645),(814,74961702855361106359713912),(815,954866483216416820),(817,15906668748),(818,15906472108),(821,8449599696438547390597),(823,14093884496543895789647),(824,314470321470415540720478142508),(825,7121267469051774681250),(829,131407076188334),(830,5152346103530618623606653851181076),(831,4685981954812272091156),(832,963886877013344311),(833,15503720512),(834,77380661308242536896782496),(835,1148524020133838998),(837,9150598488138068492316),(838,127008761323727),(841,846769648611401780),(842,792726454291079303),(843,28412966809694823700963348),(849,51509735024641985656579104496087826471),(852,5030594720010932315737876614094897),(856,38387305775272318627741725),(861,391848905400557597),(862,1720444882952626235),(865,15237582629110666403887),(866,631404734627538493006247264308),(896,1751936540138848260),(897,299613529620333006754272223257),(898,1769950938648330244),(901,1751958533056086060),(902,1823994134176776196),(903,29319919505397767626555414),(905,314473646385412920766806753312),(906,27808503967441504933453846),(907,549486988999696413),(909,3547445),(913,3318029),(914,3350797),(915,3481873),(917,1540282755446136851),(918,436893148682518557),(921,3449113),(923,3514649),(924,3547417),(927,4169401060404111065105),(928,3547421),(929,4685981957011295182908),(930,567044548113810799563835556045),(931,3547423),(933,3252517),(934,3186983),(938,14352044320389790793794),(939,9150598488138068787264),(940,1783483730447679532),(941,14942340130748496445506),(942,1531271707766267924),(948,1531271707766267929),(949,77380661164111952100982929),(951,1031448573240516772),(954,194069976997948),(956,3547447),(958,554663032026972182467176505477),(963,3547457),(964,3252551),(966,1941645),(967,207266465456183),(970,3481929),(971,314470924531246688846741938196),(972,1878068121400131634),(973,14610298737421724516418),(979,176477790765107),(981,1387138925356883993),(982,136904298913985),(984,14093884496544566927454),(986,999917878962200726),(987,69827109330999),(994,11806425167262682374161),(995,1035927981531652233),(996,1531270608053313556),(997,864771401797632064),(1009,279807698323392388059114111008),(1011,684627416702812184),(1012,1008886589873487968),(1013,1261038133911388167),(1015,1040435979809554582),(1018,207266130002012),(1019,7084373967159050666048),(1023,1117012568181407864),(1025,26296424243129542303227924),(1031,15302574166),(1032,9150409303414520447096),(1040,9187478468785342161058),(1056,4538408008819061309486),(1057,1335320),(1063,572004987136565301),(1075,8523538487),(1081,69824827285557),(1091,972894631259168916),(1094,5387097861545668386849),(1096,9408663734191759048854),(1098,869298643609600052),(1099,126458065199188),(1100,508957339790188576),(1101,139650191073343),(1102,38387896201692564689485856),(1104,9445881510650816422063),(1106,113945723088179529947455513),(1109,1396163717603188789),(1111,9408852905719489896601),(1112,1031430430090666036),(1113,11437801042410593591349),(1115,1153061707239350462),(1116,1008885487811174433),(1121,116558702321757),(1132,1031448573777313925),(1136,2576106206327918440218564071989270),(1138,9408956492909435781240),(1139,125356540370998),(1143,8523368657784918974599),(1144,3579051200252001648669),(1145,1153061707776221399),(1147,1531277205324840980),(1148,117108525670534),(1149,572016532612694076),(1152,125358553636948),(1159,1873559573903409184),(1163,7969817696441138839687),(1171,34155954870293305093259286),(1180,1071983720276615337),(1181,572023679639543833),(1182,633902378396380563593334374560),(1184,77380661164105355031191705),(1185,139654017433777),(1188,12987016787981905698841),(1190,1116972980930379896),(1197,16711868629),(1211,227057674674231),(1217,12987079847173117673559),(1222,1585329197751713877),(1227,15384967400829514850329),(1231,19647258394216945212899348),(1236,1441187618913443869),(1237,1540287703718486098),(1241,7969961814378463568007),(1243,210015244501054),(1244,210015244501047),(1245,4685981954812741689361),(1246,6383316631413488566420),(1247,14021056779272367808580),(1250,28412966809682178847457288),(1253,572010482681421849),(1257,3383639),(1258,3383607),(1259,1265545583842967574),(1260,18740379584583234373206036),(1261,382841706145816601),(1262,77077323035185856701276317),(1263,3416445),(1266,4501491996077509541920),(1268,130857387319462),(1270,1720444884228038718),(1271,1153061708313116883),(1272,66498963579883003948712076),(1274,1265563178176757782),(1275,28412966863725374375903249),(1276,13023973324872827199510),(1277,56826403581734853130793640006887981060),(1280,1396149973036736534),(1281,1396163717401862197),(1282,1531274456680013844),(1283,127008962560166),(1284,3383679),(1287,16711950529),(1288,1540278907021344823),(1289,69824827531319),(1290,1387137825643929625),(1291,31133049881308641494245398),(1292,69521425955105635693084806),(1293,11437553349376742924335),(1294,3800484194429753286741),(1299,3137889),(1300,999917878961578119),(1303,77077323035185857238147225),(1307,11806425149670160703520),(1308,15369609379),(1309,3416405),(1310,29319919527918515348176916),(1312,2891897),(1313,2892119),(1316,29319661241973535297241117),(1318,29319919527919614859722784),(1319,3514721),(1320,16711852185),(1322,210015244632158),(1325,990910679707459732),(1326,5704687645),(1328,3407993),(1329,2531449),(1330,544986138151632964),(1332,4685909891720541372436),(1333,1387199404939075637),(1336,544971293066657824),(1337,544971293200875552),(1338,38386973832963681350451225),(1340,2398346975799809384470),(1342,689132662241525788),(1343,869296994543542434),(1345,1387138925356941332),(1346,9150274193224595308596),(1347,1531277205459083284),(1348,3514653),(1349,262470492037476332793191841836),(1350,869299743725289634),(1353,77379554490087315307241629),(1355,188022595969049),(1356,104465886789779),(1360,105015844151461),(1361,3416373),(1362,18135842874288826065534996),(1363,572008833413980185),(1365,1148522920622260386),(1367,29319845709414273399390228),(1368,3514709),(1371,116010759012502),(1372,1396198906136027189),(1373,1819512527466643500),(1374,16711868569),(1377,15237582613719651172374),(1379,16711950489),(1381,16711950549),(1382,67707446749699107198189704),(1383,169882734526524),(1384,4501419918139754577940),(1385,1144051209650290712),(1386,1711437683899146269),(1387,3800443658184345960468),(1388,106389641527148872808505361),(1389,1148538315999994006),(1391,11437553318590417354790),(1392,869298093920936096),(1393,9482747966750613733440),(1396,28412966863738020437475350),(1397,208913383972924),(1398,7969714102104837128325),(1399,77379554359468629844836509),(1402,124830114288837714772418585),(1403,1121519466880598168),(1404,13023838211936069525533),(1405,1071983720075542734),(1407,3449175),(1409,414377898989232148),(1412,414377899324776473),(1413,194071990337596),(1415,1387138925356883988),(1419,4501442453731889610784),(1420,85769423954013),(1421,5172569111358703126993554247958676),(1422,8264902537481343279200),(1425,1441187618107924505),(1426,11806488200064608370720),(1428,1396149973036736550),(1429,125355601207437),(1430,38387896215219308503482400),(1431,7969952812676565639318),(1435,572010485164671031),(1436,1396151622304178214),(1437,1855545175393943637),(1438,3514711),(1439,29319919527919613382991894),(1441,14905446628856175190060),(1443,11437553318590417379366),(1444,436896998315261972),(1445,208915732856892),(1447,824242854582861956),(1448,3984933619668022165536),(1449,229256362557532),(1452,15237433991081509568537),(1454,117661570228358),(1456,9371959417022582866041),(1457,4685887361626099081248),(1459,19647332235247982129446932),(1460,1585329197751697440),(1461,1540287703248683030),(1462,4501442454832206544928),(1463,104465886683271),(1464,29319919527919614054105113),(1465,140754200223957),(1466,8523409190731657134287),(1467,1148555905367113890),(1468,4501491978483175751712),(1469,4501491978482571673632),(1470,1148541614467260563),(1471,34155954870293305429254226),(1474,1441249191900184608),(1476,1711434936193818669),(1477,1585329197751713809),(1479,1531279404817883218),(1480,8486515701484524347494),(1483,1878051626175340580),(1484,860288146155643045),(1486,1787965337157812228),(1488,869296994543485073),(1489,38386973855493776128655380),(1490,208913585365052),(1491,1143975883842428983),(1492,1013430327178879111),(1493,9150553435095270719608),(1494,1878054376632254524),(1495,1878068120527716429),(1496,1153027619224346784),(1499,8707894651365021622478),(1501,1031448573710205077),(1502,1148538315932745878),(1505,1040433780048076967),(1506,11363577184513824161817),(1507,29319919527918515347783700),(1509,762659319474357768217977626628),(1511,8117414155484079988869),(1514,29319845686869884097691656),(1515,864776896871931929),(1518,9371981873439679619127),(1520,1148541614467752086),(1521,114856697610960599413588090),(1524,9408965501208202059959),(1525,1873550777474801729),(1527,14647097636781151133702),(1532,1445730799080120340),(1533,16040190086),(1538,1585336894332993561),(1541,1396146124611698710),(1542,972894631594008597),(1543,1585329197751713884),(1544,139652338819167),(1545,1715933586945458268),(1547,869298643609600157),(1548,1878051626175340564),(1549,1711434936194211932),(1551,572004986935361601),(1552,3579082729299630407745),(1555,4685855845774891655188),(1556,1121501870599864384),(1558,4685855845774556110868),(1559,4685864854623078293529),(1560,77379554359460933263442077),(1564,16711950551),(1565,972869339471618183),(1567,210015244443703),(1568,77378373722804218773110941),(1569,8301994206003069091976),(1570,1711434936194211900),(1571,7748727289405614060789395989651518),(1572,972865490711134341),(1573,136354877866097),(1574,8449622214436684669076),(1575,963853893275656326),(1576,262463238002884740209696759812),(1578,1148524020133937318),(1579,1013431976379195542),(1581,1035945576267300947),(1582,117655261208647),(1583,127008760733831),(1585,1031448570488758405),(1586,77380661366797577248817318),(1588,9445746381771072995481),(1592,572007736049893431),(1593,1720444883154165807),(1596,1711434934314868765),(1597,1012719580079057849254460727304),(1601,1585320401323032593),(1602,117659959222405),(1603,4685864843627962171424),(1606,572004986935320598),(1609,954848893111279751),(1610,869295345343258793),(1612,869298093987987519),(1614,9664471121),(1617,232759023736076107084845989908),(1618,1787965337627713540),(1619,93701196901639459355156502),(1621,125909249695940),(1622,123314603042287727034376258),(1626,69952773377026010453851045877095014422),(1628,8032705751221024315005588545470493),(1629,12987079838376621940768),(1630,12544200348019940556805),(1631,314466089898014508338383159316),(1634,27808430076882417256439828),(1637,77379554463065167384551569),(1638,4169428084752130777110),(1640,153933775577095),(1641,17114800353),(1643,1585320400853270560),(1645,1711437684973281340),(1647,208913383784507),(1648,164714279199478351238307587385444461125654),(1649,9408879927867479834831),(1653,69219341839931097662324821),(1655,1148544913740849359),(1656,990910129817288852),(1658,175926223003680),(1662,125359358943328),(1663,2271899778577775274351287710793772),(1665,19647332235236435579551764),(1668,1867897),(1670,572010485164507168),(1672,1121517267924459668),(1673,1751958533525987372),(1674,15532302638996890222600),(1675,1585320401457291296),(1676,1585320401457127453),(1683,9408852906269715611783),(1691,544988887534764064),(1692,1013422626637553797),(1693,299610809352780450746820124697),(1695,1396198901975277621),(1697,56826646987983072070380302455355416580),(1699,1585320400517718048),(1701,1787965337627672585),(1702,896314743211597958),(1707,119859250946199),(1708,140754200223897),(1711,7969961814378463568020),(1712,69827109290044),(1713,140204444418241),(1715,29319919527919614859411478),(1717,7969957318476893986949),(1718,1540298698834763798),(1719,8191322751510859112615),(1721,572008835897081916),(1727,7969961822626344386713),(1728,9445881502405955821775),(1729,436896997912608790),(1730,69521204589670402033369222),(1731,8486475169637499846790),(1733,1540284404713824311),(1734,12618716914054838526007),(1735,972865490711117959),(1736,29319919527919613383016470),(1737,2031784),(1738,314473646274561299195126587417),(1743,129757876101284),(1745,93702598165046504173256710),(1747,972895731307823254),(1750,1441221704109490201),(1751,1711437683563700277),(1752,9408965514402811355326),(1753,990910679572783251),(1755,968374537145360519),(1758,8523368657785120546951),(1760,436899197472735254),(1761,508960089374687264),(1769,572023680713678910),(1770,544969643463712790),(1771,1126026915805282482),(1772,1387141674270367764),(1774,2398355982999265476630),(1775,7969961814377993674887),(1776,990910679573217413),(1778,572023680713678903),(1779,3579082729299630284829),(1781,17114800321),(1782,977398225181523992),(1784,14942245541958624911366),(1787,1261037034668236822),(1791,1441187619047645216),(1792,1026920778182746166),(1795,1441205211435032624),(1798,1121515611743748120),(1800,4685981957011765166135),(1802,544953148775776264),(1803,68010194893611054184792209),(1805,1884281),(1806,544971292731154457),(1807,15237433991081979469849),(1808,9445602263833949544608),(1809,972895731106570390),(1810,9150292209824074612856),(1811,30830043577577798159613956),(1812,972894631594926228),(1815,972895731106242695),(1817,140200686117036),(1818,1121480428311412832),(1819,19647332235249081842401300),(1820,69825498456124),(1821,1441187618913443865),(1825,11806488200064943972400),(1826,9408852908469007302810),(1827,1153061706366836926),(1828,77379554490087314971697305),(1829,11437553318590417379350),(1830,15906472125),(1831,999919528296767623),(1832,1711434934784532525),(1833,193520556818449),(1834,614085967227608350223638904980),(1839,1585320401322909713),(1843,1720444884026662999),(1853,34156176199688194714189870),(1854,8302025743299115630788),(1857,47834460495901),(1859,968389931113570457),(1860,999917329071923353),(1861,2150173130585465956269840052797468),(1862,7121222419309793493125),(1863,1040455773166289031),(1865,119687567288493311217205314),(1866,1261029338288168967),(1867,77078245444448234050519202),(1868,1076464776828543126),(1869,1148554808607285441),(1870,11437373172956055117849),(1871,1540300897388216345),(1873,130857387704455),(1874,103367843486942513972305945),(1875,968374537145335961),(1877,972865490711109768),(1878,1261021641035620360),(1879,10330559516384411435016),(1881,8301994206003068993669),(1882,7969952794534355206277),(1883,129757741858853),(1884,96725429056282854917668884),(1887,7896134314484615553175),(1888,968391028141875336),(1890,77379554490085665703985309),(1891,1441187619047645232),(1893,8191327264456335212694),(1894,25388475337674377253666820),(1895,968378385771577497),(1896,436895897461628953),(1899,1387207095547764772),(1900,544971292596895776),(1901,208915732987964),(1902,18777495598732707710884520403124232238),(1904,69825498456117),(1906,19647258394216945212882952),(1908,414377898989232153),(1910,26296350433634148407255060),(1911,1441221704109432857),(1912,277331515939669825596911108140),(1914,8701468188776658409987367395074069),(1915,227057674731575),(1918,11806353092076257058841),(1919,32040297616812779986280454),(1922,14647106643980540108804),(1924,127008761233447),(1925,14093884496544365289527),(1930,210015244501039),(1934,1783483730917580844),(1935,4169256927621164466193),(1936,66498484090646673965162644),(1937,12752183459),(1938,15089733919010300411908),(1940,1157565304919687264),(1945,1052281677784264068520481103889),(1947,9150598491986426708088),(1949,1711427238203236405),(1951,71946493676246669305866396131615981574),(1952,14905446628856040955950),(1961,1153061707239112815),(1968,6715263423305535332406),(1971,1387144423049437204),(1973,6494042136800291659911),(1974,15089819494548301324294),(1976,14093884496544566591535),(1978,1116971880478416921),(1980,77378373722800370482389145),(1981,100616253898804),(1982,1144041314113142950),(1983,9150287705672744869909),(1985,9187491944945446731924),(1986,1117015860944035927),(1987,572004987136647190),(1989,1144050652847726647),(1992,7822243731756700311687),(1994,75566055071188231870718099),(1995,4685864854623413837844),(1996,9150598491985956544632),(1998,9150598490336890331256),(1999,557140121178950018838906011792),(2000,38386973832974677137874969),(2003,1116971880478351369),(2004,7121298999746992775313),(2008,3579060210201981804573),(2009,436896998315450397),(2011,1585336895406874641),(2012,1824032070549258244),(2014,29319587441460051418726420),(2015,9482747976646218530880),(2020,1031448573710532740),(2021,9408956494009484279928),(2024,1008892084881170517),(2025,6752301057431852613767),(2027,1720444884227965007),(2030,26297272802364132197343252),(2031,9408915964910768808070),(2034,8744747595017273712788),(2035,1585320400987529281),(2038,1035927981732978822),(2040,1396207697397170198),(2042,3984879561627274723357),(2043,508963389251969109),(2046,3800443658184345985044),(2054,21103786620225480697445307646606786604),(2056,16644866168),(2060,8264843959344669401113),(2061,3210026235790281318425),(2062,544983388029919252),(2066,1000352269977598010409617891360),(2067,15436611648),(2068,1148544913941913775),(2070,702645111263600673),(2073,614061785242782280780928786494),(2074,15089945617330784911409),(2076,314473343563590142557753122836),(2081,105016045478050),(2085,28412966877251568299933721),(2087,1387141674538803220),(2088,1022608294668062850242652594198),(2090,103374594981762691779411975),(2093,423386195876323335),(2095,8523265057398753345686),(2096,18135916674775919785852948),(2097,262474118261451783627883208710),(2098,6936696433976968110220),(2099,116011228913830),(2100,1035907085978312785),(2102,193520556679200),(2103,7637744768020833730696),(2104,62569032400989367489888392),(2106,8486204919017993150497),(2107,1387137824704405529),(2108,1585320400316006429),(2109,123314344747334449559617602),(2111,12885893184),(2112,125357211459648),(2113,12214804534),(2114,125909249695949),(2115,1031448574515880142),(2116,126454038732824),(2117,17046683769),(2118,10469974044),(2119,126456723087424),(2120,121508518387858),(2122,572010483352510493),(2124,991339),(2125,1697924136976261173),(2133,876647),(2134,544971292731154468),(2135,1013431976379195590),(2140,32643395485580735895830550),(2143,53332153114649),(2145,4501442454831736946748),(2150,3579082729299831693367),(2152,1585336894333091919),(2153,8523368657784918950023),(2154,118209782268051),(2155,2150175607069564678944540112306220),(2156,58337681351883070110957725),(2158,8449599695888791535749),(2159,9482774994399517786262),(2160,193520556695584),(2161,113262516625542),(2162,66498779337617298539855896),(2163,139654017433791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b46067863d10ad 0x422222bc45702c1 0x8bc0b046d18da2 0x1b4e31a885e845f) (w 0x217a36cc00510b2 0x135c0b046db8c7e 0x178487090d689af 0x94e12981608bc3)) (q (w 0x165a141c5790505 0x1c0236fc8b11786 0x368a096c12d026e 0x4b46058eaf008a) (w 0x1165e587490e9a 0x10b2096c5791205 0x189a371c6170af2 0x24a237ec6251fbe))) (q (q (w 0xa9c0dd470785a2 0x1c260f885e6854f 0x1c6c02247118986 0x1a9c3fd87790e72) (w 0x1a9c34787f4808b 0x277c4df471994ca 0xd3c482471d9476 0xb2390c9071206)) (q (w 0x1a9c3fd87f30e36 0x14f410685e2805b 0x11617b80448bc7 0x257a394c07902c1) (w 0x14f42a1896d1f0e 0x96e12d8bc68e7b 0x5823a6c0f51549 0x3e4279474f9272)))) (q (q (q (w 0x1fec3c384b889e7 0x1fe452787f313be 0x1d4611f81608973 0x108a3a9c32d101d) (w 0xfec0c783510442 0xd6422d821f082e 0x155c2cf43fb8232 0x614597820d1452)) (q (w 0x14e408c814f1b1e 0x105e22d835908f2 0xf946ac863d12f5 0x11e608a81890652) (w 0x25c423c823102c1 0x11e613b81608463 0x8c411d832907c2 0x582118c1150312))) (q (q (w 0x8c60048231163a 0x454194823b19f9 0x1dc17082768b3f 0x18f44b881610476) (w 0x14fc4bd859f112a 0x2e00587530462 0x45400585e302c1 0x11f422c400b8ea6)) (q (w 0x25c2118c53d041a 0x41431e816107ee 0x1d4c00582310fd2 0x167e115816085c3) (w 0x356430083e508f9 0x1fa4170897b0a7e 0x2e3a9800b0462 0x61c118c07102c1))))) (q (q (q (q (w 0x95612a816085c3 0x25ec23ec63f12f1 0x1822f1c753157a 0x8cc0b040618d3a) (w 0x1d8634f84f08ebf 0x178c106853d05c1 0x2e3a9800b029e 0x17c21fdc5ef07f5)) (q (w 0xbbc19245e38222 0x10dc4d145f1820a 0x16f23b1c9111102 0x105c1ce423b8476) (w 0x34221cec1190a72 0x1b7c684441789f6 0x4420b83531c36 0x114220bc5d9047e))) (q (q (w 0x4440c781ff0832 0x15a42ec86f91186 0x2c20b81608833 0x16f631d8986882f) (w 0x1dc63a98417157a 0x2682038c07108b1 0x105c3a98771157a 0x1ad421b89128ee3)) (q (w 0x2af44d282391106 0x105c3b882330bc6 0xa11cc7530016 0x8e420c88c30a7e) (w 0x2c2ec823f0ea6 0xfa41818aa08007 0x7fc2f184b107de 0x52c0a7894c8473)))) (q (q (q (w 0xe00181608833 0xb4a1aec30306b9 0x1b740c38c3b009e 0x31a169c3e307ca) (w 0x9b40b044b18342 0x93e127816084db 0xedc0c483e518ca 0x2254258867706a6)) (q (w 0x178e08a81a1117a 0x13345a886510909 0xac41d859d097e 0x178c03983fb0062) (w 0x16041af85d90a52 0x63c44181db11ca 0x1ba2015c0070342 0x6141f2802f0b36))) (q (q (w 0xedc08a802b1892 0x2254258867706a6 0x1ba2015c1a1117a 0x113486982d30d32) (w 0x67c211802b0832 0xd440c785cf11ca 0x12c433b8353076e 0xae0d088bd112a)) (q (w 0x1bb434d83e50721 0x19dc01581fb0dde 0xd4c1db88950962 0x2c5a015c1a1117a) (w 0x19dc625402f83b6 0xba018c9a10dde 0x268425e80310d66 0xd4c1db889506be)))))) (q (q (q (q (q (w 0x63c4418581117a 0x39c5ce402f8342 0x2eb451e87590812 0x1f0c34786b90cae) (w 0x12f44c68b6d16a2 0x57c1f8803f1342 0x168c2c082af1332 0x1a7c06a403183b6)) (q (w 0x2d444c38651072e 0x4544d084bd0c76 0x76c2118031129a 0xbc2e788e5033e) (w 0x1604015853912be 0x63c1a888951106 0x68445e800b06be 0x2e20b87530006))) (q (q (w 0x582015c4fb02c1 0xac808402f8826 0xc3a981a1073a 0x582001c00b082e) (w 0x1d444af400b84e6 0xc634d84f08057 0x18e447388c31bcd 0x240426983b519fa)) (q (w 0x16bc4e98b3a81ab 0x1bcc4bd89131b16 0xca410d83c91c42 0x13c418083030006) (w 0x244c7d8888281cf 0x37ac0cfc4d312f6 0x13c418080e703fe 0xca410d83c90006)))) (q (q (q (w 0x6c4848849881cf 0xf246f5802a8343 0x268407383290436 0x104c06a402b9bd6) (w 0xac00183c9047e 0xae0b083290436 0x6c44de8ba10065 0x1b842e9856107ce)) (q (w 0x5f2019ce210436 0xcc3778e33054a 0xc4001850b03fe 0xc0c194821b0792) (w 0x38ca019c4f105de 0xcc01540e78b3e 0x5f62d789528067 0xb141f381ff0055))) (q (q (w 0xc0c194821b0512 0xca42cf803309e2 0x1d8a015c32901ce 0x25e444086b50b02) (w 0x26e448940339346 0x1461f890a81cf 0x294444140e781ce 0x293c4c185811186)) (q (w 0x16b431a80e71032 0x18d44b940e78006 0x25ec139c0050363 0x2212073c0e7054b) (w 0x2454222897d1f66 0xca4001803301ce 0x352073c3fd0056 0xbc00180e70ea2))))) (q (q (q (q (w 0x11645708694805f 0x86c34984f914fe 0xc0c30081ff0652 0x2cac0d040e789e2) (w 0x11420d0c1ff0652 0x3f2422781a30902 0x8ec22c8d8f0a8a 0x180418180e70342)) (q (w 0xac3b086f909e2 0xbe017823903fe 0x257a073c34f0cbd 0x142c07381a18c16) (w 0xf6427840e78006 0xc2858d8f0306 0x39a10dc02f041a 0x86c2a1854707fa))) (q (q (w 0x10b2015c02f0056 0x230c596402f8c6a 0x254a073c6b51822 0x284c10dc161047e) (w 0x8e6001897d120e 0x8ee285834f0c15 0x257c162c63f12b9 0x120c2f7807085a7)) (q (w 0xb4a038cc430a86 0x1bd437b80710476 0xa038c1610006 0x120c16943978476) (w 0x363c0c1850b02ba 0x66c1cb820d0006 0x165c48042d382c2 0x227c4af88951762)))) (q (q (q (w 0xac1cb82d30a86 0x584038819b041a 0x1c400884e880e3 0x1162038c20d02c2) (w 0x13b46c7858f002a 0x35ac7b58458802b 0x342411983f70c8a 0x22540cf80030a16)) (q (w 0x63c00a83e10022 0x142c03885490056 0x37ac6c984eb0006 0x67e10f889e802b) (w 0x5f446181451b21 0xd7c00189531206 0xfb40e98751031e 0x67c1a983b700e2))) (q (q (w 0x5820bec02b002a 0x5f41a8821f94fe 0x560158015033e 0x1ad42d68b0b15b1) (w 0x21d44b088311186 0x63c1af80030ea2 0x161c638417d8436 0x67e4be890710f2)) (q (w 0x5f40c7835f0006 0xb4e0158071002a 0x16b48618a131ec1 0x3c146b343978d6a) (w 0x2a1c01387590b56 0x2eb435c88410cae 0x1f0c58b8b511476 0x20f438884c303e2))))))) (q (q (q (q (q (q (w 0xe5c4ce8915110a 0x5f426982d30af2 0xd7c001815f07e2 0xabc00a8071031e) (w 0x9e0158011112a 0x5f648a8de71109 0x142c2bc8c111ae6 0x39a0cfc19f09a6)) (q (w 0x8fc43a896103b6 0xe540cf823902c2 0x4401382090786 0x63c1af80030a16) (w 0x9e00a80710056 0x1c4015818f0065 0x86a00ac027002a 0x1b3c0c7835f033e))) (q (q (w 0xac00189070766 0x16fc289402780e2 0x67e038875081cf 0x18cc46886df12e5) (w 0x3ca44bd819f01aa 0x229c013897d0de6 0xac1a9818f0006 0x572013c01500e2)) (q (w 0x35411983f71ed6 0xc285823f1caa 0xf941f18071031e 0x5400888950de6) (w 0x2cfa06ac1610056 0x220c2d781450b02 0xc37980d51226 0xac00a818f06be)))) (q (q (q (w 0x1ad421b40d5804e 0x258443a890302bb 0x1ec448541f19186 0x1b2c4008a131412) (w 0x7c4269817d0d6a 0x1be4002819f1186 0x54038818f06be 0x9c06a8c110056)) (q (w 0x63c01980030a16 0x5606a80710056 0x582013c4af02c1 0xac7bd8895192a) (w 0x58200ac0150602 0x210c37a802b89da 0x2692019c20d02be 0xce31b80330336))) (q (q (w 0xc01986cf0475 0x55c31b8015150a 0x5431b8003150a 0x76c5344033941e) (w 0x5431b8a8480e3 0x444461815c81ab 0x240c019895314fa 0x5408c80d5012e)) (q (w 0x358c0bd802a82af 0x3540ab896115c6 0x210c00a81190796 0x230c5d1402b82be) (w 0x274c2e089aa81ab 0x35443c875d0f4a 0x5408c811101ba 0x1084019802b09a6))))) (q (q (q (q (w 0x18d471a40d58006 0x2a1c2b587a482af 0x37406a815702bb 0xc01584d3002a) (w 0x5406e815c81ab 0xae001802b09a6 0x354015863712f5 0x1574684402b8066)) (q (w 0x46408a81611c36 0x15746c94033802a 0x45401989912022 0xce01580150232) (w 0x37403840d58336 0x44443e811912ae 0x3544b98003002a 0x1c601980050056))) (q (q (w 0x6448348709106d 0x3efc4c986ad02f6 0x1f0c06a897300e2 0x21f42c3875d1476) (w 0xcc002884312ae 0x37408881190056 0x57c1e58003002a 0x1bcc49e8db08007)) (q (w 0xae7bc8160802b 0x210c0cd890710f2 0x210c015403382be 0x18d4485402b82be) (w 0xae002802b00e3 0x1b1c7288c731de1 0x277c5d78819075a 0x28744d587b3167a)))) (q (q (q (w 0x15e4269890b121a 0x193206ac5ad0d6a 0x263c64e89ab1486 0x268c2d680d505ca) (w 0x1442180030056 0x15e46f584d302be 0x18d4440402b8066 0x356002803390fa)) (q (w 0xae06a81ff0055 0x282428981bd0da9 0x12f432687c113a6 0x16b431a898b0096) (w 0x140af83f10d6a 0x2dfa025c57909a6 0x12c7df80d59822 0x134c28580030796))) (q (q (w 0x15e40028deb0056 0x31cc35e82488097 0x20643658e5121a2 0x2cf44ef8baf0f82) (w 0x143450e87b313a6 0x265421086b50b5a 0x15e402589a3131e 0xc002815f07e2)) (q (w 0x25e2025cdeb09a6 0x12c37b815784e6 0x134c616402b8056 0xac025c0f906fa) (w 0x18d44c9415d8006 0x5766f5800502ba 0x37ac0ae804b1345 0x352015c02b0006)))))) (q (q (q (q (q (w 0x15e46f584d30a16 0xac6f5800517ba 0x12e0158deb174e 0x12c6f5819b12f9) (w 0x12c509802a8097 0x1a9455e82608057 0x127c056402b8056 0xa041758e8d0182)) (q (w 0x25f2025c0730412 0x268a06ac6f70de6 0x25e20aec9930c6a 0x263a0bdc9730c6a) (w 0x25720bec0050c62 0xac352802f0056 0x1b2c60683188057 0xae528802a8337))) (q (q (w 0x193a0cfc7450cb1 0x160436641bd8226 0x23bc06341f186fa 0x23bc70d42098056) (w 0x14f418e42098412 0x16040f68b168437 0x8e60128ecc8467 0x259a11dcdd50092)) (q (w 0x18fc4c8423f800a 0x92c1bf42498c6a 0x9ce1808f23067a 0xd1c048906502ed) (w 0x3441ae4177850a 0xdac01882890fce 0xd34139824b02ee 0x20fc05884950d8a)))) (q (q (q (w 0xba41158fd28063 0x944037833d1556 0x78c40e81610062 0x210c0e9830103b2) (w 0xba411582768063 0x4542f640d180f2 0xe3c0a4845902ef 0xc4059884301a2)) (q (w 0x52408283c681a3 0x2cc1e58177111a 0x77c0b0803101a2 0x79c0ef88548063) (w 0x40b480c88548167 0x4140ec801881a3 0x7643454105822a 0x5de2a185470a7a))) (q (q (w 0x78c00c8073103d 0x363c0c4814903b2 0xd0200cc1d30306 0x4640828f911876) (w 0x74c18081770032 0x20ec1a788308033 0x3e0c03c81e31066 0x4440c1853d0a86)) (q (w 0x1ce0b081d30032 0x5240a6849308b1 0xc041c8845880f3 0x1cc0a6814902f2) (w 0xd3c480407383a6 0x5fc03c81510c26 0x74c03981890a86 0x269203cc0190222))))) (q (q (q (q (w 0x4a42a380790e7a 0x444039817f0312 0x6601881d30032 0x22e2018c1e70fd1) (w 0x17b4468407383ce 0x524018811503ce 0x582018c019029a 0x1ca40bf40799b6e)) (q (w 0x79c03988790222 0x74c00c803103b2 0xc60ef86d10033 0x2162039c30100f1) (w 0x1b6203cc0050c6a 0xc400c846f03be 0xc62f681608033 0x2182082c25102c1))) (q (q (w 0x4a088c88303d6 0x244a08ac5cf0ba2 0x746a141778c7e 0x78409a85af152e) (w 0x15e02b90e283d7 0x7da115c0051f7d 0x191c29741f78de2 0x3608e800c84a3)) (q (w 0x8da139c0030911 0x142b142378a7a 0xb4e10182e484ef 0x12a0fdc01103f5) (w 0x442a5404b800e 0xbae3208cfe85cb 0x26a18cc3a111c1 0x19b4020409b840a)))) (q (q (q (w 0x2d61b880b48083 0x3bd218ec3b7116d 0xdc43cb43478b5a 0xd4e0f084c8869b) (w 0x13ca1aec0f51fb9 0xb9c0b0436b86fa 0xba6174816085cf 0x582116c22d02c1)) (q (w 0x9a40b042ed85da 0x1de03b816084d3 0x58203ac07502c1 0x92c0b0406f80de) (w 0x93612681608497 0x58211ac23502c1 0x9bc0b0426784ce 0x58613a816084df))) (q (q (w 0x9d65398ce107a1 0x189a1c7c75f0c21 0x4143e5439184a6 0x2a3486c439791fa) (w 0x1a9c348909a873b 0xdc45b14215842a 0xf0e1298342876b 0x13742e581d7215d)) (q (w 0x2e9425c41d78a6a 0x179c24587f313be 0x389a1e3c7f9149e 0x136026842104fa) (w 0x3c40b6801f062d 0xf26117826c803f 0xf6603b90d508b1 0xf864cc80051315)))))))) (q (q (q (q (q (q (q (w 0x1442c802b1245 0xf962bc8f3a87c7 0x19721fbc3710cf9 0x47428343fb8b92) (w 0x31521fec4dd0822 0x137473e441184a6 0xbd412986728827 0x105e54183172106)) (q (w 0x141c1c284e10345 0x105c06e81b30376 0x298c83b8881040e 0x198411182150d06) (w 0x18441c786510f1a 0x263c42f86030c1a 0x103c22786370c7e 0x68e51c85430b26))) (q (q (w 0x220c270820713e1 0x164c06e80ed0a0e 0x18343c6854310c2 0x103c30186110ebe) (w 0x6ce2a081a3089e 0x18c7d382ed0181 0x1cdc0b5816d03a6 0xbdc09d83170eda)) (q (w 0x2d7402e87ee842b 0x8521c2c391151a 0x112c1c289130366 0x164c209896d1472) (w 0x1e34842854310c2 0x18443af82230cc2 0x150420786030c1a 0x406c43041b38346)))) (q (q (q (w 0x3b5c02f421586e2 0xe944d290e70736 0x2bec5ae8667001e 0xdc410a89130722) (w 0x8d43af81b30d06 0x180c4d086110446 0x25b44cc844f0896 0x252c2c9840f0826)) (q (w 0x31c2a081a30a86 0x271202fc5410346 0xcf20d1c5a3026a 0x2e8464c41b3820a) (w 0xe6e17a8303065e 0x13e060804f0179 0x420a209c6f52115 0x104e30e841310ce))) (q (q (w 0x104c4b68f8b1225 0x66a209c6f70dea 0x261c32886031d6e 0x66e35a8cdb0d92) (w 0x3aca20bc1070305 0x53422c442380ee 0x105a21bceab030e 0x8c422c44178292)) (q (w 0xc2422c4445886e 0x10dc5b784588897 0x105c2118444889b 0x92c048839c882f) (w 0xe76176826d0182 0xd041ca869f188d 0x94c82881290686 0x9ba222ca0913a6))))) (q (q (q (q (w 0x40c22c444f846a 0x357c62489b308a3 0x3a1c7178d868903 0x9b2241c1510686) (w 0xe9c15a4485845a 0x4140aa8342856b 0x1226394818682ab 0x61c0c18ddf08a1)) (q (w 0x41c22c445182a2 0x70c0e286d4892b 0x70e18a81a90d22 0x2d3a24cc2d508f1) (w 0x654185449f829a 0xc2e1cf8e36832b 0x1422257c6af12f5 0x1162258c599081e))) (q (q (w 0x12e635084e1122e 0x5360a681050d0d 0x236225fcd851b4d 0x1492264c603046a) (w 0x137410444cd9bc2 0xd6620a83588413 0x23bc21780610a61 0x13a63af832480c3)) (q (w 0x12fa21bceb5086d 0x94c1ec44bf89ba 0x100417784e887b3 0x11e47f6800a8803) (w 0xd045cc816089d3 0x92c14444ed8686 0x224455583070686 0xad615a86a689e7)))) (q (q (q (w 0x25e40ab863f12f5 0x12e047804a89f3 0x116417380770909 0x1a7c35083090756) (w 0x23e208814d04a6 0xffa242c369209d 0xa1c34d869f0942 0x10440a682530502)) (q (w 0x9c2047c3bb011e 0x94c50342718292 0xffe276800a850f 0x267c2c183a31db9) (w 0x16fc2dc82f91a06 0x412c3a680f50596 0x552250c371026a 0x167c23c44ed8776))) (q (q (w 0x14e12680530512 0x13ee2e58d271431 0xc72043c535010d 0x7ec00984cb0096) (w 0x86c29e88af046e 0xa22025c5cb0022 0xfac360867705ce 0x1dba18ec6eb0dda)) (q (w 0x4c33b8289045e 0x1bac45b86ed0d82 0xf22283c6030022 0x128c27d407b80f6) (w 0x137429a90af0dda 0xc3400944fb8b96 0x834138862f089a 0x9fe13f83bb0a86)))))) (q (q (q (q (q (w 0x4a186c20d07dd 0x221a1f7c365043a 0x5641f681230bd6 0xa243758be905ce) (w 0xd0c34d8309060e 0x94c20888a10172 0xeec1f7827f0022 0x86c302801282b3)) (q (w 0x14c137421b846e 0x8de2a18e4880a7 0x9fe2a1820d082d 0xc1e118807708b1) (w 0x5dc48844178612 0x3144386902482ef 0x142681a8448889b 0x9d2286c0631c29))) (q (q (w 0xcac065839f0266 0xd7c06e82a68a5f 0x100c01a8bad09ea 0x1782298c5791476) (w 0xace1e882b319ea 0x1e1c297c1df0a5d 0x2ac00945478ff6 0x13e02780bf0126)) (q (w 0x2ae26384c50025 0x1a4628404f809e 0x90c13740bf85b6 0xfac360821e898b) (w 0x7fc576421f8dd6 0x152e2598d4687d7 0x7440e585a90325 0x72e297885e8327)))) (q (q (q (w 0x28ec4ef8aeb11ed 0x52c22c41d18af2 0x1586176826c8abb 0x3ea22b1c63312e5) (w 0xd3c30e456b85da 0xfb43048aee8b1f 0x10bc5fd4597840e 0x16602c86250c4e)) (q (w 0xf44024828f0191 0x79c1cf8e070562 0x265449480c99672 0x1fec3bc87870c7e) (w 0x386c84186170d4e 0xf641ff42b188fa 0x180c1ab825302a2 0x34242cdc6db0b33))) (q (q (w 0x16a6158859d9c36 0x16a483f8ed108f9 0x317c02e83fe8b53 0x94c3018a070dfa) (w 0x16a42e9cd090b73 0x1842158ce1b0562 0x34fa05dcadb0176 0x1fec11a80bb0ef2)) (q (w 0x217c353853d03f6 0x180c677863f1222 0x342415885cb1c36 0x2ec4ed90828177) (w 0xd3c30e8e1b0d06 0xb42cd40bb8562 0x3b2a016c0bb1c36 0x342205dc53d02a2))))) (q (q (q (q (w 0x187470d8683005a 0x61a016c2b1069e 0x2ddc377851f0a52 0x305c1f382e704d2) (w 0x7fc3128623049e 0xb9c116826e84d3 0x11644f486770756 0x13b486a90670d3e)) (q (w 0x420c1dd82530822 0xac60168e1b0022 0xf9e173822f0989 0x133c5e28cbd0089) (w 0x320c41c404590be 0x19dc60b856b193a 0xf9c594426984d2 0x1de413483951c66))) (q (q (w 0x1a9c3fc8a4f0ff6 0x342431e80450c06 0x185c008863f1102 0x32c17b802d1c36) (w 0x28ec3fd871b0656 0xac452e86a70fe6 0xe42022c47d0af2 0x1bf2134c4110d3e)) (q (w 0xeec1a1826900ba 0x9a6208869f04a6 0x1140168e1b2106 0x13e46c5838a8563) (w 0xac435387f113a6 0x1bd40254045808a 0x104434d8be88097 0x1afc27381268563)))) (q (q (q (w 0x2dc00981bb00ea 0x49e21c84c70122 0x1142c782b12105 0x1b6a1f3ce1b005a) (w 0x141c1ca8a010266 0x1de4684860319de 0x12c1f386a70ff6 0x11437a858f0b96)) (q (w 0x126a016ce1b005a 0x183c3088bbb08f6 0x1c62022c6030ebe 0x183c30886510806) (w 0x29ca1f3c6030ebe 0x1d6c63d8b43015e 0xcac06584b50892 0x7e435387fb0e72))) (q (q (w 0x151c35340af8976 0x1944201871c8873 0x58224dc60f071e 0x29047f344b5849e) (w 0xb40228d088977 0x3b3c047402d9c36 0x389a273c3bb04a6 0x51e1d781470e56)) (q (w 0xb1228fc5af1715 0x172c05d402d805a 0x14a623d8e4c8177 0xa041e08e991d2d) (w 0x1bbc33d8d6e8783 0x1a6c1e08343067e 0x99602c82648783 0x3e545de842f08b1))))))) (q (q (q (q (q (q (w 0x151e00986bf0026 0xa0e2bc83490505 0x21221a4c3c51775 0x1b322cdc8fd0006) (w 0x15e44ef8bad08d2 0x16a61b48cde88d3 0x8ee7b3823b2159 0x1be037807508b1)) (q (w 0xf1a226c12b0899 0x293c1bb8d190b02 0xc40a943c78ff2 0x17861018acc8063) (w 0xf0600883c1067d 0x18421e3c1f3078d 0x178e22e8cf114d6 0x375a2f5c53903f5))) (q (q (w 0x178c35f856701ae 0x178e301802d09ba 0x178c3d585912119 0x1b6c3018cef2106) (w 0x386c68484c90bd6 0x112a2f1ca63005a 0x54c2998345085e 0xc2430d45ed84a6)) (q (w 0xd5c31284590dca 0x132430181530bda 0x13742f182531a12 0x2da2f1c02d1c36) (w 0x10bc21940b785d2 0x167c278876104aa 0x63c08f8591086a 0x10ce00884dd064e)))) (q (q (q (w 0x129422c81210061 0xc6129807321aa 0xbbc22c82551d1d 0x184422e86bf1bae) (w 0x13243af860319de 0x137470d85e31a12 0x47486e4121805a 0x45e08b8458823b)) (q (w 0x1a0a21acec10312 0x8ea278ce1b1c3a 0xf1c3bc871b073e 0x11f427586a70ff6) (w 0x4842e590830196 0x420c278907f005a 0x2cbc006855c8477 0x1ca421a43c78a72))) (q (q (w 0x9ae29c81d304d6 0x9ac69b863f1631 0x11f409085a3005a 0xb429c8209078e) (w 0x4842e885cf0b96 0x3021e3c23b0db6 0xbb404982030a1a 0x179441c84ad0266)) (q (w 0x4c0f085a10c7e 0x293c11d85d10b9e 0x168c84186a70ff2 0x285484683c70242) (w 0xbdc35387fb0e36 0x172c23e83c72106 0x4354092423b8242 0x184411783aa824b))))) (q (q (q (q (w 0x3424814860308ba 0x137470d8011005a 0x48411d85d10b9e 0x2a6422c423b805a) (w 0x46471443c782a6 0x24a221ac4dd0a72 0x18fc0e5c9950396 0x420c35387fb0f0e)) (q (w 0x8ec21a8e1b0062 0x4842e885cf0026 0x10d436d4031805a 0x4842e885cf0026) (w 0x2202278c02d0476 0x18fc2c08e1b0866 0x4842e885a31a6e 0x784018802d0476))) (q (q (w 0x4842e5847d09e2 0x79c0ed886e8063 0x8ee2bc89608243 0x1a7c29984a70c55) (w 0x5441298ea7156e 0x5440bf44338856 0x190c7858098894f 0x229435344f18c8e)) (q (w 0x14342ce90828a1b 0x422a286c50b0132 0x143628687b70062 0xb12299c2350c29) (w 0x3f5c54542c58a1a 0x136a286c5b5075a 0x136e3c187850e66 0x59480685b109f9)))) (q (q (q (w 0x1e1c38d8eb882cb 0x352c2848ee489fb 0xbe63cd82fb05f2 0x137408388ef08b1) (w 0x2d9c6288aa48abb 0x96612c8d028b3b 0x96409582931949 0x1ccc52790e10f36)) (q (w 0xdc477e87830f0a 0x44c872412b83f2 0x96626e850b10c2 0x14242d18f530fc5) (w 0xa4e2a585e51cf6 0x116401280e11f71 0xc24189831507fa 0x1484006454b85ea))) (q (q (w 0x173c2a583451756 0x1ffa1a2c94b11ca 0xd1445b85ed07fa 0x2aec243824904a6) (w 0x1c6c1eb82db0a12 0x244c14987cd0f0e 0xe541cf83a30732 0x266471c812b134a)) (q (w 0x12f426e83711296 0x257c12c81f91342 0x15f42b688830dfe 0xf2c2b485790b02) (w 0x437c5b9412b8bb2 0x3804485429382a6 0x174422e82931222 0x57429b8005059e)))))) (q (q (q (q (q (w 0x14dc26e8de1000a 0x38bc00882f11042 0x137429b8d1111f2 0x2cc1b8830a85b7) (w 0x3b8416d43458bb2 0x344408980dd068a 0xa4c08284be85b7 0xc2c442886d02a6)) (q (w 0x141e581211c72 0x13746f082db0a6e 0x344406e88210a6e 0x15a42c0801106e2) (w 0x25742bc802e8527 0xbe09582930af2 0x12ba095c24110ad 0xdc409542938a6e))) (q (q (w 0x90442f412b8b46 0x5c120885885b7 0x168c1b8812b05b6 0x17142e5845d02ba) (w 0x344406e82930b92 0x44002882105e2 0x36042328276802f 0x1bc40fb85cb0be6)) (q (w 0x14ec06689610257 0x10b44ae895310a2 0xc7a00bc005002e 0x8041dc89610de2) (w 0x10b44ae89531206 0x5c29f81ad012e 0x167200bc02f0ad2 0xf1c14582f50036)))) (q (q (q (w 0x1b842798155067e 0xf4200dc0110a42 0x8bc1ca847917f2 0x4427983c105d2) (w 0x1d411a8498819b 0x3340948153133e 0x1abc78f88350036 0x25f448389710d56)) (q (w 0x2cc02889db0c5a 0xdc442a84ab12f2 0x25cc49b8975002e 0x5e55e8005005e) (w 0x6e29d80050255 0x12fa00bcc39002d 0x34446f081230a4a 0x33600284dd0a6e))) (q (q (w 0x257400d805112c1 0xdc4216895310a2 0xbe45b3401b819a 0x3361d382410b86) (w 0x15a400d8c391fa1 0x5e55e8017005e 0xec44e846b0a35 0x252c4cc846f074e)) (q (w 0x69435a837110c2 0x140a00dc017005e 0x6c4d28d2711f2 0x15a44af84dd0a6a) (w 0x6e00b802f12f6 0x41bc027808d08b1 0x4a01dc06f040a 0x3e7401d80c10126))))) (q (q (q (q (w 0x5c201dc06f040a 0xf441eb816b017e 0x340a027c7810e62 0x1d243808d130262) (w 0x195c20482fb0452 0x2d44cb83150636 0x266431d804f1546 0xdc443080f51296)) (q (w 0x5c00d846f1342 0x80429e84888037 0x25ec1fd8d390832 0x13e00b801b005e) (w 0x244c1ea8ef70efd 0x20ec0f182dd08a2 0x269469c83a7009e 0x14f42d185cb07f6))) (q (q (w 0xbc4bd801b0402 0x1202027c0171342 0x1b3c37d40b582a2 0x15a402785f70796) (w 0xbc4bd853d0402 0x2da05fc0170036 0x2342218375015a 0x2ea40cc81fb179e)) (q (w 0x3e742718e45059e 0x14f410085f51c2e 0x3772046cb7d060e 0xc2c06e81810252) (w 0xdc4046883b03c6 0xe7c4d28b7d060e 0x13c05a8913017e 0x15a400d853d0402)))) (q (q (q (w 0xbc00b897b0796 0x172c12089a48037 0x2184076836f0b46 0x4a468a404f9106) (w 0xdbc6d6852d0f06 0x13c43080ed0222 0x257c26e802f12f6 0x5c00d88830b0e)) (q (w 0x2d9c7928448809f 0x19c1fb83a70b86 0x140a027c04f00d2 0x162402740b7899a) (w 0xdbc4a589990aea 0x220c43080ed0222 0x13e00b86cf0036 0x257c2b985850199))) (q (q (w 0x252c4cc804f0a6a 0x2184076811106de 0xbc4bd801b1106 0x2f82027c0171342) (w 0x257c26e8535016e 0x13c4d280bf8b0e 0x220c017897b0ad2 0x1222027c0170036)) (q (w 0xe9c2ad40cd8416 0x26841b785a307f6 0x244c0e986b08247 0x1bec0918e890bee) (w 0x15a4367858712be 0x6c44189990796 0x5c4bd804f0a7a 0x19ac8084123805e))))))))) (q (q (q (q (q (q (q (q (w 0x161c4af8be10832 0x13c29e8123134a 0x5c4bd801b1106 0x247a00bc569005e) (w 0xbe48d801b8af2 0x255a027c57912b9 0x15e442841238af2 0x4c635a864a8257)) (q (w 0x4ac02780050246 0x12141bd8a8a8257 0x4ac0ab41539bb2 0x18c4490412b92b6) (w 0xbc42e785d108ba 0x24b4491802f1042 0xbe00880050ad2 0x5560028e9b02b9))) (q (q (w 0xbc0aa8deb0475 0x1aaa017c12b002e 0x4ac017891f01aa 0x437422c402f802e) (w 0xa420640d591f2 0x295412e89b68053 0x1f044ef8a091712 0x352095c6b50f86)) (q (w 0x4354808860306ae 0x130c389899104a6 0x244c169883b03c2 0x24ac2b485b51396) (w 0x220c2bc895f002e 0x444d086b50b02 0xbc4bd88610df2 0x80c0db40d58d9e)))) (q (q (q (w 0x4748084155871a 0x15e44af85811106 0x4762b4802f12f6 0x103401480f1062d) (w 0x4051808a8053 0xa422386350852 0x1cd455187270f2a 0x20ec7d3835b0e62)) (q (w 0x609982f703c2 0x24c5db86bf1f29 0x178405e806f0f1a 0x180c6778059210e) (w 0x410182ed0492 0x25ec4d088830a16 0x64af86070e4a 0xa627683bb078d))) (q (q (w 0x1e6c3c587890001 0x168c2d984490eaa 0x268425e894b1332 0x62c0e6400192f6) (w 0x178435f85670142 0x103c24388e50ffe 0xbb42878cf10892 0x20ec031806701ba)) (q (w 0x1d1c1ad816f02d6 0x42f287cd0e72 0x1374441894b1332 0x12f409981e112be) (w 0x15a4808897b1342 0xa4489856d0afa 0x3544d2811d10c2 0x24ac4bd85790b02))))) (q (q (q (q (w 0x2a2a000c02f002e 0x41844ec8369075e 0xbe09984490a1e 0xbc287837b20c1) (w 0x6e2017c1330892 0x140a045c5c50b92 0x13240458c570a4a 0x137429a82492022)) (q (w 0x15a4441858712be 0x23e2049c9a10002 0x14d426e8503033a 0x492051c5690143) (w 0x244c316899104a6 0x22c0068987154e 0x28c2d185c90b8a 0x26842b484dd0a6a))) (q (q (w 0x28e3a58bca801b 0x2a8c40d8f7102a5 0xecc2e187730ef2 0x2f635a8aa70a32) (w 0x4411a80750739 0x11644a1844e80eb 0xd5c86a86250856 0x35630182530722)) (q (w 0x2f408ec9130492 0x3d44d0894b1332 0x344af85830ae2 0x443089a50126) (w 0x2fc441400da022 0x2e2049c0010ad2 0x11c408040b98022 0x8bc02c81270996)))) (q (q (q (w 0x141c1db82e7071a 0x172c063860319de 0x404400886f5040e 0x81c4ee85f70a6a) (w 0x342e586f50126 0x400b892b0ad2 0x31041738a8c801b 0x1eb400640598022)) (q (w 0x1481340018002 0x600680170002 0x10b44ae80eb1205 0x954030400d92c2) (w 0x43c71284190462 0x60c0a5830680c3 0x7fc049c0010312 0x257c4418ded0226))) (q (q (w 0x142c4bd85790b02 0x5c495800102be 0x8242118494817b 0x106417040bf8a7a) (w 0x161c441810f1c4a 0x14f404980bf12be 0x24ac00080bd041a 0x60008abd002e)) (q (w 0x400bc383121d 0x3b44bd81ed1342 0x64a049c8611106 0x1d641d783330572) (w 0x5bc2d48d4b0e76 0x1ce43a389df052e 0x1f343e180e10ef2 0xbdc25e8b690ab2)))))) (q (q (q (q (q (w 0x252c4cc80010266 0x78443081a51342 0x24e4bd809310c2 0x16d44c3865313c9) (w 0x26844d280d50d6a 0x8d4631800a817b 0xa4208869f0b7a 0x7844d08001017a)) (q (w 0x24c48980c704a6 0x3762014c97b10c2 0xdec3ac4093959e 0x1a422640bd86d2) (w 0x156427e81710086 0x1f343c3873903f2 0x24ac4d084bd1292 0x44cc894b12f6))) (q (q (w 0x3c747a08a368087 0x1c345ce90250746 0x10c07880e119a2 0x1f343c3873903f2) (w 0x25ec49589a11292 0x10e00089991296 0x10a05fc3a7058d 0xbaa014c8610052)) (q (w 0x13d436384d5080a 0x10e51d89df09de 0x7544f681c70f61 0x1d0450480d51322) (w 0x24c40688011226 0x44d286b50d96 0xdf443080ed1342 0x98c004807a81d7)))) (q (q (q (w 0x75c1ed83bb076e 0x21c3428ccb09f6 0x2f8469380b71e6e 0x137444180eb0dea) (w 0x2600880290a6a 0x1ce407681c31bed 0x282440687410e36 0x7541be86cd1002)) (q (w 0x44d0865310c2 0xac41dd84fa80f7 0x244c03d89a50dea 0x1b34406871b1bb2) (w 0x400489870ca6 0xdf443080ed1342 0x220a004c0291106 0x26004895f14ba))) (q (q (w 0x1654808808b0141 0x21e004807b8052 0x13d405e84090145 0x1cbc5518a3b0d86) (w 0x1ad407a80930e62 0x170c04f87728143 0x2843f58aa70a32 0x257c31d80f51332)) (q (w 0x261c08e800110c2 0x21c4d089a50c76 0x1c2a3409f9256 0x15c7cc80ad11e6) (w 0x2548388f9d098e 0x275c0b680630182 0x33140ee883b0122 0xedc1de82e70266))))) (q (q (q (q (w 0x2c0c1af821f072a 0x1bd405c891305ee 0x257c07a809f0b96 0x81c4308001010e) (w 0x44014892b0012 0x260088288800f 0x2252014c01106fd 0x4460b40578022)) (q (w 0x2560088aaa810f 0x114a04fc0110ed5 0x4461840a18022 0x2b600884f68147) (w 0x147205bc01120bd 0x4416940c18022 0x406008904281d7 0x642087c0110755))) (q (q (w 0x440de411d8022 0x49e008861e824b 0x23a00ac0110029 0x441c2408f8022) (w 0x5b6008859682a7 0x25020c8c0110639 0x441cd41938022 0x14e00880528333)) (q (w 0x13ca013c011004d 0x44273419d8022 0xa6c03481668023 0x1d2c0118ad100fe) (w 0xd2c55d87590e46 0x7bc59183d105ae 0x2a243c081a90356 0x56c60c88990e6e)))) (q (q (q (w 0x26844cc80010c0e 0xdbc43080ed0222 0x59a011c0071106 0x6a438d822500ce) (w 0x2a245bc880d05ae 0x1fc79d8b7b0e6e 0x8c4c3865302b6 0x220c08880ed06de)) (q (w 0x1c4a589990002 0x257a011c9a110c2 0x4011807b1612 0x1f2003c861000e) (w 0x41c18340238656 0xb3c3be841880cf 0x57c6f684dd097e 0x157458d40698a16))) (q (q (w 0x137403484c90832 0x4044285815f1bda 0x9ac21d89a500d3 0x57c2858ded0412) (w 0x25ec25e8883000e 0x76c478407b9342 0x12f4495807b12be 0x1ee4d0897b1106)) (q (w 0x37b42f38af912bd 0x1c0af80010a16 0x44657c85e680ff 0x257c26e88ef00d1) (w 0x42544d2807f0222 0xdbc0f980070002 0x268425e807b1106 0x244a034c0c712f6))))))) (q (q (q (q (q (q (w 0x27b41ca84830766 0x1ad436588011412 0x44c8821b134a 0x20ea03dc0070a7a) (w 0xcd404182430ac2 0x62409480f9006e 0x108c03b8c4912be 0x3dc42d185c303f6)) (q (w 0x266417b83b31372 0x1de4106853d1296 0x2004504880d0e82 0x12c4d286b50d96) (w 0x1c1be80011342 0x1f413f895e806f 0x268403d80371226 0xde003892b06fa))) (q (q (w 0xed2025c5bb17c1 0x1ee489800103b2 0x101c3288533130d 0x257c1b58ff50806) (w 0x26942e581fb0096 0x1c29e800100f6 0xdc48982f706de 0x6146a6826c8097)) (q (w 0x35fc18382f3085e 0x2ec86a83430682 0x12c0a88253019a 0xf2c003853d018e) (w 0xde4418069006e 0x61c0c18103060d 0x106418383ea8097 0x4342034c04b0296)))) (q (q (q (w 0x1a203dc66f144e 0x24ac003803703fe 0x1f203fc53d00d3 0x268425e8001166e) (w 0x1a429c895f1256 0x1f64bd89a5000e 0x18ec041ca07130d 0x185205dc42f04aa)) (q (w 0x93c13380090556 0x21c7908008819b 0x180c06686250cee 0x189433b8008819b) (w 0x11fc30a8267045e 0x261c3018fc9019a 0x97c3e1863b0a62 0x1ca427281951076))) (q (q (w 0x38940bf830700ee 0x7fc06380010176 0x1a429c895f1256 0x25ec003803700fa) (w 0x21c15340bb9342 0x188c01e8677006a 0x148c8088603046a 0x2ec0ba81790832)) (q (w 0x1a40ff853900fa 0x31c01b80071256 0x20ec2da89ba806b 0xe8439f403d83fa) (w 0x1ca41ec883b1226 0x31c00380010462 0x3740f380be80d3 0x1f629c895f134a))))) (q (q (q (q (w 0x89c07d80e9091d 0x38e42f38cbf13f2 0x244c44d81e70b6a 0x26644a5807d094e) (w 0x14e44af803d097a 0x1a40008007006e 0x25ec4d08035134a 0x1a4030818080fb)) (q (w 0x1c4d2807d007a 0xd44d080c7006e 0x101c041403d92f6 0x10bc12a81e7155e) (w 0x268425e80dd1c4a 0x18629c895f12f6 0xdc00381fd2065 0xf0c48940698002))) (q (q (w 0x31c0348395073e 0x180c677826480d3 0x1cfc16a883b2022 0x129c489839f1c0e) (w 0x79c2f387cd0f0e 0x1c01b80c700c2 0x12f401a803d00d2 0x186000897b1342)) (q (w 0xf6441d87c51225 0x1e1c03082310e52 0x40f385e70f9a 0xd400384bd018e) (w 0x434a030c97b1342 0x37471284ef09a2 0xf64703891280d3 0x28ec03481850462)))) (q (q (q (w 0x179c3e687c30f0e 0x31c01b80070002 0x164412c407d83ce 0x57c4af84dd19c6) (w 0x20e0638037000e 0x1ca40fe80690301 0xb743e1883b1476 0x79c041807d0bce)) (q (w 0x1c000803d00c2 0x268425e80c7006e 0x37fa01ec97b006a 0xe7c2f387cd0f0e) (w 0xf40a8891303ce 0x44d084bd006a 0x296a01ac97b000e 0x14f44af85950226))) (q (q (w 0xf60038035006e 0x1de479f8141065d 0xe7c17b8b4b101a 0x2347cf406186e2) (w 0x33bc0fd8f991a72 0x180c03089a50b96 0x244c4a58001130e 0x31c1e5853d016a)) (q (w 0xd400380370402 0x1c03f803480c3 0x38440df8e4a80d3 0x3a440680610ef2) (w 0x41a683b51696 0x244c1cf803d1342 0x1c100853d016a 0x1a41b88035006e)))))) (q (q (q (q (q (w 0xc1c57681fa807b 0xf44d28b7d0b96 0xdc100853d018e 0x96a003c035000e) (w 0x257201ac5b503c2 0xde42889570262 0x1b1c26a80410069 0xda451d89df09de)) (q (w 0x12f45b48b170f86 0xf60f086b501ea 0x36401e823d10b1 0x1429b8037097a) (w 0x101c1bd8042807b 0x335c5578b170f86 0xda41bd82bc8083 0x16d46868035178e))) (q (q (w 0x1ec0f08041096e 0x263c4a384cf0d6a 0x401b803d10be 0x5ec0038537000a) (w 0x574003853b000a 0x27a01ac007000a 0xdc448d8ae30406 0xe0c60c887506be)) (q (w 0x2da45ea87c300d6 0x25740f084bd0d9e 0xdc0f0811a806f 0x40038537006a) (w 0xdc6f58706806f 0xde01a80070a6e 0x3d401ec005112d 0x14dc01b80f512ba)))) (q (q (q (w 0x1e40034037800e 0x38a01bc03710be 0x21544a98deb1612 0x14dc000850b006e) (w 0x1abc01a80070a76 0x1640b64001800e 0x164c0094035840e 0x1f0a01bc5c90116)) (q (w 0x25c481404183a2 0x455e80068087 0x2840a78e228003 0x1861b7852a800f) (w 0x1a613787c708f1 0x54a035c0010c31 0x3df431282810cf2 0x312c03dc60304a6))) (q (q (w 0x244c80889a10002 0x3a7a035c92b00d6 0x17042b2881515fe 0x17c3ff407d89a6) (w 0x6bc4d2407f833e 0x1ac430800112da 0x1bb433b808680d7 0x20e37a82070322)) (q (w 0x143c301803f0df9 0x360c77684492022 0x4ec4cc894b0bb6 0x220a045c00112da) (w 0x261c32980210106 0x1bac653869900fe 0x25ec37a8365043a 0x3a7412183950116))))) (q (q (q (q (w 0xbdc4c889a10662 0x44b689130276 0x16fc74540218b46 0x3a4a03fc9991296) (w 0x38403f85db0112 0x2a8c39b8dd9142a 0x252c01087730eee 0x4ec17b84eb1332)) (q (w 0x86000896d1226 0x24441d8fa71d59 0x1ddc06e81bb0e6e 0x38cc74e8803071a) (w 0x20c103807f872a 0x15f42c4897b1106 0x15a44c885a30042 0x44b689130276))) (q (q (w 0x20ec11185608043 0xd6c19b825518be 0x36cc397876708b2 0x404430184c915ea) (w 0x17642c0854f1106 0x2184489813b0ad2 0x3f92045c00112da 0x18443078207081e)) (q (w 0x285406e82231106 0x2bd43b38dd9066e 0x22c4bd90110c06 0xbdc2b4800112da) (w 0x8449588611226 0x21844c8892b00d6 0x183c27f82aa8043 0x4044301822f1956)))) (q (q (q (w 0x15a40c88e330117 0x1bd41038ec51526 0x168c441892b12f6 0x2644035896d0b5e) (w 0x841be835f0002 0x2cf400f83be811b 0x1dcc3bb8aa30e6e 0x78482d8efe803f)) (q (w 0x7c1988e9d075e 0xda409d82f70afa 0xebc385409786f6 0x162c00f87bd1d3a) (w 0x2a4a00fc13b05ee 0x3f2c7198ec50116 0x81c00f845f07de 0x23404b897b0dea))) (q (q (w 0xdf41b4837b1106 0x26644a589130042 0x4495806b12da 0x13ac2b4899110c2) (w 0x860008472803f 0x22e035800104d1 0x24aa046c6f502b1 0x7e4c8801f0116)) (q (w 0x3744c3805f0961 0xfe2045cdd9188a 0xfbc04580bd0c76 0x1e6474e8395056e) (w 0x1ecc3bc871b13be 0x4ec57485130f76 0x25b44cc891305ee 0x1bd44c889a10002)))))))) (q (q (q (q (q (q (w 0x154c4bd88830172 0x15b42ba86b70aa2 0x1ac430892b003e 0x7744fa8168803f) (w 0x20ec7d385a3026a 0x1bd4103809b0bee 0x134c2c3897b1106 0x257c2a686e301ea)) (q (w 0x4495896d003e 0x15a4035899110c2 0x17e410e80aa803f 0x200c7d381d3072a) (w 0xbdc07680f320c2 0x22e000896d0276 0x44b6813b00fd 0x22c44182070106))) (q (q (w 0x17e02f8c4c80ff 0x25ec01081e11b21 0x2184489813b003e 0x220a045c00112da) (w 0x3cdc2ca836501ee 0x35b204bc00112da 0x4ec60c80930f66 0x37402f85bc8127)) (q (w 0x1fc2d18fcb0126 0x268404586f5012e 0x7c4c8892b00d6 0x44b688611226) (w 0x17c774895e80bf 0x25b202fc861003e 0x198a03fc0011f0a 0x137c06b82ad1bae)))) (q (q (q (w 0x2440aa82230d7e 0x20ec18b80ab098e 0xb9c3b981dd1546 0xe547198e9d13b2) (w 0x244c09d82f70106 0x16544ee800112da 0x3e9c39b8eac8107 0x3a7404887771076)) (q (w 0x11dc1f783951c66 0x277404180dd0376 0x1fc37a8595040e 0x4ec495806b0b46) (w 0x44b688611226 0x1fe1be888306be 0x387c5ac827d028d 0x1f343e0873913a6))) (q (q (w 0x107c017408b8276 0x27dc82d81a309b2 0x252c41d8fa703ba 0x25b4489813b1332) (w 0xbe7e5845f0002 0x177c08582ed0075 0x21842e38fcb005e 0x73a017c20700d6)) (q (w 0xe5471980911eea 0x6ec0c5847707de 0x20c4ee80dd036a 0x1bd42ca8207005e) (w 0x1fc0458c0f12f6 0x24ac03589a11296 0x4ec17b801f1322 0x44b688611226))))) (q (q (q (q (w 0x17c1be888306be 0xbc38a895e805f 0x44b689130276 0x261a00fc01f10c2) (w 0x268400f863b0b72 0x18d44c8800100d6 0xbb40b0401f9342 0x11242878ca2805f)) (q (w 0x17e09a905b1b06 0xb0203fc6511b3d 0x3a4c2248d4b0a1e 0x10840fc82450b56) (w 0x7c10a89128107 0x20ea00fc00112da 0x268416a82dd0076 0x22e2dc90108077))) (q (q (w 0x2644000801f00d6 0x7c30b8248803f 0xdec32d401f9342 0x1ad473383ad0ce2) (w 0x24e26485bc80d7 0x25e2c08c1315a9 0xcd441d8243005d 0x206c09587791f6e)) (q (w 0x2cdc4dc83b30afa 0x12f41ee89991296 0x44b682f70b5a 0x26e3048086805f) (w 0x20ec4dc8a271ca5 0x16b400f802f0e52 0x49a017c00112da 0x7fc489881100b2)))) (q (q (q (w 0x24c04b8883005e 0x1be4861899112be 0x1b3c2d686b50c6a 0x1764000896d003e) (w 0x1b2a017c9a1097a 0x1f044ef89d31ada 0x1162049cc0f0f86 0x189c311825501a6)) (q (w 0x134462289870c06 0x274c20e85130d1e 0x1f0c3e0870f13be 0x268425e8e5303ca) (w 0x15ac25a8086813f 0x26c1f440a185da 0x28441d809f07da 0x220c0ff811302fe))) (q (q (w 0x25b44d080930b02 0x20ea04dc01f0002 0x6ec0c98091013e 0xef4719808705ce) (w 0x15a40bf8c850136 0x160444181ff0226 0x25b44d080110126 0x183a04dc01f0002)) (q (w 0x261c30186fd04ce 0x144c3478c4517c6 0x1f0c3e089df13a6 0x8c4394883b1ca6) (w 0x220c08981ff0136 0x31c04985690b02 0x44b689a1003e 0x24a017c02f134a)))))) (q (q (q (w 0x84017895f0af2 0x44b689a11256 0x17743ba8b7e8043 0x194c47d402f897a) (w 0x1ec4d28395130e 0x18d44c880110786 0x244c000801f1342 0x44b685af028a)) (q (w 0x8601081291256 0x1f0204dc1ff032d 0x15bc2f2875b0922 0x16b40d383730afe) (w 0xec40b2409f897a 0x27c0d3857f0ade 0x12f42d6836706f2 0xb3422a85e0813f))) (q (q (w 0x5fc1aa80091aae 0x1ca4176856b0122 0x1f047db400983fe 0x240a28ac31076) (w 0x44c0dd81b50766 0x15a404f888303fe 0x24ac00f89991296 0x16b42ec802106be)) (w 0x25b44d08a1312be 0x48c9a50002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,12953264180),(2,2040039),(3,65289927305011402011459716),(4,4543737652898444829419076175667341),(5,11141415048),(6,76774611784737313960402969),(8,1148544911525994649),(9,14631420108),(10,9408960995957830828192),(11,34155733486823878762405908),(12,100609676443681),(13,1008911875889078336),(14,1261025489527685125),(15,136349643374645),(16,9150125545845831467061),(17,74960522083562313220792373),(19,106115557154868),(20,103915527053364),(21,16711688345),(22,17114497145),(23,34155954870293305429254204),(24,17114521721),(25,15436316700),(26,1153045212618481821),(27,8449622218285310992597),(28,851250155071701024),(29,614086269606389500792306933809),(30,136903425663060),(32,1589824000480477204),(33,1121512865716142134),(34,127008962674740),(35,1013428677709635731),(36,1396149973036736519),(37,972865490979594390),(38,46524744597915008057069829775958392850),(39,116555749531741),(40,4685981958109330374681),(41,837766298721116212),(43,106115557081140),(44,9445602265483015618717),(47,144295842370696158860698959500151798104089),(48,96718751479049957876867101),(50,239478005787934450217542915456459301486157282133819396),(51,117108257235081),(52,1035927981665927332),(53,520014597561114821516810282160521910698037),(55,9799082121),(56,126456051933238),(57,118209782014004),(58,567039409256591585776046841989),(59,10268778629),(60,136899399131160),(61,9371986446866819063991),(62,4685981958110806974489),(63,127008962281581),(64,69825498357789),(65,1182079707976110946377330707929387274034364422),(66,1040457420286337199),(67,106115557081245),(68,119996218070688392208891922),(69,9408956497307415011448),(70,77077544409621690800594997),(71,9408879926766491590809),(72,628948497785444764643320324149),(73,34155733495852522185130006),(74,140200551833772),(75,4685981954812741591069),(76,7181353014),(77,614076595949311794567932067960),(78,3210026233041367859229),(81,9445746381770133455005),(83,47522051017484428944849675546773340177),(84,71938096854073946101915783),(86,783716505653289012),(87,164714279828294952905535017127915957723153),(88,5608481308422950846488),(89,123155503390753),(91,1040437629076996246),(96,66498890031626629841731636),(98,34156065550752798072037401),(99,16644882552),(100,792375320804832673815572439093),(101,1491011),(103,127008962437172),(104,1008892088639037473),(106,1144041314314805431),(111,3468379716619109343251),(114,4464548962834013659165),(115,1540278906820091926),(117,1153027619761135761),(126,38387564200849228427862041),(127,29319550471423356597141528),(128,12819341489),(130,12282290311),(132,86321663205428),(134,959364588171845684),(135,9408857406568660320428),(138,140202699579596),(139,959350843269857414),(140,117108257234996),(142,9445881489757880590388),(143,117108525670452),(144,105563586043937),(145,1035944469373657181),(146,123709353599129),(150,954863183070994486),(158,58337644372797387545436185),(159,572019281593032729),(161,614054531171238658752819683381),(166,1148524020133732487),(171,16711942240),(174,17047535742),(176,11812520072),(177,144295842370696158860477598571267283484697),(182,1153045212618539165),(185,29319587432452852163985428),(187,16644489270),(190,16711024741),(199,106115556941876),(201,9445881489758954430617),(204,6288024878813300165131376854990870),(205,34714098538968011848778456797911344392228900872242),(206,140200014872726),(208,9372062999814012846200),(215,572004985794371609),(216,126458870505568),(217,104465887019143),(228,4685909895566684586013),(229,11806780981873572970551),(232,1878054376632188948),(244,1261023840260243473),(245,6937277362910984377937929867640857),(248,1711427238538682397),(260,7969961830873352577159),(264,15089819494550180372486),(265,4685864854623413837849),(267,9445746396616225054880),(268,4686017988557764313153),(272,121508518396059),(277,1157562001888428096),(278,11611185285),(279,15369347237),(280,10268778631),(281,4501442447133477412889),(282,15369281669),(283,77379554490085665704255641),(284,25388807397082652425232390),(285,1144030862041161821),(287,136903559790678),(290,436899197473046560),(291,3800277004653611393031),(292,16644882545),(293,12282355879),(294,11745419399),(296,208920095055925),(297,15503646887),(298,15503515783),(299,7895909094915056517173),(304,14362280022),(307,11208532105),(310,96768164659336),(311,11812520100),(312,1148524020133732499),(313,6752197464743811219508),(314,53171574265421914771153822686472511510),(316,762601289780547599211818008582),(317,508960090045816887),(319,1013427027100229785),(321,841868446055898502634226229268),(323,127008962560183),(326,11363464595622852960301),(328,1013428127953821748),(330,36573769570976976991363092),(331,1878051625705553965),(332,4259959620605676826669092030561878352836862018),(334,1585320400987480096),(338,123153356300384),(340,959370085729984564),(345,479170743894688354518071863920728318771232),(346,4686017986356660674613),(353,67707963172960929854849157),(354,968390476238168117),(356,1540284404982276118),(357,414377899324776468),(360,7822104095975371448373),(364,1441187617906565137),(369,436900846472011805),(370,8449626716382547722292),(371,12953460909),(372,11879686289),(374,12953460881),(375,12013690932),(382,29319919527919614054334496),(383,105565935550637),(384,12282388532),(385,12550823988),(386,436900847008841760),(387,10268852361),(390,9445746381770938777753),(391,1031441424602669108),(392,940931155286197499954991570976),(396,314466089639638480372145266710),(400,103366039732276),(401,1945605622263676948),(402,97867541938228),(403,959372834509135924),(404,103365100077108),(406,1031441972680376372),(412,3136216726102398369804),(413,572023678968537113),(419,1062190941012775680964485652501),(420,8449563652245077270580),(423,123703179010133),(424,106115557187636),(425,508960090045915161),(428,8449577176787116400692),(430,3210116308882340356121),(433,1585320400517308441),(448,314468808837270880602240155676),(449,1878054374484451348),(451,136903559880790),(452,7969952822025031721012),(453,1753174),(455,125909249589300),(459,7084301905715446415414),(466,5172586446448372684998147017162884),(482,124807187562548),(484,1031421083302281352),(486,4685909891720541683777),(487,124805576818740),(492,8523364136589280223366),(494,436900847009005628),(495,475416126771611206299850842134),(496,8053940326),(497,136896043286552),(498,14020011938111033974837),(499,8523427152895108882484),(501,7969862720892540354693),(504,548888),(505,32039855016569794759639046),(506,32039855025580842439712786),(511,100616455241864),(512,972894627433701428),(517,1031424931592904756),(521,1157548813655220406),(523,100617327681673),(525,69827109421148),(530,12618036870511105556559),(531,3800421137435417001991),(534,116556286443604),(536,1031422181739896884),(537,1040449725315604633),(538,968391031631585332),(539,7969952807179208827016),(540,544993833390628889),(542,12988048212902223208473),(543,8449626716385970725028),(544,124826276785102180816461828),(546,15238051037011849756759),(549,100617327526020),(555,125906363514932),(556,9798992004),(557,990910129816936500),(558,1031444175731146949),(560,56497869158019043824793587025449263124),(561,1585320401457225760),(564,1032552009146113166326463168556),(566,824242854582845526),(567,1116976278525190177),(572,11812503688),(574,15033376864),(582,77077323026178108227592345),(585,1031424930250530868),(587,986407079945412756),(589,126038966321514532351680564),(591,100615582834820),(592,2292174754798240078908346274676761),(594,100616455241780),(596,5172628535200708790346518279487608),(604,65289853522525512661106820),(605,544988887064944705),(610,11812503591),(612,127008962683013),(619,125906699345972),(621,11843287130214052151321),(628,1035927980860309638),(632,1720444883825246273),(636,1835104),(646,63473212944555885685090074281619341356),(647,15089733919008555704326),(650,125908376657972),(652,1396185707164639257),(655,1585329197751656465),(659,117110606028852),(660,15906414781),(663,11806461201007503663129),(687,105565801275548),(689,1035951067718623328),(693,869299194304897169),(699,4686017983609290891319),(701,86321663098932),(711,123709420413013),(716,1040457422433869977),(717,819690320177823768),(723,15385039474368149200949),(731,116009483796532),(732,1148544913942167735),(745,1148544912935280761),(746,3579060193707361017881),(747,9371950409823395930318),(756,15680241429891399680048),(757,8523395679382884524164),(760,90170222338100),(765,90169886089268),(767,8449586183988720205876),(772,12953460911),(782,14362288214),(784,103372308125947652242915350),(802,1031432077814431796),(804,117661570228361),(818,15906472108),(831,4685981954812272091156),(832,963886877013344311),(837,9150598488138068492316),(838,127008761323727),(843,28412966809694823700963348),(849,51509735024641985656579104496087826471),(852,5030594720010932315737876614094897),(861,391848905400557597),(873,10201391128),(877,10201538584),(894,9408879933364970504326),(897,299613529620333006754272223257),(898,1769950938648330244),(903,29319919505397767626555414),(907,549486988999696413),(909,3547445),(912,7896161326732369723446),(918,436893148682518557),(923,3514649),(924,3547417),(928,3547421),(929,4685981957011295182908),(931,3547423),(935,130857387729079),(939,9150598488138068787264),(943,15369281588),(948,1531271707766267929),(956,3547447),(963,3547457),(967,207266465456183),(973,14610298737421724516418),(979,176477790765107),(982,136904298913985),(986,999917878962200726),(987,69827109330999),(996,1531270608053313556),(1019,7084373967159050666048),(1063,572004987136565301),(1075,8523538487),(1081,69824827285557),(1099,126458065199188),(1109,1396163717603188789),(1113,11437801042410593591349),(1115,1153061707239350462),(1121,116558702321757),(1139,125356540370998),(1159,1873559573903409184),(1171,34155954870293305093259286),(1181,572023679639543833),(1190,1116972980930379896),(1197,16711868629),(1211,227057674674231),(1217,12987079847173117673559),(1222,1585329197751713877),(1236,1441187618913443869),(1237,1540287703718486098),(1243,210015244501054),(1250,28412966809682178847457288),(1253,572010482681421849),(1257,3383639),(1258,3383607),(1263,3416445),(1271,1153061708313116883),(1277,56826403581734853130793640006887981060),(1281,1396163717401862197),(1282,1531274456680013844),(1284,3383679),(1287,16711950529),(1288,1540278907021344823),(1291,31133049881308641494245398),(1293,11437553349376742924335),(1303,77077323035185857238147225),(1309,3416405),(1310,29319919527918515348176916),(1316,29319661241973535297241117),(1318,29319919527919614859722784),(1319,3514721),(1320,16711852185),(1322,210015244632158),(1326,5704687645),(1328,3407993),(1332,4685909891720541372436),(1336,544971293066657824),(1338,38386973832963681350451225),(1340,2398346975799809384470),(1349,262470492037476332793191841836),(1368,3514709),(1372,1396198906136027189),(1374,16711868569),(1379,16711950489),(1381,16711950549),(1385,1144051209650290712),(1386,1711437683899146269),(1387,3800443658184345960468),(1391,11437553318590417354790),(1398,7969714102104837128325),(1403,1121519466880598168),(1415,1387138925356883988),(1419,4501442453731889610784),(1426,11806488200064608370720),(1438,3514711),(1443,11437553318590417379366),(1444,436896998315261972),(1449,229256362557532),(1456,9371959417022582866041),(1460,1585329197751697440),(1461,1540287703248683030),(1463,104465886683271),(1464,29319919527919614054105113),(1466,8523409190731657134287),(1474,1441249191900184608),(1476,1711434936193818669),(1479,1531279404817883218),(1480,8486515701484524347494),(1483,1878051626175340580),(1494,1878054376632254524),(1499,8707894651365021622478),(1515,864776896871931929),(1520,1148541614467752086),(1525,1873550777474801729),(1527,14647097636781151133702),(1538,1585336894332993561),(1541,1396146124611698710),(1543,1585329197751713884),(1544,139652338819167),(1549,1711434936194211932),(1551,572004986935361601),(1552,3579082729299630407745),(1555,4685855845774891655188),(1556,1121501870599864384),(1559,4685864854623078293529),(1564,16711950551),(1565,972869339471618183),(1567,210015244443703),(1569,8301994206003069091976),(1573,136354877866097),(1574,8449622214436684669076),(1575,963853893275656326),(1581,1035945576267300947),(1582,117655261208647),(1583,127008760733831),(1588,9445746381771072995481),(1592,572007736049893431),(1596,1711434934314868765),(1603,4685864843627962171424),(1606,572004986935320598),(1609,954848893111279751),(1614,9664471121),(1622,123314603042287727034376258),(1626,69952773377026010453851045877095014422),(1628,8032705751221024315005588545470493),(1629,12987079838376621940768),(1634,27808430076882417256439828),(1638,4169428084752130777110),(1641,17114800353),(1648,164714279199478351238307587385444461125654),(1653,69219341839931097662324821),(1655,1148544913740849359),(1668,1867897),(1675,1585320401457291296),(1683,9408852906269715611783),(1691,544988887534764064),(1693,299610809352780450746820124697),(1701,1787965337627672585),(1712,69827109290044),(1729,436896997912608790),(1734,12618716914054838526007),(1738,314473646274561299195126587417),(1743,129757876101284),(1751,1711437683563700277),(1753,990910679572783251),(1758,8523368657785120546951),(1760,436899197472735254),(1761,508960089374687264),(1769,572023680713678910),(1770,544969643463712790),(1778,572023680713678903),(1781,17114800321),(1784,14942245541958624911366),(1798,1121515611743748120),(1805,1884281),(1811,30830043577577798159613956),(1817,140200686117036),(1821,1441187618913443865),(1825,11806488200064943972400),(1827,1153061706366836926),(1830,15906472125),(1831,999919528296767623),(1839,1585320401322909713),(1843,1720444884026662999),(1853,34156176199688194714189870),(1857,47834460495901),(1865,119687567288493311217205314),(1866,1261029338288168967),(1870,11437373172956055117849),(1873,130857387704455),(1874,103367843486942513972305945),(1875,968374537145335961),(1887,7896134314484615553175),(1891,1441187619047645232),(1895,968378385771577497),(1896,436895897461628953),(1900,544971292596895776),(1901,208915732987964),(1904,69825498456117),(1911,1441221704109432857),(1924,127008761233447),(1930,210015244501039),(1940,1157565304919687264),(1945,1052281677784264068520481103889),(1947,9150598491986426708088),(1974,15089819494548301324294),(1982,1144041314113142950),(1983,9150287705672744869909),(1995,4685864854623413837844),(1998,9150598490336890331256),(2000,38386973832974677137874969),(2003,1116971880478351369),(2014,29319587441460051418726420),(2021,9408956494009484279928),(2040,1396207697397170198),(2043,508963389251969109),(2046,3800443658184345985044),(2056,16644866168),(2062,544983388029919252),(2067,15436611648),(2068,1148544913941913775),(2076,314473343563590142557753122836),(2090,103374594981762691779411975),(2097,262474118261451783627883208710),(2102,193520556679200),(2106,8486204919017993150497),(2108,1585320400316006429),(2109,123314344747334449559617602),(2111,12885893184),(2112,125357211459648),(2113,12214804534),(2117,17046683769),(2118,10469974044),(2119,126456723087424),(2124,991339),(2133,876647),(2135,1013431976379195590),(2140,32643395485580735895830550),(2143,53332153114649),(2150,3579082729299831693367),(2154,118209782268051),(2163,139654017433791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695636 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2444c189770f81 0x2694000896d1342 0x1be402c83e88123 0x17940e981a71106) (w 0x264422287c11306 0xd7c4d084bd0c6a 0x25b44d285ad0bb2 0x8449580911226)) (q (w 0x2940e640598002 0x360c3e68a8b0e8e 0x2441d81e50a3e 0x44c0da81bb0316) (w 0x15e42b6857d12be 0x17644cc894b0ad2 0x262d789a103fe 0xebc3018f090669))) (q (q (w 0x306c73d89870123 0x1a3c20e841f0d8e 0xb2428985171322 0x1de44ef89d30c42) (w 0x303c3e687c30f82 0x244c17b81450012 0xda41af892b1296 0x841be888306f6)) (q (w 0x25b44d085af003e 0x79449340098002 0x26c4c8883b0252 0x53404783070ad6) (w 0x16bc00482710776 0x1641af892b003e 0x2684010837d1106 0xffa004c00112da)))) (q (q (q (w 0x861298341082e 0x2202cc107022d 0x92204dc9a51dc2 0x2932045c9a10116) (w 0x27e0f9858105c6 0x25b4004827b1225 0x26c04589a10002 0x175c0cd40098002)) (q (w 0x1c6c4ef85f7042e 0x312c40d88130ad2 0x25b44d28c3f18e2 0x150c10682f70002) (w 0x26e00f800912f6 0x1641838c3b04d9 0x1acc37340a1820e 0x131419a40a58d96))) (q (q (w 0xa8c052880d0ef2 0xe5471982e7061a 0x15a479b849d1c8e 0xbdc2d18a2f046e) (w 0x26c4b681450a86 0xdf400f80010826 0x244c495800912f6 0x140434e8bb68157)) (q (w 0x2841518e32816b 0x150c1068c69061a 0x11d405a90108143 0x123410b8fcb08e2) (w 0x24ac10685fd0bee 0x7c004897b0a86 0x29c32a8f32816b 0x29440688090e8e))))) (q (q (q (q (w 0xb9c05085050806 0x20ec1ca8e330516 0x12747ce8e4713de 0x164c2e684a9095a) (w 0x2d42b4858d1e6e 0x252c209809b0156 0xdf44d0820d1332 0x5144bd85431256)) (q (w 0x25b4489801f0012 0x24473d409b8002 0x2b5c073841d1322 0x274c40586cd1422) (w 0x1ae43d28ab10ef2 0x281419189870d6e 0xbdc4a5863b0e2e 0x161c07c84d306fa))) (q (q (w 0x44b68913028a 0x2684441809b12be 0x26e092897a8123 0x5b4050c2e71c65) (w 0x26c0d084130326 0x25ec49580010122 0x220a048c01f0012 0x244489896d0d76)) (q (w 0x125c01d409b8002 0x27543bf8ec7008e 0x150c08988ab073e 0x4048891312da) (w 0x7c004897b0136 0xec0a1895e8077 0x244489896d1332 0x22c4d2403b8002)))) (q (q (q (w 0x82c41d82dd190e 0x150c4d0896d086e 0x220c0ec836f0002 0x7c4af827f1256) (w 0x11e004897b0076 0x67414282210a05 0x1aa406d8c87134a 0x41c27081490612)) (q (w 0xdbc0ec8047060e 0x2684000896d1106 0x257c13f892b0a86 0x7c004897b0076) (w 0x10dc0a48306808f 0x150c02382010096 0xec004897b12be 0x8c01d4009803e))) (q (q (w 0xa1a00fc009003e 0x307c6258987083a 0x134c01d89a50e86 0x22c000896d06e2) (w 0x4004801f1256 0x1992004c9a10076 0x7e23c860f05ce 0x8e1be8581162d)) (q (w 0x21da01dc63510f9 0x11e4b5896f012e 0x7244c9802f1345 0x11c019837d0b02) (w 0x22e00480050002 0x25ac43b84bd0045 0x25bc02385ad0d6a 0x8c2d6808a8047)))))) (q (q (q (q (q (w 0x24002815d0002 0x7b436990748047 0x2400280330046 0x8a023c00902ae) (w 0x13e4019902703e6 0x2400280470056 0x11e00082608047 0x1431a85d510b1)) (q (w 0x29240158c288117 0x22c004809d097a 0x22e02381db0012 0xac49481f30139) (w 0x11c04585d510be 0x1c4488408b8012 0x24002808b00e3 0x3b42c080168117))) (q (q (w 0x5e31a800510b2 0xeec01785a30029 0x41d4425837d0b02 0x5c0e981ed03e6) (w 0x41e40414015800a 0xe0c09781390f86 0x37ac4948a17013e 0x462e8995128e)) (q (w 0x3b40048005131e 0x8c00a885f03da 0x56023808b0012 0x29240218a510011) (w 0xcac00a8047097a 0xac09080090116 0x27a00bc009002a 0x263c62e89290b5e)))) (q (q (q (w 0x11c00a802b002e 0x5600480050002 0x220400480050075 0x1400a8032802f) (w 0x55c00440158012 0xac48d4015802a 0x41c3402390a2 0x18d41f1402f8012)) (q (w 0x24a4015885e8077 0x150452e89508057 0x22021c0090002 0x10e02180838d5e) (w 0x18d40028acb12ad 0x10e02180091d06 0x25ac7418acb12b9 0x5400480010086))) (q (q (w 0x145638858802b 0x22e563885e8087 0x2464ab82131325 0x143200ac015002d) (w 0x277c5048b891e2a 0x30146e087c30f82 0x1ad409a81e106a6 0x262c4b984bd0b5a)) (q (w 0xbc0048005127e 0x8ac35540178c6a 0x26e2d7802e812f 0x2400b8635012d) (w 0x24fc4c5805e802f 0x370c0178009000a 0xdc40fc809b060a 0x140d88635002e))))) (q (q (q (q (w 0x143c83d40178012 0x1a5c1238d830e1e 0xcf2017c2f70276 0x21c12580a90896) (w 0xe544c2856b00ea 0x29544db806b0cce 0x80c17689df1032 0x12b464e87b3167a)) (q (w 0x9144a3870f0a2e 0xbc48881350afa 0x2dc44a38995048a 0x144c78deb1346) (w 0xbe0f089290b5e 0x58c00085af12d5 0xbc1b881f9048a 0x26544a3801518ba))) (q (q (w 0x25ac0048005131e 0x5e00b89790002 0x5c004854500f1 0x3274387402f8106) (w 0x12e40c282c30252 0x15a46d98503060e 0x16bc07f82fd1222 0x13ac70681a503ce)) (q (w 0x217c089802b06e2 0x144c78c5d002a 0x13e4130802f0012 0x5b2017c001002e) (w 0x1504041405f8dee 0xf8a017c009005e 0x13e413080231fee 0xbc0048001002e)))) (q (q (q (w 0x274c1fa8510802f 0x1f0c3e080c3175a 0x263404983dd147a 0x255c62d84bd0b5e) (w 0x24002898b0246 0x13e400b8371005e 0x5e31a800104c2 0x3ff2035c1df0941)) (q (w 0x144c7802b01ea 0x2574000896b0012 0x5c0178979009e 0x1b425b844680eb) (w 0x397c2d28e9307e6 0x1ecc3e189ab084a 0x1c1438f84d30f22 0x169c14b846880db))) (q (q (w 0x8445f787d700da 0xdc426982f7084e 0x1b607d80e91da2 0x8d4117849f0339) (w 0x19445c789850c2a 0x277c5d683e50806 0x1b44888beb1476 0x31741e689a30596)) (q (w 0x26544a38005131e 0x25ac4ae84d3009e 0xb4400483710002 0x5c017897900ea) (w 0xef417380a2802f 0xd4006806d9c66 0x1bdc017801500be 0x8c48d80170012))))))) (q (q (q (q (q (q (w 0x242a006c02f0012 0x17c01a839506ba 0x141f189230dee 0x2400a80170c6a) (w 0xd2006c00d008e 0xf400440358dee 0x262c035403d805e 0xf431a8005127e)) (q (w 0x36023800d0012 0x5c00686350085 0x213c488400d8012 0x17a01ac929006a) (w 0xd44d186f700da 0xbc4ae81af1252 0x34004800112d6 0x268a000c017002a))) (q (q (w 0x34000801599a6 0x3404580170012 0x25f2000c009002e 0x422c00040098a32) (w 0x1fec3bc80091396 0x218a004c0010d4e 0x442a86a70f1e 0x18fc00040098012)) (q (w 0x3ac64e8c04801b 0x1a9456a86f91102 0x1fe452787f313be 0x24a448880010d4e) (w 0x1ea004c009001a 0x420c494801781aa 0xbe31f8e1b1a12 0x18fc4a389950431)))) (q (q (q (w 0x484580010012 0xd623e80008013 0x1b6c00040098012 0x7aa004c009007b) (w 0x26544a3906d053a 0x1fc44e987fb0e72 0x25ac35387f9149e 0x78400080090062)) (q (w 0x436d8035001a 0x242c6cf89088013 0x43c17483c8806b 0x192400783a509be) (w 0xa1c37e90290cea 0x94c30184c90e9e 0x1fec3c381ca801f 0xc401740438d4e))) (q (q (w 0x1de428c83cb0002 0xc44d186a70ff6 0x3bbc494402f8002 0x1a9c3fd8787005e) (w 0x400680311346 0x268c2e08444805f 0xa54023c911011a 0x1fc41a7895d131e)) (q (w 0x3a5202fc0010d4e 0x13471385170382 0x4ec74e8c0b056e 0x1fec39c8779128e) (w 0x435387f113a6 0x11c02f80e101e2 0x1fc41a7895d131e 0x2023c0010d4e))))) (q (q (q (q (w 0x11c021404da03a 0x34017896b0002 0xcec49440438012 0x19202fc00112d6) (w 0xfc0fa82d904f2 0x180c00786fd1072 0x1e1c4ca8947130a 0x1a9c3fd871b0e72)) (q (w 0x94c000896b06e2 0x244402f89a30c7a 0x13407880e10086 0x25744c780471252) (w 0xbc4b58009069e 0x431b8001001a 0xc448a4009807a 0x399c4ba400f920a))) (q (q (w 0xc448e402f8c86 0x352c65c403d925a 0x25a4018899c807f 0xdb41468e428087) (w 0xe843518b46808f 0x26240188964809b 0x25ac01889a280bf 0x2554143890280cb)) (q (w 0x2214018887680d7 0x1d61f8821880db 0x203dc5791b5d 0x3afc01040839a12) (w 0xa1c2cc84a3010f 0x20c4c780090e9e 0xda045c0010c7e 0xde26485eb0b8a)))) (q (q (q (w 0x1fec3bc8ab90095 0x297484686a70402 0x194488803712ba 0x25e400480010a7a) (w 0x263c045896b0106 0xc1c1f58458806f 0x22e025814b029e 0xde000863f006d)) (q (w 0x12c236807715d9 0x8b422c404b8012 0xb9c311826d085e 0x2dc34f90e7060e) (w 0x10cc7538ecf21aa 0x4018825302a2 0x22c00440318012 0x23643980368117))) (q (q (w 0x24e3fd87791165 0x83418680a107d1 0xfc415a40978dea 0x58204dc00902be) (w 0x3df42518649010a 0x180c129874f050e 0x2768418000810b 0x142c3678085011a)) (q (w 0x212046c0370106 0x60c00440858b72 0x404986a6813f 0x20c006850b010a) (w 0x61a050c0370127 0x19e004818300ce 0x17612a805d0c4d 0x310c1338e4d0069)))))) (q (q (q (q (q (w 0x17402c86fd189a 0x2454106809700ce 0x150c301860711fa 0x13e404680a1010a) (w 0x2401b850b0106 0x24106907e806b 0x2c3c43740978002 0x28e00480dd0226)) (q (w 0x17460582430df9 0x1c6c051809f0252 0x24b435387fb0ef2 0x400485430c06) (w 0x17602e8058813f 0x422c2e6868d046d 0x1384281858d0026 0x1746268c43060e))) (q (q (w 0x25c04f80670826 0x2340508085006a 0x2427c850b0a86 0x20c3018001006e) (w 0x128c0438008806b 0x181c390806b0e9e 0xb44b088730002 0xd3c2858083006a)) (q (w 0x386c000803709f2 0x57c03a40358002 0xde00080990012 0x1760a883d90309) (w 0x19e000863f00c9 0x14e46de805900b9 0xd401b806680d7 0xc4415940378c2e)))) (q (q (q (w 0x57c1f883711db2 0x118c0f380010012 0x1c6c3c381e70b5e 0x9443fc8a4f0ff6) (w 0xd435387f313be 0x41e580370c2e 0x1de40648034806f 0x10c35387fb0f0e)) (q (w 0x401b86170126 0xc4c11c831480cf 0x1ed203ac00902be 0x1b5c2d18c110a72) (w 0x1d41b0804d0576 0x11c56f804909e2 0x1de438d8a0900c2 0x1fec3f881290f0e))) (q (q (w 0xd400486a71baa 0x417b84eb0c2e 0x19c01b83a10d9e 0x185c01a80670aee) (w 0x17a01bc0370002 0x19441118d9f0c7a 0x16041be81f1172e 0xd435387f313be)) (q (w 0x22a023c0010c2e 0x240ff838b0a72 0x124023806c8093 0x11e0008037007a) (w 0x240af905513f5 0x943f889d30ef2 0x1c6c17b83150626 0x16bc00086a70ff6))))) (q (q (q (q (w 0x9601a800101ca 0x51450190631815 0x435387fb0ef2 0x1de417b85af20aa) (w 0x1a9c3f889d30ff6 0xda41bd8001006a 0x185c2758047004a 0x23f2012c0012132)) (q (w 0xdc012892d0ba6 0x422a023c0010a16 0x94023809d011e 0x11e000850b0012) (w 0xf4008803112dd 0x40128047001e 0x219c008c0370012 0x13243fb8020804b))) (q (q (w 0x23f400480012102 0x3422010c025006e 0x4367809d002e 0x5e01080250022) (w 0x430b87b70069 0x22a012c0110043 0x1ac47e403183fe 0x1874000403d923a)) (q (w 0xc44364047802e 0x82402c805d0102 0x185c01a80470a72 0x5c012803d0022) (w 0x25ba008c009006e 0x274c01689611b1a 0xd400086a70fe2 0xb1401080110c2e)))) (q (q (q (w 0x40088617006a 0x23f403d8902802f 0x1fcc3f889df088a 0xd42d68011002e) (w 0x8600086a70c2e 0x25ba012c09b1239 0xb44b0892d0976 0x40088617006a)) (q (w 0x185c01280210063 0x422a010c0310002 0x960008011005a 0x4b44c186070531) (w 0x293c017890311ce 0x1fe44ef8a09088a 0xfc435387f30fe2 0x42ec801702be))) (q (q (w 0xd401285ad0012 0x12a017c0110c2e 0x152412b800903fe 0x84012802f120a) (w 0x185c01a85d90d4a 0xb1400b80010022 0x430b80350022 0x24006898e8013)) (q (w 0x1a000c0010c6e 0x137429c81190802 0xc62003c00106b2 0x4ec53a83a119c2) (w 0x317c22c400983f2 0x11ec726801f0a4e 0x180c6cf84c9071e 0x14ba006c0010ebe)))))))) (q (q (q (q (q (q (q (w 0x10c297401189e2 0x27143e0803e802f 0x2444752813b13a6 0x32c31a8421132a) (w 0x7e2d681ed01be 0x1f0439c801d0881 0x4ec25e85e50f9a 0x7b400f890b131e)) (q (w 0x393a00ec5ad0066 0x17c400984590aae 0x1c29c845b06b2 0x41968852800f) (w 0x43af80068027 0x2182003c001086a 0x16c0c2401f8db6 0xa7c22c823104da))) (q (q (w 0xe241818393082a 0x16dc19281250be2 0x1d7c08c85430652 0x14a430840218002) (w 0x96000875f1b3e 0x1d7c1e783291c36 0x2682017c0010232 0x13e4017892b04f6)) (q (w 0xc0038021065a 0x3332003c01f0002 0x24ec003401f828a 0xbe177810c8043) (w 0x18fc032802112f1 0xc600083268043 0x274c3fd87390879 0x1a9c3fc8a4f0fe2)))) (q (q (q (w 0x18fc4bc80070042 0x1e1c00880168043 0x1a9c3f88a090ff6 0x386a008c00720fe) (w 0x10e2008c011001a 0x6641904017932a 0x1fc4c740338002 0x43af86371db6)) (q (w 0x268c794811c806b 0x83c019835f006a 0xc444081e91072 0x1ce44ef80171252) (w 0x1a9c3fd87f30ef2 0x1d7c00380110276 0x18fc00080210bb2 0x4fc010c9a10023))) (q (q (w 0xce003801112f6 0x45433282ff116d 0x33bc1c7847b08ba 0x43af86031b3e) (w 0x1bfc01989a50492 0x44010832b0796 0x9b417a8ff08067 0x3e9c06e82ed064a)) (q (w 0x4cc0b7816b00c6 0xd8c3e687790e72 0x24ac018888303da 0x25ec01084bd0066) (w 0x4008875f000e 0x188c79b80c08063 0x26443018b751d46 0x1ad46ca86670cd2))))) (q (q (q (q (w 0xddc29a84dd000e 0xce00082911106 0x15a453c87a71351 0x349c85781290182) (w 0xcc4d285cb17c2 0x220c29a84dd06ee 0x444b680310522 0x922018c0010042)) (q (w 0xc4495800d801a 0xba010c0110042 0x44063402f8002 0xb7433385e88063) (w 0x20ec31487350982 0x18c037805502de 0xa84172825504da 0x194423d86650552))) (q (q (w 0x180c6cf8025071e 0x1c09d875f0062 0x400889a10042 0x1c008815f08de) (w 0x24ac00689a0800f 0x420c003c011000e 0x2c0808b6e801b 0x1164008c10504de)) (q (w 0x1d7c26b802f061e 0x34010c0010602 0xc3c008894c801b 0xc043af84d7005e) (w 0x400680071226 0x1a944ad8260800f 0x1abc003400d800e 0x19141e7843e804b)))) (q (q (q (w 0xb5403440318002 0x14a019c55f0e5a 0xd61a880570c12 0x12f408f8033107d) (w 0x1427c885f0062 0x15043af85ff14a2 0x400383cb004a 0x34408f8030806f)) (q (w 0x4003875f14a2 0x1a43c28b84807b 0x47c0b5855f0e6e 0x1409d803101ba) (w 0xf401b835f001a 0x943af85ff0a82 0x1c400080070796 0x1a01bc007000a))) (q (q (w 0xdc003802b0076 0x24a46f589a28077 0x1400e8635007b 0x47c006803b006e) (w 0x1d7c01285ff0062 0x8aa01fc001000e 0x47c355803f003a 0x1d7c01285ff0062)) (q (w 0xec01b8007000a 0x247a006c001001a 0x14542a08459006a 0x1d7c012802f0bfe) (w 0xdc0068001000e 0x1dc27440078042 0x864431400d88b2 0x76430885b005a)))))) (q (q (q (q (q (w 0x12f41bb81f3162d 0x26944d088830d6a 0x93405688c31c36 0x17c400682310016) (w 0x400380450ebe 0x268402282488043 0x960008007005a 0x32c003801d0042)) (q (w 0x214c001891c803b 0xc83f40218002 0xbe36d801d0002 0xbc43080031255) (w 0x2200ec001003a 0x26016896112b2 0x2469d8fa10475 0xd1c3fc4009805a))) (q (q (w 0x243448a90390d4e 0xb406580091206 0xb449d89608013 0x1d9416f402f800e) (w 0x2bc7b68df1195a 0x34dc2f385b108c2 0x286c14781370af2 0x2c9465d827507a2)) (q (w 0x1e1c0fc83a109e2 0x28ec3fd87390ef2 0x293c3f88a090fe6 0x14ba018c6a70ff2) (w 0x1e1c0168031133a 0x1c01786a70ff6 0x3c48682188063 0x1c06580090062)))) (q (q (q (w 0x24ec00e4009803a 0xf1406e8282801f 0xc6000875f0652 0x248a017c02f0039) (w 0x195c1c08dd307ce 0x24a43818d610836 0x1764492892d0036 0x6e0008007005a)) (q (w 0x1c0c018813d1109 0x1fcc51d800f133a 0x24017801b0d4e 0x32c00e8007005a) (w 0xf146754009a106 0xd24194400f8652 0x3e000800e8037 0x2d4a017c0091341))) (q (q (w 0x1a3c26a84b31cf6 0x5cc1d783a90e62 0x15e4662816b1f7a 0x126a018c1e10266) (w 0x37401840358002 0xde000818f0652 0x1d7c01b8f7f0061 0x2664062892b02be)) (q (w 0xbc000800712be 0x32c00e80091226 0x2af486682608013 0x217c015804f0d4a) (w 0x1c4ae89110012 0x38ec06e85fa803b 0x7e426d839f198a 0x15e44ca875f0002))))) (q (q (q (q (w 0x74488800712ba 0x3a015c0010196 0x1d7c01e86b50072 0xac003895d0af2) (w 0x740f080010012 0x2af400f8260801f 0x3c01186a5085a 0x76003800910a2)) (q (w 0x6e00080070035 0xd40e880dd079d 0x7e25e85e70f86 0x3c3af801b06be) (w 0x7600e80010af2 0x6a011cabd0011 0x48200dc0010ebe 0x11e400582bf015a))) (q (q (w 0x1d7c2f8800d0462 0xf2c0008009000a 0x176400e80b3003a 0x1400190268017) (w 0x1e4000800b0012 0x2122005c00f0012 0x3082006c00b0046 0x9842698421025a)) (q (w 0x240c2cd890b001a 0x1a9400280070016 0x32d2005c0010012 0x38ec85c87830cae) (w 0xa41578133073e 0x256400d835f03f2 0x21d2006c001000e 0x32c25e800d0066)))) (q (q (q (w 0x2c1e5800f000a 0x2400d875f000e 0x42ac062400d8002 0x36006800b001e) (w 0x255c35283e10189 0x240068005000e 0x7a006c00f0016 0x1d7c00d835f025a)) (q (w 0x1c481800f03f2 0x36000800d0016 0x21bc5b480ef0081 0x8ca00ec57917ae) (w 0x63c25e887d0d6a 0x1aac31a822b1246 0x34002801b06be 0x40058009001e))) (q (q (w 0x2e003895c8013 0x102a006c0010601 0x4218400f8002 0x8e0008492803f) (w 0x2c2014c0010949 0x4067402b8002 0xc60008108805f 0x63a019c00104e5)) (q (w 0x42bd40358002 0xe6000875e806f 0x62001c0010005 0x42f840198002) (w 0xf600084d68077 0x1ca01fc00108ad 0x401340418002 0x60008044804f))))))) (q (q (q (q (q (q (w 0x185c55e8e1b1341 0x2b1c4d0834f0026 0x217c00489790016 0x11600380008087) (w 0x25e2021c043131e 0x5c02140478012 0x12661c89a0802f 0x386a00bc047002e)) (q (w 0x1eb44d080070002 0x5e02380171252 0x2574269813b1919 0x283c494404b800e) (w 0x1c4ae834f1342 0x1340258014809b 0x5c4b5834f1342 0x1c021804712ba))) (q (q (w 0x37944b940159222 0x2400a80070002 0x5e00a8009054a 0x52021c00715ed) (w 0x400b8c390492 0x1c3404001800e 0x5e00080170b1e 0x1c00086cf0341)) (q (w 0x8fc4b64017802e 0x5c4338386808f 0x52000c001002a 0x11462540178c7e) (w 0x2b4a00bc017002a 0x11600484f919a6 0x25cc00ac6350029 0x12e0048017000a)))) (q (q (q (w 0x1bdc3c38e3b1259 0x2dac1af86ab0f76 0x264c09d84d30036 0x30e4669896f12c2) (w 0x5c00280450096 0x218a000c001000e 0x2d8200bc861005a 0x30e40bb401b805a)) (q (w 0xb60048001120e 0x244c00280151215 0x24003802d0e42 0xec22c40018002) (w 0x2600080390046 0x2400b401590be 0xd3c27c8a690022 0xf401c80070d4a))) (q (q (w 0x4c000803f01ba 0xe40088014805b 0x11e200ac001007a 0xb5439c817100c6) (w 0xe43538a710ff6 0xfc06e803d06be 0x11600a80010032 0x1e6c0e2818d0111)) (q (w 0x6a424584670aaa 0x1f0c3a083631a2e 0x220419c83230e62 0x251c01b804f03a2) (w 0xf41af800712f2 0x5400c803f01ba 0x142c04c80410016 0x11402480010656))))) (q (q (q (q (w 0x25b485f897a8093 0x12c0af80428097 0x5400580450092 0x7c01884588087) (w 0x7e000803f001a 0x6a456b81c51355 0x1ebc3d2874113a6 0x7c34585870ed2)) (q (w 0x25b44c884d30022 0xd7c01c802f000e 0x6401f80dd007a 0x11402480430002) (w 0x220200ac0150016 0x268c01b84d3184e 0x54669801112d6 0xe400580490086))) (q (q (w 0x401f80dd007a 0xf401389288017 0x24aa005c00b0002 0x1c44b4015a11e) (w 0xc6000800b005e 0x10e2bc81d1121d 0x277c3e4868f18f1 0x10c0d840459476)) (q (w 0xf41af802f0062 0x64005803f01ba 0x30e412440438002 0x4005802f0086) (w 0x158c0e88a608093 0x37401e835f005e 0xc40058001007e 0x25b45a4897a8097)))) (q (q (q (w 0x6401f80dd0096 0x12e01880490002 0xb45c880510035 0xf41af802f000e) (w 0x12400080190016 0x9b200dc04b0062 0x8c408281b30202 0xf401c800d0012)) (q (w 0x1f4005402d8002 0x401789910062 0xb4430804912da 0x2540d9404d8036) (w 0xfc006800f006e 0x6c02689a50002 0xe5434483d2801f 0x202c3668c4f067e))) (q (q (w 0x161c0228ab10f02 0x3c3458c930ed2 0x6c4b6802d10c2 0xd7c00680070096) (w 0x6401f80dd007a 0xc400580490002 0xac7cb8862801b 0x12401f80dd0026)) (q (w 0xf400880090062 0x340218cd30072 0x24443e400f8002 0x334c0078635008e) (w 0x1a94008801f0086 0xbc0038049001a 0x2c000803d0072 0x30e400e891e801b)))))) (q (q (q (w 0x7c425891b002a 0x1c02080270012 0x401e835f005e 0xa2007c00d0016) (w 0x8c019803b072e 0x13e433f80170006 0x37401c832b0042 0x340058001007e)) (q (w 0x4e0188007001e 0x564b3863312d9 0x18cc4bd80fd1349 0x25cc33f8992802f) (w 0xbc0098015002e 0x2c000803f01ba 0x2e0128031001e 0x26944308c2f1105))) (q (q (w 0x163c001803512da 0x1c012800b0eae 0x34000803d06be 0x247a001c031001e) (w 0x24b409a86f107be 0x7c425886f185e 0x9c008891d0012 0x3c01880030d56)) (q (w 0xe401e835f001a 0x18d44bf40018002 0x44c24003800a 0x5f44d0863d000b) (w 0x1e31f8005800a 0x1c0028003130d 0x2863b0002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h92 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,Z816,(R u101 (R u65 Z1704 65) 101),Z2511⟩,⟨⟨Z247,(R Z3957 u120 120),Z247,Z247⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z2863⟩,⟨⟨Z484,Z4052,Z484,Z484⟩,(R u121 Z1265 121),(R Z2164 u122 122),Z3317⟩,⟨⟨Z613,Z4142,Z613,Z613⟩,Z1521,(R u62 Z2345 62),Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1773 36),Z2639⟩,⟨⟨Z300,Z3997,Z300,Z300⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z505,Z4071,Z505,Z505⟩,(R (R Z1336 u92 92) u122 122),Z2203,Z3375⟩,⟨⟨(R Z669 u69 69),(R Z4162 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1560,(R Z2381 u126 126),Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u52 (R u36 Z1830 36) 52),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,(R u85 Z1157 85),(R u36 Z2030 36),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z529 15),Z4090,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1391 u92 92) u123 123),Z2261,Z3458⟩,⟨(R u15 Z734 15),Z1597,(R u15 Z2401 15),Z3758⟩⟩,⟨⟨⟨Z139,Z3937,Z139,Z139⟩,Z985,(R u37 Z1906 37),Z2798⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,Z1213,(R u121 Z2100 121),Z3247⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,Z1501,(R u101 Z2317 101),Z3545⟩,⟨(R u15 Z784 15),Z1646,(R (R Z2458 u44 44) u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z820,(R u36 Z1727 36),Z2560⟩,⟨⟨(R Z270 u5 5),(R Z3982 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R u52 Z2872 52)⟩,⟨⟨Z491,Z4057,Z491,Z491⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z3322⟩,⟨⟨(R Z617 u92 92),Z4147,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1537,(R u62 Z2349 62),Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u20 20),Z1791,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z332,Z4001,Z332,Z332⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z512,(R Z4075 u120 120),Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2214,Z3401⟩,⟨Z694,(R u15 Z1565 15),(R u15 Z2386 15),Z3710⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),(R Z4020 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R (R Z2058 u100 100) u120 120),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z541,(R Z4096 u120 120),Z541,Z541⟩,(R u21 Z1449 21),(R Z2270 u100 100),Z3488⟩,⟨(R u15 Z743 15),(R Z1604 u79 79),Z2413,Z3762⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3943 u20 20),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1021,(R u37 Z1911 37),Z2811⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,Z1220,Z2112,(R Z3259 u123 123)⟩,⟨⟨(R Z587 u44 44),Z4127,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u62 Z1507 62),Z2329,Z3564⟩,⟨Z788,(R Z1655 u92 92),Z2467,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,Z1756,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,(R u21 Z1079 21),(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨⟨Z497,(R Z4061 u120 120),Z497,Z497⟩,Z1294,(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨(R u15 Z622 15),Z4151,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1548 u126 126),Z2362,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,(R Z1813 u100 100),(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨Z375,Z4006,Z375,Z375⟩,(R u21 Z1130 21),(R u36 Z2017 36),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R u15 Z517 15),Z4082,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1365 u28 28) u59 59),(R Z2221 u123 123),Z3433⟩,⟨Z718,Z1571,Z2390,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3929,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u65 Z443 65),(R Z4025 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,(R u85 Z1482 85),(R u37 Z2278 37),Z3501⟩,⟨(R u15 Z749 15),(R (R Z1629 u28 28) u64 64),Z2425,Z3773⟩⟩,⟨⟨⟨Z175,Z3947,Z175,Z175⟩,(R Z1038 u116 116),(R u101 Z1932 101),Z2824⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,(R Z1231 u120 120),(R (R Z2141 u44 44) u58 58),Z3296⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4133,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u62 Z1513 62),(R u62 Z2335 62),Z3572⟩,⟨Z792,Z1659,Z2480,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),Z2613⟩,⟨⟨Z291,Z3991,Z291,Z291⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z501,Z4066,Z501,Z501⟩,(R Z1313 u58 58),(R Z2196 u59 59),Z3337⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,(R u15 Z1556 15),Z2373,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3914 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R u36 Z1822 36),(R u52 Z2658 52)⟩,⟨⟨Z401,(R Z4010 u120 120),Z401,Z401⟩,(R u21 Z1141 21),Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1381,Z2253,Z3439⟩,⟨Z722,Z1584,(R u15 Z2395 15),Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,(R u101 Z1898 101),(R u62 Z2770 62)⟩,⟨⟨(R u65 Z450 65),(R Z4029 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R u57 Z2076 57),Z3239⟩,⟨⟨(R Z560 u79 79),Z4118,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1490 85),(R u101 Z2310 101),Z3521⟩,⟨(R u15 Z780 15),Z1636,Z2435,Z3820⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,(R u21 Z1046 21),(R u101 Z1936 101),Z2851⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,(R u57 Z1242 57),Z2147,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨Z600,(R Z4137 u120 120),Z600,Z600⟩,Z1517,(R u62 Z2341 62),Z3579⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2485,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,Z817,Z1712,(R u121 Z2516 121)⟩,⟨⟨Z261,Z3958,Z261,Z261⟩,(R u85 Z1061 85),(R u101 Z1941 101),(R u52 Z2865 52)⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z3318⟩,⟨⟨(R Z614 u92 92),Z4143,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1527,(R u62 Z2346 62),Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3899,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R u36 Z1774 36),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u15 Z305 15),Z3998,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,(R (R Z1337 u92 92) u122 122),Z2205,Z3378⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4164 u120 120),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1561 15),Z2382,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3921,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u52 (R u36 Z1834 36) 52),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),(R Z4017 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),Z2031,(R Z3155 u126 126)⟩,⟨⟨(R u15 Z530 15),Z4092,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1392 u92 92) u123 123),Z2262,Z3463⟩,⟨(R u15 Z736 15),(R Z1600 u79 79),(R u15 Z2402 15),Z3759⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z988,(R u37 Z1907 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z463,Z4035,Z463,Z463⟩,Z1214,(R u121 Z2102 121),Z3251⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,Z1503,(R u101 Z2320 101),Z3546⟩,⟨(R u15 Z785 15),Z1647,(R Z2459 u64 64),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,Z821,Z1729,Z2586⟩,⟨⟨(R Z272 u5 5),Z3983,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u37 Z1960 37),Z2875⟩,⟨⟨Z492,Z4058,Z492,Z492⟩,(R u121 Z1280 121),Z2170,Z3323⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1538,Z2351,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3903,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1808,(R Z2646 u123 123)⟩,⟨⟨Z333,Z4002,Z333,Z333⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u15 Z513 15),Z4076,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1341,(R Z2217 u123 123),Z3412⟩,⟨Z697,Z1566,Z2387,Z3712⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),(R Z4021 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),(R (R Z2060 u100 100) u120 120),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,(R u21 Z1461 21),(R Z2271 u100 100),Z3491⟩,⟨(R u15 Z745 15),Z1606,Z2414,Z3763⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3944,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1027,(R u37 Z1913 37),Z2814⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,Z1222,Z2117,(R Z3260 u123 123)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4129 u120 120),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u62 Z1510 62),Z2330,Z3566⟩,⟨Z789,Z1656,Z2468,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),Z1757,(R Z2592 u122 122)⟩,⟨⟨Z288,Z3987,Z288,Z288⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨(R Z643 u5 5),Z4153,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1550 u126 126),Z2366,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R Z1814 u100 100),(R u52 Z2652 52)⟩,⟨⟨Z378,Z4007,Z378,Z378⟩,(R u21 Z1131 21),Z2019,Z3105⟩,⟨⟨(R u15 Z518 15),Z4083,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u28 28) u59 59),(R Z2222 u123 123),Z3434⟩,⟨Z719,(R u15 Z1572 15),(R u15 Z2391 15),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,(R u101 Z1894 101),(R u62 Z2764 62)⟩,⟨⟨(R u65 Z446 65),(R Z4026 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1180,(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z554,Z4115,Z554,Z554⟩,(R u85 Z1484 85),(R u37 Z2281 37),Z3505⟩,⟨Z777,(R Z1630 u64 64),(R Z2430 u79 79),Z3810⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1933 101),Z2829⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,(R Z1232 u120 120),(R Z2142 u58 58),Z3297⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,Z1514,Z2336,Z3574⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2482,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,(R u85 (R u65 Z862 65) 85),(R Z1762 u100 100),Z2632⟩,⟨⟨Z293,Z3992,Z293,Z293⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,(R (R Z1314 u28 28) u58 58),Z2198,Z3339⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4157,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1557,(R Z2376 u126 126),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,(R u21 Z1142 21),Z2026,(R u57 Z3117 57)⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,Z1384,Z2255,Z3445⟩,⟨Z723,Z1586,(R u15 Z2398 15),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R u101 Z1901 101),(R u62 Z2771 62)⟩,⟨⟨Z455,(R (R Z4030 u20 20) u120 120),Z455,Z455⟩,Z1197,(R u57 Z2080 57),Z3241⟩,⟨⟨(R Z563 u79 79),Z4119,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u85 Z1493 85),(R u101 Z2311 101),Z3522⟩,⟨(R u15 Z781 15),Z1640,Z2439,Z3823⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3953,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1048 21),(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨Z479,Z4049,Z479,Z479⟩,(R u57 Z1245 57),Z2152,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨Z604,Z4138,Z604,Z604⟩,(R u62 Z1518 62),Z2342,Z3598⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2486,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,(R u36 Z1723 36),Z2537⟩,⟨⟨Z262,Z3960,Z262,Z262⟩,(R u85 Z1062 85),Z1957,(R u52 Z2866 52)⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,(R u121 Z1271 121),(R Z2167 u122 122),Z3319⟩,⟨⟨(R Z615 u92 92),(R Z4144 u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1529,Z2347,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3900 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1782,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u15 Z308 15),Z3999,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3052⟩,⟨⟨Z507,Z4073,Z507,Z507⟩,(R (R Z1338 u92 92) u122 122),Z2209,Z3380⟩,⟨⟨Z671,Z4166,Z671,Z671⟩,Z1562,Z2383,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3922 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z953,(R u52 (R u36 Z1837 36) 52),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z411 1),(R Z4018 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),Z2046,(R u62 Z3178 62)⟩,⟨⟨(R u15 Z531 15),Z4093,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1393 u123 123),Z2265,Z3465⟩,⟨(R u15 Z737 15),(R Z1602 u79 79),Z2409,Z3760⟩⟩,⟨⟨⟨Z146,Z3941,Z146,Z146⟩,Z1016,(R u37 Z1908 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,Z1216,(R u121 Z2106 121),Z3252⟩,⟨⟨Z576,Z4125,Z576,Z576⟩,(R u62 Z1504 62),(R u101 Z2322 101),Z3550⟩,⟨(R u15 Z786 15),Z1648,(R (R Z2460 u44 44) u64 64),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,Z822,Z1737,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨Z495,Z4059,Z495,Z495⟩,Z1282,Z2183,Z3325⟩,⟨⟨(R u15 Z619 15),Z4149,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1540,Z2356,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3904,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1810,(R u52 Z2648 52)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4003,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1128,Z2011,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,(R (R Z1363 u28 28) u59 59),(R Z2219 u123 123),Z3417⟩,⟨Z701,(R u15 Z1569 15),Z2388,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,Z968,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z440 65),(R Z4023 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1169 85),(R (R Z2062 u100 100) u120 120),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z546,Z4098,Z546,Z546⟩,(R u85 Z1475 85),(R Z2273 u100 100),Z3498⟩,⟨(R u15 Z746 15),Z1609,Z2416,Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3945,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1036 u92 92),(R u37 Z1915 37),Z2815⟩,⟨⟨Z471,Z4041,Z471,Z471⟩,Z1225,(R (R Z2138 u44 44) u58 58),(R Z3262 u123 123)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4130,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1511,(R u62 Z2332 62),Z3569⟩,⟨Z790,(R Z1657 u92 92),Z2473,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),Z1758,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z289,Z3988,Z289,Z289⟩,(R u21 Z1081 21),(R u37 Z1974 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨Z650,(R Z4154 u120 120),Z650,Z650⟩,Z1553,Z2368,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,Z925,(R Z1815 u100 100),(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,(R u21 Z1133 21),Z2020,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u15 Z519 15),Z4084,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1367 u59 59),Z2250,Z3436⟩,⟨Z720,Z1580,(R u15 Z2392 15),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,(R u101 Z1895 101),(R u62 Z2767 62)⟩,⟨⟨(R u65 Z447 65),(R Z4027 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z558,Z4116,Z558,Z558⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3517⟩,⟨(R u15 Z778 15),(R (R Z1631 u28 28) u64 64),(R Z2432 u79 79),Z3816⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1934 101),Z2849⟩,⟨⟨Z475,Z4045,Z475,Z475⟩,Z1235,(R (R Z2143 u44 44) u58 58),Z3300⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,(R u62 Z1515 62),(R u62 Z2339 62),Z3575⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2483,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),Z1765,Z2633⟩,⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,Z1322,Z2200,Z3341⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4160,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1558,(R Z2378 u126 126),Z3668⟩⟩,⟨⟨⟨Z87,Z3917,Z87,Z87⟩,Z930,(R u36 Z1825 36),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,(R u21 Z1144 21),(R u36 Z2028 36),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z524 15),Z4088,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1389 u92 92) u123 123),Z2256,Z3454⟩,⟨(R u15 Z730 15),Z1588,Z2399,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R u62 Z2773 62)⟩,⟨⟨Z459,(R Z4031 u20 20),Z459,Z459⟩,Z1202,(R u121 Z2093 121),Z3245⟩,⟨⟨(R Z564 u79 79),(R Z4120 u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1496,(R u101 Z2313 101),Z3524⟩,⟨(R u15 Z782 15),Z1641,(R (R Z2456 u44 44) u64 64),Z3825⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3954,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1052 21),(R u101 Z1938 101),(R Z2856 u120 120)⟩,⟨⟨Z480,Z4050,Z480,Z480⟩,(R u57 Z1248 57),Z2154,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z606,Z4140,Z606,Z606⟩,(R u62 Z1519 62),(R u62 Z2343 62),Z3613⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),Z2487,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z819,(R u36 Z1726 36),Z2541⟩,⟨⟨(R Z268 u5 5),(R Z3981 u20 20),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1066 85),Z1958,Z2869⟩,⟨⟨Z489,Z4056,Z489,Z489⟩,(R u121 Z1274 121),(R Z2168 u122 122),Z3321⟩,⟨⟨(R Z616 u92 92),Z4145,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1532,(R u62 Z2348 62),Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1785,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u15 Z309 15),Z4000,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z509,Z4074,Z509,Z509⟩,(R Z1339 u122 122),Z2211,Z3395⟩,⟨Z687,(R u15 Z1563 15),Z2385,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,Z956,(R (R u36 Z1840 36) u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z429,(R Z4019 u20 20),Z429,Z429⟩,(R u85 Z1166 85),Z2052,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z532,(R Z4095 u120 120),Z532,Z532⟩,Z1447,Z2268,Z3467⟩,⟨(R u15 Z740 15),(R Z1603 u79 79),Z2411,Z3761⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3942,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1018,(R u37 Z1909 37),Z2806⟩,⟨⟨Z466,Z4037,Z466,Z466⟩,Z1219,(R u121 Z2109 121),(R Z3258 u123 123)⟩,⟨⟨(R Z586 u28 28),Z4126,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1506,Z2325,Z3563⟩,⟨(R u15 Z787 15),(R Z1653 u92 92),(R (R Z2461 u44 44) u64 64),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1755,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z285,Z3985,Z285,Z285⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1288,Z2188,Z3326⟩,⟨⟨(R u15 Z621 15),(R Z4150 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1543,Z2359,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,Z1811,(R u52 Z2649 52)⟩,⟨⟨Z372,Z4004,Z372,Z372⟩,Z1129,(R u36 Z2016 36),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z516,Z4081,Z516,Z516⟩,(R (R Z1364 u28 28) u59 59),(R Z2220 u123 123),Z3432⟩,⟨Z717,(R u15 Z1570 15),(R u15 Z2389 15),Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3927,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),(R Z4024 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),(R (R Z2063 u100 100) u120 120),Z3211⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R u85 Z1481 85),(R Z2274 u100 100),Z3500⟩,⟨(R u15 Z747 15),(R (R Z1628 u28 28) u64 64),Z2420,Z3769⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R (R Z1037 u92 92) u116 116),Z1931,Z2823⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,(R Z1230 u120 120),(R (R Z2140 u44 44) u58 58),(R Z3263 u123 123)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4132,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1512,Z2333,Z3570⟩,⟨Z791,(R Z1658 u92 92),Z2479,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),Z2594⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,(R u21 Z1083 21),Z1983,(R u121 Z2939 121)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z651,(R Z4155 u120 120),Z651,Z651⟩,Z1554,Z2370,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3911,(R u65 Z69 65),(R u65 Z69 65)⟩,Z927,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z400,(R Z4009 u120 120),Z400,Z400⟩,(R u21 Z1140 21),(R u36 Z2022 36),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,Z1378,Z2252,Z3437⟩,⟨Z721,Z1583,Z2394,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3932,(R u65 Z125 65),(R u65 Z125 65)⟩,Z979,(R u101 Z1896 101),(R u62 Z2768 62)⟩,⟨⟨(R u65 Z449 65),(R Z4028 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1191,(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4117,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u85 Z1488 85),(R u101 Z2304 101),Z3519⟩,⟨(R u15 Z779 15),(R (R Z1632 u28 28) u64 64),(R Z2434 u79 79),Z3817⟩⟩,⟨⟨⟨Z181,Z3951,Z181,Z181⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1935 101),Z2850⟩,⟨⟨Z476,(R Z4046 u120 120),Z476,Z476⟩,(R u57 Z1239 57),Z2145,Z3309⟩,⟨⟨Z598,Z4136,Z598,Z598⟩,(R u62 Z1516 62),Z2340,Z3578⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2484,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2636⟩,⟨⟨(R Z298 u69 69),Z3996,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,Z1331,Z2201,Z3352⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4161,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u15 Z1559 15),(R Z2379 u126 126),Z3670⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z932,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z404,Z4015,Z404,Z404⟩,(R u85 Z1156 85),(R u36 Z2029 36),(R u121 Z3143 121)⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,(R (R Z1390 u92 92) u123 123),Z2259,Z3456⟩,⟨(R u15 Z731 15),Z1592,(R u15 Z2400 15),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3936 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,Z1905,Z2776⟩,⟨⟨Z460,(R Z4033 u20 20),Z460,Z460⟩,(R Z1205 u20 20),(R u121 Z2096 121),Z3246⟩,⟨⟨Z565,Z4121,Z565,Z565⟩,Z1500,(R u101 Z2316 101),Z3525⟩,⟨(R u15 Z783 15),Z1642,(R Z2457 u44 44),Z3829⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3955,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2862⟩,⟨⟨Z481,Z4051,Z481,Z481⟩,(R u57 Z1251 57),Z2158,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R Z612 u92 92),Z4141,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u62 Z1520 62),Z2344,Z3614⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),Z2488,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
