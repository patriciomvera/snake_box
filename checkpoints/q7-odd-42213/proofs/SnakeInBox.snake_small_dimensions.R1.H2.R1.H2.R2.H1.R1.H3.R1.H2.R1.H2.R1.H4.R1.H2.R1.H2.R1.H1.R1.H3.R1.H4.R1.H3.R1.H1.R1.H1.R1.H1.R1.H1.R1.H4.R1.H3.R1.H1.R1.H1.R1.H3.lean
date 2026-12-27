import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2746917 : Store4 := (node (node (node (node (node (lf 57349) (lf 810742502202318980) (lf 7449731143) (lf 1859763)) (node (lf 11342585993) (lf 15906218125) (lf 122060220809366) (lf 3211535)) (node (lf 99516339626131) (lf 1396149973036711974) (lf 12913288357382577635406) (lf 3277119)) (node (lf 14698373275) (lf 55531042021381) (lf 130857387704486) (lf 3506535))) (node (node (lf 11074084997) (lf 96218610196615) (lf 1712335) (lf 16846119099)) (node (lf 113809185431687) (lf 11745419407) (lf 9224371956933029675162) (lf 3375385)) (node (lf 30238247673875) (lf 101717107875993) (lf 17114587343) (lf 3293511)) (node (lf 14966595739) (lf 1468229558850871302) (lf 16980484269) (lf 3391859))) (node (node (lf 9597689991) (lf 10920940892388331929636) (lf 5704933395) (lf 1720444884026638398)) (node (lf 7674638256168252833928) (lf 11879702673) (lf 105181121531399715726917660) (lf 3211559)) (node (lf 100615582834823) (lf 483357) (lf 1153045214430625952) (lf 3490133)) (node (lf 6509830173) (lf 647245) (lf 17114718383) (lf 3539325))) (node (node (lf 22541666164741) (lf 1433773) (lf 1531270608053633044) (lf 3252619)) (node (lf 46731190509587) (lf 12550856883) (lf 139103053717661) (lf 3178801)) (node (lf 1261025489527685128) (lf 69823216705591) (lf 125909316706469) (lf 3375457)) (node (lf 55528357437477) (lf 7315628109) (lf 140753462198448) (lf 116560312827956)))) (node (node (node (lf 1204359) (lf 30239724216359) (lf 14966972615) (lf 8523849851)) (node (lf 95118293082253) (lf 4228259887) (lf 1794139) (lf 3457297)) (node (lf 99516339658901) (lf 11437260579116744491030) (lf 123710025162959) (lf 3440961)) (node (lf 6241361933) (lf 15369609413) (lf 57731273498665) (lf 3228009))) (node (node (lf 11074183301) (lf 127004935774343) (lf 15101206733) (lf 141304224768221)) (node (lf 13892706439) (lf 8781505959783715618958) (lf 53332555816989) (lf 3490073)) (node (lf 47832447000599) (lf 101717040758936) (lf 53332690051105) (lf 3244363)) (node (lf 12819062927) (lf 15503909063) (lf 1135037413527748780) (lf 3449251))) (node (node (lf 11208351879) (lf 101716168335525) (lf 14430150867) (lf 1153061709118423230)) (node (lf 5570224147) (lf 11879653521) (lf 123709890977949) (lf 3408169)) (node (lf 14429642899) (lf 1024053) (lf 15436906723) (lf 3424599)) (node (lf 6509830161) (lf 1695949) (lf 131407143362735) (lf 3441023))) (node (node (lf 84122371432583) (lf 1417261) (lf 120960574963908) (lf 3326211)) (node (lf 46731190542357) (lf 3557187621) (lf 9298167940976811344028) (lf 3375413)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 129757741613220) (lf 3514795)) (node (lf 55528357404677) (lf 14832738501) (lf 140753327751344) (lf 123159530176596)))) (node (node (node (lf 2483101701) (lf 56628540153895) (lf 16040714383) (lf 8523833403)) (node (lf 918828891648401540) (lf 4228243471) (lf 6376087635) (lf 3522835)) (node (lf 117110136316053) (lf 105015642742935) (lf 15101321423) (lf 3547567)) (node (lf 88521223348365) (lf 15369543813) (lf 68726792429645) (lf 3309933))) (node (node (lf 1105927) (lf 819750800968704134) (lf 14027432081) (lf 140754468946156)) (node (lf 82208726765350394861289480) (lf 3288719377) (lf 68725987057749) (lf 3244315)) (node (lf 10256777027746147745798) (lf 1007675) (lf 1585320401457250336) (lf 3178833)) (node (lf 999903581619568790) (lf 127008023044231) (lf 69826438094895) (lf 3309947))) (node (node (lf 13356032135) (lf 97318121808009) (lf 14430134419) (lf 141304359002337)) (node (lf 14161191059) (lf 3959857203) (lf 123709890928845) (lf 3522857)) (node (lf 14429905047) (lf 8389042205) (lf 59930430971941) (lf 3359067)) (node (lf 10805780625) (lf 1679437) (lf 16040960209) (lf 123154966773776))) (node (node (lf 11342520455) (lf 368677) (lf 120960574849172) (lf 3457285)) (node (lf 46731190509573) (lf 101716973625493) (lf 53332690034775) (lf 3522869)) (node (lf 828750302635278472) (lf 17114325175) (lf 57731273252903) (lf 3424613)) (node (lf 10773348927599370608644) (lf 14832738445) (lf 811091) (lf 1835104)))) (node (node (node (lf 4630814725) (lf 56628540137479) (lf 53331750395921) (lf 16980599003)) (node (lf 1216014781417381894) (lf 12819243183) (lf 16846135515) (lf 3227927)) (node (lf 117110136283269) (lf 855785096552431766) (lf 17114587355) (lf 3342661)) (node (lf 990878240020267148) (lf 56630687948871) (lf 16980484325) (lf 3309935))) (node (node (lf 1543626759) (lf 22542605918217) (lf 15101206673) (lf 2089087)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 68725987057693) (lf 3522845)) (node (lf 118207768879251) (lf 12550824091) (lf 1013431976714698912) (lf 3375445)) (node (lf 1318945) (lf 114362498449544) (lf 17114718439) (lf 3416479))) (node (node (lf 22541129293831) (lf 828759099802173576) (lf 51132995510293) (lf 3162371)) (node (lf 1220629) (lf 11289668611578937106450) (lf 123709890863261) (lf 3260715)) (node (lf 18143619768341) (lf 8523341883) (lf 13134568226422340206628) (lf 3211615)) (node (lf 123705863938201) (lf 5436448781) (lf 17248919761) (lf 116558702215196))) (node (node (lf 10268778629) (lf 11879686285) (lf 1540282755446358038) (lf 3178761)) (node (lf 83418980840616371454885892) (lf 99517749035156) (lf 69825498701903) (lf 3473719)) (node (lf 1270064576834265106) (lf 516129) (lf 13208364209916567371814) (lf 3359079)) (node (lf 125905424130181) (lf 5436465223) (lf 2056419) (lf 2080894))))) (node (node (node (node (lf 155653) (lf 1026915284316102788) (lf 7449862223) (lf 1728691)) (node (lf 11342651529) (lf 1062946280693858444) (lf 118211594469526) (lf 3293455)) (node (lf 117108525670547) (lf 1396149973036711958) (lf 123710025195735) (lf 3350935)) (node (lf 1286173) (lf 1459212463857246212) (lf 127008761233574) (lf 3539303))) (node (node (lf 13221568645) (lf 127005338443943) (lf 14027448465) (lf 2072701)) (node (lf 11745239183) (lf 16040452263) (lf 1810525) (lf 3408153)) (node (lf 47830433718291) (lf 101716973658265) (lf 9371954918371161194702) (lf 3342663)) (node (lf 10805764239) (lf 14430101703) (lf 15906480301) (lf 3506547))) (node (node (lf 10134560903) (lf 10920940888539839889416) (lf 6107619411) (lf 14093884496544365527102)) (node (lf 1204243) (lf 97318390276241) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 118207768879239) (lf 1024059) (lf 1859683) (lf 3539285)) (node (lf 2214797329) (lf 745549) (lf 16040714415) (lf 3359103))) (node (node (lf 22541666230281) (lf 1532077) (lf 12544200348022960848916) (lf 3260675)) (node (lf 46732801122323) (lf 12282388627) (lf 139103053652125) (lf 3211569)) (node (lf 1261025489527668744) (lf 69823216672815) (lf 129757741859012) (lf 3408225)) (node (lf 55528894308389) (lf 14027432133) (lf 130857723101360) (lf 1474612)))) (node (node (node (lf 9798992004) (lf 25841275035655) (lf 16040714439) (lf 8389615707)) (node (lf 112710479126669) (lf 7449485359) (lf 6376104027) (lf 3490065)) (node (lf 117108525703317) (lf 101717107957927) (lf 140202833862871) (lf 3473729)) (node (lf 85837127537679366701088780) (lf 13758931077) (lf 197919140266084) (lf 3309929))) (node (node (lf 13221666949) (lf 100617059360903) (lf 1712333) (lf 139105067180253)) (node (lf 13892968591) (lf 1450033) (lf 68725718605909) (lf 3522841)) (node (lf 47832446984211) (lf 101716906541208) (lf 53332689952801) (lf 3260747)) (node (lf 14966546575) (lf 14430036103) (lf 1957999) (lf 3187075))) (node (node (lf 13355835527) (lf 92919941079177) (lf 14698586323) (lf 1153061708313116862)) (node (lf 82814444134824463330082835) (lf 797232803100295312) (lf 139103053766869) (lf 3424553)) (node (lf 118209782145171) (lf 368669) (lf 1876069) (lf 3473751)) (node (lf 10805813401) (lf 1794253) (lf 140203773255855) (lf 3506559))) (node (node (lf 9731907719) (lf 3288703013) (lf 120960574963860) (lf 3350935)) (node (lf 29138736029701) (lf 29140480991253) (lf 9298167940976811278492) (lf 3391797)) (node (lf 720660063086346376) (lf 17114325179) (lf 1892455) (lf 3539297)) (node (lf 55528894275589) (lf 15906480325) (lf 1007715) (lf 1736788)))) (node (node (node (lf 4630585349) (lf 56627600613383) (lf 8781650092566125265038) (lf 8255135803)) (node (lf 918828892453732493) (lf 7449600047) (lf 8255168603) (lf 3178773)) (node (lf 99516339626117) (lf 855785096552530086) (lf 17114603743) (lf 3178821)) (node (lf 720662262378037388) (lf 125908377182341) (lf 68726792429613) (lf 3342701))) (node (node (lf 1543577607) (lf 1035923583082487942) (lf 1843409) (lf 140754468946140)) (node (lf 82209907429036952849072140) (lf 3288703017) (lf 53332555767837) (lf 3277083)) (node (lf 10256777044238822162438) (lf 4228341811) (lf 1585320401323032608) (lf 3211601)) (node (lf 999903581619568782) (lf 1035945575865442438) (lf 1648386740300070990) (lf 3342715))) (node (node (lf 7305658333200028598407) (lf 828759099802173604) (lf 14698569875) (lf 17249067233)) (node (lf 10403111059) (lf 3557187603) (lf 139103322218709) (lf 3162411)) (node (lf 118209782145159) (lf 11658900732827557789724) (lf 57731139018789) (lf 3391835)) (node (lf 15100813465) (lf 5436448837) (lf 17248936145) (lf 1179664))) (node (node (lf 84122371432581) (lf 368653) (lf 1761367) (lf 3514795)) (node (lf 46732801187861) (lf 101167217918116) (lf 69825498701915) (lf 3359031)) (node (lf 828750302635262088) (lf 17114325167) (lf 61029808365639) (lf 3457381)) (node (lf 99517413531813) (lf 15906480269) (lf 811059) (lf 1867876)))) (node (node (node (lf 78582687194285503361908741) (lf 10846928735012546469894) (lf 1513262256791076940) (lf 16980598971)) (node (lf 1216014783430647814) (lf 11879702671) (lf 14832853147) (lf 3277079)) (node (lf 6641530511650192507012) (lf 855784546461073558) (lf 140202699579599) (lf 3162439)) (node (lf 990879889489035404) (lf 56630151012359) (lf 15906676941) (lf 3342703))) (node (node (lf 2617434119) (lf 57727649128487) (lf 1728595) (lf 1720444884832075870)) (node (lf 7674638247921714299016) (lf 11215841098488869093392) (lf 68725718556749) (lf 3178789)) (node (lf 10268893319) (lf 16845856923) (lf 1153045214564941984) (lf 3391829)) (node (lf 2214830105) (lf 13289160840) (lf 16040911055) (lf 3441021))) (node (node (lf 22541666164743) (lf 828759099802157192) (lf 1531274456545771588) (lf 3187075)) (node (lf 15944596496403) (lf 12282405043) (lf 139103322218653) (lf 3309867)) (node (lf 13745439023113) (lf 4228309039) (lf 13134550210374361710628) (lf 3277151)) (node (lf 123705863938193) (lf 6241755205) (lf 17248919729) (lf 123155772080156))) (node (node (lf 11342520453) (lf 15906250925) (lf 1540278906820018198) (lf 3227913)) (node (lf 86321931657363) (lf 101167217803412) (lf 69825364451415) (lf 3506487)) (node (lf 10537361555) (lf 175926021586976) (lf 13208337187768711561254) (lf 3408231)) (node (lf 99517413499013) (lf 6376005711) (lf 2056403) (lf 99517413499013))))) (node (node (node (node (lf 141838207991812) (lf 1026919682631049348) (lf 14027448519) (lf 137454121795762)) (node (lf 9887797121271134789636) (lf 1433647) (lf 122060220711062) (lf 3326223)) (node (lf 117110136283283) (lf 1396146124410372118) (lf 140202833862875) (lf 3375425)) (node (lf 2214830101) (lf 1459221259950268420) (lf 130857387475110) (lf 3178857))) (node (node (lf 11074117765) (lf 100616656707719) (lf 15101206735) (lf 8389501021)) (node (lf 13892722831) (lf 12819226767) (lf 53332555817045) (lf 3424537)) (node (lf 30238247673863) (lf 101717040857256) (lf 1843297) (lf 3162443)) (node (lf 12819112087) (lf 15503843527) (lf 139104127590605) (lf 3539315))) (node (node (lf 11208302727) (lf 10920940892388331929608) (lf 5839151123) (lf 1153061709118554334)) (node (lf 1543675923) (lf 11879686313) (lf 123709890978005) (lf 3326247)) (node (lf 118209782161559) (lf 434221) (lf 6913040483) (lf 3359063)) (node (lf 53328528744465) (lf 745551) (lf 140203773452495) (lf 3383707))) (node (node (lf 9739988966106397196292) (lf 1532079) (lf 1531274456545656852) (lf 3293443)) (node (lf 15944596496389) (lf 12550824083) (lf 9298167940976811344076) (lf 3326257)) (node (lf 101715094462601) (lf 11732696719070832541742) (lf 129757741858980) (lf 3440993)) (node (lf 55528088969221) (lf 14832771277) (lf 1153052362329948336) (lf 139650057355316)))) (node (node (node (lf 1089541) (lf 56628003282983) (lf 13893165199) (lf 8389615675)) (node (lf 112710479093893) (lf 4228243495) (lf 6241869907) (lf 3522833)) (node (lf 99516071190661) (lf 105015777091751) (lf 15101321431) (lf 3506497)) (node (lf 88521223397525) (lf 15369674949) (lf 197919140266024) (lf 3342697))) (node (node (lf 13221798021) (lf 127005875364007) (lf 14027432081) (lf 141304224653533)) (node (lf 927837190414786694) (lf 3288719401) (lf 51133398294557) (lf 3162395)) (node (lf 47832446984199) (lf 516155) (lf 1585320401457348688) (lf 3293515)) (node (lf 855771900466610318) (lf 15503777927) (lf 69826438291535) (lf 3219847))) (node (node (lf 11208417415) (lf 101716705222823) (lf 14295916691) (lf 1148555359906676926)) (node (lf 10134659219) (lf 1466419) (lf 121510733455517) (lf 3457321)) (node (lf 12282159239) (lf 1024045) (lf 55531981545509) (lf 3490135)) (node (lf 10805813393) (lf 1794255) (lf 1144045712428351662) (lf 3539327))) (node (node (lf 92919001325703) (lf 401453) (lf 117112082825364) (lf 3416479)) (node (lf 46730922074117) (lf 3557072917) (lf 9298167940976408625308) (lf 3473717)) (node (lf 828750302635278484) (lf 12819292335) (lf 61029942616135) (lf 3375461)) (node (lf 10773132750418941878276) (lf 13758931085) (lf 1007699) (lf 1753174)))) (node (node (node (lf 2483200005) (lf 30239724199943) (lf 1712209) (lf 13946306041455445753914)) (node (lf 918828892453707908) (lf 91277957943850287122137102) (lf 104576584825608357357961242) (lf 3277077)) (node (lf 117108525670533) (lf 855785096552530070) (lf 140202699612375) (lf 3227973)) (node (lf 990879889489084564) (lf 1026937276964839556) (lf 1639370194458083372) (lf 3211631))) (node (node (lf 2617319431) (lf 1035927981531652230) (lf 15101206673) (lf 139105000063196)) (node (lf 82209907429036952849072136) (lf 26941055115281) (lf 68725987057741) (lf 3293467)) (node (lf 10268893331) (lf 12819325083) (lf 141302345490653) (lf 3244369)) (node (lf 999903581619536014) (lf 13960265924) (lf 1648378493358686254) (lf 3375485))) (node (node (lf 1122313) (lf 792726454291169416) (lf 981902380739747986) (lf 17249050849)) (node (lf 14161240211) (lf 3959873587) (lf 123709890928797) (lf 3195179)) (node (lf 7896026202252887867526) (lf 1564735) (lf 59930162274341) (lf 3178845)) (node (lf 15100813457) (lf 6241787981) (lf 17248936113) (lf 1245208))) (node (node (lf 9731907717) (lf 892973) (lf 52232641372183) (lf 3547567)) (node (lf 46732801122309) (lf 101167217918100) (lf 53332690001999) (lf 3408183)) (node (lf 1270046982634954770) (lf 1144019321196298414) (lf 61029808136231) (lf 3506533)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 679987) (lf 1884262)))) (node (node (node (lf 9463472261) (lf 10847144907794660253702) (lf 1513254010252525584) (lf 17114816731)) (node (lf 9731956871) (lf 16040468655) (lf 14967070875) (lf 3293463)) (node (lf 7822122132367603810436) (lf 101717107974313) (lf 14967038159) (lf 3211591)) (node (lf 10805797007) (lf 56630687883271) (lf 15906676909) (lf 3482023))) (node (node (lf 4764917767) (lf 57727649128457) (lf 5839167571) (lf 1720444884832075838)) (node (lf 7674638256168252850316) (lf 97318524493969) (lf 51132995575837) (lf 3227941)) (node (lf 12282175639) (lf 1126004372998078618) (lf 9445746397716005126304) (lf 3424597)) (node (lf 53328528777241) (lf 13960265864) (lf 16040911023) (lf 3473789))) (node (node (lf 13745036271621) (lf 385069) (lf 12544200348022960848916) (lf 3195139)) (node (lf 29138736029715) (lf 12550840499) (lf 139103053717709) (lf 3326251)) (node (lf 1261025489527685140) (lf 8523341879) (lf 13134568224772871192612) (lf 3318163)) (node (lf 1008894837687255184) (lf 7315497029) (lf 17248690353) (lf 1277980))) (node (node (lf 92919001391241) (lf 11611185293) (lf 1540282755446259734) (lf 3326217)) (node (lf 99516071190675) (lf 1499191) (lf 69825364418639) (lf 3522871)) (node (lf 12550643867) (lf 1613893) (lf 13208364209916567142438) (lf 3424615)) (node (lf 125906229502117) (lf 7449747535) (lf 2056371) (lf 125906229502117))))) (node (node (node (node (lf 1106053) (lf 1368103) (lf 16040730831) (lf 2056315)) (node (lf 86321394720901) (lf 3288719399) (lf 999917328870719638) (lf 3440913)) (node (lf 86321931657349) (lf 1396149973036613654) (lf 15101321435) (lf 3408193)) (node (lf 6241361941) (lf 14295867589) (lf 1071983720075411622) (lf 3211625))) (node (node (lf 13221601413) (lf 127005875314855) (lf 14027448465) (lf 1711436586065690716)) (node (lf 11745222791) (lf 16040583343) (lf 68725987057755) (lf 3473689)) (node (lf 47830433718279) (lf 101717040857240) (lf 53332690051153) (lf 3195211)) (node (lf 12819112079) (lf 13893165191) (lf 139104127590573) (lf 3252619))) (node (node (lf 13355786375) (lf 10920940892388331913224) (lf 6107586579) (lf 1153061709118554302)) (node (lf 1812127763) (lf 11879686289) (lf 139103322218715) (lf 3375401)) (node (lf 12282159251) (lf 434205) (lf 15504023779) (lf 3408215)) (node (lf 6509830169) (lf 181425459019852) (lf 140203773452463) (lf 3408255))) (node (node (lf 9740061023700435124228) (lf 12483674284) (lf 121510330671253) (lf 3318163)) (node (lf 29139004497941) (lf 1482805) (lf 8265136760400524181660) (lf 3227955)) (node (lf 101715094446217) (lf 12819325111) (lf 125909249589412) (lf 3490145)) (node (lf 55528894341157) (lf 15906513101) (lf 140753461969072) (lf 1490998)))) (node (node (node (lf 1409359877) (lf 30239321546759) (lf 16040845519) (lf 8523833435)) (node (lf 112711552966797) (lf 7449468967) (lf 8255152219) (lf 3391763)) (node (lf 117108257235077) (lf 101717107859607) (lf 140202833862863) (lf 3522881)) (node (lf 121506572230797) (lf 14295801989) (lf 1941613) (lf 3178861))) (node (node (lf 7231862348606289805445) (lf 127005875298439) (lf 15101206733) (lf 1153060609606910172)) (node (lf 44533509398537) (lf 26941189333009) (lf 53332555767885) (lf 3195163)) (node (lf 10256632912558071889926) (lf 483355) (lf 1585320401457348640) (lf 3342667)) (node (lf 999887088542466190) (lf 127008023109831) (lf 69826438291503) (lf 3277179))) (node (node (lf 13355901063) (lf 101716168335497) (lf 14698602707) (lf 17249067261)) (node (lf 10403094675) (lf 3691421747) (lf 139103053766813) (lf 3506473)) (node (lf 14429642887) (lf 1024029) (lf 59930430971973) (lf 3539287)) (node (lf 15100813469) (lf 14631420108) (lf 17248936173) (lf 85771570872336))) (node (node (lf 10268778631) (lf 7315267629) (lf 990909030104334484) (lf 3449251)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 1826911) (lf 3506485)) (node (lf 828746454143238280) (lf 140200551833775) (lf 61029942616103) (lf 3391845)) (node (lf 10773348923201055662084) (lf 15906611405) (lf 1007667) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 56628540203047) (lf 53331750412305) (lf 17114833147)) (node (lf 25839664226311) (lf 11879702695) (lf 14967087323) (lf 3211543)) (node (lf 117110136348821) (lf 828762948696850582) (lf 14967070935) (lf 3293509)) (node (lf 990879889489084556) (lf 1630279) (lf 1639378441399271468) (lf 3285391))) (node (node (lf 4764803079) (lf 1384489) (lf 1712273) (lf 140754468831452)) (node (lf 82209907429036952849055752) (lf 3288702993) (lf 53332555702301) (lf 3440925)) (node (lf 100615582834835) (lf 16845889723) (lf 1153045214564942032) (lf 3342673)) (node (lf 999903581216882830) (lf 114362498449544) (lf 1648386740299874350) (lf 3391869))) (node (node (lf 13745036271623) (lf 828755251310133384) (lf 1744981) (lf 141304291885280)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 139103322218701) (lf 3244331)) (node (lf 1253401) (lf 4228341815) (lf 13134568226422340206660) (lf 3277149)) (node (lf 88521223381137) (lf 7315529805) (lf 16040730801) (lf 100066027552796))) (node (node (lf 92919001325701) (lf 11879686309) (lf 1540282755446358086) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 828761849185206420) (lf 69825498701911) (lf 3424567)) (node (lf 1270064576834273307) (lf 516145) (lf 13208364209916567371846) (lf 3539301)) (node (lf 125906229469349) (lf 1695823) (lf 1666398938913718322) (lf 2064508)))) (node (node (node (lf 10000343173) (lf 100617059377319) (lf 15101206735) (lf 17114816699)) (node (lf 96216999387271) (lf 12819226791) (lf 14698569883) (lf 3326231)) (node (lf 1237015) (lf 101717107974297) (lf 17114587351) (lf 3227975)) (node (lf 12819112091) (lf 1468220762757849094) (lf 16980484301) (lf 3359091))) (node (node (lf 4765048839) (lf 10920688686960707141640) (lf 6107603027) (lf 1720444884831944766)) (node (lf 7674638256168252850312) (lf 11879702697) (lf 68725718556701) (lf 3326245)) (node (lf 14429659287) (lf 483381) (lf 1153045214564843680) (lf 3473749)) (node (lf 2214830097) (lf 13960249480) (lf 17114718415) (lf 3506557))) (node (node (lf 22541129293829) (lf 163831125229612) (lf 1531274456545771540) (lf 3227907)) (node (lf 46730922074131) (lf 12148170899) (lf 121510330736797) (lf 3359023)) (node (lf 1261021641035644936) (lf 8523341871) (lf 13134568226422339960868) (lf 3342687)) (node (lf 1351717) (lf 5167947789) (lf 140753462198480) (lf 1376296))) (node (node (lf 10268844169) (lf 15906218149) (lf 122060220809414) (lf 3178765)) (node (lf 117108257235091) (lf 34638307581975) (lf 12913288357932669026382) (lf 3277117)) (node (lf 14698127515) (lf 55531042086981) (lf 130857387704518) (lf 3457383)) (node (lf 125906229436549) (lf 6375989319) (lf 1859795) (lf 125906229436549))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fee1cc84f508ed 0x1d9635287a90ec9 0x7ee08981fb05f5 0xbea3fec2db0629) (w 0x18fa3ffc11303ea 0x10f423c48018c12 0x201613e81929007 0x201e31385ed08b5)) (q (w 0x1dba404c5ed0c7d 0x1d1423e480b8f72 0x20360b086a10cee 0x1d12407c51b08fd) (w 0x1f1437948118f8a 0xc0c40ac6a11027 0x205e07782cf02ba 0x1d8c3dbc7b90f6d))) (q (q (w 0x12d440cc52f0c4e 0x184002481b8b22 0x18042c0481d80b6 0x2086094815c903f) (w 0xf3c04a80a10175 0x2862fd8644812b 0x11e4411c8110d41 0x18fc2f78302904b)) (q (w 0x19cc3e486fb104f 0x20a63a4874d0cde 0x11aa415c5f508f1 0x185c317482d8bf6) (w 0x20c621e845e905f 0x1f0a419c13f0901 0x4040c948358f8a 0xe8c242483782f6)))) (q (q (q (w 0xe3c23648398a12 0x5c241ec1191077 0x15142bb483f83a6 0x210e088846a9083) (w 0x1d14422c7c50e71 0x21263dc8706908f 0x1a04425c7ad0e4d 0x6000809b078e)) (q (w 0x1d82340c6170c65 0x213e3e1884d8f8a 0x1e7c2fb48518a62 0xc8c3ef479f8cee) (w 0x21561b9826690a7 0x1d2a42bc3ab00a5 0xc6242cc77f0f3a 0xdc418a485b86e2))) (q (q (w 0x217e3dc873a90bb 0x16642b148618ec6 0x21343a24863871a 0x1d9a432c477109b) (w 0x219e38687678ed2 0x1cf2434c3a90905 0x17b431d486b8f52 0x21be1c3846890db)) (q (w 0x1172438c8530fc5 0x185c318445d887a 0x21d61d5848490e7 0xd7431f48778a3e) (w 0x21ee3e2870490f3 0xef2340c6510d01 0x1eb4357487d8866 0x4be34b812e8d5f))))) (q (q (q (q (w 0xc0443fc8130e09 0x72c0d6488186f6 0x4c634b81309107 0x6ba34bc38708e1) (w 0x1bcc18048858396 0x22262198540910f 0x1faa445c2cf05dd 0x18da446c7e30222)) (q (w 0x199c34e488f8b32 0x1b6c3ae872c8ccf 0x99a34ec25f078e 0xb7c17a48918b82) (w 0x2a44ac1051127 0x1cf423248978756 0x12cc0c586b70cde 0x97c33586dc8d6f))) (q (q (w 0x226640484768dbb 0x99a44dc2250631 0x147c419489d8c36 0x1a663d386989067) (w 0xef244fc4e108d5 0x1a7a450c3bb07c6 0x9dc133469f8cd6 0x1bae3dc86ea9147)) (q (w 0x18da452c3210fcd 0x1bba453c4e30b3e 0xbbc454c7410ed2 0xb3c456c4611157) (w 0x1dcc3ce873e915f 0x22ce2ad84611163 0x99a45ac21f0631 0x21ec3e1436986d2)))) (q (q (q (w 0x1d0245bc37b10f7 0x180c24147418ed2 0x22ee2c786369173 0x1de245ec50310e9) (w 0x183c31f48bf8f8a 0x230e2cc85de9183 0x14da462c603062d 0x1b6c12f48c789ae)) (q (w 0x74c289853e8db7 0x232e11482589193 0x1732466c4db0c65 0xfac2ef48cf8816) (w 0x168416285e891a3 0x2356404847891a7 0x235e12d827f0bc1 0x181246cc2db05e9))) (q (q (w 0x137c34b44998932 0x237603f816a91b7 0x5ca46fc35d0601 0x1ea438448e1820e) (w 0xe342b348e38d96 0x239e310860491cb 0xe1c474c42b077d 0xf1c425879491d7)) (q (w 0x23be1af88ed8b6a 0x19cc3e4874d1131 0xc0437b86fb0cde 0x1d22339c35d09ee) (w 0x11dc3e488998f52 0x19cc2f785f510f2 0x185c322467389ee 0x1f243d486f691e3)))))) (q (q (q (q (q (w 0x23ce31f83010def 0x1b5c47ac7a70cbd 0x1ea436548f7800a 0x1447a87288d97) (w 0x1e9c39448f5878e 0x23ee27b847691f3 0x2202443c677110d 0x133c250488186ba)) (q (w 0x221c3b048fd82fe 0x24062d2856291ff 0x1592481c35d06f5 0x17cc18049058b4a) (w 0x24261678300920f 0x18fa485c1e30ab5 0xcd41ba490d909e 0x19a219ac1b5035e))) (q (q (w 0xb7c06b46698cd6 0x116c2fa83008cd7 0x116c2f88556921f 0x19b439d876f1223) (w 0x1dbe17086048cdb 0x158a489c7670a59 0x1d3248ac45b06fa 0x246637d89178ed2)) (q (w 0x902449c1011125 0xb84133491b83c6 0x14bc1bc8800923b 0x19dc33787610f92) (w 0x10f423b87450e92 0xd7448447498962 0x248630c8604923f 0x248e25980f308bd)))) (q (q (q (w 0x14ba492c1df05dd 0x1bec183486590ca 0x24a6430852e924f 0xf3a495c43d08ed) (w 0x179c2f084050b46 0x179c13d85de925b 0x24c6426852e925f 0x24be2ef892f0b51)) (q (w 0x24ce14b824d0461 0xc1249ac61f04cd 0x19d435549379232 0x24e628b84808d57) (w 0x1eea49dc4150a65 0xdf4313846510d6 0x24f62b285670b1e 0x24fe330865f0009))) (q (q (w 0x10f422f884711f5 0x250e2fa845e9283 0x6c24a2c4150bbd 0x13dc3a4494782fa) (w 0x252603181608e93 0x19bc379873d121d 0x19be3da87bb0cee 0x189a39ec6dd0f35)) (q (w 0x247418a490f87ba 0x11924a6c22d1297 0xb6c179494f81b2 0x1b4633a86d092a3) (w 0x222a37ec6750df9 0x5f4133488b81de 0x19d633a86f092a7 0x189a378c8f704bd))))) (q (q (q (q (w 0x1b5c12f48f78b1e 0x1ca639483c68daf 0x187428c817f0941 0x255e0e680c092ab) (w 0xbba4acc80b0d91 0x224141495b81de 0x237c2f7887892bb 0x19de33b86f30f86)) (q (w 0xcf2379c70906f5 0x1d94299495f82fa 0x198432f881c92c3 0x19862d385648cbf) (w 0x18fa40ec37d08c1 0x259646f89638bde 0x2056183881502c1 0x11844b3c85f0d45))) (q (q (w 0x196c32c800492d3 0x196e3ce86cc8cb3 0x58c11f86cd8d4e 0x2084411847a92d7) (w 0x14ba4b6c43d0252 0x24dc23d496f8966 0x117c4b3815c92e3 0x25d628c864c92e7)) (q (w 0x4940b049778c3a 0x1a963d486a492f3 0x24c447d497b8e12 0x77c11f493189ee) (w 0x25fe30b864692fb 0x1cea4c0c43d11f5 0xd6439e48499092 0x18ec31f82930b6a)))) (q (q (q (w 0x260e1c985668e7b 0x58a4c2c5f508f5 0x5ec0ca498781d6 0x1ab63d586ac9313) (w 0x262e23e884d0a61 0x11c24c6c2c70179 0xb8c302498f8726 0x5ec06b4991889a)) (q (w 0x19324cac1031327 0x219c299499786d6 0x5a24ccc37b10cf 0x1cc05c499b827a) (w 0x267e3e286c6933b 0x12024d0c1cb02d9 0xce430249a38892 0x212c3ac43398676))) (q (q (w 0x267219dc501078e 0x187c4cb484b810e 0x2b615080ac8c3f 0x11ea4cbc08302e5) (w 0xc26184899d9232 0x13dc4d2c60910f1 0x19be3378626934f 0x21fe1bd887f060d)) (q (w 0x9024d4c50d0a71 0x17cc2ac49ab8da2 0x17ac32149ad85de 0x9dc17946438aee) (w 0x26be13d86310bfa 0x117a4d8c0a3017d 0x1ea43e449b3897e 0x26de2a38582936b))))))) (q (q (q (q (q (q (w 0x26e60a584510905 0x1d124ddc14b0015 0x211c22f4745933e 0x216423d48479006) (w 0xb7410182f2937b 0x1ee43bd426384c6 0x13c0288316937f 0x334014800a9383)) (q (w 0x270e16d82f512a2 0x27162d685af0d39 0x16024e3c5f10af5 0x1e042bd49c98a8e) (w 0xc243a685f30ed2 0x10a42a0474d88f6 0x1dc24e5c4d70a83 0x22c42ab47718f52))) (q (q (w 0x26d64da877c9163 0x1dfa3e1c8450f85 0x26fc39d477f8f3a 0x2116212853e8e77) (w 0x23823bcc99f0ef1 0xe5c2c348e180f2 0x1e743b9499f8b56 0x5c400f816c8ee7)) (q (w 0x273608482fa937f 0x11ea4e7c22d0625 0xe5c2bd49c7938e 0x274e1be83b693a3) (w 0xa7c188804d0461 0x27562cc86308623 0x11b2451c2991145 0x180417949d78222)))) (q (q (q (w 0x276e30082f693b3 0x124eec4330bcd 0x28c0da46698cd2 0x278604e80be93bf) (w 0xbda1b4c36f06d1 0xa7c18b436f83fe 0x190214fc2db0ffa 0xa7c13349e390f6)) (q (w 0x15142bc49e58c36 0x1c3e388870e93cf 0x66a4f4c4390181 0x29420949eb804a) (w 0x24003811c93db 0x1df63d4877c93df 0x1ea62cd83890ac5 0x18f2423c43d108d))) (q (q (w 0xeb443e49f18c12 0x19242e0893490fb 0x23e438a49f38c96 0x217247cc385078e) (w 0x27ca4fac2db027a 0x27de2dc861f10aa 0x24d4133836b0c91 0x9413e820293f3)) (q (w 0x2b602480ac93f7 0x21da4fac31f13e9 0x1c44654877829e 0x212e0eb884a9197) (w 0x1246bc2c511ad 0x197400246658cca 0x1633180048cbb 0x32a00dc6710035))))) (q (q (q (q (w 0x1a4406546638d1e 0x19c6369825e8197 0x97a347c6d504bd 0x1b7c14a425f8db2) (w 0xb6637382d8852b 0xf1a348c725078d 0x1cac1e346d38e4e 0x1b6639683c68dab)) (q (w 0x12521e3c72f078d 0x1d4c24a46df8ea2 0x1b9e3d085f6892b 0x17da392c7a50bed) (w 0x1ebc30a45f78f46 0x1cae3d986148e4f 0xa5230ac7b10c29 0x1f1436f42958f8a))) (q (q (w 0x198e3dc86628dbf 0x1b9a24ac7b90929 0x1e7434446e78f72 0x6e3ce801a8d13) (w 0x1aa2345c7690d15 0x1c4435c46a98ed2 0x1a36388868c8d73 0x1c6a065c7110195)) (q (w 0x1eac33847118f56 0x1a463d586908ce3 0x1a3a32ec7ad0cb9 0x1eb4369468f8f5a) (w 0x19ee3d3867a8da7 0x1c5235ec7a70d79 0x1e9c38f47158f4e 0x1c7e3d387888e37)))) (q (q (q (w 0x1216cc7a705b1 0x1e5c12f40058f2e 0x1b563cb86d484bf 0x1ad2341c75d0d05) (w 0x1d7438b46b58eba 0x1c863ae87208e2f 0x1b62332c75d0cc9 0x1c0c34246d98eba)) (q (w 0x1afe38186be8d0b 0x19f2362c7030d89 0x1c0c372467d8e06 0x1c0e4a683188dcb) (w 0x26b204ac0070129 0x78c2af472d83c6 0x1d46037887c8e5f 0x11c4226838f0015))) (q (q (w 0xefa3a9c4d308d6 0x1da6219875d871a 0x1e262198391077d 0x4de0a081370015) (w 0xc0a3cbc2270b05 0x1e863e6879d8dfa 0x1e8e282850f079d 0xc523d2c5fd05e9)) (q (w 0xf7434e47a786d2 0x1eae2ac855b04de 0x200a3d6c4250a6d 0x89c2c047af9052) (w 0xa417947b18b72 0x98e13182dd0f67 0x189a3dcc7130705 0x202c3db85590bd6)))))) (q (q (q (q (q (w 0x110421f88f48f8b 0x25364b3846490fb 0x26b625980e902c6 0x784146832d0d39) (w 0x91c122837b087e 0x217c32d870908be 0x58c35186a70d4a 0x18cc13d889c93fb)) (q (w 0x84c37849ff8c6e 0x185c324420d841a 0xb7413182f49403 0x280e090893e84c7) (w 0x58a460c4f31181 0x8444f340e581ca 0x1434d8132940b 0x281e16e895e8d37))) (q (q (w 0xbfe0b082ff0489 0x5ec16f86190679 0x28c00583cf04ce 0x22c044809d014a) (w 0x282606080bf010e 0x186428b844f11f9 0x108c21683ce91fb 0x282602a8a091417)) (q (w 0xb7c228814901ad 0xbfa506c10102f6 0x19a217fc6d10d56 0x283e07680df024a) (w 0x572508c16302c2 0x19a2509c12101be 0x284450ac06100b6 0x213c2974a179426)))) (q (q (q (w 0x129427988c11433 0xb5409083029437 0x83c10486dd0cd2 0x91c12281e503c2) (w 0x287e16b8302943b 0x285450e4a218242 0x129422d4a159442 0x288e279852e943b)) (q (w 0x128c45d4a25894a 0x15362a686e69177 0x217c41a880908bd 0x289e29787630ec2) (w 0x28042078515079d 0x77c17c4a2992fe 0x4040054a2b81b2 0xd4c12f86fe945b))) (q (q (w 0x58c515824686a7 0x1a5237fc6cb0d4a 0x12a45114005800a 0x288e08b846a8d2b) (w 0x28ae09080db02b9 0xd6c17f865f0dad 0x1c3c1a5837b06ae 0x15ea32fc6ab1456)) (q (w 0x47c4134a2b8422 0x28be23f848309de 0x288a518c3e9079d 0xfbc3194a3389c2) (w 0xfbe30b88731452 0x21ba514c3a3101d 0x145c1e74a3589ba 0x120451cc51d146f))))) (q (q (q (q (w 0x112451a81511477 0x28fe2f78300947b 0x290604380750181 0x280a4f0c06b13c1) (w 0x53c43a4a03824a 0x414522c00b1487 0x1124234846b071e 0x209e41a8826948f)) (q (w 0x29263b587610dfa 0x1212525c4b10a65 0x27840054a4d8a3a 0x137c1e749e19482) (w 0x11ac5148a4f899a 0x2a528c1170892 0x26ea529c149029e 0x112451149bb82a6))) (q (q (w 0x12e43f587dd14ab 0x18f252bc4a30962 0xca252cc2890516 0x296e17d82f905b6) (w 0x2976348878f0b2d 0xa241438a3f14b1 0x297e00b855e947f 0x298620e86910e61)) (q (w 0x165a531c3a908fd 0x19a438c4a6584de 0x23c2533c0170706 0xdc45004a698c9e) (w 0xccc16c86d694d7 0xcce37283c685b3 0x1b961448287060d 0x29b62c8837f0cd9)))) (q (q (q (w 0x3e2537c5b90bc5 0xf42bd4005800a 0xa2c14389e681f3 0x29ce076816294e3) (w 0xdfc43e4a7580c2 0x15da53bc45f08ca 0x29e61ff84038806 0xc0a07cc03b01f1)) (q (w 0xf4c1c14a7b8be6 0x297e0f28a5e94fb 0x29fe1e283c30839 0x1d5c06f80db0985) (w 0x2a0639486d5127e 0x2a0e17c85fd0c65 0x2a161ac86110c7d 0x15fa1f0c3e10aad))) (q (q (w 0x2a262dc8a878752 0x13e429883fd0c75 0x1606280049517 0x25e2546c0d905f1) (w 0x32422f497980b6 0x18412340c981be 0x11244344a8f83ca 0x185c32786329523)) (q (w 0x1a9c32d82449527 0x2a5e3668246952b 0x16e42c24a9982c6 0xee41f683949537) (w 0x2a7e2f58a8a953b 0xc6a550c3550c7d 0x24fc39a4aa382a2 0x18c53b841d01be)))))))) (q (q (q (q (q (q (q (w 0xf5c336473580b6 0x1554313466d87a6 0x21f4394845b0926 0x914064803b127e) (w 0x29d439a8161048e 0x1a64099455587f6 0xd0c17f828d0dae 0x91401d870f06f6)) (q (w 0x5840b180c50da2 0x184431e42ff8d56 0x11b41f484ea8d33 0x2a962df88f08e6b) (w 0x99a553c5a110e5 0x109c05e426384c6 0xebc2094aa9814a 0x147405284270b76))) (q (q (w 0xf4c1eb8806875f 0x1b643c885949557 0x2ab63cd85b48f23 0x257a557c4150779) (w 0x1d940b04ab18c36 0x120c277811f0a5e 0x1602559c44908fe 0xacc36d4ab58b72)) (q (w 0x8b42c04ab7855a 0x193c5534ab98b7a 0x2af60e687d29577 0x278255fca570fd9) (w 0x2b0e5068ac1839a 0xae43e982ab086e 0x2b1e1a787dc958b 0x2b143f64ac9958a)))) (q (q (q (w 0xb044a94acb958e 0x7344f081b1058e 0x54403187d3086e 0xd343f682ff141a) (w 0xd3c3ee837b06aa 0x13bc566c76b0e1e 0xd0c3474acf8a66 0x2b46031841d0e66)) (q (w 0xdec1b2c70106c9 0x196c1a1870b04be 0x254a380cad1048a 0x7344f081b1058e) (w 0x121c2ff857e8e17 0x582569c3a90b72 0x3b406f86a90d36 0x18c12289fd0d9e))) (q (q (w 0x1c2c11987d30062 0x1f9c3f68151046e 0xd343804ad5840e 0x81c5698ad5050a) (w 0x28340a883710636 0xfec20a84ef05b6 0x29443f587e7159e 0x1a3a380c7ed0ff2)) (q (w 0x5443ac870b050a 0x13bc3f68501141a 0xd341aa83fb082a 0x1f4c383837b0686) (w 0x1c041e1841914da 0x2b3c3f68a510fd6 0x2b2c56387e70ff2 0x2b143ee47018fe6))))) (q (q (q (q (w 0x1fb428f8acc959f 0x1fe43808acb0a5e 0xd0c34e47018fce 0x2b5e3b18a6d15ab) (w 0x1eec43587711221 0x29842c883d30c4e 0x268c3f58ad70a66 0xab4159886b8c12)) (q (w 0x13cc27c84ef0572 0xdec47182449223 0xd3434e835f0416 0x27f406f80ed127e) (w 0xd0c3948a6100c6 0xd341af886a8417 0x1064536870706f6 0x268c29987eb0416))) (q (q (w 0x13cc27c84ef159a 0x1fb43f381511222 0x21ae1bb88008417 0x6ac00581130325) (w 0x28e404580b9013a 0x1f4c5668437039a 0xbfc506805500c6 0xd3441a87dd10d6)) (q (w 0x14bc3b58761069e 0x1f9c55f87010416 0x1f720d5c7f30fda 0x12c425c87eb14a2) (w 0x1fac50986648417 0xd6c1a68a510db6 0x25e454787dd0686 0x1aac368865f06f6)))) (q (q (q (w 0x140217fc76b0e1e 0x29b43518a170ebe 0x140629983fb0676 0x24fc0ef8a9712f1) (w 0x36406f80ed05f6 0x197e36b8ad113fa 0x1edc35286cb0aa9 0xdec383870910be)) (q (w 0x14041e1865f06b6 0xd343ee8a510fd6 0x14cc1fd8343069e 0x1fb43fc820b05fe) (w 0xbf419487f31596 0xf0e0ab82370356 0x82c2978ac905fd 0x1fb43f987f90786))) (q (q (w 0x297c00d420b8356 0xf4c1ec81e500c2 0x28844bc8533127e 0x1bf435587710ece) (w 0x1f043dd87bd0f7e 0x1b5c34e85910c4e 0xf1a00dc2ad0566 0x1b2c3138a150b22)) (q (w 0x1c1c38488130f6e 0x13cc00d837b0e0a 0xd0c1ae860909f2 0xbfe50c88788037) (w 0x82c3048a570036 0x6e3f687f30356 0xc440d5c5f90c99 0x16e454d8ad30afe)))))) (q (q (q (q (q (w 0x7c52d420b8752 0x10ac1c583b90042 0x16ec11783cf0016 0x1144227857f0b06) (w 0x13bc0a884870bfe 0x82a188c3a9046e 0x8dc3fc820b8a3e 0x17a421b87d28787)) (q (w 0x66a280c2ab0572 0x7341dc8a3907d2 0x1f4c21b80870e16 0x2c02a80630226) (w 0x81c116822f047e 0xd540a88a0d0636 0x15443ee850106f6 0x195c313834f0b1e))) (q (q (w 0x1edc1e186390c12 0x1dac3b1870f0da2 0x1f9c16d83110a5e 0xea4311852502ae) (w 0x1fcc52b85890fea 0x1fac1bf866e8623 0x1404559869d0b1e 0x8f411d82ad0566)) (q (w 0xd0c1ae86090752 0x82c3fc84f309f2 0x8ee11b85890fea 0x14cc2d5858f1289) (w 0x1edc3b3863d0c4e 0x1c14383870d106a 0x8ec17f423d8c12 0x18241ae823d06f6)))) (q (q (q (w 0xc4410587f90cae 0x6c2c487f514ae 0x188c3f682370a4a 0x26ec240401b8fe6) (w 0xca444a8a448417 0x112441e84ef0416 0xeac0a984828477 0x12741d18a30847b)) (q (w 0x35c4dc846b08da 0x8f4005814b020a 0x112441e82db0416 0xbfe1a586da8417) (w 0xc461bd835906be 0x193c553836907dd 0x2a1434e43c38fee 0x140621f845a87df))) (q (q (w 0x167c2f283e50c5d 0x145428d8299079e 0x98c2e088f10c8e 0x1fdc30b864f154e) (w 0xa661a0869c84c7 0x98e1e1832904c5 0x1c2c1e1c36704cd 0x7344f082c70582)) (q (w 0x2122aac4370aa3 0x2d41af82730002 0x1c24343837b016e 0xbe401d897c8003) (w 0x58c53a80d91502 0x21635286cb02c2 0x1f4c03182b90002 0x1f7433f8a0d0aaa))))) (q (q (q (q (w 0x149c25784b30d22 0x13cc27c84ef05b6 0x1fdc51e87eb02a2 0x54450685548003) (w 0x62e1ec818a8aab 0x14cc34d8a61018e 0x1aac35c876302ba 0x3a453b874310be)) (q (w 0x18c3e985550fba 0x1f9c3f6806100b6 0x1f4c15c80b48bcb 0x1a6c3ee80390aaa) (w 0x58c53a80c901d2 0x1aac346885f02c2 0x1fb4299876b0ec6 0x26b43ee40b58fce))) (q (q (w 0x1f4c530855506fe 0x1aa401c81608cbf 0x91c13986cf0162 0xd641af81df06a6) (w 0x3b41bd82f9127e 0x1c2434380d901be 0xae417386ff13fa 0x23427183f48cdf)) (q (w 0xf3c005859f0716 0x15fc2c185bb045e 0x1fd41d484870bfe 0x283447e866f0b12) (w 0x1fac0a882db0fba 0x58a337c7f7147a 0x3a4188867f92f6 0x106439486d90cde)))) (q (q (q (w 0x2d420a865f0572 0x28f43f580010bca 0x1fb427784f909e6 0x2b0a000c7e70fee) (w 0xc463ee80b58556 0xb042f2c89d0c69 0x28e4504859f0cbf 0x155447e81cd04d2)) (q (w 0xd541ac835f06a6 0x1dac387831106f6 0x18c3e9843705ce 0x1902188c7f70fba) (w 0x2d43e9466f906a 0x278c1bd40b580c6 0x167c163865e8d0f 0x23f40e68a391412))) (q (q (w 0x18c3e983550aaa 0xff405a86868cbf 0x1f4c21b83110a62 0x12cc3ee865f00c6) (w 0x1fdc251820b0fd6 0xab415983ee816b 0x1d84387883506f6 0x2d453085310ed6)) (q (w 0x12bc25987dd0cbe 0x1fac3fb84a3094a 0x1a6a05ac0630416 0x1aac22f815d0882) (w 0x14bc3b1885f0ed6 0x1bfe26783ce8623 0xaac4ab470189c6 0x28e42aa470b8fa6))))))) (q (q (q (q (q (q (w 0x1c2c1bd865f09c6 0x3a43ee82f913f6 0x1dac387831101b2 0x1f4c21b80b50a5e) (w 0x154030805b00c6 0x1fe400082db0fee 0x6c0ab823704c6 0x1fb43f3820b0fd6)) (q (w 0x78411f40b58fe6 0x47c18d8353040e 0x5841aa835906be 0x1c3c35586d106f6) (w 0x27fc2ed85e48623 0x1f4c56182c70582 0x1dac2988415082e 0x12cc3ee8acf0622))) (q (q (w 0xb6c3fb82e70946 0xc422aac20b0fd6 0x1aac0b180e9159e 0x155432fc52f0ed6) (w 0x82c3f582db05ce 0x298442883ee8aab 0x1c2e15c82ad0566 0x2a0413980390161)) (q (w 0x1aa40b0816314ea 0x78411f86cf0d16 0xd7c18d86dd040e 0x5441e3835506b2) (w 0x2984042870906f6 0x1c2c188876b0a62 0xb9c25284af0966 0x2d42aa865f05b6)))) (q (q (q (w 0xb6c000820b0fd6 0x1fe43f982e70fce 0x8dc3f6801b04c6 0x2b141bd400182ae) (w 0x1f7450b86a50e12 0xe625784b3078e 0x28841a08665156d 0x16c53b87430dfa)) (q (w 0xa62042c0e900c2 0x1f7404289ad06fe 0xacc3e984371586 0xe415582b9055a) (w 0x23f41d783ce810b 0x1f4c2c487dd0fea 0xf4420c866d01d2 0x29d429983c714ee))) (q (q (w 0x1a943b38979142e 0x1c1c384870d10be 0x1fac01c808506f6 0x55c27c84f30476) (w 0x291a01cc35d046e 0x28ba042c4a31472 0x1dac3b086fd106a 0x2c1d580850a5e)) (q (w 0x112444a883d146a 0x12cc567408586ba 0x2c63fb80850fd6 0x285c29883fd078d) (w 0x1c2438686a50ece 0x12bc058837b0d0e 0x1fdc04287eb1436 0x18441a940b186ba))))) (q (q (q (q (w 0xdec43c82ad0566 0x1d84074870f106a 0x2c42978a270ed6 0xca401c80850fd6) (w 0xb9c00082fd06ba 0x98c3fc87f70fe6 0x55c11b87ed0036 0x294c51c84848003)) (q (w 0xe640988268037 0x912042c37b0e0a 0x256412140b18ef2 0x2d62a282110ab6) (w 0x15ea0f0c7990b69 0x15142c48a050802 0x1124531420b8422 0x15fc15182668477))) (q (q (w 0x16842fc861b0b06 0xf3a131c6370c66 0xea41de42738b76 0x108421583ce8533) (w 0x155645383ce8623 0x18c2000c1c70001 0x2864400465f8c36 0x1a2e1fd852e8cdb)) (q (w 0x280447882a713f1 0x19fc1bd470b954e 0x1d7e2d086308cff 0x17e42c0477184ce) (w 0x19142fc857e8f77 0x209e37e87828f7b 0x1b62435c37313e5 0x1ca244ec4f909e6)))) (q (q (q (w 0x23ca471c4f909e6 0x1612478c61105aa 0x25162dd8911874a 0x255e25980e9144d) (w 0x28724bdc85f08c1 0x221c363497d887e 0x25664ac855a910f 0x2592337c66f0ec1)) (q (w 0x11aa4b2c813106a 0x1f3432049b98892 0xb6c0a8885c9377 0x914366816093c3) (w 0x278e258852e8d9b 0x12bc4fec4190a65 0x12e625c852e93ff 0x28260b187650a61))) (q (q (w 0x284e24385ff0b05 0x2a50ac3a3079d 0x112441e4a17820a 0x28761c583be9433) (w 0x11fa517c3a90909 0xeea518c3a30a3a 0xe251ec8a1072a 0x1a94379403986ba)) (q (w 0x47c52485308de7 0xef401183b4948b 0x291e1ca83b48047 0x11b2042c35d0109) (w 0x218422f4a51820a 0xbd252bc52f10c3 0x10b41db47b38f66 0x14bc427863a94bf)))))) (q (q (q (q (q (w 0x298e304863a909f 0x66a540c5bf125d 0xdcc3234a8f8116 0xdb44e746478b82) (w 0x2a5e08b82f4939f 0x57254dc3970779 0x29c41bd4a8d951a 0xb1415f8266954f)) (q (w 0x2afe2f1861f1567 0x2afa53cca790a61 0xfc1cf4abf8b72 0x1dd43a0845a9587) (w 0x16441bf8806958b 0x14ca403c7b710be 0x174539468b8d16 0xd6c10b830094e7))) (q (q (w 0x280c10c83049593 0x2b2e36d86d70cca 0x2b361fe83f90aed 0x7405e4a7994f2) (w 0x8642bd401d817e 0x3b423240bd8736 0xf2c274439b8702 0x7044b744e989da)) (q (w 0x25be08482f489db 0x1f1a422c5111089 0x10241d94acf8dce 0x1e408681728813) (w 0x2b4e32a862e95a3 0x118a56bc4d308e1 0x11e2231c7750e82 0x213423c4ad98bda)))) (q (q (q (w 0x514240484d8a5e 0x514462848295b7 0x2b76037800a918b 0x74456fc13b02e1) (w 0x10c0b94ae180d2 0x1c4c1c24ae382da 0x22406043858cb2 0x2b96225846e8e27)) (q (w 0x2b9e2ce81fd0ac9 0x158a574c8111005 0x24342974aeb8a8e 0x11f442c8576921b) (w 0x2bbe42c857a95db 0x18f2578c38d08d1 0x22c423049b5936a 0x2bd6089836e95e7))) (q (q (w 0x129c27884431099 0x2be6219853e95ef 0x1246245849108bd 0x11aa57dc12908f5) (w 0x26b257ec4690056 0x25340ae49ad837a 0x3a40de84b3129b 0x2c060e3815c95ff)) (q (w 0x2c0e27b835d1051 0x192a276c4f709d9 0x204447d4b058b82 0x2c262198536960f) (w 0x2c2e08a838f08e1 0x1954586c4390a79 0x2c461d2857e961f 0x16e43224b138b8a))))) (q (q (q (q (w 0x16fc287864a962b 0x232632988c8962f 0x80258cc38d08d9 0x14843254b1b84fe) (w 0x138431a4b1d8b7e 0x291e0118a46963f 0x14340e784330a71 0x1e763ce874e9643)) (q (w 0x1dda591c4a31525 0x1e40b549ab9356 0x2c9e33a8776964b 0x2372594c3a30905) (w 0x3a44b64b2b83a2 0x1cd639a846a965b 0x2692597c2b906f5 0x18f2598c9170f96))) (q (q (w 0x19d41774b3386ba 0x14fe0ea853e966b 0x2cde23f804f0901 0x121a59cc2c904a9) (w 0x16642b2414f829e 0x2cf60e7853a9677 0x2cfe167835d0605 0x237a5a0c5110a6d)) (q (w 0x19ca5a1c7830dfa 0x112451a46738422 0x1124085889e968b 0x2d2621083be968f) (w 0x5aa5a5c51d1485 0x14345214b4d80de 0x2d462178538969f 0x10a45a9c389076d)))) (q (q (q (w 0x2d5e219853c96ab 0x3f416f845101ad 0x22f41e74b598272 0x113423548bd9072) (w 0x197e2cc865e96b7 0x22f25aec0790f11 0x1bc0a183ab16aa 0x2d7e2268b1896ab)) (q (w 0x16125b0c1bb02b9 0x73c29c4b638752 0x26ea5b3c4d916cb 0x114443449bb8dfa) (w 0x2146428864090d3 0x2da6218808b0181 0x27525b5c96702bd 0x10842f34b6d8c2e))) (q (q (w 0x17a420385e096df 0x1c2e327870a880f 0xe8c210838d0769 0x24e6227893896e3) (w 0x158a5b9c44f0901 0x2c6c2b14b758bfe 0xefa58dc5ff0ace 0x3fc5af4b778866)) (q (w 0x2de6037817096bf 0xdc418d4b7b8282 0x2dfe32a888e96fb 0x185c2cc864f0c5d) (w 0x2e0e0e9816c9703 0x2e1602280471189 0xbda5c3c601062d 0x2a925c4c1f701fa))))))))) (q (q (q (q (q (q (q (q (w 0xc7417a450f8a1e 0x8c1f58394954b 0x10945404b8b876a 0x281a540c6530792) (w 0x24d6133893506d6 0x1bc2503c2c70582 0x2b241828357018a 0xb741794b8d8602)) (q (w 0xe644c04b8f83ee 0x102c02383b29723 0x20625c9c3b5077e 0x80240cc4b10c12) (w 0xa5c12b4b95805a 0xa3c10d4b9784b6 0x27b210dc5770af6 0x182442749ed8846))) (q (q (w 0x3d43344b998962 0x4143354b9b81c6 0xda44bf4b9d889a 0x4a44158302973f) (w 0x5a25d0c8111026 0x13444374ba380fe 0x2e961fc83a090df 0x23561ae84f711a9)) (q (w 0x15ea5d3c6d90c29 0xae433f49bd937a 0x64405d467f80c6 0x8b44e440bb817e) (w 0x26de1d489b68323 0x58a436c86d08f1 0x7f433049c980c6 0x2eae11b83289753)))) (q (q (q (w 0x18f25d6c5b912fd 0x17ec2434baf8dee 0x24f25d9c64d1763 0x13dc31d493d81b2) (w 0x12c44184bb58c12 0x2dbe2df8b6e9063 0x5a24cdc0831335 0x166431a4bb78106)) (q (w 0x66c01383ed072a 0x115c1be845b0946 0xe5c20a83b49773 0x2ef62fd846e9777) (w 0x26c25dfc39711f5 0x20c0b54bc1857a 0x2f161ea84c29787 0x2a2c1fc85ed11f5))) (q (q (w 0x2f26170895e978f 0x2f2e23e899f10d9 0x21a2454c8a908bd 0x168431b48698272) (w 0x2eb63278bac979b 0x2e225e7c64f16d9 0x12ec4034b898646 0x19fe0e1867e900f)) (q (w 0x255a05ac5890169 0xb7c5c44957837a 0x28162c48a049713 0x2aaa536c4bb14d9) (w 0xac51e4aab8976 0x2043e94bd18776 0x1c40054bd38fbe 0xfb40cb4bd58fbe))))) (q (q (q (q (w 0x12bc1e343ed87d2 0x15144854bd7894a 0x2f6626d888e9217 0xcb406280f90de1) (w 0xc1412082ef0512 0x1bf436886751212 0x902144c211059e 0x844368828904da)) (q (w 0xa4c44382408513 0x2814108858914e2 0x3e40628664865b 0xbbc2ad8305002e) (w 0x1b1c375880b1026 0x78c2a282cf0d92 0xbba443c2110b12 0xb3c33a8289001e))) (q (q (w 0x182c22087248513 0xf7453286650706 0x156c2ac87ab0026 0x90401b82890eee) (w 0x1c5c3c788870486 0x15ec10586db0ce2 0xcb42a282110b12 0x1c92196c1e3059e)) (q (w 0x1c92223c613088e 0x1c54306838310fa 0xe0e1ee872914ba 0x1c9432c843f0f71) (w 0xcb41c18613088e 0x156c2ac83dd04de 0x90410582890eee 0x16242bd8243006e)))) (q (q (q (w 0xbba105c5450422 0x16c121426f83d6 0x73c0cd42138426 0x133c319428993f6) (w 0x156a1c1c619065b 0x200a1eec2ef164e 0x111e0ae843f9046 0x25ba38ac9070af1)) (q (w 0x31453347178646 0x11e23d5c16302c2 0x89412b47b98246 0xe6447a488780da) (w 0x200c23b8123120f 0x1b4c3ac84fe92df 0x11ac08c8a168eb3 0x29962278486942f))) (q (q (w 0xe141e384ab08b5 0xb5c1824a718cd2 0x243c22d4b278256 0x243e3db885f0976) (w 0x3de32c869301ed 0x7c2349c323176d 0x3f40b6426b84d6 0x171c3264bdb8272)) (q (w 0x4ac09680f697bb 0x136429e4bdf8252 0xb6c5524be1885e 0x10c0238484954b) (w 0x183c27d863a97c7 0x2f9e39183a097cb 0x2fa627d84fd0d39 0x14ba5f5c5ff08dd)))))) (q (q (q (q (q (w 0x9621eac53107aa 0x2a5f6c06d044a 0xf1a5f7c0fb020e 0x1b0c10e4bf187aa) (w 0x2fd62b78bf38cca 0x1a725fbc6d50ead 0x178a15bca61056e 0x87c18b4bf98b9a)) (q (w 0x2fee31a85e50bfa 0x2ff613f82770bc5 0x289a33cc6590cf1 0x123c5d34bff89ee) (w 0x2e9e42f86e714ee 0x300627884a514ad 0x3a4601c129088d 0x167c21585de980b))) (q (q (w 0xf41fc88f4980f 0x14b400b837f018a 0x117c22d84771006 0x1f2c42f88990ece) (w 0x13dc21e87c70f92 0x12e60e084b89813 0x22fc18285f30af1 0xd8c5d789089817)) (q (w 0x12025d7c2170b5e 0x66a0a5c4510296 0xbba0d0c1990342 0x841294c0d83c6) (w 0xc7c14f4c0f84b2 0xbb6176855e853f 0xd92097c65d025d 0xc744a8425f84be)))) (q (q (q (w 0x304606280f686cb 0x304e27a84f10e51 0xc643d3821f1239 0x43418f836e843f) (w 0xe3c087847086df 0xb3c09483028f4f 0x1ca438d83a0923b 0x53e1d8814e982b)) (q (w 0x5ce0b880cd02e5 0x18f21d8c2111211 0x26ac2ac4c17938a 0x306601f893e9357) (w 0x2f9a60dc3970b09 0x17d457d4be78cd2 0x2e542b14c1d860a 0x41c0b44b958aca))) (q (q (w 0x30862738634983f 0x308e22d801717bd 0x3096027804b0669 0xae01580cf0015) (w 0x13dc0e381290109 0x13dc581847c810b 0x30a600a81ec984f 0x30ae13882750ab1)) (q (w 0xcfc616c3450db9 0xb44169820c985f 0x30c62d786d685a3 0x192098c65d0261) (w 0x4b44e340658cf2 0x71c1bd4679873a 0x30ce09f8484938f 0x1de648d877913cd))))) (q (q (q (q (w 0x2c0c41587a10c81 0x246e27b812906ba 0x118461ac38112dd 0x30e6103891e986f) (w 0x309c415857511e5 0xd7448d84f71606 0x129c4e24c278252 0x30f621e845a9877)) (q (w 0x1e8261fc9790cc9 0x1e864d288291056 0x15f2415c35d0252 0xb54180457d904e) (w 0x269626a89a8904f 0x1e3a280c4ab0a01 0x51c4ca4c418ce2 0x156a4cac44d05c6))) (q (q (w 0x1a6a621c1e50702 0x12ec3134c458192 0x1b5c107893e988f 0x182c24586269893) (w 0x48c09386688917 0xdc01a8c1c9897 0x7b42af4c1d8252 0x87434786c08abf)) (q (w 0xd7c1ac86da989b 0x2b605681b4989f 0x263a487c43d121d 0x424349498f822a) (w 0x31462f585788d27 0x27f2629c077183d 0x4b449f49fd896a 0x19e610c867898ab)))) (q (q (q (w 0xa4e14682930af1 0x1a72087c10f02dd 0xb8c4c94c57882e 0x316e20a83b698b3) (w 0x2cba62ec1071655 0x12c0d74b2f8392 0x16c093815e98bf 0x19a41ce847a98c3)) (q (w 0x19544664c639896 0xdfc1f0845a919b 0x3196247879e87c3 0x100e4b783990805) (w 0x13f423b840114c5 0x19e0e1806694c7 0x10f449f84030e51 0x1302201c8bf1022))) (q (q (w 0x11da260c6d50eae 0x312c5eb4757974a 0x31a601f824298cf 0x31ae31a86070c75) (w 0x9125ecc65517b1 0xe12135c24304d6 0x4c1c24c6d87b6 0xffc00988f898df)) (q (w 0x200c248847b02be 0x10f422f846107b6 0x194c2898b568923 0x182448783c691f3) (w 0x1652638c4fb09fa 0xdc0334c73869a 0x78639081e080cf 0x1c860e986551111))))))) (q (q (q (q (q (q (w 0x2d5a63ac37312fd 0x73c47c4c778ca6 0x31e616a86da91f3 0x236263dc5990bd1) (w 0x31fe0848c7d863e 0x160a640c66917ad 0x2a8418a4c83845e 0x541234aa18c0e)) (q (w 0xabc36b4247801e 0x100430783c6855f 0x165a642c6410c7e 0x4ba13ac72d04ea) (w 0x2740294c87807a 0x322e1fc85309913 0x1ca2646c1d91111 0xaba647c4bb0956))) (q (q (w 0x16642b442af856a 0xa1c0328242856b 0x90449f86d7055e 0x3140974065841a) (w 0x1b5c309879e825f 0x117c6368460855f 0x123c198872a8c27 0x26e148809a8663)) (q (w 0x9d2148c5ef0c4d 0x136c646448f8f26 0x31a601b8c688e57 0x1caa636c0330485) (w 0xec6364c8d8caa 0x1e7a01dcc6908f6 0x136c29d4c6985d2 0x2ad62a38ab498db)))) (q (q (q (w 0x2e0a648c5f90ac5 0x4ac50f4b83827a 0x324e2d38200943f 0x183630682d50f3d) (w 0x1b6a64ac14d0631 0x168431a4c9786b6 0x31b60e98c6c9933 0xbe264dc59d0ac9)) (q (w 0x87a64ec5670c02 0x191c4fc421f86e2 0x2c161b98b04993f 0x1932650c5450ab1) (w 0x22462fe82dd1122 0x328e1a1834d0db5 0x329619f83450db5 0x156a653c1d9132d))) (q (q (w 0xdcc3254ca98a8a 0x2f761b98bdc9957 0x32b60e581d30fb5 0x962657c1cb176d) (w 0x15c0b04cb18592 0x5060a0889a9967 0x66c0ca808912a5 0x254e0fb83649137)) (q (w 0x23321e1c36d0785 0x316a38bc7170bfa 0x316e0b1853100aa 0x185c65ac59f0c61) (w 0x32e60f98364996f 0x2f32349c1cb0d25 0x32f610f8cbb8c9e 0x24fa65fc5131679))))) (q (q (q (q (w 0xcfc36d4cc18702 0x16e416285e09987 0x312c1fc83c68bc3 0x3b42988a2507aa) (w 0x3252662c4f702b2 0xcf41334cc7844a 0x876147821c9993 0x332e0a3814d0015)) (q (w 0x333606f80ed0cd1 0x20fa667c22904ad 0x15141f0483f8106 0x812668c80b10be) (w 0x9f652080c104fa 0x290632a84250a79 0x251e1e1894704cd 0x221c5f683671145))) (q (q (w 0x87432041418282 0xd8c642421d9212 0x9c4334893f0dae 0xbbc1ed8a850032) (w 0x329a138c2cf08c2 0x51c00548878212 0x1f7407487d49147 0x200c662847697db)) (q (w 0x329e21e89170ece 0xf0a662c3db0981 0x89466583191972 0x236408081130016) (w 0x13b425988609973 0x89418b4861887a 0x4f408680fd0016 0x1ecc6654cd385b6)))) (q (q (q (w 0x22d46644cd585b6 0x7cc06783c313ca 0x33543d98365023a 0x1fdc66982db08ae) (w 0x32e446c87dd069e 0x254c3f94cb98fc6 0x334e18e87e29993 0x10c0aa4cb99972)) (q (w 0x335617d8257019a 0x335e5598bd504b1 0x34e11b817d01a6 0xfc404880811961) (w 0x2060698193032a 0x4ee09a813b0015 0x2cc627b8b311005 0xee41f6c3ed0729))) (q (q (w 0x3340aa8bd5009e 0x335406981f30102 0x73c11b84330ffe 0x152c2398457110e) (w 0xb7c06682f481a7 0x221c069804d02aa 0x2cc43f88ac708e6 0x13665c87e7023e)) (q (w 0xf3a069c5bd0b01 0x5ec66b41558992 0x2f52658c23702fa 0x8dc17d82570202) (w 0xfb41dd4cd58ffe 0x4045ea800b184a 0xa941ba82dd05ea 0x8dc65881af0362)))))) (q (q (q (q (q (w 0x152c22b87ff039e 0x1f5441584ef0c72 0x1182152c7e7110e 0x1b9c66682d71982) (w 0x217c21e8545073a 0x8a4449800a86eb 0x1ca423d83750fea 0x1bec5368c71122e)) (q (w 0xa9410383070dea 0x20ac27d84fd0ffe 0x10f444387d50252 0xa963f3835d0c12) (w 0x4a43ea8109195d 0x1f9c15287f11662 0x136563804d1972 0x31dc5f08a8102a9))) (q (q (w 0x171c3dd42a58ca6 0xa921bac22317ba 0x152c2e3c1cf0a26 0x1eee02687f90c46) (w 0x1184443c9671041 0xb0c5604967887a 0xdf41dd4b31886a 0x8d44b38bd500a2)) (q (w 0xbec66a80d90202 0x1ffc3ea87e7046e 0x31c63ff813a984b 0x29b4657c34d0d39) (w 0x58440a86a306ae 0x2e5c1298055040e 0x2bea40ac2bf050a 0x28f4103839715de)))) (q (q (q (w 0x3345ea4b9784b2 0x7cc16282fb04b6 0x68c0404cb1846e 0x2f5412580cd0552) (w 0x20543fa8545172e 0xdcc1ba85c1057e 0x10f422b8cb1126a 0x1ffc08f854b046e)) (q (w 0x213457b84ef09ea 0x10f463887d5038e 0x1f9c08f87f10962 0x30944658a2c8103) (w 0x24d40f982c505f6 0x88412c41a38ffe 0x2f540d182a9857e 0x71c3ff88930016))) (q (q (w 0x1fc411b86930faa 0x1fe465c87bb0102 0x2b4409d404d809a 0x221a040c7d503a6) (w 0x2fb43ea89b30376 0x274a0d1c7dd087a 0x13456347bb872e 0x18642888554809b)) (q (w 0x23345878655102b 0x1f540e187d30fee 0x1c5e0dc87f70e2e 0x1f54040c081107d) (w 0x1fc438b87dd0376 0x14441e747178946 0x195440a8b56910f 0x20560e787f7119a))))) (q (q (q (q (w 0x2902465c4a30fe2 0x55c04049b38a22 0xc1a516c7f10103 0x204c1ae8a1f1832) (w 0xe0435087590e52 0x30144b3815d07fe 0x28b45f687d5165a 0x232c3ee84bd095a)) (q (w 0x20fc3ea47178e2e 0x1f9c38b811f0252 0x6ec4b947178fe2 0x1f543ee8bed0eb3) (w 0x287e06c89729197 0x232c520c4db1029 0x28b43ea8129161f 0x1f9c21e87f10e2e))) (q (q (w 0x31c434947178fee 0x1fe4277870a945b 0x12cc21e884d09ee 0x1f740e08a2d0fba) (w 0x14641e74b97945a 0x202c1f08c849833 0x1d8c2f5866910be 0x3024498863f01e2)) (q (w 0x21842768a1b09ee 0x704259843d06ba 0x139c28c8c9e984b 0x2aec273ccb71526) (w 0x30943fc86170c9e 0x1f745cb812b025a 0x28b622b8525145a 0x2e5e27b8b031005)))) (q (q (q (w 0x2c12638c4a30c65 0x232c426893509de 0x10f43278abb18e2 0x32c630b87d5038e) (w 0x1f540948b970ff2 0x1fdc3f38717145a 0x2a026ccb9009a 0x40412d8253008a)) (q (w 0x2e3c17d87ff1566 0x245c248471783ee 0x1bd437d885f0d52 0x20438b81a28923) (w 0x1c5e3f887f30fce 0x28b656381f71399 0x71c4b980d905f5 0x7dc21e8a2d0faa))) (q (q (w 0x1a4c5634a2d8962 0x28b408f81290faa 0x1fcc65c87e70e2e 0x12441814693809a) (w 0xb343fc87d506ba 0xbcc34080d90212 0xbca38bc4db05f6 0x13fa516c303059a)) (q (w 0x1b543ad8a2d06ba 0x30141ff84bd095a 0x6ec59688cb0922 0x2fb43ea87dd087a) (w 0x1f9c29287170102 0x13fe3fb87f303ee 0x232a2d3c5a704cd 0x1fe238bc7dd0966)))))))) (q (q (q (q (q (q (q (w 0x1fcc5cb875b979e 0x1f9c27f87f10fee 0x7dc4ed8b3a89ff 0x33063308266945b) (w 0x8842bd8543171e 0x1fd423a8257040e 0x22fc3b18ccf0a5e 0x2c39c885f00da)) (q (w 0x28b406c810d08be 0x12cc5c4843d0382 0x1f7408f883f0fe2 0x4a43ea81f7139a) (w 0x1fcc34987f709fe 0x13665c87e7009a 0xa5c5c789d91981 0x7dc041825704b6))) (q (q (w 0x1dac49d83b480db 0x13fe355837d072e 0x1fec1e386790cd1 0x15ee49f8c128a87) (w 0x2f9a2adcac50ab5 0xc1c57d8693807e 0x1ddc3b686fd1022 0x1bd4181493b8252)) (q (w 0x57c0338afa958b 0x4a4354891702ba 0x3a40dd896680cf 0xe7410c874c9713) (w 0xb5456786988e9b 0x4b442646998c22 0x12cc07081c1184a 0x2002567c4f7087a)))) (q (q (q (w 0x7cc1334b8f86be 0x309617a82fb05ba 0x19a403386fb1441 0x204445f85429983) (w 0xe7410c8aee8a87 0xe644c54aef98c6 0x33562588972999f 0x86a66bc129172d)) (q (w 0x2f5c1dc86c5072e 0x14c453c837d082a 0x217c3bf876108c2 0x86e3a3874b1022) (w 0x22cc57981e914b9 0x86c5c8896f0702 0x10f460084f7095e 0x116a0f4c545038e))) (q (q (w 0x1343f1421b9162 0x1b162a28aee809b 0x22cc230801116d5 0x19ec6668cc10702) (w 0x151425d8c8f078e 0x22c621e81290e9a 0x164441a860d182d 0x116c10d87390b26)) (q (w 0x3302306c6090a8a 0xe041e3867d199a 0x13f4458860d06fe 0x4a43a687af09f6) (w 0x183621e87d506ba 0x99c1e785c313b9 0x186c30c859f1566 0x10cc46986330c6e))))) (q (q (q (q (w 0x136c465474d8caa 0x18343fb874d0946 0x21c43ea8129087a 0x13465c87e7046e) (w 0x22c60278c5e8c1b 0x157e1a686250abd 0x2264183803f15f5 0x27763e687c90dfa)) (q (w 0x37c076893b0abd 0xd743d784fd087a 0x30741d0455f8252 0x1aac408815f15f6) (w 0x11843a187390dfa 0x1ebc27e843d0abe 0x16d22afc12906ba 0x1f2c183863d051e))) (q (q (w 0xe0422c80670df6 0x1af438d87990abe 0x12ec64786d90cf6 0x13ec27e843d0c12) (w 0x157e094835d0f5e 0x128c2af874d0fed 0x21c43f3860d0faa 0x157e65c804d046e)) (q (w 0xd34147859117d1 0xc1c31e86270686 0x1d0437e88350f7e 0x18241ae87430e72) (w 0xe5c12685848cf7 0x245c2c78afb0bc6 0xc1c37a86fb0f8a 0x16d41a6821503da)))) (q (q (q (w 0x4a411b863d0b56 0x1e644ee860906ba 0xf1c36c86bf199a 0x116c22f839b06fe) (w 0x13ec27e843d0cf6 0x1f9c094835d0f5e 0x8dc43887d51972 0x1fda126c04d0fea)) (q (w 0x157c465824d1482 0x4a421e860d0866 0x1f9c11b88710faa 0x249a126c04d1972) (w 0x2cb40338cc1007e 0xf1c260867d0376 0x10f41bf838108b2 0x9343f9403f8252))) (q (q (w 0x171c0d140678fe2 0x9363fc87f10c46 0x128c12686810fed 0x2332260c7f90fe2) (w 0x232c12687f70c2e 0x1f54094843d0982 0x21c403387f90fe2 0x13465c87e7046e)) (q (w 0xac410a829480cf 0x1f4c3b0869d012e 0x105421b85330686 0x29ea04bc58f157e) (w 0x25c3e285590dea 0xdd449a826903da 0x1b142d987f51276 0x1b6435e893f0f32)))))) (q (q (q (q (q (w 0x1fcc38b8c13078e 0x37c57b8b970ff2 0x13d42778cd501da 0x4a421e84b1109a) (w 0x21c43ea81c70fce 0x19c65c804d046e 0x1bd453d821a812f 0x25c536859106fe)) (q (w 0x21c43ea8129087a 0x1fcc65c87e7046e 0x25e03384b1009a 0x213427a8af7195d) (w 0x71c094843d0962 0x17ac3df862683db 0xdfc22d821b0e82 0xd6c0f6424d8b22))) (q (q (w 0x32e43f3809706ae 0x1fcc03384b1049a 0x8dc02688710faa 0x32c43fb4097887a) (w 0x19c5cb87f9012e 0x8dc43887d50252 0x19e65c804d0fce 0x13bc2518b650345)) (q (w 0x2ce204bc7f10866 0x7b611b87d317a6 0x1f9a126c5850fe9 0x70c5464097812e) (w 0xc0c10382cd03da 0xdd635586fd060e 0x25c41588f90ff1 0x1f9c3ea81a30946)))) (q (q (q (w 0x1bcc0b040978fe2 0x157e16682f88983 0x32722d9c6fd0606 0x1d0c2dac45b06fa) (w 0x1d0a2e3c1f70b66 0x171c06c845f06ea 0x1f540fb8129087a 0x13242df83ce86eb)) (q (w 0x194c63b8be10c96 0xbe416f8b308c1b 0x2f4c21a8bc1126a 0x19ee0e782370fa6) (w 0x1fe41aa84ef0c19 0x1992306c7f1039e 0xc146518161006a 0x1aac33d855f0386))) (q (q (w 0x36406f80ed0dfa 0x183440188470e9e 0xdd41ae835b0ff2 0x7dc09487f1012e) (w 0x25e3f387d50346 0x71c66a80d90b8d 0x68e2588129087a 0xd3460e8acb17cd)) (q (w 0x20440b08afb0abe 0x1d0c39c86fd0d56 0xd5c1ad85b50252 0x37c07684f50346) (w 0x12c466a884d01b2 0x4a421e8097038e 0x25e0fb87e70faa 0x128c3f88b7f0fed))))) (q (q (q (q (w 0x16ac60d87f48347 0x68c5ec88ca86eb 0x1fdc3ea8129087a 0x2f541de41a38fe2) (w 0x14cc1c88397082a 0x1d3c3b5856715f6 0xbe42d9860105be 0x71c0fb8129046e)) (q (w 0x1fdc21e8b23143e 0x68c5cb87f9038e 0x19322afc7d50252 0x25541e785210b96) (w 0x159449a862d0c06 0x180450089050cc2 0x185c06c8bed05f2 0x25b427f894c8b67))) (q (q (w 0x213427785b31602 0x1fe42af83551646 0x1fdc0d18b97038e 0x4a403381f7012e) (w 0x32e421e87e70faa 0x13611b804d10e2 0x27e2033c4db1679 0x1343f1409790d6)) (q (w 0x1dfc3e58642809b 0x16b423b874b122e 0x2a0d1c39909fa 0x13f401f44ff81fa) (w 0x6ec6028b89095a 0x1fc425188150fba 0x10f4587835d0faa 0x1f5409487f70fe2)))) (q (q (q (w 0x55626c8154807f 0x12b62cd83890ad1 0x2aca2afc5211831 0x7ac45745b386d6) (w 0x171e1a4804c8b6b 0x1fda2e5c3970769 0xe5c23b45c78b8e 0xefc20283b28c1b)) (q (w 0x16ac2c246438776 0x22cc63487388cc3 0xe64576467b88c2 0x176c2b4467d89fa) (w 0x1ec0fc839104b6 0x7e41c885688d7f 0x1bce0bd800a8d8b 0x12c0548b53079d))) (q (q (w 0x1a4a025c00b17aa 0x11ec401830507fe 0xd243fb4693887a 0x1a4e16786928e2f) (w 0x2a3a6c9b513cd 0x3cc43047999382 0x217c4088c368f7f 0x1540b186a30d42)) (q (w 0x300411b84af03d2 0x13dc2238127087a 0x7a60e3804d01de 0xa5c11a47c594ae) (w 0x12ec255869c902b 0x165662085948977 0x248c25981bd1251 0x233621283ce90d7))))))) (q (q (q (q (q (q (w 0xc6a3abc7570a59 0xd443ee436d86da 0x23e61cb83b886a3 0x3bc21e84f70f89) (w 0x241a3e2c1c7009a 0xe5c3304905873a 0x248e1a387dc920f 0x20fc4cb813b020e)) (q (w 0x249e026883f83a6 0x314c07d81410015 0x50609e81cb176e 0x24a63f887bf0fba) (w 0xfb249dc927009a 0x2acc02883b902fa 0xfb612d82570bba 0x1ba412c88131871))) (q (q (w 0x77c10282ef058a 0x36407d800b07da 0x47c0e58bb718a6 0x24ec3f382cf172e) (w 0xb9c22b87bf0fba 0x1fc42a58083009a 0x2e5c3f343ed924e 0x47c3f886bf026e)) (q (w 0xc444e945dd907e 0x1afe25184cf08b6 0xbbc309801908c1 0x932309c6eb10be) (w 0x81c1cb85ab0aea 0xc04126c9810c82 0x184c37a87470f8e 0x4ac0e58bb701b2)))) (q (q (q (w 0xb3c1ae8b97025a 0x1efc3ee89290fce 0x20fc3f884f7087a 0x1341f687f30bba) (w 0x1b5419f872687db 0x188c21e8cd10dce 0x151402682cf0b8e 0x177602682cf158a)) (q (w 0x4ac1ad82170611 0x2e9c33486dd0732 0x9bc22f833f0662 0x217c3738cd1068a) (w 0x171c311843d0dd6 0xc262a2804d059e 0x12940bb86ad0d75 0x198c1a2833f03de))) (q (q (w 0xbbc22f80030256 0xb3c375885f0c26 0x1fe2001c43d068e 0x171c1f681ef8c9e) (w 0x19843fa43998faa 0x1904103837487db 0x198632a87f086eb 0xe042da46638b8e)) (q (w 0x1ab65cd86690b6b 0x198c2e384f703dd 0x1ce42ba8b068e4f 0x302422d8641043a) (w 0x165c176483f887a 0x2fcc3e3825d1016 0x12bc5eb81a3043a 0x8dc21e891f107e))))) (q (q (q (q (w 0x1e4c1ae85c70c46 0x4b432e86c11736 0x13407180f5172e 0x26042578c8484bb) (w 0x217c48b87cd08b6 0x10f437a86fb0dfa 0x23043e1897c85db 0x2e6c1ae82ed04ba)) (q (w 0x9760268b97025a 0x321410e891911f5 0x10f41e38c090346 0x9f241fc04d046e) (w 0x81c3e981ed0592 0x286c18888f30392 0x116441f84890c1e 0x1974360825d06fe))) (q (q (w 0x2e5c1ae812d1736 0x171c173864f0ff2 0x1f7416781cb0106 0x1f544528663068e) (w 0x3d407187270732 0x200a13ec54b009a 0x85c157479d8f3a 0xc041a287570a8a)) (q (w 0x217c37e88110ec6 0xabe16787430e72 0x260432085750439 0x12a10ec811106a) (w 0x5ec29183350622 0x6541fb82850c32 0x128c5eb8cc30c6a 0x87439c845b068a)))) (q (q (q (w 0x1f7429282ed123e 0x4b408f843d068e 0x166423982cf0f3a 0x247a025c7f90fe6) (w 0x1dac3b086fd043a 0x11641c283d30a5a 0x16643fc86c50096 0x1fcc06c82370c9e)) (q (w 0x197436086651736 0x3d4167879d025a 0xd1c3ee81cb01c6 0x12c1ae81ee8097) (w 0xc842e3804d04fa 0x198c3ea8399114a 0x1b0410e404b8e4e 0x7ac37e865d123e))) (q (q (w 0x118445787430e72 0x4ac096835d087a 0x7240f641ef972e 0xa1c177868703be) (w 0x8745f986e90b62 0xb3c11b891f040e 0x87632e86c106ba 0x245c3e682711301)) (q (w 0x1bec37e86eb10be 0x20fc0d1821d0dea 0xdfc1ae843d078e 0xe0432e86c10cd2) (w 0x4b411b804d03de 0x117a10ecb970256 0x8742528271855e 0xe04334893f0e46)))))) (q (q (q (q (q (w 0x13411b843d03de 0x2e5c095812d06ba 0x1f1c126891e843b 0x87400186f50e8e) (w 0x1fe45cb835d025a 0x13433185c70c9e 0x8dc1cc87d5114a 0x19ea025c04b0e4e)) (q (w 0x313a126c5f30bde 0xabe02e827d8cca 0x118422f838118cd 0x319c29742ed887a) (w 0x217c33a876304de 0x71c07782ed0e86 0x148e15886868733 0x77c36d81ed0b62))) (q (q (w 0xd144ad8c4f067e 0x26041cb8c5a83db 0x1bbc40886a90ece 0x1fd411381ed0dd2) (w 0xdf41c0866503d2 0x188c21e846108be 0x48c3fc8c030fce 0x193c2238399024e)) (q (w 0x198c07781c70b8e 0x7a6026804b0e4e 0x20443b18c8b1301 0xe640f4873910be) (w 0x171c32784470ff2 0x3bc33181c70e4e 0x15620f4c04d0096 0x1f1c2cb880b05d2)))) (q (q (q (w 0xd541e1896304d2 0x1f143fa82270636 0xdfc1c08c4b0f26 0x7a416685f3049a) (w 0x193c3fc8447023e 0x1f9c2e38623087a 0x1c9c33181c71806 0x7a6026804b01de)) (q (w 0x7b607781c7088d 0x14c402a8397155d 0x20443b181631302 0x1d0c39c885f0d56) (w 0x105430683bc849b 0x1d8c0b1853100aa 0x1ce442f86ab1022 0x9a6077843d0e86))) (q (q (w 0xe66093812318dd 0x1dac23b8bbb0a61 0x58c35086ab1022 0xf6c1be843d0732) (w 0x71c134846108be 0x7b60f6843d01de 0x12c393866303d2 0x31b4491404b809a)) (q (w 0x1f5402585c7009a 0xf3a0f4c7f109de 0x272c29d8845098e 0xe744b8426983a6) (w 0x2c543fa43998432 0x2e6c29dc39907b7 0xb3c30b843d17ae 0x1bc2306ca6b0fce))))) (q (q (q (q (w 0x1a4c33c835706b6 0x204445f8303068a 0x116c3a187390dfa 0x29ac3f382cf0c1a) (w 0x38c21e804b0b8e 0x24fa306c04d01ea 0x18341bf8c130a76 0x185c27a80e301ea)) (q (w 0x1fe453587e7059e 0x13bc02585c709ee 0x280229dc43d009a 0x1d0c37e830306aa) (w 0x1f9c167843d08c2 0x1fe42e384ef14d6 0x1836026804b09ee 0x18540bb80cb0e49))) (q (q (w 0x17741cc8357127e 0x171c311843d0a8a 0x1acc1ed804d059e 0xe0460986d90daa) (w 0xd1c29d860d06fe 0x1f9c30b84f109ea 0x171c27b87f914d6 0x32e02684ef0096)) (q (w 0x1fd44208ac90b6d 0x1bf445f87f9162a 0xdfc22d87430e72 0xb3c3cd8bd7078e) (w 0x11d4096812b0d5a 0x185c53587e70196 0x13dc27a84f10ff2 0x13421e84ef03d2)))) (q (q (w 0x1fc2065c04b0b8e 0x2ba439c41779396 0x211428383ce83d3 0x74c0bb806707b7) (w 0x13449187f10faa 0x1f72033c04b0b8e 0x1fe43df853b8396 0x1f9c45281408bbb)) (w 0x1d3c3ee86fd167e 0x1343fc88030f7e 0xc1b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,69288037761435769936287948907093327878),(2,25389360799404313821626372),(13,118211191816324),(14,7674638256168252850309),(17,13960265861),(21,108312298430598),(28,1860056471401062422),(29,846840451219166216171825692679),(31,3083240734005459473779599006425128),(37,1157518019946799189),(38,761165517469425716),(50,402911604487568148167359253387199425593348),(51,6235467924057472278552),(54,9335083926778918805657),(64,1013411083376205977),(66,4685909891718528237593),(74,4422080338314117699579800034803847),(75,140754602934444),(77,1216014784571498502),(80,1153061708313116883),(86,67102983902946036691419280),(88,13245230645675735433224),(90,31133566403654604560826376),(93,62870636581021727692275848),(94,108202698242201285713911815),(100,12544200348019135275027),(101,51080953256401209223979032),(105,127008761045158),(114,10330320812410021150725),(123,15717068780756244143063044),(124,13208337187768711176199),(135,7859141721854412128389),(151,1992356458997481521156),(152,3172948079714691497988),(155,100615582834820),(157,10268893316),(160,828762948092797081),(165,122060220588179),(167,1040453574143393927),(170,123709890871453),(185,828750302635253896),(187,1153060606586388576),(197,703177750596666467320108105748),(200,1071983720276615343),(208,1004423673719980172),(209,38387232159450403762200638),(213,1148548762098712766),(240,1472738107891236910),(244,1535779155819012118),(246,30226724582102228453990425),(247,172880225866910014581160223139768662556692),(253,828761848849604741),(261,59488956659663841706005026728650768388),(262,31131979875570177766735876),(265,89464348038143194538647559),(269,267426484283635825972804730948),(270,28082517534498068704632868514101125140),(271,9408668240540165546134),(285,127008492937429),(286,118211594346631),(291,10920940892388331790341),(294,6916616140935117606556350921515028),(302,230051983642608178828352458867517289848853),(303,4648863265240792809516),(305,1153060608331710662),(308,1153060607929073817),(309,6004316231099598000573751083728900),(311,11363649242107861958661),(312,2427716888119668927062416240971103062545342602608292036614),(313,131407143452876),(314,60487095108641116949374121985440030740),(318,4685756745689214271492),(324,68917073743751320328970388),(328,1711436585126035507),(329,13208337187768711503919),(330,124825649438156246720233486),(332,127008023117960),(335,824258249356419222),(338,77078319186390184499609757),(340,828758550046113927),(343,314455812183571598607749554182),(346,139103590449316),(347,27203819665191653647720494),(360,31131795439656287464644612),(364,19042574141505591390339090),(374,6896269358449164832930028966830100),(383,222105241501725),(388,567619070521377446126572259874361573539846),(392,1786065),(406,1153060609606770845),(408,1837537925522219101),(409,167681563672652),(410,76774980719648480066453646),(412,124258908332187),(413,4649007398023202455628),(424,10470006837),(425,4575053767648745979932),(434,100617462030500),(436,140200551833772),(438,824256600089084054),(439,8449433044008532385925),(442,115457101705610652214083623),(449,140754468692125),(450,3689691126247949647876),(460,31133049957870936080433159),(461,12544240884268098854917),(471,127008023109777),(472,11437445230550093045801),(481,12819292332),(483,224306412503116),(490,1585320401457225760),(493,1153045214631919776),(494,257522057164172478927826354196),(496,881516070503235683983752314957),(502,108862792130662),(503,945824576877196547209141010476),(513,4605245458077011133855380658710488512095895556),(515,140753327743152),(516,1035950524204638342),(543,1265563178176782358),(547,28412966877236173258014740),(558,12544200349122673803284),(561,13171389646529085603860),(581,1711436585126060123),(583,67797849085458154250345060816981925908),(584,93997672215712058747043860),(586,126035018123768025208995866),(588,1017935026519163058),(598,15369609380),(604,1585335794821480477),(605,37782363340203724858834988),(608,2287612455515962130440),(627,633902378470293657721645662364),(628,1135030266232471708),(630,12987079838376353505309),(639,815235655193903236),(640,1531292598890307652),(647,1153061709319774415),(657,38387453479833145385943057),(669,10805780508),(671,1153045214564843665),(672,1153045214430601376),(673,562163752206663922295627062543898512605188),(678,126035018155287723565793317),(680,67103057658391635908771985),(682,1153060607459180701),(685,257522057164280582913217036324),(687,17114587340),(701,29319956398883712532529156),(702,11474370266987869290534),(714,4021840609816753848364),(723,1139541013222080686),(729,140200551784617),(730,30528513261087326856183813),(739,1135000021809946709),(741,13960249415),(750,76772730086224762210263093),(752,9445881513402145546409),(754,1139540462862188716),(763,1927607717301207090),(774,5152150509306052706143261990494230),(777,8458012418423302814398211323740166),(783,140203706269883),(801,1035945575193837702),(803,140754603163823),(812,213856219611140),(813,3481897),(814,216055242866692),(815,140754468774075),(816,17249050720),(818,222652312633348),(819,3318039),(820,224851335888900),(821,7748447747163028619411),(822,38388006895683750760792096),(823,1589840494832894014),(824,213858904293420),(825,38387195238940657773371433),(826,3547445),(827,1860056471401062438),(830,314470019275912684101796749334),(831,279245718563225617),(832,140204712927452),(833,3318031),(834,3350799),(835,4685968442362444513312),(836,3481873),(837,1585320401323024416),(838,3547409),(839,216057927548972),(840,213861052039244),(842,12987079838376621506589),(843,120960574922900),(844,38387453497858540018556983),(845,3173083187703512612868),(846,3320765255823988736044),(847,3350807),(850,3449113),(852,3514649),(853,3547417),(855,3219739),(858,3318043),(859,240186059803931909357631078412),(860,3547421),(862,3252517),(863,841875699426501891853336092754),(869,3449129),(870,257506036793998641153001570312),(872,3547433),(873,216060075294796),(875,217707194990636),(876,222657145061452),(877,222105241501740),(878,224854020571180),(879,124826092304153396034289690),(882,1396146124343336982),(883,1878068121400131634),(885,3416373),(888,2140029502323630850052),(889,86322065752196),(891,3137847),(894,3547447),(895,1139532215585702045),(896,139103053660317),(897,8523251547150365327510),(901,17114833118),(903,3547457),(904,3187015),(905,62870636653085369849487496),(906,886458763938104537795170590758),(907,2064437),(909,3252551),(911,3252585),(912,139103322210457),(916,217709342736460),(917,1153060607928541337),(918,881506399244266231986032812052),(919,107598382910851808959569961),(922,76170591758968490734878868),(925,2941269),(926,115457101795687044351639596),(928,3514709),(930,2810153),(932,4686035998007800537158),(934,314473646274736963223181312038),(936,127008693756039),(937,1139534415078260870),(940,27808430166940115682902036),(941,16980418686),(942,125908377272456),(943,140754468946093),(946,2892057),(947,3514721),(948,125909182619784),(951,1126024165750956215),(952,1153060609606500526),(953,3481957),(956,272378244514577812723161440294),(958,3449191),(959,3481959),(964,125909181988997),(968,4021840617514677665836),(971,1040455772025577641),(972,7342632904285098229892),(974,28412966877252667945926678),(975,1860053722890649650),(976,38388006882169101574660118),(977,140202833862860),(978,138001058799764),(979,120960574496901),(980,15369781453),(981,693271812246240726328182636550),(982,1153045214564942031),(983,38386863152510234679238678),(984,1148544913740587177),(985,101167217918085),(987,3416445),(988,12617996332616565071891),(989,114358336675909),(990,9445881514501657575622),(991,4685909891720541544477),(993,3137877),(994,230051984048263800355268608504184332271641),(1021,12618036870511105556559),(1022,855785096552554646),(1023,828761848581169285),(1024,1720444885033271358),(1025,1540282755446382614),(1026,6383316631413488566420),(1027,1878069770868924493),(1028,1720444882952806462),(1029,3416421),(1030,28412966809682178847457288),(1031,1148536116574019782),(1032,3383639),(1033,3383607),(1034,1035927981732978822),(1035,25691961310803128658108438),(1036,38388006945224996063715360),(1037,37783433323428041827393568),(1038,1531332180906229780),(1039,130857387319462),(1040,10330568524683647590420),(1041,2810137),(1042,1265563178176757782),(1043,1396149973305188390),(1044,12655038443398636167190),(1045,4686035996358532849689),(1046,138003474981012),(1047,1153061709319864540),(1048,12544348973408069525524),(1049,140202162667673),(1050,3383679),(1051,815239504021577868),(1052,123709488226454),(1053,117112082432133),(1054,117112082702469),(1055,20490262405530599802448368360320120601508285494440544059187206),(1057,990909030104211609),(1058,140752589545632),(1059,3468402264857574031380),(1060,2793793),(1061,7674552683927042113669),(1062,29319919527919614859411478),(1063,38387896273767753061204000),(1064,38387453493361538668937248),(1065,101716973527080),(1066,140200551858348),(1067,7932847631706153353351),(1068,2941271),(1069,1148519072331514006),(1070,1148519072331612310),(1071,3416405),(1072,4685909891720541347860),(1073,139103590695125),(1074,29319919527919614859722784),(1075,1445708812874547232),(1076,127008022667411),(1077,29319919496391666742566937),(1078,115465033918161135642271766),(1079,123709354033357),(1080,101715093651496),(1081,140754603188460),(1082,122060220317831),(1083,17114521735),(1084,1720444884831944759),(1085,3137857),(1086,3136320334185749331972),(1087,2287643989510319243286),(1088,4685720720192743718944),(1089,7010469897823791005838),(1090,8191061518541202309262),(1091,123710025187532),(1092,140752589652128),(1093,11363577185613537116185),(1094,84122639433780),(1095,140754468774108),(1096,9408839381174900383916),(1097,101167217746067),(1098,117110337872019),(1099,118210855846020),(1100,3449175),(1101,8117351106738832703633),(1102,1824027674583752780),(1103,1139527817807241364),(1104,13758939272),(1105,100615448477828),(1106,101716168220726),(1107,140754468577437),(1108,1391662868097286164),(1109,1535756613347213332),(1110,25692699239112873404039188),(1111,25692699239113973116993556),(1112,999908529421893767),(1113,257522057164249056065618214932),(1114,7010591510958125162646),(1115,210560637861920),(1116,118210789007510),(1117,140754467790941),(1118,1013428127349784711),(1119,3383655),(1120,1720444883154198590),(1121,1153060608801546448),(1122,7932991765588678590617),(1123,9445872500154973159629),(1124,140202833739929),(1125,5756068748723980222486),(1126,123709689569484),(1127,1144045712428294318),(1128,1153052360450875589),(1129,1153060606787821737),(1130,115465033918153988346667030),(1131,9445804923617285578888),(1132,101167352160404),(1133,117111746961556),(1134,720660063086346385),(1135,1396185707164614694),(1136,828750302903738501),(1137,1783495277937418316),(1138,125909249728676),(1139,1017933926403367090),(1140,13758922888),(1141,14295867528),(1142,4095636601008770613294),(1143,38387490409365485067534399),(1144,4685896367176019271718),(1145,38387896201690914952200230),(1146,3320765255821304053764),(1147,1711498158918287452),(1148,114362363740231),(1149,12618144956902162448454),(1150,139102919516317),(1151,1589804757013643302),(1152,1139536614974398660),(1153,1441221703438303264),(1154,31133160660864922755940356),(1155,127004733988935),(1156,1396149973036736550),(1157,107598235332395619655786537),(1158,38387896215219308503482400),(1159,15385147574503235821645),(1160,130857387548838),(1161,1932097572764876880),(1162,102767402561894836414881874),(1163,3514711),(1165,4685968444013389733913),(1166,11437373172956055117849),(1167,1396185707164639270),(1168,1139534965237235890),(1169,1278005),(1170,1387199398496583700),(1173,1540282755446382662),(1174,9445804942310728138925),(1175,9445868003702574022860),(1176,38386973855493775927328800),(1177,833265998501306502),(1178,1148517422460141725),(1179,1544764912113598486),(1180,14698602646),(1182,567044848352715553701045698645),(1183,218254266122244),(1184,38386973855493776128655380),(1185,1531274456545517588),(1186,15503843494),(1187,67102135280663800793243798),(1188,10330361346455935041553),(1189,7010591510958058078358),(1191,1531305793096949828),(1192,101167352160420),(1193,125906363785385),(1194,1148538865957093533),(1195,38386973864499874327928857),(1196,10957834409676634619940),(1197,11363577184513824161817),(1198,8707655931444088512657),(1199,1126004372998078621),(1200,1265564827779727392),(1201,1720444882952634419),(1202,15237582613717973393446),(1203,26297272829385728552280084),(1204,1265558230038773780),(1205,118854636663162253121731854344),(1206,26297272838392927807021076),(1207,465523393665058907057361380230751223595012),(1209,27808430166941764950343700),(1210,1148555359906652350),(1211,140203706245310),(1212,10330424401798990340103),(1213,1878047779361161236),(1215,1153061709319880894),(1217,1031448573777313925),(1218,1540278906014556182),(1219,10330415389651463372805),(1220,990879889489035411),(1221,29319919505397767626555414),(1222,7674624745369370738828),(1223,1031445275242373253),(1224,1126024165952250003),(1225,7748434238013413949587),(1226,117110270566547),(1228,3579082725449997352992),(1229,6789226070776395014292),(1230,1400667318371532822),(1231,1040455769877504071),(1232,828748653367836820),(1233,122060220833942),(1234,8302003224201131196573),(1235,14093884498192760496183),(1236,1013430876867526816),(1237,267426484283635801780595769380),(1238,3579051193653321211912),(1239,9445872477612233072813),(1240,7674638264415596716168),(1241,1139534415548506272),(1243,127008962699430),(1244,120960709206164),(1245,1400689310483333182),(1246,257522661627167870579594543126),(1247,828750302635278469),(1249,828762948898054278),(1250,38387490413869084560539692),(1251,1441205211233648665),(1252,10330361346455935025169),(1254,828761848245624985),(1255,1040432681274720431),(1256,13208765030283403345958),(1258,140754468946149),(1259,959382182505652377),(1260,124806919266468),(1261,1022418282630906004),(1263,8191210148874247389329),(1264,1148536114828992693),(1265,12987070831177568526368),(1266,76473819184913246393303190),(1267,13208364209916567396390),(1268,8301827554674377588872),(1269,8117310574342186369157),(1270,1071978770998018193),(1271,954848893111279751),(1272,1720444885033402430),(1273,1153061707239112876),(1274,140200014946457),(1275,1153061707843354796),(1277,125355601207437),(1278,12987070831176427241489),(1279,12986944723789791100945),(1281,1787959290313760772),(1282,13208364209366676987945),(1283,1148517422661345425),(1284,29319919473846178935898120),(1285,14631444625),(1286,118209647976595),(1287,15089819488500987387925),(1288,123622995615113317506555912),(1289,8523395679381877997718),(1290,119861197504711),(1291,990909030104211590),(1292,118211795656837),(1293,4685909893919564873760),(1294,114362967720069),(1296,1396149973036507155),(1297,990909030104211613),(1298,12987079838376621940768),(1299,314466089898014508338383159316),(1300,140202162667727),(1301,108202698242201285109932073),(1302,9335083926778918805652),(1303,127008492937366),(1304,14430126287),(1305,1139527817807437981),(1306,139102516822221),(1307,122609976590540),(1308,14967038156),(1309,118211594518678),(1310,1026937276561686660),(1311,14094708658021262041135),(1312,139103321694332),(1313,14899929223),(1314,373896278838049340145084588064),(1315,1026937277233332422),(1316,13023973324872827199510),(1317,12987070831176964505632),(1318,118211393142934),(1319,121510330744989),(1320,959382182505652371),(1321,14429642884),(1322,990910129817165981),(1323,29319919527918515347783700),(1324,1720444884831576111),(1325,815243902537891988),(1326,4575283472122610548780),(1327,923346788416626824),(1328,405368501919383568),(1329,115465033918169381509677135),(1330,999919528229519510),(1331,3099395315889445421062),(1332,140204713033950),(1333,1153061709319749815),(1335,1148547662855405744),(1336,56494725369673081613575009960063975428),(1337,10330559504839539302405),(1338,10330559509787811454981),(1339,841829755485587614731245502468),(1340,886471457437845056170932953120),(1342,1459212464192790532),(1343,184724061036560),(1344,1148556458747240655),(1345,9445872497403442266260),(1346,210015244501051),(1347,130857387704535),(1348,140203236540631),(1349,115465402853049207104331808),(1351,8117490718327281189009),(1352,127008023158934),(1353,17114833116),(1354,10367538570177045381128),(1355,959367887847833757),(1356,257506036793989633953746812936),(1357,13959757895),(1358,68916594074378699415814276),(1359,115465402853036562720612384),(1360,945862056898437423727169757278),(1361,968378385771675814),(1362,100617462030484),(1363,886461786031288140784453672992),(1364,932341890627543180),(1365,14021056788617746849869),(1366,1837529677708247086),(1368,1139515171880190109),(1369,12483698857),(1370,140203236565158),(1371,222105241526313),(1372,127008761110703),(1373,17114833069),(1374,10805813264),(1376,936845490053595281),(1377,1468220762757849127),(1379,1278077),(1380,1396172513025081391),(1381,51509674068472335329081600336944316420),(1382,13208337187768711651407),(1383,2576123541720889508418066762145813),(1384,828761847977156741),(1385,1139548160517742812),(1386,4612091385279905382444),(1387,1139534415078654100),(1388,1540298698834763798),(1389,999917328870596761),(1390,84122438541444),(1391,828750302635163783),(1392,101165338599559),(1393,828750302635262087),(1394,990912328840544404),(1395,125909249466541),(1397,129757876101316),(1400,125908847075538),(1402,8449437547608159789189),(1403,4612122917624860639254),(1404,140752589668512),(1405,12617964804669589348377),(1406,120960574963845),(1407,3579051193653321211926),(1408,1261061223655587860),(1409,12655038445049581330454),(1410,140754602934447),(1412,140752589668572),(1413,120960574529669),(1414,9445746397716004733073),(1416,130857387704527),(1417,140203236540623),(1418,1153061709118496990),(1419,1153061707440578750),(1420,125908377288852),(1421,8449559153044570308740),(1422,140754602811582),(1423,1139548160517644445),(1424,123709823836317),(1425,17114832989),(1426,720660063086346373),(1427,1396163716931960851),(1428,118211594543254),(1429,84122707067025),(1431,1441205211233591313),(1433,1720444884832075831),(1434,1950087779065298964),(1435,122060220809351),(1436,761199607497760904),(1437,139103590695076),(1439,1396185707164639254),(1440,1153045214430625999),(1441,1616862088905768998),(1442,139102651064525),(1443,1139528917520195737),(1444,13893140616),(1445,14430101639),(1446,720660063086346375),(1447,15101255815),(1448,1013431976714674336),(1450,1031448024155627655),(1451,1153045214564941984),(1452,968373436022988947),(1453,120960574455955),(1454,125909182128261),(1455,125908376821907),(1456,1261023840260243476),(1457,130857387614374),(1459,1013431975909367965),(1460,7563957791726800871560),(1462,140754603188453),(1463,140754602811568),(1464,125908511531215),(1465,122060489285782),(1466,129757741736132),(1467,15101100168),(1468,828750302635278471),(1469,828762947488784519),(1470,1148518522240155798),(1472,140204712960220),(1473,1013411083510292628),(1474,7932928714642126086279),(1475,1022418282765140118),(1477,1067478470241157318),(1478,6287802009404685512048074960191492),(1479,1720444885033271343),(1481,1076486769141743812),(1482,8707894651362471149736),(1483,4685909891720541560854),(1484,38388006954232195318456352),(1485,1842018980395655174),(1486,959366236768223379),(1487,9445881522748464226476),(1488,15237433991081979469849),(1489,6789122479188201341073),(1490,1468229559052197894),(1492,1139536614974202029),(1493,101717040627753),(1494,140204712976574),(1495,4686022490505305563183),(1496,1130525566690705558),(1497,77077802650529023699435670),(1498,14093884498193632993367),(1499,6789163015433339715732),(1500,6896645738466578810302791351443538),(1502,1130524467044843668),(1503,12618469232568678670418),(1505,761196308224721044),(1506,105181121517887267174752284),(1507,7748752081750438496603893685411872),(1508,1126004372998119581),(1509,7748727289405614060789395989651478),(1510,140754468700333),(1511,17114833125),(1512,1026937276561793160),(1513,9194242064),(1514,80273543823400),(1515,1837521980522930254),(1517,7932928713543084351635),(1518,1148555359436914863),(1519,26296165952668867930267652),(1520,9445746397714998100125),(1521,122060220211335),(1522,1720444884026613847),(1523,3763487110841554223108),(1524,38386900045993434027507756),(1525,1022438075987951764),(1526,85772108210197),(1527,86321931657350),(1528,123323420545420914286247968),(1529,30829305680793252013326340),(1530,274854424721399925251499933700),(1531,191870819483724),(1532,76775497444674020832575662),(1533,626468994619155837600761454742),(1534,130855843766437),(1535,314466089824205014045408100372),(1536,29319808824936074953621524),(1537,28412966877248818111520788),(1539,140754468847821),(1540,948300457214053257685785829461),(1541,1022632168259496368033604354070),(1542,11363649242107862130708),(1543,828759099802173573),(1544,15717068780757343856017412),(1545,1783478785128718412),(1546,3763541157889266212870),(1551,55616491367525793297137797),(1552,626473226450000462390811525276),(1553,56494056017969720086927536568496480277),(1554,828761848916811924),(1555,38387896242242555199545369),(1556,10773132750418941878293),(1557,1603338648727339053),(1558,224854020628526),(1559,27447959598),(1560,14610393324560448962604),(1561,122060220711065),(1562,3813567642067318199992365231652444036218953734),(1565,2576175538225075449395465706487852),(1566,1531274456680013892),(1567,1002816058657857559997156835332),(1569,107598235323386772274356229),(1570,6896247072203837765527830072967172),(1571,14020088513050138288205),(1572,143617668984422448746939432964),(1573,1842020078028251140),(1574,30829748429675369062522886),(1575,222109872152620),(1576,13208422760010325221414),(1578,14647106637931078631428),(1579,240187571441019947888413081617),(1580,7748456756011550802067),(1582,707149264204210309),(1584,10330568516986596392967),(1585,1012738319093439253095324467204),(1586,15237452008780970213426),(1589,115461750888668850079776862),(1592,140754468946013),(1593,1639378991155281996),(1594,1153061709319880879),(1596,1819484489450373164),(1597,1153060608197394608),(1598,100617461899412),(1599,100617461932185),(1600,29319882602901317951209476),(1601,1040455772025577607),(1602,123324527485173324740878398),(1603,2619680866042317520900),(1604,7305658333200229924999),(1606,139103321694361),(1608,138004548853956),(1609,76473302878739515617616004),(1610,855785096552431751),(1611,1819488887966720044),(1612,139104999932077),(1613,125909249400996),(1615,1153061709118423212),(1616,13134568226422474448932),(1618,27112415278),(1619,1062190940680720776838831611925),(1620,13134550211474074664996),(1621,1153061708313116847),(1622,88520954478620),(1625,10330320810210796642311),(1626,140754468946125),(1627,140754603188429),(1629,140204712886445),(1630,77078356043826992294207638),(1631,1153061707440685213),(1634,37480242601799905253564444),(1635,855785096552456327),(1636,100617462030436),(1637,12282159236),(1639,255044968012293734397450125334),(1641,101717107875892),(1642,309514329408786528776199782420),(1643,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746917,get4 s2746917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185606c83211335 0x185402680f30a75 0x128c09e8cbc8a77 0x171c3068321108e) (w 0x2eb43fa453b8a76 0x38c07a86650732 0x153230ac2cf087a 0x211c17784610662)) (q (w 0xd1436d86dd0c2a 0xd5c1ad867510be 0x1e743a7874706aa 0x14ec3f382cf1006) (w 0x13421e860d0c72 0x32c3ea85c70c46 0x29fc489433180ce 0x286c46081c90f96))) (q (q (w 0x9741bf8459107e 0x1b0c5cd873706ba 0x13407180f50cca 0x17745db88a5025a) (w 0x1343fc811f01b2 0x50410e87e684bb 0x1343fc87bf0fba 0x1fe410e88a48a77)) (q (w 0x87612e853b04ba 0x1db41a285970aad 0x157a12ec5450a86 0x185c58a85b9180e) (w 0x129422c825c8a77 0x171c311843d095e 0x97602680f501c6 0x1d8c2cb83d70a59)))) (q (q (q (w 0x86c2ad885f03ce 0x1dfc56641e788b6 0x1fec3b0874b0a5a 0x14b210dc3c70a86) (w 0x20440e4876114fe 0xee41cb892b10ca 0xdfc10d84890622 0x151412e81e706fa)) (q (w 0x188c21e853b0fea 0x3d4071804b0b8e 0x79e3c98737009a 0x79a10dc357192d) (w 0x4b45cd821d0106 0x36408f8bb7114a 0x3cc3ee81cb009a 0x1cec4f341e7809a))) (q (q (w 0x128c2d5820708be 0x20c65d88d704b2 0x168416285e10fea 0x10f43f388a5043e) (w 0x9765648ca4843f 0x14ec3fa83090dea 0x4b409585b50cca 0x13421e821f059e)) (q (w 0x18e408f804b0b8e 0x19c19881e7043a 0x1f52033c7d50196 0xf6a065c7f104d2) (w 0x1f540e980cb02ee 0x136c49140cb8fe2 0x79e2ee8bb682ef 0x1fcc025888f0b8d))))) (q (q (q (q (w 0x2acc203421d80ce 0x133c1e785990cbe 0x171c10e821f89c6 0x1f7403387f30096) (w 0x1552033c04d068e 0x136c4d98b570a0e 0x12c2e3821d839e 0xd1c02642698fe2)) (q (w 0x99a134c2690fba 0xc6c30082e101a6 0x128c5e643098786 0x117c3fa82270612) (w 0x111c08f824d0f8a 0x171c311843d09ee 0x71c02680ef0096 0xcc603387e704d2))) (q (q (w 0x157c271859f105d 0xcc43fc83db94d6 0xcc63f3804b0b8e 0x1fe453584ef10d5) (w 0x10f419887dd0f7e 0x9a4026804b0b8e 0x1fe2198c0670fce 0x101e27784f714d6)) (q (w 0x7b22a6c4a314ad 0x1f9c1988269080e 0x134033804b0b8e 0x12241ff8cc484d3) (w 0xf3c4b3896d12e6 0x1f4c214841f0386 0x10f42778b0d0a7a 0x73c0c181290c46)))) (q (q (q (w 0xde43ce43318fe2 0x4a416780ef1806 0x1fc40bb833086f3 0xd1c3ee837901de) (w 0xd5c1ad8c2c8663 0x13d440b897317ae 0xde419883ff838e 0x171c21e82690252)) (q (w 0x13403380ef0096 0x1a8c662897a8097 0xf1a026c15d12e6 0xdfc38e8bd704e2) (w 0x7bc32e8669127e 0xd7427b843d0b6a 0x19e5cb812b025a 0xffa134cc091909))) (q (q (w 0x4a41bc80ef087a 0xde649b847884e3 0x117a1ccc12d0731 0x163c39743ff9156) (w 0x10a625184590c6e 0x172420784110669 0x155e0e28948866b 0x9d6375880b04e9)) (q (w 0x222a2adc1c51391 0x1bd424886eb03c6 0xc1609482cf060a 0x19d4405858f0e59) (w 0x128c3a787470c6e 0x171e21e884708f2 0xc122e4c4fb078d 0x257c133430581de)))))) (q (q (q (q (q (w 0x18362a984608bbb 0xf3c18885bb0bbd 0x2f441d6800a8c2b 0x198e0b3810701f6) (w 0x9be07a88a904dd 0xf3a33cc0a704cd 0x18b40cd467b892e 0x962b38563004a)) (q (w 0x83e096820f06f1 0xb8c0058079183d 0xde618c8315045e 0x2f9c1e083c504d1) (w 0x92134c0f51736 0x159a012c391020e 0x159a1e2c5631926 0x82a316c39103fe))) (q (q (w 0x202c32d877f1886 0x78c2a286f50df2 0x17e448a4693859e 0x166444789d50946) (w 0x117c45d872c8d5b 0x1ace375885f1016 0x177618d822d0bb9 0x22c1e784231581)) (q (w 0x6540cd817f02f6 0xc1610883048847 0x1782360c43318f5 0xe2448045e18b42) (w 0x1b1664288fa8d87 0x18ac1e783a504c5 0x133c30a42638c32 0x186c19646158c6e)))) (q (q (q (w 0x16f42dd8267079e 0x294425432d914e 0xb2c03f83b9072a 0x179c4a283a5052e) (w 0x18cc2678311079e 0x115c2d0832d04c6 0x1f744538615114e 0x1f8c3ea80cb0f7e)) (q (w 0xcb629d87f88597 0x98c31942cb8596 0x1f7425188a70c6e 0x13dc0e3886b14ae) (w 0x232a30ac0ef087a 0x1c0c25184db023e 0x167c13183c30c66 0x131c13942638b42))) (q (q (w 0x98c31b85df09ae 0x1fc419884330fce 0x10f43f1832b0c2a 0x98e165832d02ae) (w 0x18dc139c5a104cd 0x18cc2fc861b1572 0xcb61b582668597 0xd141048a850db5)) (q (w 0x245c37e87cb123e 0xffc13488fb0e9e 0xd740f1826f0cca 0x10f416784f7041e) (w 0x26c2134cb970256 0x16c4343426f8582 0x199455b8c4f0db6 0x48c17684610702))))) (q (q (q (q (w 0xd1419f824d024e 0x10f407781c7088e 0x186c2ee433189ee 0xc24116830b04ce) (w 0x1efc3ee813d0786 0x193c3fc83310faa 0xc2e3f986550fe2 0x4f40e583c306f1)) (q (w 0x1f543df87dd0616 0x1fc432787f90662 0xf3a185c7f30caa 0x6540cd817f011e) (w 0x7242a643798e02 0xb1c13c87d30336 0xde421085bb0bc6 0x13dc21e85a10396))) (q (q (w 0x2f9a2a6c7bf0fba 0x128c498884d007a 0x9e43e9819b0392 0x10842dd85e3058e) (w 0x38c0e5837907ee 0x15ac21e854d01ea 0x1f543df87dd09ee 0x160a13cc5a10662)) (q (w 0x4dc1d6822f170e 0x9e4331810717de 0x1efc3ee84570616 0x193c3fc83310faa) (w 0x9e63f986550fe2 0x1ba440888350d89 0x10f42da82ef0cd2 0xd743d7812b059e)))) (q (q (q (w 0x1e456e430b89ee 0x5a42eec17b0a9b 0x72c18580d9032a 0x83c08f84a3095e) (w 0xb3c1ae87af04d2 0x10f413c87e7064a 0x1f7427b81e30ad6 0x1fe419887d50f7e)) (q (w 0x1fcc32a87f10c9e 0x14ea131c2630fc6 0x16ec58842698c9e 0x3bc0e38a5684f3) (w 0x200c097845e8663 0x1b4440887410076 0xcc43bb876d0eea 0x123a2efc43d09ee))) (q (q (w 0xb4c33a877318c6 0x117c1ff87430e7e 0x1514459837f0702 0x1624077843d03c6) (w 0x18562c48ca0891f 0x12bc252890511f5 0x10f43b685df1022 0x29e22efc0e301ea)) (q (w 0x1ca43b0874b0efe 0x10f449f840312de 0x7941c088b28807 0x49c09184af0806) (w 0x10f42238c0114ae 0x1922201c5450b12 0x2e7c1b485bf0cf6 0x21cc31985a10b3e))))))) (q (q (q (q (q (q (w 0x29aa315c64f0c2e 0xf6c3ee46638abe 0x1fe43f1864f068e 0x12bc3a38c3487b7) (w 0x1acc4598c01024e 0x3bc0e384470662 0x15142c481e3087a 0x1dcc52e86148cf7)) (q (w 0xbbc1ff86ed094a 0xd1419f806505a6 0x78c459837f0702 0x1fec032c5890a8a) (w 0x1b243a3877b01f2 0x188c21e86b30b8e 0x13dc33d85450b12 0x3e442c88fa8b8f))) (q (q (w 0x220a362c12f007a 0x2e4044818f0786 0x7243e9807f014a 0xc441e786c5109a) (w 0x4f40e58637099e 0x177c21486150b1e 0x19ec3ea85c701ea 0x13dc3df87dd114e)) (q (w 0x15142c481e3087a 0x2adc4d5442985fa 0xcfc1698665041a 0x1ddc33a834512b6) (w 0x128c31b858f0c2a 0x22cc1c08623091e 0x78c3a3803b0a8a 0x162421e86b30d92)))) (q (q (q (w 0x1cac3ee403b8196 0xec07780f30faa 0x1de201dc4290fe2 0x27141068665156e) (w 0xd1419f81270246 0x13dc0e384471802 0x78c459837f0702 0x10a62c48545087a)) (q (w 0x1cb422f84a514b9 0x1b24375885f1016 0x23ec3fd803d00ca 0x78c459837f0c46) (w 0xd142c48545087a 0x3e41698658807b 0x9d43bf82ef0f1e 0x1d3c3a3874b0cea))) (q (q (w 0xf42a2858903c6 0x22cc1bf83810c46 0x16242a2843d03c6 0x19f452e403d8852) (w 0xd14396833f138a 0x1d1c25286751016 0xf440188470e9e 0x188c21e88b306fe)) (q (w 0x13dc2a2858903c6 0xd643578174807b 0x183c24a88c10e66 0x14b45668a61083a) (w 0x7243bf87610f96 0x1d1c3a58811122e 0xdfc22c8803109a 0x38c2ef890b0d8a))))) (q (q (q (q (w 0x1efc01e80ef01ea 0x10f432a87f109ee 0xec2a2858903c6 0x1fcc3f182fd07b6) (w 0x150a01dc2630fea 0xffc1bf86e9094a 0x10f42da88af05de 0xd145c6403d859e)) (q (w 0x193c065803d01ea 0xe64593891f0ff2 0xc1416782110d26 0x78c2c4803b0fce) (w 0x98c3f187f30fea 0x9dc2f4403b887a 0x17e41888b950aca 0x166431b8631099e))) (q (q (w 0x2db43fc87bf0fba 0x9dc2b2403d8fc6 0x17e44ea4065972a 0x1fc4360806501f3) (w 0xf601d803d0b32 0x98e30c84cf0c69 0x180413383c30679 0x19416082c7031e)) (q (w 0x29403f80bf0172 0x6e40e487d50fa6 0x138c52b8331079e 0x1fc43f184a30c52) (w 0x166413183110caa 0x1ce441a863a80cb 0xdf45fe84610b56 0x181c5ca85630aca)))) (q (q (q (w 0xc4403286350bf2 0x193c3fc859904c6 0x1efc3ee84f7087a 0x19543f8864f0ff2) (w 0x1bc02940658fc6 0x5ec0da800b061a 0x20142058411081e 0x941bc816d17fa)) (q (w 0x72c09e8b950aca 0x962cc82630622 0x170c0c7c2970bc5 0xf0c18d895f04ce) (w 0x4bc0f486be84eb 0x8cc018806f00a2 0x1afa097c7d5087a 0x16ac46786410f86))) (q (q (w 0x212459741e98ff2 0xb1c2b487d31772 0x9de2cc85e317fa 0x103c0f485dd1109) (w 0xc6c1aa82770822 0xf3c13a8261025e 0x18042a3863509c6 0x98c18880250bf2)) (q (w 0xbf427b8599087a 0x72c09e80f501b2 0x1efc3ee80ef0faa 0x1fc432787f900ca) (w 0x241a012c7e30caa 0xdd447d4065840e 0x1d1c3e383b11212 0x4be1ae84f70dea)))))) (q (q (q (q (q (w 0x4bc30980d91341 0x83c3ea811f0256 0xc941678271172e 0x1efc3ee80250fce) (w 0x193c3f887f909ee 0x152c3f1803d0caa 0x963ef843d0076 0x161201dc36b10a9)) (q (w 0xe5c46f85ab040e 0x20d447d89630c82 0x1d0c39c86fd1022 0x99a01ec35d09ee) (w 0x4be2fc861b1572 0x2d020f4c3c30369 0xf0c381420f883e 0x9de20b853084eb))) (q (q (w 0xb4e03181c31531 0x8fa182c61b0b4d 0x16c0b043318e8a 0x18cc182863686d7) (w 0xdd6116836c860b 0x91a182c4db0609 0x22c1fa43798da2 0x16941c484e3085a)) (q (w 0xffe41a896287b7 0xcf406a849f08a9 0xdba06ac2e10ede 0x1944287436f85b6) (w 0x10762c4890a881f 0x1b0220fc1cf1349 0x147c38544298caa 0x1b6191806c88ab)))) (q (q (q (w 0xcd2040c3230101 0x16243bc43358b8a 0x123e2fe8aa088b3 0x82a1b0c3610d31) (w 0x734211420b83c6 0x125643e8a708847 0x138417a860308d5 0x3ec4c4449f822e)) (q (w 0x150e09487588a1f 0x295a2c7c37d0b95 0x131c29b45a7887a 0x74c42245378a0e) (w 0x18dc30d82728b87 0xf0418542738c66 0x13dc03381ef0aa6 0xbba033cb97025a))) (q (q (w 0x19d442f86130c1a 0x82a0f7c74f0e8e 0x18ba185c8bf0cb6 0x10ac2cf8b9307d2) (w 0x14ec1b8866312fe 0x1f9c23986170c9e 0x1f2c4b1427184e2 0xd1448b81ef189e)) (q (w 0x19943c6858d0ff6 0x7b417683811896 0x934091812708c2 0x9c43fc84f7088e) (w 0x71c0258237087a 0x1e5c5df87f883db 0x7b43f842718f62 0x87449141ed8faa))))) (q (q (q (q (w 0x940f687e30caa 0x17f418d41ed8fc6 0xbb62838886843b 0xc843f181411245) (w 0x1fe2283c1ed004a 0x1f8c11b806704d2 0x9402585070fce 0x1bf412e453b8fe2)) (q (w 0x1fec5eb845f0e86 0x16d4334866503de 0x97621e82cf0732 0x192a2a9cc71108d) (w 0x16ce2df8b6f0b66 0x1c042dacb0504e5 0x185c2a984ef0b66 0x1fe412e812b0c9e))) (q (q (w 0x8dc29d87f500ce 0xd1c3ee80250096 0x1f8c28387e70fe2 0x81c2b883ec80cf) (w 0x23ec48f8641072e 0xc0f786f50f8e 0x13dc1ae82cf087a 0xe5cb812b025a)) (q (w 0xa0f7c5f90c69 0x87a001c04b046e 0xc3fc8b810c9e 0x1f7403387f3004a) (w 0x141c3f387f1068e 0x1c840f640038fc6 0xe3f1800302ee 0x19e18885d904c5)))) (q (q (q (w 0xe5c0b1882311f5 0x19c1df83b500aa 0x9cc126846106fa 0x1fd43ee84a306ea) (w 0x10f4201886114ae 0x13dc00187e705b6 0x324431a4067838e 0x295c23084a306fa)) (q (w 0x11742c7893082ef 0xa8c0c741ed887a 0x2ea41e18267043a 0x128c31a85f90c36) (w 0xc131831103da 0x156c3e9418f8b32 0x7b43b584370d56 0x63c3ee84b309da))) (q (q (w 0x1f9c03387f3049a 0x111c08f81c709ee 0x1fc427b87d5038e 0x21843ee40678ff2) (w 0x1fe40018c7f031f 0x9642ed827283db 0x894154804f17f6 0x2f5400581f317a2)) (q (w 0x23643ff889306ca 0x218452b87dd0946 0x10f422b8cc90a96 0x1f7c001831d09ee) (w 0x7b43ea8067038e 0x19e3f387f90fe2 0x2a6a0f6c6231481 0x20440b1847700aa)))))))) (q (q (q (q (q (q (q (w 0x87e3a187390d56 0x11c65a812f0765 0x83c5bb83b5079e 0x1184251837d179a) (w 0x10f4239821f08be 0x1f9c32a84330a6e 0x1f72107c7d500ce 0x87e3ea81bb03da)) (q (w 0x1a9c3448189016d 0x106c03182b902c6 0x1b4c0ea87330fa6 0x149425184bd0a7a) (w 0x1f4a126c7df0313 0x1aac0b180630a7e 0x1f7c126845f0e86 0x1f542198655087a))) (q (q (w 0x1f7427d84fd09de 0x1fe410f820f03da 0xcf43b8420f80ce 0x4744f288b5019e) (w 0x331c55287b31386 0x83c18e88d30786 0x1f9c16d845703da 0x19c21986550006)) (q (w 0x47603783bc819f 0x149406781570195 0x11da033c0670caa 0x1d0c3a784610f76) (w 0x186c06a40cf887a 0xdd45d483c304ce 0x251a107c2db0a8e 0x13fa126c3c313be)))) (q (q (q (w 0x74c5c189bf16f6 0x1eba12ec31f027a 0x1f543fc812906ba 0x6244b9433d80ce) (w 0x10cc10f803f009a 0x1fc421e86230caa 0x19c3ea8129172e 0xcf427d84fd09de)) (q (w 0x217c356403f8ff2 0x195410f88210d46 0x4a45cb87f1087a 0x1fcc03387d50ff2) (w 0x34640403f807e 0x108c1e7809107ee 0x18d42ed85a10b3e 0x5fc17c8a830bfa))) (q (q (w 0x128c0cd819513f6 0x15d40f08ba4809b 0x14b41808401051e 0x20d43b189630c82) (w 0x1d0c39c885f0dfa 0x72c026894108be 0x4ac09687dd0212 0x10f427b8b9710c2)) (q (w 0xfc3fc835d0006 0x32a0c4c0670a96 0x6240f0c7f10caa 0x2a0c4c03f02ae) (w 0x1ffc4498c250552 0x21843ee8109043f 0xc8c04180810fe2 0xfc3fc80030312))))) (q (q (q (q (w 0xf440e85628313 0x21e2154c43d0a8e 0x1ce431a88350c0e 0x10f45ff81770946) (w 0x258a0bbc4f706ba 0xdf418084610f86 0x1fc06783b90dfa 0xe5c0bb81c90fa6)) (q (w 0xaa43fa82110ce6 0x1b43ef835d087a 0x1fe427b8067007e 0x1fcc2cc82630622) (w 0x1fe40c780030312 0xe01f815703c2 0x32d455d855f193d 0xc01fc6170c9e))) (q (q (w 0x19e3c985968007 0x20d45f383c11909 0x19a42c487611262 0x2b3c27681c10966) (w 0x70c260406d81e2 0x6141bd40cf80c6 0xacc542835282ef 0x8fa0c2c9c7055a)) (q (w 0xc6c3328207156e 0x56e08f815b024e 0x1aac0cd85571579 0x11e4426874f0946) (w 0x71c06c89fb02b6 0x29820c4c1df0fbe 0x31ac2ab85310b5a 0x129425786ab0ec2)))) (q (q (q (w 0x21343a788110946 0x71c27b843d08f2 0x11cc10787f502b6 0x1b3c06f80ed08ae) (w 0x1f9c16d835906aa 0x1c343e5818506ba 0x188c27b80e9194e 0xc2cc80ef0fc6)) (q (w 0xb6c0c481ff1996 0xd541ae83590fce 0x1f2c52d81df030a 0x329c3f1870d0d9e) (w 0x3b407780e901be 0x10f431187d517da 0x13dc3ef800301b2 0x24c4643884c82b7))) (q (q (w 0x3c407081c10966 0x10f417e8c7f0fba 0x6160ab84f70006 0x116c05a803d0fe9) (w 0x1341c081e5001e 0x10f40c181cb1822 0xb9c0ab87df01b2 0x4b400180c5004a)) (q (w 0x1fcc27b835d0f5e 0xf403687dc807b 0x4b400180c5087a 0x1f9c27b835d0f5e) (w 0x1f7c0ad8025030a 0xf63f887f90fe6 0x81c47d82ab0661 0xcd44a283a10bc6)))))) (q (q (q (q (q (w 0x1e141e7871107ee 0x15ac2a3858b0d86 0x13618885990a96 0xaac03f86bf0845) (w 0x217c597823f0fa6 0x1f343e3870f0da2 0x19cc2b683970c82 0x10f402687f50422)) (q (w 0x4b408f800301b2 0x72c27b835d0f5e 0x1362cc82630fce 0x1b0c036c279079d) (w 0x6262cc82630a8e 0x84412189650d8d 0x3c02681890fea 0xc0c18c11002a))) (q (q (w 0x1ebc09682e702ae 0x6143f384f706ba 0xd0455b8176802b 0x13b4332876b0e1e) (w 0x543ee404d81e2 0xc09680c5009a 0x13dc3f3835d0f5e 0x56c012803d030a)) (q (w 0x563ef87f10ff2 0x16fc49a855f1955 0x2aec4538a930e02 0x54012803d8c9e) (w 0x185c22b84e6809b 0x540268abb0c9e 0x136c1448a82802b 0x5400180d90caa)))) (q (q (q (w 0x14940654025804a 0x1f74074804d802a 0x5432a8003004a 0x73c176853c804b) (w 0x2ac66581b48197 0xca40e783c305da 0x7fc2d282f5079e 0xe0c54186370bfa)) (q (w 0xc143f182610c66 0x1f545f680ef09b6 0x9400a800301b2 0x940ab804c804b) (w 0x2b2200ac0150caa 0x961ae85af1376 0x4b45cb404d994a 0x9a43c387f90cba))) (q (q (w 0x12c11b87f50b1a 0x5445280f501c6 0x12e00180ef0faa 0x229c380855f0b65) (w 0x31d20adc64f04e6 0x56e0ad864f0b82 0x56c3fc84f70099 0x10f402583990cca)) (q (w 0x229416780f501c6 0x1f5407987dd002a 0x1f8c3f8800301de 0x1f740ad80148097) (w 0x79a026c00301e6 0x3bc3ea80d9023e 0x2cfc3f340e38fe2 0x11e43a781410dfa))))) (q (q (q (q (w 0x1343fc84f701c6 0x1f743f88015087a 0x1f8c07787d501e6 0x1fe2025c04b0006) (w 0x2fb43f38cd7007a 0xc429831d0faa 0x12c3f88015046e 0x335c46c87e6807b)) (q (w 0x13600180d90faa 0x116c334837f1909 0x213442f8835025a 0x12cc3b187611262) (w 0x3c407084ed0382 0x1f9c1ae821f0fba 0x13dc0268083154a 0x28b43f9803f0ff2))) (q (q (w 0xc06c843d007a 0xf602587f1002a 0xf40798c8d0fb9 0x1f8c00180ef0faa) (w 0x12e0f6803c807f 0x2fb400a80810079 0xe01f80030096 0x193c5d6875f06d1)) (q (w 0xf4c1c240158c2e 0x2eb42f08368807b 0x604250403f8c9e 0xc6c1aa86408097) (w 0x160c2c286010b56 0x23ec23c8397023e 0x13627b8811106a 0x18c2040c5f90c65)))) (q (q (q (w 0x1541dc85d10ba6 0x1dac30386ab02c6 0x3862d5852f109e 0x173c3f58bbd0c69) (w 0x38607084a304e6 0x38e16588a70dfd 0x98c078c387079d 0x9e42bf80e10b9e)) (q (w 0x9f44b140e18fd6 0xbbc1a2812300c2 0x1f2c0ae816318c2 0x1d3c48b86ab0cea) (w 0x78c070839711f6 0x38c3f187df0fe6 0x71c0018ab904f2 0x168413a40e189ee))) (q (q (w 0x47c19587eb163e 0x13dc001847901e7 0x1aac079815c8283 0x3842fc81410e9e) (w 0x1f8a070c1c70006 0x2cd20a0c7dd068e 0x2984298415b83c6 0x1d9c545855b07aa)) (q (w 0x1ba437788350d52 0x1f7c3f981e305de 0x3cc42641778fc6 0xb2c13c84a30bf2) (w 0x543fc84f701c6 0x38e0a081c70006 0x16142c185cf03dd 0x454005822f075a))))))) (q (q (q (q (q (q (w 0xb2a079c4e10206 0x1f520a0c7eb09a6 0x110c0bb40e381c6 0x38c0bbc5f50bda) (w 0x1fe43ea81c709ee 0x5043f840e3802a 0x382071c00301c6 0x543fc87d501e6)) (q (w 0xc32a87f10fd6 0x5dc3f1892301c6 0x19543f881c709ee 0x543ea87f901c6) (w 0x18ec54588ee802b 0x1dac3e683d51012 0x543f340e18bda 0x48c412815c802b))) (q (q (w 0x11344c940e3888a 0x1fac2a3886281e7 0xa456b41778006 0x151c1c688e5078a) (w 0x560bb80148303 0xeb40a6806b1911 0x1d940ae4177845e 0x260c0148470830b)) (q (w 0x1714326418f8726 0xdc41a387e483c3 0x7b664c827483cf 0x45604381150335) (w 0x83e28880a50369 0x248a10fc0030fd5 0x79c0f0424389c2 0x16841e141e18ff2)))) (q (q (q (w 0x79e113811f043a 0x1a8440888351795 0x79c3fc81c702ba 0x18dc31984070c2e) (w 0x812040c2270102 0x79e1298c0f04fe 0x574354870d138d 0x7ac2cc87f2840b)) (q (w 0x99c1428ca50cca 0xb8431a82ef0b42 0x87618d821d059a 0x9c414185f51249) (w 0x1f241e78899011e 0x1e5c2c0863f0816 0x1f742fc86070c32 0x168455983470c6a))) (q (q (w 0xf0c1b387f909ee 0x49c10e835506e2 0x876113811f0246 0x11e4070c44301c1) (w 0xfc129c7f909ee 0x57435086ab1022 0x15ac12181c7043a 0xf3a10ec015043e)) (q (w 0x9c6265824389ba 0x71c29784a30101 0x13dc0f04081880e 0x9c429787dd09de) (w 0x78625184e10c52 0x15ac3fc80e10099 0x95201fc03f044e 0x18d4113827f04f6))))) (q (q (q (q (w 0x2df45ee82e104ce 0x13bc27b87f90c2e 0x15408f81e1007e 0x2040e3816302ba) (w 0x1bbc33a86a90ece 0x87c113821d0dd2 0x1f9c3f187f1002a 0x186451a83ce802b)) (q (w 0xc0a0403f8bf6 0x5600a87e70caa 0x13626984db0fb1 0xbfa01bc03717cd) (w 0x17ec56940818682 0x271a070c59f146a 0x180418941418562 0xe5c2d583550b0e))) (q (q (w 0x11e423e886d1012 0x1f520f0c811106a 0x40c4c44015802a 0x87e081800a843b) (w 0x87400582291671 0x138417781df022a 0x1bd43e887db0dd6 0xb3c59f8b0116c2)) (q (w 0x5740dc815f00aa 0x1a043fc421d8252 0xc3f584d304f7 0x4a458087f084fb) (w 0xefc1c382ec84ff 0x1fac3e984350a72 0x8743f4404d809a 0x2c045b08003009a)))) (q (q (q (w 0x70c0dc815f00aa 0x13600a812902ba 0x54026827d04fd 0xd545d687f8809b) (w 0x1a844098b3f123a 0x54094804d043b 0x30343f9404d8fc6 0xb3c37a86eb0302)) (q (w 0x6063ef80030fd6 0x1fac2698b3f04f5 0x60609481810006 0x6043f8821d1601) (w 0x1f8c02680150252 0x138431940158faa 0x6061118272809b 0x9cc55c85ff08d5))) (q (q (w 0x8b4139421d89c2 0x166415f81e684f7 0x138431b82730302 0x1f720c0c7d7064e) (w 0x39c06c8181043a 0x207c4e74181802a 0x138413d82730b7a 0x60419587e70fba)) (q (w 0xc3f5801501ce 0x18d20f3c6610303 0x17ec2ff85810b9e 0x89c3ee84e1113e) (w 0x1fac07380d90fce 0x313c4e3421d8006 0x58402d8be684f7 0x11f443686ab0802)))))) (q (q (q (q (q (w 0x18e4408883504a6 0x2f12129c1c709ee 0x1964398875514fe 0x155c297853100b6) (w 0x94c350876102c2 0x71c27b80030c46 0x9e4078846e84a7 0x98c078c5f90bf6)) (q (w 0x138413a85a103da 0x1f743ef8253023e 0x3ac07380d90ad6 0x1fac10e87e701ba) (w 0x6040f3821d0656 0xdaa0c0c0150006 0x6043f141e7824e 0x7b609488d48303))) (q (q (w 0x229c30c88cd0195 0x7b43f886550c66 0x1bec37e89170f9a 0x1fac3ee84e1167e) (w 0x1f8c094800301ce 0x1320c0c181002a 0x13d401b404d8c2e 0x13201bc47908f6)) (q (w 0x1fe43ee804d8c9e 0x1fac00a80e70302 0xdc0b040158006 0x90a01bc6ab1022) (w 0x2c5431985190a42 0xc3f086170c9e 0x39e00a81810fca 0x13ec0c0c44308f1)))) (q (q (q (w 0x8760e6889a83db 0x1a72073c0e70fa9 0x267c23b4243896e 0x2e2129c8090c82) (w 0x134c44440b9813a 0x2ab213ac1d30caa 0x2dd458c427d8dba 0x11a213fc599071a)) (q (w 0x155a144c4cb0896 0x1ba460642a98252 0xb862828b148597 0x46a17fc5211609) (w 0xbfc1964305819a 0xab41bd42ff963a 0x204191c35b063b 0x5ac2268adc864f))) (q (q (w 0x1e9c09d87a708d6 0xc72194c10b09c2 0xb04133431d86be 0xcc60888c7c865b) (w 0x2d60f2805f0169 0x39219acbf70985 0x1844c340e580c2 0x20445e38530867b)) (q (w 0x4ac62a4353906a 0xd9601a893e8257 0x19a2194c1cb0651 0x16d21b5c0eb01ba) (w 0xe341dc43838c9e 0x38626980e0870b 0xed21c9c44b12a9 0xc6a023c3bf008e))))) (q (q (q (q (w 0xe7423e4399829a 0x11143dc43c1824e 0x8be1178398878b 0xfb615d86710dc1) (w 0x4a46138b0315b1 0x7243e7440389ee 0x1e408744078382 0x106e0a88838821f)) (q (w 0x2ff2211c0ef02b9 0x9841e4842b0b9a 0x11161048c48886b 0x1d3222ec1450635) (w 0x2c221b1c363042e 0x14418d4479898e 0x11ee28487ac80a3 0x119223ec50308f1))) (q (q (w 0x1aac07681630026 0x12f63b1885f0ed6 0x5721c9c4cd0725 0x2fa2007c161001e) (w 0x14c2260c34d0686 0x1a843b08161015e 0x582261c1291742 0x2884183800f06ca)) (q (w 0x27f43b586fd0d56 0x1b7426184f5078e 0xd341a182b10dae 0xd960948af706f6) (w 0x5844fe803511e9 0x288418384f5001e 0x204c5d086a50ece 0xd9438287090e1a)))) (q (q (q (w 0x29da007c12915ee 0xe6c0ae81630066 0xd9625383c6806b 0x117c019801310f9) (w 0x130e0ae816308ca 0x2fe226ec2b114c1 0x2d421e4c3c907c6 0x10445d943e389b2)) (q (w 0xc92206c1b5081a 0x117a208c16d1786 0x13442a044e78882 0x15e4561857689db) (w 0x1ba418586ec89ff 0x5445be430b859e 0x141e0e189c88a0b 0x86a288c1510499))) (q (q (w 0x3b43324537869a 0x2240c9453b81be 0x15141498aa68327 0x14f603580b88527) (w 0x14fe2a2858914f1 0x150658c838d1635 0xf721dfc311077d 0x113452845538a8a)) (q (w 0x143e0e5850e8ae3 0x2dca2a9c1e30aa5 0x133423545038a06 0x135626a85388aff) (w 0x161e226810508d5 0x189a2c7c2ad138d 0x41c592459798e6 0xe5c45c831a820f))))))))) (q (q (q (q (q (q (q (q (w 0x15de2bc8577040e 0x1c522bcc0070235 0x169a2d2c6fd0efa 0xb5422245a78962) (w 0x1f342d287c88b67 0x105c29645a58c7a 0x16d62cd8aea8a5b 0x203a0c2c1850a65)) (q (w 0x71c00745bd8142 0x18d42e78632801f 0x17fc54385fb0b8f 0x17461f483b88b97) (w 0xfd22eec13f1655 0x29a22efc38b011a 0x2e22f0c5bf0a36 0x734288460d80d2))) (q (q (w 0x1c41d383848a23 0x15e60048578870b 0xae234802b0941 0xd4a250c35d165d) (w 0x10b429e435389ee 0x14f62f883dc885b 0x1262307c3ad1905 0x151c573449988a6)) (q (w 0x185622988e68c27 0xb6c17a830f0cd5 0x644153831a8c2f 0x1ea41e74191845a) (w 0x151c2c182a78816 0xc3417a445388a6 0xfac036430d85b6 0x352314c5670aca)))) (q (q (q (w 0x114422685fb0a8e 0xc34229858081ab 0x3462a380d101aa 0x18842c182a70b01) (w 0x151c16d80d10c0a 0x1ff4178862881ab 0xcdc06a8617019a 0x34430283390c42)) (q (w 0x99a068c2db0a8e 0x3442a3822d15ce 0x99c1788c9a81ab 0xb6c0668191062e) (w 0x3562a380d501a2 0x642116c1fd05f1 0x3541168267028e 0x183a068c2db01a2))) (q (q (w 0x18b4068800b0a8e 0x113c49040d18a8e 0x646089802e81ab 0x1fb2153c3510fed) (w 0x15e2186c7eb0006 0x112c2368469099a 0x3940f3893e866f 0x131426883ce81cb)) (q (w 0x4a44ce83068673 0x5f40d94351887a 0x7560ea820e88a7 0x16f2107c5210819) (w 0xb3c105440d8a36 0x9360e6824c8417 0x154a1e4c3eb0791 0xae416943eb8b12))))) (q (q (q (q (w 0x33e15c80ce85a7 0x16d215bc4dd056d 0x32b429c446d8712 0x187417044dd8a4a) (w 0xda44f942e18ca6 0x154e468892e8a37 0xfd22c0c4250825 0x2132047c08f0b46)) (q (w 0x159a1fac1c70252 0x22c21645b58722 0x40e0818b5a885b 0x14ec55b853706f5) (w 0x1aac38781e71042 0x184076815e8b7b 0xb541a6844482bf 0xd74181830705ae))) (q (q (w 0xed41f48a4685ab 0x18c0e186cc87d3 0x3034075820a888b 0x1dfc32d86f50dd6) (w 0x1314578420b8df2 0x1dac1a946058896 0xc2a307c6a10d56 0xe2452f430b8702)) (q (w 0xe7409689bc8c2f 0x187428c8648825b 0x43407e87988c53 0x175c543462f85b6) (w 0x18c60a18b788baf 0x16a231bc4331191 0x2c22140c28107e6 0x49c29d43f38ca6)))) (q (q (q (w 0x19260e38a4a8c77 0xc0a325c4f71055 0x19464098811130a 0x196636c878b0b19) (w 0x24ba196c2c70659 0x14ec36d465d8816 0x83606f820c8cc3 0x198e3e6870f0941)) (q (w 0x17fc58d802111c9 0x19d643d831c8ce7 0x1c14386876706a5 0x19ee2588c3c86a7) (w 0x2192331c663134d 0x263233ec4f10886 0xd6c33846818112 0x1a4e32a88c28d13))) (q (q (w 0x1a6626384d7079d 0x10b2356c655118d 0x1e943f1442d839a 0x16ce16b85b28d5f) (w 0xfaa359c06f15bd 0xc2e1678c0d0616 0xec21f5c4b108bd 0x9f2105c2cf0416)) (q (w 0x13dc2d3427d938a 0x21342f6890c8763 0x14545b946bf89ee 0x1a5e26886968d83) (w 0xf2362c3a70769 0x1a2c01a403d8882 0xe2c03c8b76806b 0x16a613085a88717)))))) (q (q (q (q (q (w 0x2a345ca15090d 0xf5419a46cd803e 0x1ba625a8c3a8dab 0xf3a376c31d1949) (w 0xf1407246158c2a 0x1bfe1a686dc8ddf 0x178a000c0010fc5 0x20c43fb45a98b52)) (q (w 0x78c1ee47038006 0xf4436c470b859e 0x60627881808e23 0x217c5cb8c231061) (w 0x10f44d387c70692 0x16cc18347158962 0x4fc52645b38606 0x15fe225857e8e47))) (q (q (w 0x6ca306c1d10c19 0x24d20d9c0a306e6 0x5ec0c9c1b30326 0x57c16a41b38202) (w 0x19443a786a10dfa 0x10f41ae812915f6 0x57e0af85b285ab 0x4a40e3835d0d7d)) (q (w 0x25e453a86f086e7 0x1aac1a1831d1442 0x1afe1ae870f0dfa 0x12520c3c18702b9) (w 0x163a24ac0df01da 0x2c022c7c6db06b6 0x19bc29746f18242 0x6f425980348cdf)))) (q (q (q (w 0x7ac29e88ac8e4b 0xb9617286148a7b 0x2c2a1abc3570d11 0xac235461589c2) (w 0x72015c6190996 0x145c025401d865a 0x22c41d9404b889e 0x1a2637e89088a2f)) (q (w 0x7ae1c081eb07b9 0x1f8a1eec10b11b5 0x85c18347278f66 0x85c10c86608e57) (w 0x1c8e1d187228cc3 0x1f8a396ca0f078d 0x10bc3564117822e 0x25e28f8096885f))) (q (q (w 0x6d2084c1090fc5 0x1f8a0c6c1b7031a 0xdc431442df85be 0x7ce0f987e28d5b) (w 0x1f8a179c2f30fc5 0x7ec3f142f785ee 0x1cbe3fe87e283f7 0x1f8a17ac2f50fc5)) (q (w 0xbe43f141118222 0xbee17d87e285f3 0x46a398c8370fc5 0x44c3f1411b85ce) (w 0x40608087e28227 0x1f8a07ec0fd0fc5 0x4343f14105820a 0x46608c87e2821b))))) (q (q (q (q (w 0x1f8a178c2f10fc5 0xc7c3f141f583ea 0xb6e16d87e2863f 0x1f8a16ec2dd0fc5) (w 0x7f43f141f783ee 0x7fe0ff87e283fb 0xc92195c2e70655 0xb9c100432585ce)) (q (w 0x1cce42187e28403 0x1f8a39bc9510fc5 0x27d43f1473b91b2 0x1d064eb87e28e7f) (w 0x1f8a3a2c9af0fc5 0x276c3f1474793b2 0x1d3651987e28e97 0x1f8a3aaca0d0fc5))) (q (q (w 0x2a5c3f14757907a 0x1d7e56887e28eb3 0x1f8a3b2c9e10fc5 0x2d643f1476f94aa) (w 0x1dce57a87e28ee3 0x1f8a335c66b0fc5 0xb9c58d4775973a 0x1e1650c87e28ef3)) (q (w 0x1f8a3c7ca070fc5 0x2f6c3f14797942e 0xa7e14f87e28f33 0x1f8a1b7c36f0fc5) (w 0x24d43f1479d9122 0x1eb644987e28f4b 0x1f8a3d7c9530fc5 0x127c3f147b1939a)))) (q (q (q (w 0x97612e87e2893f 0x1f8a3d9cc7d0fc5 0xb9c00a462d8c5a 0x39e17380e6802b) (w 0x1042182c2e70609 0x161c3f1441185ce 0x15c62b887e28b0f 0x1f8a3dcc8950fc5)) (q (w 0x6443f143318662 0x1efe57387e28323 0xcda116c22d0fc5 0xb9c2bc433785ce) (w 0x34606887e28af3 0x1f8a339c2e70ce5 0xb9c2a0462f8c5e 0x150630987e285cf))) (q (q (w 0x1f8a0d9c1b30fc5 0x288c3f141938326 0x11842fa895a8c27 0x16d2008c0130022) (w 0x201c34e40138a8e 0x1f0e16e82f88b6b 0x87a37fc3430dfd 0x112451447c59616)) (q (w 0x1f5e18f872e8f9f 0x1c2440886a50ddd 0xf541f746ef8e0a 0x183c41a876b0d2a) (w 0xc741a586a10d56 0x36e06d80e287df 0x12e43fb8b230a5d 0x1aac1f7876b0ff2))))))) (q (q (q (q (q (q (w 0xfbe06d86ef01ca 0xc1225cc44910dd 0xc1622489a315fa 0x20e4281c503079d) (w 0x33625c80cd0d2b 0xc145a787850015 0x22f2066c0cd0a1a 0x1e9c07f800b0286)) (q (w 0x10cc20f40ff8972 0x112423580ff019a 0xf3c0a48838819b 0x3fe06684d1098a) (w 0x119c1db8be30d99 0x52441d800a8293 0x3345a783a30892 0xce4284843301fe))) (q (q (w 0x12b428140cd819a 0x285207fc7890042 0x2f820a4c4c709ae 0x17cc5154305839e) (w 0x1912180c8bf0602 0x1ca220fc61d0a2a 0x3ac0ac893f07aa 0xe00187f682b3)) (q (w 0x5aa0c5c52b0315 0x2a233c06f0286 0x2d0c62844b981f6 0x13161ae85a50bde) (w 0x131e37c877f18a1 0x2c62079c2df01e5 0x15343ae410b8216 0x12a412144d196be)))) (q (q (q (w 0xf9c20283ce8487 0x17fc1c685630776 0x13445af854d0896 0x42c491874087cf) (w 0xa9a085c38d07ce 0xf9421083cf0996 0xf3a1dac38d076a 0x2dc41c68b450512)) (q (w 0x7c3398b1887cb 0x80200fc38d00f6 0xf94153425184a2 0x2ff412885e287cb) (w 0xc44014840b0c86 0x9fc2cc8271002a 0xed41c682a70512 0xf943f6810b0faa))) (q (q (w 0x5415a8716802b 0x1da42754015871a 0xb9c2ff80710f52 0x15e419b8b1904fe) (w 0x42c1c68015000e 0x11340c7811a802b 0x5423484710bfe 0xf3a00ac10b071a)) (q (w 0x2c3d480711692 0x40c2ff844b0ef2 0x541c68469131e 0x2c21083848053) (w 0xe3422683cf0ef2 0xf3c21086c48237 0x46c10f8b18831f 0xa426f84cd031e))))) (q (q (q (q (w 0xefa08dc38d002a 0xa4266811b003e 0x2a00ac38d002a 0x15fc2ff818f0c5a) (w 0x15c408b88db1632 0x2a00fc38d002a 0xa61c680150ae2 0x46e0c7842b008d)) (q (w 0x63e31685ff0ead 0x63c1c6811b0051 0x77428b4029802a 0x18141e6801f0216) (w 0x151c02384370936 0x15c40c7800b166e 0xe3400a8469092e 0x6ba08dc0290896))) (q (q (w 0x25842ad41af8372 0x1fc43e981af043f 0x10c0208bd50faa 0x1814085811b0776) (w 0x125c2518b1901b2 0x105422584690936 0xa40058047086e 0xe3400a8571031e)) (q (w 0x6f410f87d48083 0x1f543f887d30fbe 0x10447281f70fba 0x128c0238415086e) (w 0x2c58c846901b2 0x63c01486050896 0xe3400a8571003e 0x173c4ba40158216)))) (q (q (q (w 0x10c18d401f8c52 0x142014c3b9008a 0x7f42b44041809e 0x173c32640438b3a) (w 0x13e29081aa808f 0x14620485bf0355 0xeca014c0410051 0x2ad43fa405180a2)) (q (w 0x104a085c2070422 0xb4417740ab8156 0x10cc26a411b8472 0x194c58b418f839e) (w 0x1e3c0438aa8835f 0x19542868b08843f 0x21c089819a8473 0x94632a8b08810f))) (q (q (w 0x17ec30c87a90d15 0xa84209427f8bf2 0x14e05480528513 0x2a623283d30985) (w 0xbe2153c7150005 0x16dc27f42d1929e 0x8e2173c71d0f2a 0x16fc206423989b6)) (q (w 0x3a42a142ef942a 0xcde00184bf087a 0xc321c2c4a90cf9 0x50c43a427584ea) (w 0xcf433286ec871b 0x54c115836c8767 0xdb63d787de82a7 0xeca1dac1470635)))))) (q (q (q (q (q (w 0x1c3c35586d10426 0xece32a85c28427 0xece1d986990e41 0x1f7a1dfc4f90a59) (w 0x7dc3ef425b84b6 0x18c43cc800a83ef 0xa7e0a2829e87cb 0xf9e09c81430015)) (q (w 0x1e92202c67b0005 0x9be137878f0e26 0x2a12bc2570fbd 0xac50a440990d2) (w 0xae1d58449168a 0x1bca205c31d185d 0x10360da81b1013a 0xfe138803f0c65))) (q (q (w 0xc1424bc629079d 0xdc42898653035e 0xc7c0dc8b7a860b 0x43407e800a8987) (w 0x130e18f84c31706 0x101c3e881bf0fb5 0x5a403980210f62 0x130c18f81b9021a)) (q (w 0x4243d944cd827a 0x1f4418f8ba289a3 0x4f426887db037e 0x2a26bc4c30372) (w 0x135c07e84db95c2 0x13443ed81bf0fa2 0x6fe26684c3063e 0x42407e84db080d)))) (q (q (q (w 0x6fc3d984cd063e 0x2e602280b8837f 0x1f52203c1bf0fa9 0x24fa0ddc7dd0376) (w 0x6fc0dd44c3878a 0x6fe043840c8377 0x22c04380b90015 0x7540aa81bf05da)) (q (w 0x2e621c82db0636 0x2aa40d48155032d 0xf0c04482c70d02 0x332c05c41a98872) (w 0x7205cc1a9010e 0x29400ecccb08a6 0x13640aa82ed03aa 0x4040ca41bf8872))) (q (q (w 0x6fc05c819582f6 0x101c0e187d30352 0x71c3f881b90376 0x10cc34940b9880e) (w 0x12e310804a8353 0x31620ddc7490005 0xec400141bf828e 0xec64f1800283ab)) (q (w 0xa203c90f0005 0xc7c317440d8b4e 0x7e30e801e88a7 0x4b21b1c5af06c5) (w 0x3d40f5412d8432 0x62e293818a81eb 0x64a0f5c4f7194d 0x71c1024193839a))))) (q (q (q (q (w 0x460768010840b 0x1f7a10cc2c30fbd 0x7cc3ef42c3858a 0xb1616487de83e7) (w 0x1f7a15fc2bf0fbd 0x1f43ef42bd857a 0x20e04187de80fb 0x1f7a03bc0770fbd)) (q (w 0x7d43ef407180e2 0xb2619087de83eb 0x1f7a190ccd30fbd 0x88c3ef42218442) (w 0x8a611487de8447 0x1f7a113c2270fbd 0x1ec3ef41f983f2 0x93e12787de80f7))) (q (q (w 0x1f7a124c2490fbd 0x8943ef424b8496 0x96612c87de844b 0x8c212ac2550fbd) (w 0x8dc1194231846e 0x80e11b82028467 0xcaa100c2370401 0x8dc192432b846e)) (q (w 0xc960e383ee846f 0x159a074c0e90e49 0x20c1dd43ef83ee 0xa9e1a782a68777) (w 0x27a2266ca5907d9 0x43a268c2c503b6 0x2b2087c2c9027a 0x5445be8371041e)))) (q (q (q (w 0x4f6112800a815b 0x83e29d84e70cc9 0x294c2b483891475 0x99a26bc5690722) (w 0x231226dc2c3057e 0x5bc5f783ab044a 0xb261648083028a 0x1f1226fc0830779)) (q (w 0x1124270889f047a 0x13ae32788a689cf 0x94a27fc09d0465 0xc6418b83550c02) (w 0x204411381e1023e 0x2e1425c41e1906a 0x94e0a2817102da 0x2c2a105c35d0415))) (q (q (w 0x11440df44b9949e 0x2b628f80ac837f 0x114403dc07b17a9 0x1612281c4831142) (w 0x8021d6c3ad0452 0xe244744435886a 0x5c411b810c8a13 0x22dc31e417182d6)) (q (w 0x96c40a82568a2f 0x149e161825a8a43 0x217442d82e30279 0x5f433c800a827b) (w 0x6c60d881b502f6 0xacc55b821b104d 0x12e625c800a8567 0xeb21e0c4f70781)))))))) (q (q (q (q (q (q (q (w 0x88c06943ad8b72 0x146e5e6851a81a7 0x3e60fb80f91675 0xb0e2ce82c30bd1) (w 0x2a295c1f70ad1 0x13fa296cb5d16aa 0x1e8c57c44ff8146 0x7cc39b44ed89da)) (q (w 0x7cc3d845438642 0x159e5b483ce8ac7 0x17e404b803b008d 0x147c1f7852b0086) (w 0x11e2468c648087 0xfbe0fb88710f61 0xf3a246c42f079d 0x158c3d2452b814a))) (q (q (w 0x23f42aa456390e2 0xf3a2aac64f0bc2 0x15c6391813f0d82 0xf3c28a84cf0a35) (w 0x133e32785e109d6 0x149a275c4331351 0x1804168451583e6 0xb462b4856506fa)) (q (w 0x136426482ef079d 0xbbe28586531612 0xea41dd83910811 0x4a204c9b70452) (w 0x107c1e741f983f2 0x107e2f0864f196e 0x30228dc2dd05e5 0x2260e680890432)))) (q (q (q (w 0x30606985f917b9 0x86615f822304b1 0x149e11383710625 0x2c4c13382e50015) (w 0x7dc236801301a6 0x4e1d685470a82 0x27dc3de84db1259 0xb842dc85130c3e)) (q (w 0x28c11940d38ca6 0xc6c15182328147 0x10630180410c9a 0x1b0a170c1d7151d) (w 0x27ac17c42e58a8e 0x11043cf45658226 0x104242444185ae 0x6b2020c14515b6))) (q (q (w 0x5fc0c940a38146 0x124119417f8a32 0x20cc2ff87a88ad3 0x5143eb45718ae2) (w 0x103c23c848c8af3 0x1bc2207c50b0ca6 0x159a23cc6650a76 0x9da039c21f00e6)) (q (w 0x177c100421f89ea 0x9de0fb82548403 0x23aa246c1d716d1 0x14ac05f450b8106) (w 0xb14295c1cd16d2 0x169621383ce8acf 0x169e1628b690a56 0x7a20f7c1ef1675))))) (q (q (q (q (w 0x109c05286810a3a 0x2f5a0f4c1cd02a2 0x109e27c85290816 0x10c4170860d17dd) (w 0x23f40f483cf0116 0xb8427183ce85c3 0x1f52170c8fd03d2 0x105c1f644318592)) (q (w 0x13e442880250d0e 0x151407a402586ba 0x1ea447987f3189a 0xb3c31a85f90c0e) (w 0xe0429e40f58b3e 0xfdc07a83ce8a3b 0x329434e889d0cca 0x15f207ac34506ba))) (q (q (w 0x14a64e28ac9042e 0x121c3f982e51471 0x1fd41d485cb0a3a 0x19a438e839f0a52) (w 0x128c2398bd70da6 0xb9616784af094a 0x1a1c3e682870d11 0xd7427c85b10c82)) (q (w 0x23f407a82e5050f 0x47c0908125068a 0x3bc0e38817067e 0xd7425184a5095e) (w 0x85c2638bae81eb 0x48616789c51592 0x1f4c03e88fd0b4d 0x9203ec1b90392)))) (q (q (q (w 0x140c51c4025938a 0x2912172c3a9145e 0x1fd414c82e5082a 0x329434e889d004a) (w 0xd14041835d059e 0x66424e847e85cb 0x2f441888027089e 0x102414c83bb147a)) (q (w 0x1fd2013c0830752 0xcfc01382e50242 0x3d43ea807d068a 0x128c25284af08ae) (w 0x9c2aa87f8804f 0x17f431a40278fce 0x71c03e87d481eb 0x2f4c29587d280fb))) (q (q (w 0xb966178bd68243 0x1e0c3e68a9f14f1 0x224184439f8ed6 0x105c1138bd30fa6) (w 0x1dac1cf85310fea 0x30c005430989f2 0x199c099839f844a 0x3d462780331546)) (q (w 0x1aac1a281630846 0xf3c2cf85df0612 0x23f418882e507ee 0x11cc1aa835f02a2) (w 0x3bc26787f905fa 0x9c251807d0862 0x105c2d588508753 0xdec15582bb0bc6)))))) (q (q (q (q (q (w 0xf3c184859f0e1e 0x1f40a888fd0622 0x133c3fc84f907ee 0xb941a2868f0dc6) (w 0xc2601383a9067e 0xc4415582b10241 0x225c2cf85de8243 0x11841be83b9142a)) (q (w 0x44099887d0186 0x1a940b180550066 0x1c1c38486eb10be 0xc4409089c7040a) (w 0x3bc03e847311fa 0x12bc2518bd70d3e 0x482008c43105fa 0x16c4343803391fa))) (q (q (w 0xc24008c01109f2 0x133c3fc807d0752 0x942c64027804e 0x1294617869d0f1a) (w 0xcfc1a282cf095e 0x1c14019837a804b 0x1e2c2c68ac91026 0xd7401282870db2)) (q (w 0x1f9c2aa82cf0ff2 0x9c03e84af094a 0x105c1a283ec804b 0x13e42d688510d0e) (w 0x1f4a019c33f05ca 0x30e1888bd30ace 0x3d434d839f1545 0x15c02e86ab0846)))) (q (q (q (w 0x105c2988a090ed6 0xf3c2cf85df0186 0xc4417283f709f2 0x1f4239835511fa) (w 0x133c3fc82fd0946 0x4ce012843101de 0xcc2c68c2f0f19 0x1fe4013807d0266)) (q (w 0x42013c025099e 0x133c3fc802706be 0xfa008c07d004a 0xc4421082630bb2) (w 0x40c5ea8897077a 0x443f584a30c2a 0x28e4015801a8023 0x962248b4515fa))) (q (q (w 0x128c3ee84b30fd6 0x252a008c7170022 0x23c10040278786 0xb3c01c82ca8067) (w 0x1fcc06c87e7023e 0x544dc84e71522 0x128c2778a930ff2 0x1f741a487f70022)) (q (w 0xfe3fa823b0fea 0x16242a2837d0e15 0x1fcc06c87e708d2 0xfc00a89b909ce) (w 0x112400884a30fba 0xfe1a383490fee 0x10b42ef86f3032d 0x7341e7859f0116))))) (q (q (q (q (w 0x315a03ec43711fa 0xcfc1a28a0906be 0x3bc0e380630cfe 0x40e1d7807c8117) (w 0x1fe4081808b0fa5 0x1f4a099c7f50aaa 0x1c2435281030a0e 0x15543fc8133084e)) (q (w 0x1f7407784af094a 0xfc3f587f50966 0x128c00883490fee 0x1f4c0f4807c8207) (w 0x1fe4105808b0fce 0xcc256408b8aaa 0x271463540338712 0x1c1441a8a85068a))) (q (q (w 0xf3c1fb8bd70816 0x22c3f985990066 0x23f418881c70946 0x129425785550ff2) (w 0x1fac08184b30fba 0x441a487f7007e 0x46c04c82948117 0x2adc34e8c4f00b6)) (q (w 0xcf40b18507138a 0x1a94342833f068a 0x1c1c3848bd70dd6 0x109c27c889d0e0a) (w 0x442aa87f90116 0x12940e383490fee 0x12cc3ee80ef095e 0xfe081803f0fd6)))) (q (q (q (w 0x1fac3fb8b471245 0x22e01f87d50692 0x26623381070015 0x40e188854d0531) (w 0xd243fb886911fa 0x12cc3ee803f0faa 0x237208dc7f50116 0x6fc005413383ae)) (q (w 0x119c0838411032f 0x1f5406c81cb027e 0x22c25987dd007e 0x1e0c166815a837f) (w 0xd54103857708ba 0x15142c4868708b2 0x12941a289c482b7 0xe340054201895e))) (q (q (w 0x8040ad84ef0a1e 0x1f4c0e482b9067e 0x1fcc18587e705c2 0xf3c083859f0066) (w 0x72c09f87230622 0x6fc2aa87f911fa 0xd243fb80110946 0x12cc3ee803f0faa)) (q (w 0x1faa008c11b0116 0x2c843f84033819a 0xf3a01fc4a30022 0x1954217847d08f6) (w 0x1fdc25f80328117 0xfc28687dd0116 0x4625180110fe2 0x2ca4240849d079d))))))) (q (q (q (q (w 0xc44011801a8067 0x9451c84cb0056 0x89418b4025968a 0x12f442f8c448057) (w 0x943fb403f8ec6 0xf4c43e411b8692 0x117c23285330032 0x1bac42f876b1116)) (q (w 0x6607786a30d56 0x48420c8867138d 0x17450186d70e52 0x13e4061801902c6) (w 0x289c1a288fd024a 0xd7450d8817067e 0x1fdc07781c70022 0xadc13d40198692))) (q (q (w 0x28941df83d3113a 0xcfc232852f0a66 0x217c386876b068a 0x71c35186a90d56) (w 0x227413d412181de 0x1064057870f068a 0x32429785330e86 0x15c02e869b007e)) (q (w 0x30c090842302c6 0x71c008847311fa 0x641a487f701de 0xd243fb85550ff2) (w 0xd1c3ee811b0fd6 0x303200cc7f10faa 0x486375885f1286 0x265411e8a310971)))) (q (q (w 0x24e41e7415b8892 0x1f6380807c837f 0x77c26b420183d2 0x117c2fa843b12b6) (w 0x3bc00886eb10be 0x1f40f487e6840b 0x156c36b87d31406 0x1a8c18e8a750846)) (w 0xd142aa87f90e0e 0x71c1a487f7067e 0x1e981de 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,8322211925),(2,25389360799404313821626372),(7,37782510923154717495468049),(8,14429167669),(9,1148544913940840488),(10,1876181),(12,1008924524231958568),(13,118211191816324),(14,4503209972497742212998773492293774),(15,140203639136446),(17,13960265861),(18,16980304085),(19,828762948428464278),(20,7674728344656025108615),(21,6789226075723526103080),(25,968389382297051286),(26,58492928527078490931552604244706271252),(27,589437682971393781237757212902465940373508),(28,1860056471401062422),(29,17114325164),(30,30226281810701563914665988),(31,7159918397051309481042992764739590),(32,5172633488472244598832288998039593),(33,9408870920117192917032),(35,1860040528415645746),(37,120960977658043),(38,140204712829085),(39,1148548762098589886),(40,77077507525141292794757254),(41,7637843850511506276487),(50,127001042673703),(51,1837536825003573292),(54,127008761397452),(56,9195020328),(57,5172554243986944112202939708252212),(59,84121834528808),(61,9799016488),(62,1139528917050433681),(64,27112357917),(65,10268778536),(66,4685909891718528237593),(67,8117288054693976645684),(68,7674624743720103247912),(69,1139534415682830551),(71,8117504253867792375965),(74,4422080338314117699579800034803847),(75,140754602877100),(76,64985666469539169401208978),(77,1216014784571498502),(80,1153061708313116883),(81,4665424676533369262663500282511401),(84,6896712539471997919559463507009556),(85,8781650092566125265071),(86,9408807852129016610960),(88,13245230645675735433224),(90,31133566403654604560670725),(92,12281348129),(93,62870636581021727692275848),(94,108202698242201285713911815),(96,1148544913472086056),(97,119857303846928),(100,12544200348019135275027),(101,9445746396615688159389),(102,15101255893),(103,279245718563242001),(104,127008962437172),(105,140203236532264),(106,1139534965237276850),(109,3468379716619109343251),(112,139103322153165),(113,3468379716618840866835),(114,983009019209883096316450643986),(115,1139537709519003701),(116,871612556682206555180565241881),(120,9261305977477028028564),(121,7859020123015071555636),(122,139104060407987),(123,15717068780756244143063044),(124,1153060608196116520),(126,84122639949876),(127,8449622213886458642565),(128,86321663205428),(129,1040451375119671442),(130,117107988783156),(131,720662262310944901),(132,86321931657268),(133,1148543802752180263),(134,84122639835188),(135,959367336212602920),(136,117108257234996),(137,86321663090740),(138,8117526747124300128389),(139,117108525670452),(140,117107988668468),(141,14430150709),(142,114362498097287),(144,126034243351505879311917076),(149,1787976884513071108),(150,31435871780660140451487751),(151,1139548709937668268),(152,3172948079714691497988),(153,707149264204234897),(155,100615582834820),(157,10268893316),(158,9408668240538688847912),(160,11806353090425982754833),(164,1139534415615680711),(165,122060220588179),(167,1040453574143393927),(169,968374537145409671),(170,123709890871453),(172,479133691420899604187727744184777600811014),(173,118211795673245),(175,6288240249245978955175772867993622),(184,55012028439702429993312297),(185,828750302635253896),(187,127005875118215),(191,9408825852231861542964),(192,1540284404982276118),(194,29319845686869884097708052),(195,10330595533636826767382),(196,139103724937373),(197,703179262270467858807965040660),(198,8191210138977971642510),(199,123709958037661),(200,59243416400315122732539956),(201,77077212061951150754242612),(202,990879889489027124),(203,7932924196748511985796),(208,1004423673719980172),(209,38387232159450403762200638),(212,139104194699489),(213,1148548762098712766),(215,140202833731774),(216,67102393526067036201074820),(217,77077212075463598836686900),(221,572010484829167686),(223,118211326083222),(234,4685909891720541372436),(240,1022608294705032899583736995880),(243,10330568516987066195975),(244,1030031098240955210075667243033),(245,129661980063560699528552469),(246,1540300897656692758),(247,1139540463466545316),(249,95118829191208),(250,90718635196456),(251,125905154768936),(252,127008962027560),(253,828757449729155124),(254,125905692565556),(255,125905155432500),(256,1139528915506929809),(257,1026915284114505769),(258,126039224589470400243998745),(262,2089298656513848450872936084185092),(263,122416283436329223074136068),(265,71947041395400895349816111510145146898),(268,1040432680737505320),(269,222105577119788),(270,990887586070429841),(271,12986944724889436946449),(272,96218475716648),(273,127005338427432),(274,100616522227752),(275,127005875298344),(276,127004801294376),(278,1031422182813761588),(279,1040435979809603719),(280,819750800901324841),(281,1035923583015108649),(283,101717039816745),(284,139103322169501),(286,118211594346631),(289,29319882571365127322697757),(291,10920940892388331790341),(292,101716034101288),(293,91820295004200),(294,8191178622027387027601),(295,101716033871912),(296,139103322226908),(297,64986552030352146531819652),(298,792724804889280552),(299,828753601908244520),(300,828759099600601128),(301,828759099466383400),(302,123707340300340),(303,4648863265240792809516),(305,139104060399773),(308,17114833127),(309,6004316231099598000573751083728900),(311,77076695566629534834950196),(312,139103053717710),(313,140754468700334),(314,139103322161305),(315,8449401510561984184360),(316,15503999183),(318,314470320990746151607964385324),(319,9335183030712484421782),(320,138554371768461),(324,71939277558301698171461799),(328,1711436585126035507),(329,108210667240147478122979360),(332,127008023117960),(335,968374536943902772),(338,77078319186390184499609757),(339,4686035998007800537143),(340,84628386433217748785111057),(343,314455812183571598607749554182),(345,14906365357681660993574),(346,139103590449316),(347,3320778767723590533169),(350,97318524297256),(351,11879702568),(353,1153047412648288296),(354,11879456808),(356,968374535735943208),(360,102767402561860751554420788),(361,3837107434709196111889),(362,314474552120465860266473889817),(364,19042574141505591390339090),(365,12282388532),(366,12550823988),(367,12013690932),(371,7951590967784583843016944327966766),(374,15101321420),(375,140202833797277),(376,101715899752500),(377,101167016476724),(378,101167016345652),(379,828760198978109492),(380,97867541938228),(381,101166076821556),(383,140754602811564),(384,8377402720568368475406257415856166),(386,140202833535133),(390,16980295892),(392,1786065),(398,1441221702901375008),(399,101717107744820),(400,101717106917416),(401,1441182120482775072),(402,119989466688488441722937369),(403,14906410393677397753885),(404,139102516387993),(405,101715026550825),(406,12483698833),(408,117110270533684),(409,167681563672652),(410,37480131907821365579317276),(411,391859900516638745),(412,123709890928846),(413,4649007398023202455628),(424,26297272838396777641328665),(425,11843381705806361255968),(427,213859239911468),(432,4685968444562810036279),(433,38387896246749454301323311),(434,15053106167432971141196),(436,140200551833772),(437,1842001386330562566),(438,125906362728488),(439,1031424930250530868),(441,4685909894469454848025),(442,1040432131183337622),(444,15975348768584748933125),(449,140204712902876),(450,3579078225699197419549),(453,123708816695429),(457,140202431127709),(460,855784546461073543),(461,12544240884268098854917),(470,140203235794984),(472,12986944728738264948768),(473,16980385945),(474,855784546461073555),(480,103367843513969610435272711),(481,12819292332),(482,1540282755445891091),(483,224306412503116),(484,9371981930071911170222),(490,1585320401457225760),(493,1139536613564719249),(494,117111746961561),(496,881516070503235683983752314957),(497,1013431975707672733),(498,7932928701997742325812),(499,118207768879236),(500,1026942225304125638),(501,12544348973407935283220),(503,1031410636598706216),(505,140202833854684),(506,29319919527919614859599897),(511,1860056471401119795),(513,4685936918815998140441),(514,1531277205459083332),(515,1878068120661958733),(518,3579091736499086163988),(519,140204712927447),(520,6715335502893363134517),(525,123709488226487),(526,13134545706772720951337),(527,140204713033943),(532,139103590686896),(538,76775275971131501166633001),(543,1265563178176782358),(544,15237560097920403300371),(546,31433842382079911780335633),(547,28412966877236173258014740),(553,896316941429547060),(554,17114833111),(561,13171389646529085603860),(563,968361891083747463),(566,15504023757),(572,1002816060207582233216747094020),(581,1711436585126060123),(582,7563957790077264994440),(583,115461676867485035196833886),(584,93997672215712058747043860),(586,6896328780477671077391604264378374),(587,1153061706165485758),(588,1017935026518900883),(591,1139527816062410804),(592,11806488217656794357777),(598,15369609380),(605,37782363340203724858834988),(606,13023815693936053395461),(608,4686035996908288835630),(609,119998505593084558329298948),(610,4685968447862754172966),(614,945824577910070084203733909520),(616,8301741978034784763944),(618,8302034749398522790045),(619,1062975420570943652),(621,12483698728),(622,8302034753246813429788),(623,114362498097192),(628,1135030266232471708),(629,123709823836320),(630,1153061707440627872),(639,1035919733248090153),(640,1531292598890307652),(642,1148536114761842854),(643,1261030437329993745),(644,15369609352),(645,117111746928680),(648,8191322743263783526545),(650,828757448319205416),(651,4686022494354065981472),(653,102816686571572),(656,69520023849405603923410984),(657,38387453479833145385943057),(659,9408879910273146044456),(662,1031448024155627666),(667,222109737934903),(669,1824004580007124998),(671,886471457400942560273295024160),(672,127008962355252),(673,100616924201000),(678,10268852361),(680,67103057658391635908771985),(681,9445868003702574022853),(683,10330613552982870114321),(685,10330613552982870097937),(687,17114587340),(689,9408623190248964653096),(690,8117369121137342062644),(692,1035923583015182377),(696,140203102232729),(700,968378385771470900),(701,29319956398883712532529156),(703,120410818715796),(704,8781663611061588770958),(707,120960574447668),(711,1000352269387086021770032259097),(714,4021840609816753848364),(715,114861382656092462492909644),(722,119860794851473),(724,76171108312835801694470319),(729,93694038664121072536961028),(730,8458074320261265653906236120612908),(734,8782592869688267422987617470513177),(739,139105000087772),(740,15053115173532311601228),(744,995409880617107592),(747,1040455773166641329),(750,118207768854673),(754,1139540462862188716),(763,1927607717301207090),(775,10367642179909597126688),(777,990909030104014900),(778,139102516387973),(779,1031437027898433672),(783,140203706269883),(789,17114833079),(790,125909249073204),(795,17114603673),(797,14942254559603240132629),(803,140754603163823),(804,12987070831176964505625),(805,4686035998007800291353),(808,15237402456538739040278),(812,3874275672124255993896),(813,3481897),(814,77380550641284494938177735),(815,140754468774075),(816,255041339906525182220868722709),(817,38388006895679899986894865),(818,222652312633348),(820,224851335888900),(821,7748326147773932134452),(822,38388006895683750760792096),(823,38387453493361539474243616),(824,213858904293420),(826,1724948479425716256),(827,1860056471401062438),(831,279245718563225617),(832,7674624745370176069774),(833,3318031),(835,4685968442362444513312),(837,8191336271657402204310),(838,3547409),(839,216057927548972),(840,213861052039244),(842,123709488201878),(843,123709353992340),(845,3173083187703512612868),(846,3320765255823988736044),(850,3449113),(852,3514649),(853,3547417),(854,140754602909879),(855,138001058529332),(857,101165808427143),(858,3318043),(859,240186059803931909357631078412),(860,3547421),(862,3252517),(863,8782597832933219837330848030654489),(869,3449129),(873,216060075294796),(874,58488547073515932024524565088693387292),(875,217707194990636),(876,222657145061452),(877,222105241501740),(878,224854020571180),(879,124826092304153396034289690),(882,1396146124343336982),(883,1878068121400131634),(884,314474553005990655443782287404),(891,3137847),(894,3547447),(895,27448549422),(897,1531277205459083284),(903,3547457),(904,222664862679118),(907,2064437),(909,3252551),(911,3252585),(913,14430101657),(915,101167016222772),(916,217709342736460),(917,11437445230550092996630),(918,222854899623069639660422750229),(919,855785096552300596),(920,720662261908209716),(921,990909030103982132),(922,76170591758968490734878868),(923,101167352021044),(925,101167351889972),(926,115457101795687044351639596),(927,140200014716980),(930,9445872477611964604468),(931,124806919127092),(933,1022418281489924148),(934,1139527817807241268),(936,127008693756039),(937,1139534415078260870),(938,118208037281844),(939,117112082309172),(940,959367887646335028),(941,16980418686),(943,828750302635139124),(946,1148536114828992564),(947,3514721),(951,990910129816969268),(952,968358592548855860),(953,8449437545957482864692),(954,959351393092788276),(958,3449191),(962,118211795263540),(967,1148515222295814196),(968,4021840617514677665836),(971,990909030103826484),(974,9408839381174766108724),(976,38388006882169101574660118),(977,140202833862860),(978,1148513574035103796),(980,15369781453),(981,693271812246240726328182636550),(982,101165607051316),(985,100615582810164),(987,3416445),(988,117110337593396),(989,114358336675909),(991,125909249400884),(993,102815344263220),(999,140202162692303),(1024,1720444885033271358),(1027,1878069770868924493),(1029,3416421),(1030,28412966809682178847457288),(1032,3383639),(1033,3383607),(1036,38388006945224996063715360),(1037,37783433323428041827393568),(1044,12655038443398636167190),(1045,4686035996358532849689),(1046,138003474981012),(1049,140202162667673),(1050,3383679),(1062,29319919527919614859411478),(1067,7932847631706153353351),(1071,3416405),(1074,29319919527919614859722784),(1076,127008022667411),(1080,101715093651496),(1083,17114521735),(1087,2287643989510319243286),(1088,4685720720192743718944),(1094,84122639433780),(1099,118210855846020),(1100,3449175),(1104,13758939272),(1105,100615448477828),(1120,1720444883154198590),(1127,1144045712428294318),(1135,1396185707164614694),(1136,828750302903738501),(1137,1783495277937418316),(1142,4095636601008770613294),(1144,4685896367176019271718),(1147,1711498158918287452),(1148,114362363740231),(1149,12618144956902162448454),(1150,139102919516317),(1151,1589804757013643302),(1153,1441221703438303264),(1158,38387896215219308503482400),(1160,130857387548838),(1165,4685968444013389733913),(1169,1278005),(1177,833265998501306502),(1180,14698602646),(1182,567044848352715553701045698645),(1183,218254266122244),(1186,15503843494),(1195,38386973864499874327928857),(1196,10957834409676634619940),(1198,8707655931444088512657),(1201,1720444882952634419),(1204,1265558230038773780),(1205,118854636663162253121731854344),(1209,27808430166941764950343700),(1211,140203706245310),(1212,10330424401798990340103),(1220,990879889489035411),(1221,29319919505397767626555414),(1224,1126024165952250003),(1226,117110270566547),(1228,3579082725449997352992),(1232,828748653367836820),(1238,3579051193653321211912),(1240,7674638264415596716168),(1250,38387490413869084560539692),(1251,1441205211233648665),(1256,13208765030283403345958),(1265,12987070831177568526368),(1270,1071978770998018193),(1271,954848893111279751),(1272,1720444885033402430),(1278,12987070831176427241489),(1279,12986944723789791100945),(1281,1787959290313760772),(1282,13208364209366676987945),(1284,29319919473846178935898120),(1285,14631444625),(1288,123622995615113317506555912),(1289,8523395679381877997718),(1290,119861197504711),(1293,4685909893919564873760),(1294,114362967720069),(1296,1396149973036507155),(1298,12987079838376621940768),(1299,314466089898014508338383159316),(1307,122609976590540),(1308,14967038156),(1311,14094708658021262041135),(1313,14899929223),(1315,1026937277233332422),(1316,13023973324872827199510),(1317,12987070831176964505632),(1319,121510330744989),(1321,14429642884),(1324,1720444884831576111),(1328,405368501919383568),(1329,115465033918169381509677135),(1330,999919528229519510),(1331,3099395315889445421062),(1335,1148547662855405744),(1337,10330559504839539302405),(1338,10330559509787811454981),(1340,886471457437845056170932953120),(1342,1459212464192790532),(1344,1148556458747240655),(1348,140203236540631),(1349,115465402853049207104331808),(1353,17114833116),(1354,10367538570177045381128),(1358,68916594074378699415814276),(1361,968378385771675814),(1365,14021056788617746849869),(1368,1139515171880190109),(1373,17114833069),(1376,936845490053595281),(1379,1278077),(1380,1396172513025081391),(1381,51509674068472335329081600336944316420),(1386,4612091385279905382444),(1393,828750302635262087),(1394,990912328840544404),(1403,4612122917624860639254),(1405,12617964804669589348377),(1406,120960574963845),(1407,3579051193653321211926),(1410,140754602934447),(1412,140752589668572),(1417,140203236540623),(1423,1139548160517644445),(1427,1396163716931960851),(1429,84122707067025),(1431,1441205211233591313),(1433,1720444884832075831),(1437,139103590695076),(1445,14430101639),(1446,720660063086346375),(1447,15101255815),(1454,125909182128261),(1457,130857387614374),(1459,1013431975909367965),(1470,1148518522240155798),(1477,1067478470241157318),(1479,1720444885033271343),(1484,38388006954232195318456352),(1493,101717040627753),(1496,1130525566690705558),(1498,14093884498193632993367),(1508,1126004372998119581),(1510,140754468700333),(1511,17114833125),(1512,1026937276561793160),(1513,9194242064),(1514,80273543823400),(1519,26296165952668867930267652),(1522,1720444884026613847),(1524,38386900045993434027507756),(1525,1022438075987951764),(1526,85772108210197),(1527,86321931657350),(1528,123323420545420914286247968),(1529,30829305680793252013326340),(1530,274854424721399925251499933700),(1534,130855843766437),(1541,1022632168259496368033604354070),(1545,1783478785128718412),(1546,3763541157889266212870),(1552,626473226450000462390811525276),(1556,10773132750418941878293),(1557,1603338648727339053),(1559,27447959598),(1560,14610393324560448962604),(1561,122060220711065),(1567,1002816058657857559997156835332),(1569,107598235323386772274356229),(1571,14020088513050138288205),(1573,1842020078028251140),(1575,222109872152620),(1582,707149264204210309),(1596,1819484489450373164),(1610,855785096552431751),(1620,13134550211474074664996),(1625,10330320810210796642311),(1631,1153061707440685213),(1637,12282159236),(1639,255044968012293734397450125334),(1642,309514329408786528776199782420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2746917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4843f985990409 0xd243fb80ef03d2 0x1fac1a387dd0022 0x643f887d50236) (w 0x46e0a483e88033 0x1c5c49182390031 0x186424d86348033 0x5262778c328243)) (q (w 0xdc441985fb0081 0x1e421a40418a3e 0x40a03cc509095a 0x40e434813f1272) (w 0x1be0378167032d 0x3ec44b88a10035 0x72c09f8411020e 0x98a00dc0191246))) (q (q (w 0xe8c26f41678b32 0x59c3f941978842 0x20c164801a82cf 0x225a00dc9230032) (w 0x75c0b983bd11c2 0x12843e9807f086e 0x8dc46f88130e0a 0x248c17e82cf0422)) (q (w 0x118c20e41738032 0x8f41db843b06fa 0x36407d8bef112e 0x1e403787f302d6) (w 0x1fac18883cf04a6 0x1c8c0ad8939020e 0x51449180110396 0x1fe40b987e70032)))) (q (q (q (w 0x463fa87f10036 0x21dc0208bef0821 0x6449181cb027e 0x1a52008c0110036) (w 0x76409f850d07c6 0x40c00c89230022 0x2d2c00540118032 0x24fc22087388033)) (q (w 0x13fc0da401b841e 0x63c3f84041861e 0x32ca037c4ef09ee 0xd9c5e44079838a) (w 0xc34269825081f7 0x1bc1c187f8820f 0x1fb43fb830d09c2 0x44491834909de))) (q (q (w 0x41c07082ec80df 0x19c2ac4107861a 0xba42d7856d185e 0x110c0238be508ee) (w 0x20d43b5852f066a 0x1a84355880b1022 0x58c20b84190d46 0x71c2a280031412)) (q (w 0xb145604067868a 0x19c20a87d302b7 0x543f9806f1412 0x248c0c18995038e) (w 0x1fd420187e7061a 0x443f687f701ce 0xabc06140678faa 0x14bc19a84891182))))) (q (q (q (q (w 0x20d43b583c107aa 0x1a84355860f1022 0x58e0e380030306 0x1b5c62785af0a45) (w 0x17602e893f0cca 0x1f4c0adc43702b5 0x58c0ae812700ba 0x1bc0e380e300ce)) (q (w 0x248c4ca833f068a 0x1fd420187e7061a 0x443f687f701ce 0x123c07d40678faa) (w 0x4545608ccb065a 0x1f4c3e68437039a 0x78c2c482d30426 0x1f9c4ca80670656))) (q (q (w 0x1fd449184e10806 0x38c18680150fe6 0x1fdc07387d5038e 0x19e03780110fda) (w 0x13840338a930ff1 0x248c00887f7061a 0x195407080ca80cf 0x138403387f10866)) (q (w 0x248c00887f7061a 0x6045f840678692 0xe74408876b06d6 0x203435086ab0c1e) (w 0xe9c02940cb82c2 0x14c2bf83ce80a7 0xe3c0058ccb044a 0x32a2070c995070e)))) (q (q (q (w 0x2f9447d82eb0ada 0x56453e8443008e 0x202c3b385310a5e 0x1c341a98811106a) (w 0x37407787050e0e 0x312c38c81270a8a 0x15c02e404781d6 0x384237844b0186)) (q (w 0x1f4a02ec4e100aa 0xa144e3821d0562 0x24fc33286d7189e 0x1740658127008e) (w 0x3640378345067e 0x543f980dd01d6 0x3bc3f584e1038e 0x100c3f3892300ce))) (q (q (w 0x443f680e70fea 0x1072023c7d50ff2 0x1ddc1e083d514ce 0x1624109874f0ed6) (w 0x71c06e80ef03c6 0x1bc07387f5008e 0x3bc3f580150fe6 0x443f687f900ce)) (q (w 0x1352023c7170faa 0x10cc34b81cf05da 0x248c02387f100bb 0x19c07787eb01b2) (w 0x13449140478faa 0x1f5403380ef0fd6 0x6c2023c717008e 0xca43ee404d8276)))))) (q (q (q (q (q (w 0x11c3fb830d068e 0x5aa008c3490022 0x174c4bb40478a9a 0x304c1d840678d5a) (w 0x32e2e2891080df 0x153206ec4d30619 0x14ba070c16b1312 0x228c09e40e38daa)) (q (w 0x1ac2073c13d029a 0x12c26d40eb9406 0x134c045404b879e 0x2c4c2e2804e8117) (w 0x3be1e18aa2809f 0xee207dc2bd1361 0x27400541158aa6 0x13c1c983ce813b))) (q (q (w 0x56625a8364827b 0x182c36f83c502e9 0x58e40884f10886 0xce20b9c123127d) (w 0x5d600a83f31502 0x1fba0c0c2e30769 0x6fa0c7c7f10766 0x16520dfc13f0e46)) (q (w 0x1a400541c587a2 0x1d3430182f883c7 0x2c7a0f4c011022e 0x1ca2102c4e1105a) (w 0x13dc0e38325070a 0x4408b82048417 0x3ce00880f2840b 0x1a4137848d0b49)))) (q (q (q (w 0x1cc09d80f30016 0xe4c0e581110f1e 0x204c18040698022 0xc0c1048c7880e7) (w 0x41417b4209860e 0x1e42109c01105be 0x44198421d87ae 0xb6c1158398846f)) (q (w 0x64527422b8022 0x4422486130eaa 0x8e64098c0a8033 0x8ee00888710fa9) (w 0x440fb87471675 0x12b4025825a847b 0x440fb81970106 0x2c03b85208097))) (q (q (w 0xfbc274804a832f 0x1f540088525002a 0x12e3f6823b047a 0x6fa11ec46d037d) (w 0x119c00541bf895a 0x6fc0ff87550396 0x441a787dd0212 0x1d5404c41bf8fee)) (q (w 0x4409f81090396 0x120c3b8889684a3 0x17fc1c883e70066 0x4459d84ad056a) (w 0x5242848a148067 0x237c11f896300aa 0x1c2440988350d96 0x1f4c25082b90e0a))))) (q (q (q (q (w 0xd742a581670266 0xcc0ff83e703be 0x48433541338022 0xef444b8a1508a2) (w 0x166403f84370a12 0x17c09841218022 0x237c11f82d700b2 0x1c2443f88130d96)) (q (w 0x1f4c25082b90e0a 0x1f740e0812100bf 0x7fc17883e70266 0x1fd4108803303be) (w 0x443fc835d047a 0x15c402581bf0fce 0x4c608489a08243 0x4c2099c8970779))) (q (q (w 0xd3c3ee8011027e 0x6e40e8805e8263 0xd743fa83e50422 0x1fe411e81df03fe) (w 0x4c43fb8bcf0066 0x12c09087e70022 0xa019c7d50fda 0x1804116404b854e)) (q (w 0x13202fc0110f7e 0xec0e581ab0c5a 0xd3c001404d8022 0x21942a688f88243) (w 0x1f4c0d681c902f6 0x7fc196829b0276 0x166c25683890bc6 0x13bc28c855f0622)))) (q (q (q (w 0xec13285c1009a 0x4240e5805f0f4a 0x12c421e81210fba 0x4400a87eb0006) (w 0x1f9c02587f90faa 0xce01980150fd6 0x1360fc82290015 0x87205dc06b0175)) (q (w 0x2a2c297853309e6 0x1fdc2cc81ee8263 0x543f584a30962 0xb420b3c01103ee) (w 0x4442f87b711ee 0x133420c827c8357 0x240c3248b33147e 0x1c1c37a87630f8e))) (q (q (w 0x19b450d84f90356 0x71c1ae8343069a 0x6b6008860903ee 0x6fe17d87471279) (w 0x59c00a81ad0fd5 0x1242df841283df 0x2c44b83cf00a6 0xe4403d848914a6)) (q (w 0x11cc02187550676 0x7dc25684ef0ff2 0x1b6429b40438022 0x14e3f684f1001e) (w 0xfec20a89fd0086 0x71c29787eb0c92 0x10e0f78167002a 0x7e600881cd04dd))))))) (q (q (q (q (q (q (w 0x1fe402187d317a6 0x1fac324841503de 0x37c1f54043802a 0x17bc2f68ac91596) (w 0x7dc00987f50356 0x543f5834310be 0x12f437e834d0022 0x71c021876b0ec6)) (q (w 0x1fe400a87eb02ce 0x17fc26b401383de 0x59e2cc8b3b0087 0x4c00187f70fda) (w 0x4400a87eb03ee 0x27c18880ba8027 0x19fc2f287d30582 0x1dcc06c81fd0016))) (q (q (w 0x3d41ae86af05e6 0x1eb43fc82630c6a 0x12c43fb8bcf0b32 0x4400a87eb0946) (w 0x2ee0988626813f 0x1afc3b587c10f9a 0x4c60e38609069a 0xbd20dfc011037d)) (q (w 0x294c3ce80a7031a 0x7fc3d2803b0016 0xcec24981bf03fa 0x1fe400a87eb08e6) (w 0x29e00887ad09de 0x27f405380530fcd 0x27c0e3852f07f6 0x19243f381571756)))) (q (q (q (w 0x14e01980150fd6 0x1e3c0e681b31581 0x105427780530fa6 0x1fe40e386490a5e) (w 0x55c5d5809f0262 0x4c2a580150fd6 0x14e00887e70066 0x11e41a1834d0b1d)) (q (w 0x12f438786ab12f2 0x14c053c1c70ed6 0x2eac04f80150fd6 0xcc3f3801302ae) (w 0x33c396867e80a7 0x175432f41318832 0x28540528413065a 0x1f4c1ed807d1582))) (q (q (w 0x14cc27784f90262 0x1fe41ae8a1b0a5e 0x71c00a87eb179e 0x1f62cc82630622) (w 0x240c4bc84790565 0x12f438786fd0d56 0x1fd4108807d0ed6 0x1fe40e387eb0312)) (q (w 0x1fb43d68015179e 0x27c02980030fee 0x4c00a87eb1756 0x4401981570fce) (w 0x6b40b387f68027 0x1fb400a87eb03ee 0x3aa029c01106e6 0xcbc063817900c2))))) (q (q (q (q (w 0xf4c35b89ad15fe 0x14cc27c8a6107b2 0x6f450d84b30a5e 0x30fa03ec35d0cfe) (w 0x1bf435583271442 0x1f43b584bd0e1e 0x12cc1ae81bd00a6 0x1fda029c0150fd6)) (q (w 0x1fe45e7807d869e 0x4c3ee8bed00a6 0x543f5803302ae 0x2d2c51b40138fce) (w 0x1ea4316800b1486 0xbfc24b40338022 0x443d487bf0076 0x14e2ce895c8077))) (q (q (w 0x191a04fc0110a35 0x4401d87a50bf2 0xd7c16c85f681d7 0x37c0f5834d0ae6) (w 0x7540dd866d1732 0x10f40e3860909ee 0x1d400541318022 0x14d42f3406b80d6)) (q (w 0x8c415082970b02 0x10943a883a5128a 0x543f540758b76 0x62600882f682f3) (w 0x1cba0d6c01103f5 0x4417a41bb8022 0x6fe00882f8837b 0x1cc20f5c01105f5)))) (q (q (q (w 0x4408b41ef8022 0x3f600880fc822f 0x432082c0110209 0x4408c410d8022) (w 0x7ee00882f08233 0xb6a10ec01105bd 0x4416e42298022 0x7c600881f0847b)) (q (w 0x7fa0fec01103f9 0x4439941ff8022 0x996008888c84a7 0x1cea137c0110e6d) (w 0x4439f427b8022 0xa1e008874484fb 0x1d5214ac0110e95 0x44357429b8022))) (q (q (w 0xabe00882d8854f 0x12159c0110ead 0x4400040058022 0xad600887588003) (w 0x1c9a164c0110ebd 0x443b242cb8022 0xb46008876e859f 0x1dd2169c0110ee5)) (q (w 0x443c242d78022 0xb6e008878e85b3 0x3da16ec0110f2d 0x445ef40f78022) (w 0xb86008836e85bf 0x1e92135c01104d5 0x4412e42e38022 0xb9600887b284bb)))))) (q (q (q (q (q (w 0x161a174c0110c59 0x443dc42eb8022 0x646008819085e3 0x342116c0110459) (w 0x4422940d18022 0xbd6008854085e7 0x40217bc011093d 0x4418f41018022)) (q (w 0x64e008819285f3 0x442084c0110211 0x440d941118022 0x44e00881128367) (w 0x1f0a043c011010d 0x440fb42fb8022 0xc06008887083ef 0x6520fac01103e9))) (q (q (w 0x4405c41958022 0xc2600883208173 0xa7a0f9c01103e5 0x441b6429f8022) (w 0xc3e00885628617 0x145218fc0110a85 0x4461443218022 0x3e600880f8864f)) (q (w 0x5fa194c0110ac9 0x4413b417f8022 0x46008857884ef 0x87407e822d04cd) (w 0x6a4296865f053a 0x63c3f886550852 0x1fdc00981790006 0x874019418f8faa)))) (q (q (q (w 0x4c3f840338c02 0x5ac62e81e28027 0x2440f741e38212 0x5ec06b85ff0f52) (w 0x2d34595800b043a 0x4ec0ec810900be 0x1ca048cac716ba 0x24400940738422)) (q (w 0x5b2048c7d5031e 0xb2409d800b01fa 0x17c07540d78d66 0x17e183849101b2) (w 0x4c3fb865501f1 0x4045ea813281d7 0x10cc01981bf0226 0x18240d540f983ee))) (q (q (w 0x2b1c07c80128267 0xa7413340eb81d6 0x197c0d48429050e 0x55c5d587f70caa) (w 0x5b6089800a81f3 0xa6c005803305a5 0x2b1c0ab8bab169e 0x24400980eb01f2)) (q (w 0x7f42ce80428067 0x1fda01dc0970076 0x25e00a8043861a 0x182435184070981) (w 0xbec26d827681d7 0x5740b080d900aa 0x7dc103821701d6 0x1252075c82b0252))))) (q (q (q (q (w 0x1bd4248885f080e 0x4a41a88307073a 0x2f4c162827681f3 0x81c07581c30fa6) (w 0x18241ae854b01f2 0x543f5882b09fa 0x99c08082fa81d7 0x1360fb8223009a)) (q (w 0x1344a281550a71 0x73c07587f505ea 0x1fb4563882b09de 0x4c01980970866) (w 0x84407c404d8122 0x16c2c5826a81d7 0x1a4460a87870d76 0x101c32d80ed0da6))) (q (q (w 0xc1c37a86f90922 0x1fd42a38583040e 0xe5c27d84fd01d6 0x1fb409482d51056) (w 0x1fac304835d0a96 0xcc04b8015009a 0x2c14171404d8122 0x194c19b82c30fba)) (q (w 0x1fac3f687f90f46 0x7dc00a8433095a 0x6bc0aa8cbe812f 0x17c075c65306aa) (w 0x194c08583370fba 0x1fac3f687f90252 0x13404b80150a96 0x1f9c00980910066)))) (q (q (q (w 0xf1c25585968027 0x8f413340338f26 0x17e0ca800a809b 0x9a048c30b0025) (w 0x4dc14f826f03fa 0x9e00982e105f2 0x1ce43b080a90a65 0x8b404a40978d42)) (q (w 0x27bc0228617079a 0xa8c11988cf0b9a 0x1f4c21b82010bc6 0x8a400a82ab0572) (w 0x1664048801301a2 0x18c54a8506808b 0x54c5588266812b 0x3e6114829b0016))) (q (q (w 0x13e453086b90315 0x289429785330e86 0x1a6c01f80c9018e 0xf40c2403f8966) (w 0x18401f8aff12e6 0xbf42a5806300b6 0xf625980910026 0x28e406a827f1841)) (q (w 0x541dc86170ac2 0x54411480f90b32 0x59c0fe81ff0786 0x178a00ac4370026) (w 0xeac11982c10546 0x18c3e98437002a 0x166404880d100aa 0x8a40b381fd01de)))))))) (q (q (q (q (q (q (q (w 0x3e45f6896b0026 0x3bc1e18207008a 0x59c0ef81fd03fe 0x4c05c80910452) (w 0x5e401387d50c72 0x1d6c3fb40158fee 0x52c0054015802a 0x5442868b4f01fe)) (q (w 0x54009803f8836 0x1160848ac6802b 0x7f402940c784f6 0xaac15c87d30a22) (w 0x2712029c0910026 0x1edc3b386491556 0x145c383870d10be 0xd341a1805306f6))) (q (q (w 0x243450d87dd09de 0x1f5430480b9069e 0x5e400a84b1004e 0x1fc400980d10fea) (w 0x2ea064c37700a7 0x1b3c3db88350ece 0x2ee30486c90d8e 0x7c409986a314e9)) (q (w 0x4c05c854b03be 0x7343ee40d58122 0x1f4c29d8041007a 0x35411f806300b6) (w 0x313c36b80bb0d7a 0x1f5423980b90a96 0xd7c0648091004e 0x81c0a8831506b2)))) (q (q (q (w 0x543f884b11546 0x14c1aa80d102f2 0x206201ec0130452 0xf42778a39038a) (w 0x14c1af8359069a 0x5e405c854b0fe2 0x4c01f80150026 0x141428f8040807b)) (q (w 0x1f4c0e682cf06e2 0x24406882290572 0xfe01e87f90026 0x124c14286ff0065) (w 0x364116833b05c6 0x14bc1fd8aab0152 0x1edc35287670c92 0x1c1c384870d10be))) (q (q (w 0xd3c3ee803f138e 0x8a42a580270faa 0x1fe400984730172 0x543f884b1007a) (w 0x634116402782f2 0x8a411982e30092 0xce048801301a2 0x2c0c681ff037d)) (q (w 0xa6c01981530542 0x54400880ad03ba 0x147c00982290a0a 0x1040e68ac6807f) (w 0xb3c282851f007e 0x344114802706aa 0x1fe400a80130122 0x3641164015807a))))) (q (q (q (q (w 0xea013c0130452 0xf43fc80150ca6 0x7fc08981be802b 0xf600a87ec8077) (w 0x4c17c80c70005 0xfe01e81790faa 0x1fd43f884b10261 0xfc00980d105fa)) (q (w 0x10601e81790006 0x17a024c1cf0361 0x8a41c484d90052 0xea014c1cf0026) (w 0x2b0201dc0130452 0x19fc08087d3058e 0xd541e18027045a 0x9e04880130452))) (q (q (w 0x1240da82610ad1 0x34401d802905da 0x8a418d81cf0122 0xec66584330026) (w 0x1045638433004e 0x5e4001803f0026 0x19c1884027807a 0x157c0db402986e2)) (q (w 0x2c2f1817b0b36 0x170411582970542 0x4c1b882290636 0x7f4256855e8077) (w 0x8a418d82e30066 0x8a019c01306e2 0xec01fc2e900a2 0xdc406880330456)))) (q (q (q (w 0x332a019c0130052 0xa4019814d007e 0xdc406881210fba 0x9c3fc80150026) (w 0x62009c03d02f2 0xe3c017401585b2 0x74409d809303ea 0x35c0b783210396)) (q (w 0x6608880830a16 0x94013c07d0fb9 0x563f687eb002a 0x9617882cb0015) (w 0x2a017c2cb0405 0x622019c1050232 0x9201dc11903ea 0xc7c1e18319044a))) (q (q (w 0x262012c3090452 0xf609f829b0212 0x3f4086889717a1 0xfe009808302de) (w 0x2dc05980570135 0x8f4017809e8083 0x175c14c402f8026 0x7d40cb825b052a)) (q (w 0x50c09c83e7021a 0xfe1808083007e 0x2fc0b880fd0139 0x74403f85dd086e) (w 0xdec25082ab0fa6 0x12609f87e706ba 0x237c1cb814907fd 0x124382881300e6)))))) (q (q (q (q (q (w 0xd7408187f50422 0x1f5401f87f10fce 0xf43ee404988ae 0x1fd201ec1b90382) (w 0xfc02485890206 0x1f5401e87f308ae 0xf600a80130fe2 0x12600988971539)) (q (w 0x180c028ca390d15 0x66c0248329011a 0x8841e440538536 0x5f40ce84db10ae) (w 0x1241dc8199072a 0xa6c03d88970016 0x167c02840578026 0x284a028c60301ea))) (q (q (w 0x225c02480570342 0x14c0df824903ea 0x14e188829b00f6 0x95414182210bc9) (w 0x167c31a861b09b6 0x2c02483b9072a 0x1ec0fd8113112e 0x14402940498026)) (q (w 0xa6c47e83110092 0xdec05781608093 0x292438286a10a62 0x15e0e3835d0072) (w 0x179415f822104b1 0xee41ca859f00bf 0xb2c19088970016 0x15c08f80510092)))) (q (q (q (w 0x23f403d80c30622 0x1f9c22b86390536 0x4c25887f70946 0x167c5d8863480cf) (w 0xb2c44b83b9072a 0xa6c03d80510092 0x1f600988fd0622 0x28541e780ab04cd)) (q (w 0x3d42e3859f0b42 0x44c17d81bf0bfa 0xc4403e8a5303ea 0x1fdc03384ef11fa) (w 0x115c31c84a30962 0x30ac3308bf280cf 0x20d433b837b147e 0x49438786fd1016))) (q (q (w 0x1d8c3b084bd01be 0x15c2f586110ed6 0xd74486852f144e 0x180c2404091838e) (w 0x14e53280530127 0x1b5c36d84bd0035 0x10542a283630c92 0xe540a783b90fea)) (q (w 0x182422b83cb089e 0x1fcc0e38343069a 0x139200dc0130062 0x14c00d83110ba2) (w 0x115c31c88970016 0x1fc43fb829b00f6 0x7d404981be8063 0x16ac08a40318062))))) (q (q (q (q (w 0x20d400d8b330622 0x44c04b88970016 0x182414d81c701b2 0x145a029c0130fee) (w 0xf442d5869d0562 0xc441dc83950aa6 0x115c44b800b0036 0xd34304835d1436)) (q (w 0x1fdc3f381c70686 0xac42da401b8026 0x71c32489990ec6 0x145c147887e8127) (w 0x24c20c82b70d3a 0x7d40f58031023e 0xd341a180530036 0x286c32b87f70c12))) (q (q (w 0x13bc03d835d038e 0x56c3e9809109f2 0x1fcc31c80670536 0x6e00987f10fce) (w 0x1f41dc84e30729 0xa6c03d8a53112e 0xc600988fd0622 0x14cc1e380af1421)) (q (w 0x1bec354876713fe 0x95410388df1102 0xbec0df84db059a 0x14e01881f50226) (w 0x24427784f90036 0xa6c03d815b0fa6 0x286c3f9845700ce 0xd7431c87f1038e)))) (q (q (q (w 0x2a00dc0130fce 0xc84165859f00be 0x1f402480511472 0x1ec0618057023e) (w 0x12631c829b11fa 0x8d450a8289079d 0x3d412a85c70b3e 0xbec0df84db0bfa)) (q (w 0x1c0fa81130ad6 0xc42c6807b0622 0x238c38f829b11fa 0x12bc3fb804909de) (w 0x115c31c84a30962 0x28fc5fa40318fce 0x1bf441a867706f6 0x12f406f81250e1e))) (q (q (w 0x289c02b876b0ec2 0x71c1ae852f0cde 0x145c4e2858c8093 0x106447182b70e3e) (w 0x18241a683430126 0x13e41ae81c71436 0x14c3fb40518092 0x12427784f900a2)) (q (w 0xa6c03d815b0fa6 0x1fcc22b801b0062 0x18e43f881c71436 0x6e00987e706ba) (w 0x1a7433284bd13fd 0x12cc0e383410102 0x4941bf8afe8063 0xd2c1a080310d3a))))))) (q (q (q (q (q (q (w 0x1a943b380e88063 0x1c1c384870d10be 0xc437082ba8093 0x1241bd8a3f0ce2) (w 0x20d451083410696 0x255c27c80971026 0x6c3ee8bed0966 0x55c00081c71436)) (q (w 0x1fcc3f8835d007a 0x6e00980150fce 0xbe413d82f30909 0x1f5408482e48063) (w 0x13bc06c8a26807b 0x51417c803104f6 0x1f74259801106aa 0x4605c87d5007a))) (q (q (w 0x54418a831f0785 0x1fc400880010612 0x4c00a801b0452 0x7d40f540118fda) (w 0x56178800b0232 0x131200dc10102d9 0x4c3f940318422 0x1261d3800a807b)) (q (w 0x663ea823b0031 0x14600880030fd6 0xc441de865d079d 0x15fc00980830a16) (w 0x1fac3118ac70222 0x188c32b804b0faa 0x146008863900a2 0x864190804d0569)))) (q (q (q (w 0x7b41fe8332809b 0x20a429882bb07aa 0x15c136828b1492 0x21448d835d038e) (w 0x44028812909ee 0x43c09b802480a3 0xc3ea87eb0fce 0x1b9a029c0510022)) (q (w 0x1d8c2d78593055e 0x2064336884d018a 0x12c40ea83b11732 0x151411b87eb087a) (w 0x1fcc3ea860909ee 0x15e00987e70172 0x4dc0fa807704ad 0x15c3fa8227062e))) (q (q (w 0x1f543f383010452 0x14e028801100a6 0x15e18482251929 0x18d403885db04b1) (w 0xc3200ac273002a 0x960088473004a 0x56133861b0029 0xafc12c82eb00f5)) (q (w 0x332c0124015802a 0xc3418482290076 0x1fdc3f3801108e6 0x8a415a402580a2) (w 0x7843fa405f8612 0x12c44f181310ec2 0xc243ee805f0fd6 0x943f381c7069e))))) (q (q (q (q (w 0x4427b805100a6 0x1460e580d6804b 0x8c40df82610405 0x16841014053823a) (w 0x4c30a820503d2 0x112c1c3806c80bf 0x19e12984710bfe 0x1084300802300a5)) (q (w 0x9c44a283a504f2 0x8e3fa801300ce 0x243429785ef11fd 0x16bc2d6834b0486) (w 0x8442c4803111e2 0x1f7401181c106ba 0x4c17e87f300be 0x44001826509ee))) (q (q (w 0xc617287e68047 0x1fdc3ea82650046 0x8e0088003004a 0xdcc35081870fb9) (w 0x1fdc01c82f7038e 0x13dc17e81291756 0x394394403982ae 0x71c1ea800301c6)) (q (w 0x1684416863480a7 0x82c25b886480cf 0xc440d183b9072e 0x8457e8ae50876) (w 0x13dc0338203005a 0x4c3f98589038e 0x19bc1a08c308043 0x71c01084a300cf)))) (q (q (q (w 0x861a584f7064a 0x1c61af83590dad 0xc940df834b0042 0x8a427b805f0fba) (w 0x1b5c15686868043 0x12dc2548341138a 0x13dc03381c709ee 0xd2c038834b038e)) (q (w 0x8408b87dd064a 0x167c036402189ee 0xb458f8beb15ca 0x6fc2708203025e) (w 0x2c7a016c0130452 0xb42d0826301e2 0x2304029402d89c2 0xd4c41a86a50ece))) (q (q (w 0xc7438287090e1a 0x13dc06d83410dae 0xd2c038834b038e 0x1fd2029c4f7064a) (w 0x1f7408b8021005a 0x1fdc3f3801100a6 0x9400880230072 0x8600880030fd6)) (q (w 0x75c08f80f303c5 0x198c1ae87d30f42 0x1f7422b87d504ca 0x1f9a011c4f7069e) (w 0x443ea8023046e 0x1572011c021004a 0x11dc03085f10f56 0x14c41fc81df127e)))))) (q (q (q (q (q (w 0x6fc36b81e7078a 0x202c44c87670d3a 0x129c1a186250d56 0x1f343e387c90f96) (w 0x206c22b88010cda 0x18240e3834d09ee 0x14bc0b18760805b 0xe627b89c50dd2)) (q (w 0x79c4c5800d02e5 0x183c20083fd0016 0xe43fa873d045e 0x71c1a6881b176a) (w 0xd3c32587e70452 0x4c30484f70fe6 0x2c0bb87f48073 0x105c006853f0fa6))) (q (q (w 0x14bc298866502b2 0x1df43b381e7078a 0x1f243e586ab1132 0x1ad44ca80390f9a) (w 0xd6462786d70dba 0x71c1a6802d06aa 0x45c32587e70452 0x13dc3f9834f0fba)) (q (w 0x19d45c7400d8026 0x13dc0e3800d005b 0x8401280230022 0x12c0228030801b) (w 0x8e00887eb0faa 0x2134336863b189d 0x10f4258834d03aa 0x3401187eb038e)))) (q (q (q (w 0x1fc400884f70042 0x10cc08d8b08801b 0x46009808b0caa 0x13ac52383a302a9) (w 0x4c21981cf16ce 0x8e08b805c8043 0x5ba008c50d0021 0x1434010402587ce)) (q (w 0xc601987528043 0x1fb400680110fed 0x3340108ac68023 0xd340af4021801a) (w 0xe63e686fd0d56 0x311a008c0210021 0x443f640218b22 0x74c06b87d48023))) (q (q (w 0x1163ea8301001a 0x12e0068023158d 0x1944183806513e1 0x1fda029c813106a) (w 0x11cc083805d8096 0x27c202fc00d0022 0x20d432883070aea 0xf8426040619026)) (q (w 0xd8c03087390eda 0xd74094803d0a8a 0x44415843d0c12 0x178c14084d080cb) (w 0x161421c82c5049e 0xd440e183970fa6 0x23b452c828f1206 0x13f456389f10b56))))) (q (q (q (q (w 0x84382882b09f6 0x1943fa80530f6a 0xc243f3812906ba 0x1fdc304805f0fd6) (w 0x442398045020e 0x19e009803d001a 0x2b5457d82150741 0x1f2437e8899060e)) (q (w 0x1ca438d80670f9a 0x14c3da834d0042 0x13f427d80650fea 0x17c3f5843d1056) (w 0xf4304835d0252 0x4423981070fee 0x11418487e7001a 0x15bc2b6835080cf))) (q (q (w 0x2fa437e872a80db 0x1b459983610f9a 0x1843da834d0042 0x18241ae81290a8a) (w 0x44415843d007a 0x1ed4010865880db 0x13ec03687f500a6 0x17c3f5882b09fa)) (q (w 0x41c3fb860900ce 0xc243f3812906ba 0x44239803d001a 0x88400a4067808a) (w 0x19545e682730062 0x343fb80dd061a 0x19c025801588e6 0x1b403240318022)))) (q (q (q (w 0x296437b86e48097 0x2b04264819480cb 0xb140e784330186 0x19448181c30fa6) (w 0x20ac563800d0982 0x14c3da80210e0a 0x4a41ae804b0fea 0x5430480310fd6)) (q (w 0xf4008804500ce 0x6ec0fa8cca8063 0x11602b801b03d6 0x7ac665802b0035) (w 0x1141e181f3035a 0x2b1c01887e70452 0x560088067002a 0xae23982750019))) (q (q (w 0xc63ea801100ba 0xbb41c5813b01c1 0x1f7408481d309ba 0xd0c4e240458866) (w 0x863048021069a 0x1ed4039847500c1 0x1d43fa85890042 0x13bc27d84dd02aa)) (q (w 0x182401e863f1666 0x1f541ae802b0fee 0x543f380310fd6 0x3421987dd0022) (w 0xe0416f85b28043 0x114251845b08be 0x1f1c37e885f069a 0xf400680210f9a))))))))) (q (q (q (q (q (q (q (w 0x1f541ae802b0fee 0x1f9c01887eb087a 0x1fdc1a78011002a 0x9743ea80110056) (w 0x2b02010c00d0faa 0xae0aa81cf032a 0xac19682c7005d 0x1f4c27785ab13da)) (q (w 0x33c41583971666 0x1fac16a84330072 0x1fdc3048ac70046 0x341ae8bab020e) (w 0x4a40ab801508e6 0x8e00880210fce 0x101c4008a630b91 0x1c1c3348811106a))) (q (q (w 0x3b406f81270e0a 0xae433f80cf06f6 0xae0018609087a 0x1b5c53a81e70985) (w 0x1f241a186ab1132 0xc01688010f9a 0x6546658550805b 0x74126402f810e)) (q (w 0x55405286810786 0x1f4c01684ef005e 0x2b1c0e780b90056 0x3600684330006) (w 0x29d200ec43f02c1 0x14ec332838112d2 0xae21e81270246 0x74223805b0a75)))) (q (q (q (w 0x1a8c0f3853a803b 0x2fa425d840712e6 0x313c015801d09fa 0xd3421e835f06b2) (w 0xf400880030c12 0x1fac001834d001a 0x8401180b900be 0x2a4a006c011002a)) (q (w 0x193c55d82ff04e2 0x5600682e68023 0x7604482bd05c5 0x1fb43fb84550ff1) (w 0x443fc4021801a 0x840068473061a 0xb6401240218fee 0x8ec041803f0222))) (q (q (w 0xb42011c7ed0faa 0x87424c4025949e 0xcc005846b0e6a 0x11243e7802510ee) (w 0x1fb431180cd05b2 0x52015c00d0ff2 0x1b6c347820f017a 0x217c1cd885f0686)) (q (w 0x29e400a402d8a8a 0xa4c016868f0ec6 0x71c1a184b10a8a 0x7d40468190802b) (w 0xdf41dc8897142a 0x105c19d84890a02 0x1d9c2978649082a 0x1dec3c0885f100e))))) (q (q (q (q (w 0x3403d84b1038e 0x561a68014805b 0xdf433089d10771 0x105419d8501069a) (w 0xd0c297864914f2 0x201c3528767006a 0x1c1c384870d10be 0x12c40e38545002a)) (q (w 0x153c2454015801a 0x1edc42f833b0a02 0x502017c00d100e 0x105c017403186b6) (w 0x1dac017c52f0c92 0x83c50180790d56 0x1b6c258885f0736 0x71c1a180310dae))) (q (q (w 0x280c03c4035869a 0xd43518a7308f2 0xd0c01886db0dae 0xba01ac1c7069a) (w 0xd4383870d0ece 0x1ec3e9802d002a 0x71c3f6829b02b6 0x1f9c01587eb0962)) (q (w 0x152401e80210046 0x2b0200ac0130ad6 0xbbc3f8401d803a 0x343f687f9002a) (w 0x65a00ac021158e 0x5a409d813503ea 0x8ec08481cb15c6 0x8456387d50106)))) (q (q (q (w 0x1e8c0ba40238ad6 0x333a015c1170d2e 0x1572016c4f5082e 0x202c193804107be) (w 0x1dac3b181850d1a 0x1aec2c889fd0832 0xd5c34e81590d06 0xd341bb86ff0436)) (q (w 0xb4017c35b038e 0x71c0948545001e 0x22407d82e2806b 0x1f4c5e981cd1416) (w 0x2bdc1a18393006a 0xf401587f1038e 0x4a43fc80210c46 0x3400a87e70046))) (q (q (w 0x3a015c021158e 0xd0c57b8545005e 0xfd427a81c70252 0x72017c43d0962) (w 0x7340bf81b31416 0x13bc01787d317a6 0x12c466a83f501b2 0x10f409487f9038e)) (q (w 0xac3f583370fba 0xf401087e7002a 0x1fe200ec00d0046 0x73c0068013054a) (w 0x1f7400e87f10a26 0x188c01587eb066e 0x1f9c01187f90042 0x264200ac00d002a)))))) (q (q (q (q (q (w 0x76019800b054e 0xc4c1b481f304dd 0x8a401d801d044a 0x6c0f5401d8612) (w 0xc2416787ec8043 0x8e00680150ff2 0x543fc830901cd 0x4843ee402b801a)) (q (w 0xac00381f50042 0x1fe400e87eb0612 0x8c2b58549002a 0xb72003c013001a) (w 0x6fa00ac945149e 0x113400a801d8492 0x861d68117043a 0x64426d828114dd))) (q (q (w 0x7d41c7831105f6 0xeb4010807b0016 0x52005c013022e 0x1ec22682130496) (w 0x9a4005804d075a 0x1f3c012400b8726 0x6c00e81bc802b 0x2a241d68b630c02)) (q (w 0x1fb400387f50b72 0x1fdc563800d0ff2 0x1c3fa85b9083e 0x7600687ed0ff2) (w 0x20c10c830f158d 0x11cc02187d50476 0x1c3fa801d0032 0x2b1a00cc00d0ff2)))) (q (q (q (w 0x1fd400887f70016 0x2e00687f9000e 0x863b580370ec1 0x7c3e98355001d) (w 0x2e2c1d283cf02fe 0x292c20a85e30b46 0x36419b87dd0042 0x10c66a80df01da)) (q (w 0x71c21e812908e6 0x1fe43fa85b90fd6 0xb8c26d800d0026 0x1fe42dc80c10c3e) (w 0xfd427783370fba 0x11cc021843d0962 0x7400c800b0fd6 0x3400387f50fce))) (q (q (w 0x1c06987f48017 0x3400587f10ff2 0x1fe429387f48017 0x1c00582290612) (w 0x343fc4007801a 0x2c00887f68017 0x5600a87ec801f 0x2c9c0f280590cc9)) (q (w 0x1b1c37e8241048a 0x16dc50282390f06 0xd3410d868f0f2a 0x162443f834306b6) (w 0x3400382b90422 0x72c07980468033 0x6200ec117023e 0x1a43e940198392))))) (q (q (q (q (w 0xf3c1fb801d0032 0x5408b857f07ba 0x16a200ac7eb007a 0x4740de82311266) (w 0x9e406583a50c02 0xf742dc8311079e 0x188c00a87f50afe 0x1c00987eb022e)) (q (w 0x6610e81bc802b 0x3c56380150fa9 0x1f9c3f8800b0fd6 0x7e2007c00b04fa) (w 0x1f5200ac43700d6 0x1f540058637001e 0x1c15c8444801f 0x1c0098000803b))) (q (q (w 0x1f4c02a81f8803f 0x1c09482a902c2 0xd3410f869c8043 0x2bdc1a189fd0062) (w 0x1aa43868129038e 0x2b02011c6ab0ed6 0x8c3e982db0032 0x45c1c983110042)) (q (w 0x2b1c00887f7038e 0x55c5d580110fee 0x1c007800b003e 0x23a008c7f10fce) (w 0xb8c52783870856 0x8a41ba804f027a 0x18ac3fb401986e2 0x15142c48958803f)))) (q (q (q (w 0x5c10387f5047e 0x145be801903ca 0x79c2ab855b023e 0x18c0c187f30452) (w 0x1c4ca80150fa6 0xa3411f40058026 0xd0c0df825f03be 0x196c3868b2f069a)) (q (w 0xae400286a70d52 0x265400a87d300c6 0x71c11482fd022e 0x2c00f800f0002) (w 0x2b1c009800d000e 0x1fc4008800b003e 0xb5c1598048800b 0x69c0cf80a10b02))) (q (q (w 0xce40d785bf034a 0x194c276851307e6 0x163f580050016 0xaa2007c323000d) (w 0x4c00380010046 0x4c00087f08023 0x115c0024001800e 0x1fdc1288ac6802f)) (q (w 0x1fb400587d508aa 0x201c3bd40018002 0xb42db869d140a 0x1c002800315ee) (w 0xe0405a4019801a 0x1b5c3cd80190256 0xd3400783430dfe 0x1400380030392))))))) (q (q (q (q (q (w 0x1fc21b81f8801f 0x1c0c62180f68033 0x204c42f880b164e 0x4b400787050e0e) (w 0x1c21e85450422 0x59450e400f800a 0xfc40ca401f8276 0x7c0b5402183de)) (q (w 0x7e0e5810900a2 0x21343b5837905bd 0x12c421e83b1081a 0x8e00280070006) (w 0x25dc0278711079d 0x4aa012c3550436 0x1b2c1048703048e 0x1b64609881310be))) (q (q (w 0x106438287070e12 0x13d4012899906f6 0x1fd42dc802309e2 0xae40e4834d001e) (w 0x1fcc0c180190fa6 0x1c3ea80030962 0xc5638013000a 0x1f9c3f88001000a)) (q (w 0x153400f400f8016 0x13c18883cf0042 0x16e4597835512ee 0x1c00c87d30396) (w 0x4ac0128302803f 0x13c427a8c130522 0x10141d8854f0702 0x217c3db88070ece)))) (q (q (q (w 0x1c14383870d1026 0x1f4c0e4834d003e 0x16e400184b10032 0x143f985890fea) (w 0x3c5638013000e 0x1fc400080030faa 0x3e002800b0fce 0x101457d806b0f75)) (q (w 0x10543a1874f02f6 0x1f4c52585bd0326 0x29c1a184ef01b2 0x2b1c1fa8cd50022) (w 0x12c400781c70252 0x1fc40008003087a 0x1c002800b0fce 0xa340588292801f))) (q (q (w 0xae4597834304be 0x34003834d00c6 0x5ec0a380a28023 0x540e680090302) (w 0x912004c00706e2 0x1c0c1cd8343041a 0x1c1c384885f0d96 0x1f4c03182b90022)) (q (w 0xd3417e87f50012 0x12c405c827d0faa 0x1400380030fe6 0x1d9c03740098026) (w 0x49c07686cf127e 0x7404a82450246 0x2cbc1a1825f051a 0x1400180630572))))) (q (q (q (q (w 0x82008c00d000e 0x15ea00cc015039a 0xe6c0f383b101be 0x217c35287670e06) (w 0x7638387090e1a 0xf4400c87d30022 0x16e44bb804f079e 0x1f541a682fd0012)) (q (w 0x1fcc25880b904fa 0x1c00283710006 0x2ff40df40098026 0xd0c12f828505c6) (w 0x6c1a682fd165e 0x643e98229045e 0x16e44bb804f079e 0xdc400485890fea))) (q (q (w 0x1fc40078ac70052 0x2c00080030fe6 0x4c0068005000e 0x25dc1e783d1003a) (w 0x16243fa85b9009e 0x1f5456383710012 0x3c05c87f304fa 0x1fc400080030962)) (q (w 0x4c00380050016 0xbbc20780268003 0x52001c00b0002 0x1f4c0ed85130366) (w 0xcdc3ee80eb019e 0x1fb431b87d50252 0x1600280070fce 0x140218305158d)))) (w 0x5c00580010006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2746917 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z930 u81 81),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨(R u100 Z186 100),(R u85 Z1112 85),(R (R Z2219 u108 108) u123 123),Z3384⟩,⟨Z491,(R (R Z1363 u28 28) u59 59),(R Z2408 u15 15),Z3610⟩,⟨(R u79 Z660 79),Z1732,(R (R Z2642 u116 116) u123 123),Z3791⟩⟩,⟨⟨(R u65 Z64 65),Z968,(R u120 (R u100 Z2043 100) 120),(R u121 Z3150 121)⟩,⟨Z333,(R u85 Z1167 85),Z2325,Z3432⟩,⟨Z515,Z1428,(R u79 Z2428 79),Z3649⟩,⟨(R u79 Z754 79),(R (R Z1788 u33 33) u36 36),(R u120 Z2794 120),Z3835⟩⟩,⟨⟨(R u65 Z115 65),(R Z1011 u28 28),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z405,(R u120 Z1218 120),Z2353,Z3500⟩,⟨Z546,(R u32 (R u30 Z1503 30) 32),(R Z2487 u108 108),Z3713⟩,⟨(R u32 Z793 32),(R u37 Z1873 37),(R u120 Z2841 120),Z3879⟩⟩,⟨⟨Z155,(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨Z466,(R u121 Z1274 121),Z2374,Z3545⟩,⟨(R (R Z590 u28 28) u44 44),Z1566,Z2577,Z3758⟩,⟨Z896,(R u37 Z1913 37),(R u120 (R Z2907 u116 116) 120),Z4039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z941,(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨Z287,(R u21 Z1131 21),Z2276,Z3395⟩,⟨Z497,(R Z1367 u59 59),Z2413,Z3616⟩,⟨(R u30 Z691 30),(R u100 Z1750 100),Z2651,Z3795⟩⟩,⟨⟨(R u65 Z69 65),Z972,(R u100 Z2048 100),Z3187⟩,⟨(R u79 Z344 79),Z1180,Z2333,Z3437⟩,⟨Z522,(R (R Z1445 u96 96) u124 124),Z2439,Z3665⟩,⟨(R u79 Z764 79),(R u100 Z1799 100),(R Z2804 u117 117),Z3861⟩⟩,⟨⟨(R u65 Z126 65),Z1017,(R u121 Z2093 121),(R Z3260 u123 123)⟩,⟨(R u1 Z421 1),(R u120 Z1227 120),Z2359,Z3509⟩,⟨(R u79 Z551 79),(R u32 (R u30 Z1513 30) 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3719⟩,⟨(R u32 Z797 32),(R u101 Z1889 101),Z2851,Z3883⟩⟩,⟨⟨Z172,Z1076,(R (R Z2164 u108 108) u122 122),Z3327⟩,⟨Z472,(R u30 Z1293 30),Z2378,Z3563⟩,⟨Z612,Z1592,(R (R Z2593 u116 116) u122 122),Z3763⟩,⟨Z902,(R u101 Z1936 101),(R u120 (R Z2911 u116 116) 120),Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z945,(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨(R Z296 u69 69),(R u21 Z1143 21),(R u37 Z2287 37),Z3410⟩,⟨Z501,Z1384,(R u79 Z2417 79),Z3620⟩,⟨Z708,(R u100 Z1754 100),Z2770,Z3816⟩⟩,⟨⟨Z88,(R Z983 u81 81),(R u120 Z2053 120),(R (R Z3206 u94 94) u122 122)⟩,⟨Z374,(R u32 Z1190 32),Z2341,Z3445⟩,⟨(R Z534 u15 15),(R u30 (R u21 Z1456 21) 30),(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨(R u79 Z773 79),Z1811,Z2826,Z3871⟩⟩,⟨⟨(R u65 Z130 65),Z1027,(R u121 Z2106 121),Z3293⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),Z2366,Z3515⟩,⟨(R u79 Z557 79),(R u30 Z1519 30),Z2554,Z3733⟩,⟨(R u79 Z808 79),Z1905,(R u120 Z2888 120),Z3909⟩⟩,⟨⟨(R u100 Z177 100),(R u30 (R u21 Z1081 21) 30),(R (R Z2169 u108 108) u122 122),Z3334⟩,⟨Z477,Z1328,Z2383,Z3570⟩,⟨(R Z616 u108 108),(R u79 Z1598 79),Z2604,Z3778⟩,⟨(R Z908 u17 17),(R u101 Z1940 101),(R u57 Z2926 57),(R (R Z4138 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z956,Z2026,(R u121 Z3137 121)⟩,⟨(R (R Z322 u5 5) u15 15),(R u85 Z1157 85),(R u101 Z2310 101),Z3425⟩,⟨Z505,(R Z1392 u123 123),(R u79 Z2424 79),Z3641⟩,⟨(R Z722 u94 94),Z1782,(R u120 Z2790 120),Z3824⟩⟩,⟨⟨(R u1 Z99 1),Z992,(R u120 Z2057 120),Z3211⟩,⟨Z401,(R u32 Z1199 32),Z2345,Z3458⟩,⟨Z542,(R u85 Z1490 85),(R Z2483 u108 108),Z3707⟩,⟨Z777,(R (R u100 Z1867 100) u116 116),(R u120 Z2837 120),Z3875⟩⟩,⟨⟨Z147,(R Z1040 u116 116),Z2135,Z3317⟩,⟨Z459,(R Z1256 u17 17),Z2370,Z3522⟩,⟨Z566,(R u32 Z1557 32),(R Z2563 u58 58),Z3752⟩,⟨Z816,(R u37 Z1909 37),(R u120 Z2899 120),Z3950⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1105 85),(R (R Z2193 u44 44) u59 59),Z3351⟩,⟨Z484,(R (R Z1339 u94 94) u122 122),Z2390,Z3577⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 (R u30 Z1609 30) 32),(R Z2616 u59 59),Z3784⟩,⟨Z925,(R u37 Z1959 37),(R u121 Z2939 121),(R (R Z4166 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z932 u81 81),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨(R u100 Z187 100),(R Z1128 u94 94),(R (R Z2220 u108 108) u123 123),Z3388⟩,⟨Z492,(R (R Z1364 u28 28) u59 59),Z2409,Z3613⟩,⟨Z671,(R (R Z1734 u33 33) u36 36),(R (R Z2644 u116 116) u123 123),Z3792⟩⟩,⟨⟨(R u65 Z65 65),Z969,(R u100 Z2044 100),Z3158⟩,⟨(R u79 Z334 79),(R u85 Z1168 85),Z2329,Z3433⟩,⟨Z516,Z1434,Z2429,Z3651⟩,⟨(R u79 Z755 79),(R u100 Z1796 100),(R u120 Z2795 120),Z3840⟩⟩,⟨⟨(R u65 Z116 65),(R Z1013 u28 28),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨Z406,Z1220,Z2354,Z3505⟩,⟨Z547,(R u32 (R u30 Z1504 30) 32),Z2488,Z3715⟩,⟨(R u32 Z794 32),(R u37 Z1875 37),(R u120 Z2842 120),Z3880⟩⟩,⟨⟨Z158,(R u85 Z1062 85),(R Z2142 u58 58),Z3323⟩,⟨Z469,(R u121 Z1277 121),Z2375,Z3546⟩,⟨(R (R Z591 u28 28) u44 44),Z1571,(R (R Z2588 u116 116) u122 122),Z3759⟩,⟨Z898,(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120),(R (R Z4047 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z942,(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨Z288,(R u21 Z1133 21),(R u37 Z2278 37),Z3397⟩,⟨Z498,Z1369,Z2414,Z3617⟩,⟨Z693,(R u100 Z1751 100),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3799⟩⟩,⟨⟨(R u65 Z70 65),Z979,(R u120 (R u100 Z2049 100) 120),Z3192⟩,⟨(R u79 Z346 79),Z1182,Z2335,Z3439⟩,⟨Z528,(R (R Z1446 u96 96) u124 124),Z2444,Z3666⟩,⟨(R u79 Z765 79),(R u100 Z1800 100),Z2806,Z3866⟩⟩,⟨⟨(R u65 Z127 65),Z1018,(R u121 Z2096 121),(R Z3262 u123 123)⟩,⟨Z429,(R Z1229 u96 96),Z2361,Z3510⟩,⟨Z554,(R u32 (R u30 Z1514 30) 32),Z2541,Z3721⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z2852,Z3885⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1077 21),(R (R Z2166 u108 108) u122 122),Z3328⟩,⟨Z473,Z1296,Z2379,Z3564⟩,⟨(R Z613 u108 108),(R u79 Z1595 79),Z2594,Z3764⟩,⟨Z903,(R u101 Z1937 101),(R u57 Z2923 57),(R (R Z4121 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z946,Z2009,(R u57 Z3124 57)⟩,⟨(R Z297 u69 69),(R u21 Z1144 21),(R u37 Z2290 37),Z3412⟩,⟨Z502,(R Z1389 u123 123),(R u79 Z2418 79),Z3632⟩,⟨(R Z718 u94 94),Z1758,Z2771,Z3817⟩⟩,⟨⟨(R u1 Z90 1),(R Z985 u81 81),(R u120 (R u100 Z2054 100) 120),(R (R Z3207 u94 94) u122 122)⟩,⟨Z377,(R u32 Z1193 32),Z2342,Z3446⟩,⟨(R Z538 u15 15),(R u21 Z1458 21),(R (R Z2461 u44 44) u64 64),Z3690⟩,⟨(R u79 Z774 79),(R Z1817 u97 97),(R (R Z2827 u53 53) u56 56),Z3872⟩⟩,⟨⟨Z139,(R Z1037 u116 116),(R u121 Z2109 121),(R u120 Z3298 120)⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),Z2367,Z3517⟩,⟨Z558,(R u30 Z1525 30),Z2557,Z3735⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),(R u120 Z2893 120),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z178,(R u30 (R u21 Z1084 21) 30),Z2170,Z3337⟩,⟨Z478,(R (R Z1336 u94 94) u122 122),Z2385,Z3572⟩,⟨(R Z617 u108 108),(R u79 Z1599 79),Z2606,Z3780⟩,⟨Z920,(R u101 Z1941 101),(R u57 Z2927 57),(R (R Z4145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z61,(R Z957 u17 17),(R (R Z2032 u36 36) u56 56),(R u121 Z3138 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1158 85),(R u101 Z2311 101),Z3427⟩,⟨Z506,(R Z1393 u123 123),Z2425,Z3642⟩,⟨(R Z723 u94 94),Z1784,(R u120 Z2791 120),Z3825⟩⟩,⟨⟨(R u1 Z102 1),Z996,Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨Z402,(R Z1205 u56 56),Z2346,Z3488⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),(R Z2484 u108 108),Z3708⟩,⟨(R u32 Z789 32),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2838 120),Z3876⟩⟩,⟨⟨Z149,(R Z1041 u116 116),(R (R Z2138 u44 44) u58 58),Z3318⟩,⟨Z460,(R u121 Z1265 121),Z2371,Z3524⟩,⟨Z567,(R u32 Z1558 32),(R Z2565 u58 58),Z3754⟩,⟨Z818,(R u37 Z1910 37),(R u120 Z2900 120),Z3952⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨Z486,(R (R Z1340 u94 94) u122 122),Z2394,Z3578⟩,⟨(R u79 Z645 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2618 u59 59),Z3786⟩,⟨Z926,(R u37 Z1960 37),(R u121 Z2940 121),Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z934 u81 81),(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z272 u5 5),Z1129,(R (R Z2221 u108 108) u123 123),Z3390⟩,⟨Z495,(R (R Z1365 u28 28) u59 59),Z2411,Z3614⟩,⟨(R u30 Z683 30),(R (R Z1735 u33 33) u36 36),(R (R Z2645 u116 116) u123 123),Z3793⟩⟩,⟨⟨(R u65 Z67 65),Z970,(R u120 Z2045 120),(R u30 Z3178 30)⟩,⟨(R u79 Z335 79),(R u85 Z1169 85),Z2330,Z3434⟩,⟨Z520,(R (R Z1442 u96 96) u124 124),Z2435,Z3661⟩,⟨(R u79 Z756 79),(R u100 Z1797 100),Z2796,Z3841⟩⟩,⟨⟨(R u65 Z117 65),(R Z1014 u28 28),(R u57 Z2080 57),(R Z3258 u123 123)⟩,⟨(R u1 Z408 1),(R u120 Z1221 120),Z2356,Z3506⟩,⟨Z548,(R u32 (R u30 Z1511 30) 32),(R u57 Z2490 57),Z3716⟩,⟨Z795,(R u37 Z1879 37),Z2849,Z3881⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨Z470,(R u121 Z1280 121),Z2376,Z3551⟩,⟨Z599,(R Z1579 u15 15),(R (R Z2589 u116 116) u122 122),Z3760⟩,⟨Z899,(R u101 Z1933 101),(R u120 Z2909 120),Z4049⟩⟩⟩,⟨⟨⟨Z35,Z943,(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨Z291,(R u21 Z1140 21),(R u37 Z2281 37),Z3399⟩,⟨Z499,Z1372,(R u79 Z2415 79),Z3618⟩,⟨Z698,(R u100 Z1752 100),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3800⟩⟩,⟨⟨(R u65 Z71 65),Z980,(R u100 Z2050 100),Z3198⟩,⟨(R Z349 u69 69),(R u32 Z1187 32),Z2336,Z3441⟩,⟨Z532,(R u30 (R u21 Z1449 21) 30),(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨(R u79 Z771 79),(R u100 Z1801 100),Z2823,Z3868⟩⟩,⟨⟨(R u65 Z128 65),Z1020,(R u121 Z2100 121),(R Z3263 u123 123)⟩,⟨(R u65 Z434 65),Z1235,Z2362,Z3512⟩,⟨(R u79 Z555 79),(R u32 (R u30 Z1515 30) 32),Z2551,Z3722⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),(R Z2858 u117 117),Z3886⟩⟩,⟨⟨Z175,(R u30 (R u21 Z1078 21) 30),(R (R Z2167 u108 108) u122 122),Z3331⟩,⟨Z474,(R u30 Z1305 30),Z2381,Z3568⟩,⟨(R Z614 u108 108),(R u79 Z1596 79),Z2600,Z3775⟩,⟨(R Z904 u17 17),(R u101 Z1938 101),(R u57 Z2924 57),(R (R Z4130 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z953,Z2011,(R Z3129 u53 53)⟩,⟨(R Z298 u69 69),Z1154,Z2299,Z3417⟩,⟨Z503,(R Z1390 u123 123),Z2420,Z3635⟩,⟨(R Z720 u94 94),(R Z1763 u97 97),(R (R Z2776 u53 53) u56 56),Z3820⟩⟩,⟨⟨(R u1 Z91 1),(R Z988 u81 81),(R u100 Z2055 100),(R (R Z3209 u94 94) u122 122)⟩,⟨Z378,Z1194,Z2343,Z3447⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),Z2464,Z3691⟩,⟨(R u79 Z775 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z2829 u53 53) u56 56),Z3873⟩⟩,⟨⟨Z141,(R Z1038 u116 116),(R Z2112 u97 97),(R u120 Z3304 120)⟩,⟨(R u65 Z450 65),(R u57 Z1248 57),Z2368,Z3519⟩,⟨Z562,Z1553,Z2560,Z3742⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R u120 Z2894 120),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z180 100),(R u30 (R u21 Z1085 21) 30),Z2188,Z3339⟩,⟨Z479,(R (R Z1337 u94 94) u122 122),Z2387,Z3574⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1601 u96 96),Z2613,Z3782⟩,⟨Z923,Z1957,(R u57 Z2928 57),(R (R Z4151 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z959 u17 17),(R (R Z2034 u36 36) u56 56),(R u121 Z3143 121)⟩,⟨(R u79 Z331 79),(R u85 Z1159 85),(R u101 Z2317 101),Z3428⟩,⟨Z507,Z1422,(R u79 Z2426 79),Z3644⟩,⟨(R u79 Z752 79),Z1785,(R u120 Z2792 120),Z3830⟩⟩,⟨⟨(R u1 Z103 1),Z1008,(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z403,Z1214,Z2347,Z3491⟩,⟨(R u79 Z544 79),(R Z1496 u94 94),Z2485,Z3710⟩,⟨Z790,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2839 120),Z3877⟩⟩,⟨⟨Z152,(R u21 Z1044 21),(R Z2139 u44 44),Z3319⟩,⟨Z462,(R u121 Z1268 121),Z2372,Z3525⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 Z1560 32),(R Z2566 u58 58),Z3756⟩,⟨(R Z829 u96 96),(R u37 Z1911 37),(R u120 Z2905 120),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z184,(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3359⟩,⟨Z488,Z1341,Z2399,Z3579⟩,⟨(R u79 Z647 79),Z1712,(R Z2619 u59 59),Z3787⟩,⟨Z927,(R u37 Z1961 37),(R u121 Z2941 121),Z927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z936,(R u101 Z1987 101),Z3105⟩,⟨Z284,(R u21 Z1130 21),(R Z2222 u123 123),Z3394⟩,⟨Z496,(R (R Z1366 u28 28) u59 59),(R u79 Z2412 79),Z3615⟩,⟨(R u30 Z690 30),(R u100 Z1749 100),(R Z2646 u123 123),Z3794⟩⟩,⟨⟨(R u65 Z68 65),Z971,(R u120 Z2047 120),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z343 79),(R u85 Z1170 85),Z2332,Z3436⟩,⟨Z521,(R (R Z1443 u96 96) u124 124),Z2437,Z3663⟩,⟨(R u79 Z758 79),(R u100 Z1798 100),Z2797,Z3854⟩⟩,⟨⟨(R u65 Z118 65),(R Z1015 u28 28),(R u57 Z2083 57),(R Z3259 u123 123)⟩,⟨(R u1 Z417 1),(R u120 Z1224 120),Z2358,Z3508⟩,⟨(R u79 Z550 79),(R u32 (R u30 Z1512 30) 32),(R u121 Z2516 121),Z3718⟩,⟨(R u32 Z796 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2850,Z3882⟩⟩,⟨⟨(R Z164 u36 36),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2161,Z3326⟩,⟨Z471,Z1288,Z2377,Z3557⟩,⟨Z605,(R u79 Z1591 79),(R (R Z2591 u116 116) u122 122),Z3762⟩,⟨Z901,(R u101 Z1934 101),(R u120 (R Z2910 u116 116) 120),(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z944,(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨Z293,(R u21 Z1142 21),(R u37 Z2284 37),Z3403⟩,⟨Z500,Z1375,Z2416,Z3619⟩,⟨Z706,(R u100 Z1753 100),Z2753,Z3810⟩⟩,⟨⟨Z87,Z982,(R u120 Z2051 120),(R Z3205 u122 122)⟩,⟨Z372,Z1188,Z2340,Z3443⟩,⟨(R Z533 u15 15),(R u30 (R u21 Z1455 21) 30),(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨(R u79 Z772 79),Z1808,Z2824,Z3870⟩⟩,⟨⟨(R u65 Z129 65),Z1023,(R u121 Z2102 121),(R u120 Z3292 120)⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),Z2365,Z3514⟩,⟨(R u79 Z556 79),(R u32 (R u30 Z1516 30) 32),Z2553,Z3724⟩,⟨(R u79 Z807 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2887 120),Z3896⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1080 21),(R Z2168 u122 122),Z3333⟩,⟨Z475,(R (R Z1312 u28 28) u58 58),Z2382,Z3569⟩,⟨(R Z615 u108 108),Z1597,Z2601,Z3776⟩,⟨(R Z906 u17 17),(R u101 Z1939 101),(R u57 Z2925 57),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z954,Z2020,(R u121 Z3132 121)⟩,⟨Z306,(R u85 Z1156 85),(R u101 Z2304 101),Z3424⟩,⟨Z504,(R Z1391 u123 123),(R u79 Z2421 79),Z3639⟩,⟨(R Z721 u94 94),Z1765,(R (R Z2777 u53 53) u56 56),Z3823⟩⟩,⟨⟨(R u1 Z92 1),Z989,(R u120 (R u100 Z2056 100) 120),(R (R Z3210 u94 94) u122 122)⟩,⟨Z379,(R u32 Z1196 32),Z2344,Z3454⟩,⟨Z541,(R u85 Z1488 85),(R Z2482 u108 108),Z3696⟩,⟨(R u79 Z776 79),(R (R u100 Z1866 100) u108 108),(R (R Z2830 u53 53) u56 56),Z3874⟩⟩,⟨⟨Z146,(R Z1039 u116 116),Z2117,(R (R Z3313 u96 96) u124 124)⟩,⟨Z455,(R u57 Z1251 57),Z2369,Z3521⟩,⟨Z565,(R u32 Z1554 32),(R Z2562 u58 58),Z3746⟩,⟨Z814,(R u37 Z1908 37),(R u120 Z2895 120),Z3945⟩⟩,⟨⟨Z181,(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨Z480,(R Z1338 u122 122),Z2388,Z3575⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 (R u30 Z1608 30) 32),(R Z2615 u59 59),Z3783⟩,⟨Z924,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z967,(R u100 Z2042 100),(R u121 Z3144 121)⟩,⟨Z332,(R u85 Z1166 85),(R u101 Z2320 101),Z3430⟩,⟨Z512,Z1423,(R u79 Z2427 79),Z3645⟩,⟨(R u79 Z753 79),(R (R Z1787 u33 33) u36 36),(R u120 Z2793 120),Z3833⟩⟩,⟨⟨(R u1 Z104 1),(R Z1010 u28 28),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z404,(R u120 Z1215 120),Z2348,Z3496⟩,⟨(R u79 Z545 79),(R u32 (R u30 Z1501 30) 32),(R Z2486 u108 108),Z3712⟩,⟨(R u32 Z791 32),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2840 120),Z3878⟩⟩,⟨⟨Z153,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2140 u44 44) u58 58),Z3321⟩,⟨Z463,(R u121 Z1271 121),Z2373,Z3536⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1562 32),(R Z2567 u58 58),Z3757⟩,⟨Z883,(R u37 Z1912 37),(R u120 (R Z2906 u116 116) 120),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1109 85),(R (R Z2217 u108 108) u123 123),Z3372⟩,⟨Z489,Z1358,(R Z2406 u15 15),Z3602⟩,⟨(R u79 Z648 79),Z1729,(R (R Z2641 u116 116) u123 123),Z3789⟩,⟨Z929,(R u37 Z1969 37),(R u121 Z2942 121),Z929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
