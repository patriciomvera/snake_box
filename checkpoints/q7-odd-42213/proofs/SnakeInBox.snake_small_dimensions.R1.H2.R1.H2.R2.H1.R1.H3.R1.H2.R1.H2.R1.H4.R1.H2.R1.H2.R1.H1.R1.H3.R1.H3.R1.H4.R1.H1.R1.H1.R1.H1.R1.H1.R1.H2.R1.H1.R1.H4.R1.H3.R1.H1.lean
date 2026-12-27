import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 110510650499205) (lf 2031651) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 1540278906820018198) (lf 68726792364093)) (node (node (lf 47830433718279) (lf 16913031292) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 17114603743) (lf 3309863)) (node (lf 1351843) (lf 47833655336967) (lf 128108474212521) (lf 3359067))) (node (node (node (lf 2483200005) (lf 126453501706256) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 62128917192783) (lf 1085498367650955440)) (node (node (lf 9731956871) (lf 15771959336) (lf 9731956871) (lf 9731956871)) (lf 12282388627) (lf 2039961) (lf 1720444884831944766)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 12685058221) (lf 1859683) (lf 3375413)) (node (lf 125906229469349) (lf 40136939708425) (lf 1925347) (lf 3162467))) (node (node (node (lf 4764917767) (lf 125354526933016) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 132506252353741) (lf 1859795)) (node (node (lf 936845489248239752) (lf 16644472884) (lf 936845489248239752) (lf 936845489248239752)) (lf 34638307680295) (lf 1810525) (lf 3416479)) (node (node (lf 1794203) (lf 131956697071716) (lf 1794203) (lf 1794203)) (lf 1540280) (lf 1062977070777794724) (lf 3211583)) (node (lf 56628540203047) (lf 1679555) (lf 132507057823917) (lf 3244397))) (node (node (node (lf 40134925950983) (lf 1597603) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 1728659) (lf 136905708339384)) (node (node (lf 1243006692703223812) (lf 13422362691) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12416639129) (lf 1810637) (lf 3473689)) (node (node (lf 10403111055) (lf 17046683755) (lf 10403111055) (lf 10403111055)) (lf 55530236715013) (lf 9076870067985174806694) (lf 3539273)) (node (lf 1384489) (lf 100344827939109294114897932) (lf 69826438291503) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 483375) (lf 14966989007) (lf 62129722499121)) (node (node (lf 110512261177481) (lf 17046683683) (lf 110512261177481) (lf 110512261177481)) (lf 16174686353) (lf 1843415) (lf 14020088513050138345532)) (node (node (lf 10256632912558071889926) (lf 123158724870216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12550824091) (lf 14967038159) (lf 3424553)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3277149))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 62128917192781) (lf 1007667)) (node (node (lf 13892706439) (lf 139649252048936) (lf 13892706439) (lf 13892706439)) (lf 33538661720085) (lf 1117015867253129368) (lf 140204511772894)) (node (node (lf 1677893641) (lf 138552827412566) (lf 1677893641) (lf 1677893641)) (lf 16980091053) (lf 1876069) (lf 3506485)) (node (lf 125906229436549) (lf 1477224663142154248) (lf 62129722662989) (lf 3391845))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 132506252353681) (lf 17114800375)) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146124410372118) (lf 1567320846287716428) (lf 3547567)) (node (node (lf 10403094669) (lf 15435915366) (lf 10403094669) (lf 10403094669)) (lf 1597507) (lf 1612349146651181094) (lf 3178821)) (node (lf 100617059377319) (lf 1794255) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 14362632278) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 1728709) (lf 8389615675)) (node (node (lf 1220755) (lf 15033172035) (lf 1220755) (lf 1220755)) (lf 12416622745) (lf 53332690034775) (lf 3244315)) (node (node (lf 14899429526) (lf 139654083887216) (lf 14899429526) (lf 14899429526)) (lf 15369576645) (lf 128108608659625) (lf 3260747)) (node (lf 10920688686960707141640) (lf 14027432077) (lf 140203907735783) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 9731940485) (lf 11274838056) (lf 9731940485) (lf 9731940485)) (lf 3959857203) (lf 16711950551) (lf 139105000063164)) (node (node (lf 12282175639) (lf 15772221512) (lf 12282175639) (lf 12282175639)) (lf 68723570860085) (lf 1843297) (lf 3162411)) (node (lf 55528894308389) (lf 127008023060679) (lf 9150666052578913616040) (lf 3318163))) (node (node (node (lf 13221601413) (lf 92369177608216) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 26939175854089) (lf 109963242962996) (lf 26939175854089) (lf 26939175854089)) (lf 1387141674136010772) (lf 8255152219) (lf 3162371)) (node (node (lf 12416393353) (lf 15033262176) (lf 12416393353) (lf 12416393353)) (lf 16980091053) (lf 1603340847750348836) (lf 3424567)) (node (lf 8412526037914533249156) (lf 8560226109437932765320) (lf 62129722466349) (lf 3539301))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 8855446076609906933904) (lf 17114783975)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 1107986675685277862) (lf 1810651) (lf 3211535)) (node (node (lf 14832607387) (lf 138553901154406) (lf 14832607387) (lf 14832607387)) (lf 811075) (lf 128108608413863) (lf 3211591)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 15302156388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 14832672917) (lf 17114833147)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 16711622825) (lf 69825498701903) (lf 3244321)) (node (lf 6509764625) (lf 13758931077) (lf 136904835915977) (lf 3359055)) (node (lf 1333091880732491784) (lf 15906611405) (lf 140203907735727) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 8781650092566125265038) (lf 1085498367919587536)) (node (node (lf 13758472325) (lf 123156577386536) (lf 13758472325) (lf 13758472325)) (lf 12282405043) (lf 2040033) (lf 2089087)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 12685107381) (lf 6510321745) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 876643) (lf 3473761))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 123709085573265) (lf 2023603)) (node (node (lf 792713258540826760) (lf 126455917625396) (lf 792713258540826760) (lf 792713258540826760)) (lf 828761849185206420) (lf 14967087323) (lf 3252619)) (node (node (lf 155037179535378) (lf 138553498501216) (lf 155037179535378) (lf 155037179535378)) (lf 1432213954964701230) (lf 1062977070778040516) (lf 3391803)) (node (lf 56628003282983) (lf 745551) (lf 110016824881924623630434348) (lf 3457383))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 5839151123) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107986125593821334) (lf 1843421) (lf 3178773)) (node (node (lf 120956615032972) (lf 2031723) (lf 120956615032972) (lf 120956615032972)) (lf 1859779) (lf 9076870068535266394278) (lf 3408201)) (node (lf 127005875298439) (lf 7315529805) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 1335403) (lf 92919001325703) (lf 92919001325703)) (lf 11879686313) (lf 47834326425623) (lf 17114816699)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 140202833862875) (lf 3227941)) (node (lf 303139) (lf 47834058006599) (lf 132506789388489) (lf 3424599)) (node (lf 128104984289445) (lf 5436465223) (lf 131407143362735) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (lf 8560118009301034123400) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 92919001325701) (lf 2031779) (lf 92919001325701) (lf 92919001325701)) (lf 11879653521) (lf 1540282755446259734) (lf 1711436586065690716)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 12685107379) (lf 140202699612375) (lf 3326247)) (node (lf 1368227) (lf 56629748359175) (lf 136905372803273) (lf 3490139))) (node (node (node (lf 4630683653) (lf 15771762704) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 53331750395977) (lf 1085497268139327664)) (node (node (lf 11745239183) (lf 131952670539816) (lf 11745239183) (lf 11745239183)) (lf 12550824083) (lf 16711950537) (lf 1720444884026638398)) (node (node (lf 7896026202252887867526) (lf 15772336214) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1548469) (lf 6913040483) (lf 3391797)) (node (lf 125905424130181) (lf 1477224663142154308) (lf 2056427) (lf 3228003))) (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 123709085556881) (lf 1859763)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 68725987057755) (lf 3449251)) (node (node (lf 12550627475) (lf 16644866148) (lf 12550627475) (lf 12550627475)) (lf 1540272) (lf 1892455) (lf 3277119)) (node (lf 56628540137479) (lf 1794253) (lf 139104396091597) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 13422362659) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 14698602707) (lf 2056315)) (node (node (lf 1243022085866012676) (lf 13423370312) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 16711622839) (lf 2072797) (lf 3490073)) (node (node (lf 14966546583) (lf 17047576702) (lf 14966546583) (lf 14966546583)) (lf 11953832472922519257092) (lf 132506789404901) (lf 3162443)) (node (lf 26940786663461) (lf 14027432133) (lf 110620845065368920025317422) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 16040730831) (lf 1657386792662171728)) (node (node (lf 7379454317793767399558) (lf 17046986878) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8855234388183685070992) (lf 1761481) (lf 1711436585126035516)) (node (node (lf 10268893331) (lf 125357748158536) (lf 10268893331) (lf 10268893331)) (lf 16845856923) (lf 17114587351) (lf 3457321)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 8855486620552901755048) (lf 3293533))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 62128917192777) (lf 811091)) (node (node (lf 13892968591) (lf 100067638165556) (lf 13892968591) (lf 13892968591)) (lf 1387141674136125476) (lf 1794139) (lf 140204511707358)) (node (node (lf 1261021641035644936) (lf 139652339056726) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 2072765) (lf 1603340847750594628) (lf 3522869)) (node (lf 6641602578041397330052) (lf 1477224663142137864) (lf 62129722662957) (lf 3424613))) (node (node (node (lf 10134610055) (lf 16644243480) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 8855446076609906966728) (lf 16712130791)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 139103322218715) (lf 3383707)) (node (node (lf 12684845205) (lf 15772467302) (lf 12684845205) (lf 12684845205)) (lf 565315) (lf 1612345298024710182) (lf 3227973)) (node (lf 96218610196615) (lf 1925327) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 11215841098488869093392) (lf 1810629) (lf 8523833435)) (node (node (lf 12147925139) (lf 15033983072) (lf 12147925139) (lf 12147925139)) (lf 16711622837) (lf 69825498701915) (lf 3293467)) (node (node (lf 14899429518) (lf 16913465468) (lf 14899429518) (lf 14899429518)) (lf 13490495621) (lf 136905372803303) (lf 3293515)) (node (lf 1333091880732508196) (lf 14832738501) (lf 132507192058063) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 13893165199) (lf 1657386792527724592)) (node (node (lf 11611021453) (lf 13087604776) (lf 11611021453) (lf 11611021453)) (lf 3557187603) (lf 16711868617) (lf 139104999932092)) (node (node (lf 100615582834823) (lf 131954818023496) (lf 100615582834823) (lf 100615582834823)) (lf 68723570810925) (lf 53332690051153) (lf 3195179)) (node (lf 55528088969221) (lf 127007083520135) (lf 1925227) (lf 3375457))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 132505178595529) (lf 2056439)) (node (node (lf 82209907429028706310520840) (lf 117659824472116) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 103916265447589) (lf 6241869851) (lf 3187075)) (node (node (lf 828746454143238280) (lf 15772418144) (lf 828746454143238280) (lf 828746454143238280)) (lf 69823216705591) (lf 130307497681061) (lf 3473719)) (node (lf 8412526040113556504708) (lf 647245) (lf 68726792429645) (lf 3359079))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 8855446076609772716176) (lf 17114783959)) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (lf 1107986675685277846) (lf 16980353243) (lf 3490065)) (node (node (lf 12684796045) (lf 139653412798566) (lf 12684796045) (lf 12684796045)) (lf 1614019) (lf 127008828350631) (lf 3227975)) (node (lf 127004935774343) (lf 1679437) (lf 1957999) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 11879702673) (lf 120960373522580) (lf 16980599003)) (node (node (lf 1220741) (lf 15436636262) (lf 1220741) (lf 1220741)) (lf 16711622809) (lf 69825364451415) (lf 3277089)) (node (lf 19327549456) (lf 15369543813) (lf 136904835915945) (lf 3457359)) (node (lf 101716168335525) (lf 15906480269) (lf 132507191861423) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 13758734477) (lf 125355600674856) (lf 13758734477) (lf 13758734477)) (lf 12550840499) (lf 1843353) (lf 69826438225983)) (node (node (lf 12282159239) (lf 123159664394326) (lf 12282159239) (lf 12282159239)) (lf 1548475) (lf 1585320401457348688) (lf 3326251)) (node (lf 99517413531813) (lf 127008023044231) (lf 1007723) (lf 3490145))) (node (node (node (lf 1543577607) (lf 109961363914776) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 132505178595473) (lf 2056419)) (node (node (lf 936828446616682632) (lf 12080472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 846776247694688404) (lf 16846135515) (lf 3293443)) (node (node (lf 155037179789339) (lf 139653010145376) (lf 155037179789339) (lf 155037179789339)) (lf 12685090993) (lf 1062977070778040484) (lf 3440955)) (node (lf 30239321546759) (lf 876635) (lf 110016824868412175078228012) (lf 3506535))) (node (node (node (lf 40133315338247) (lf 12215148598) (lf 40133315338247) (lf 40133315338247)) (lf 16040452239) (lf 6107586579) (lf 16577650871)) (node (node (lf 1220629) (lf 16644489270) (lf 1220629) (lf 1220629)) (lf 12416639157) (lf 15101305037) (lf 3211543)) (node (node (lf 120958896783508) (lf 2031851) (lf 120958896783508) (lf 120958896783508)) (lf 1613893) (lf 8781695141208057757862) (lf 3424585)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 69826572574799) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 1925283) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 52232641372183) (lf 16846119099)) (node (node (lf 30238247673875) (lf 2031683) (lf 30238247673875) (lf 30238247673875)) (lf 4094124083) (lf 15101321435) (lf 3309861)) (node (lf 319523) (lf 56630151028807) (lf 132506789388457) (lf 3473751)) (node (lf 128105521160357) (lf 7449747535) (lf 140203773255855) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 100949364644900102929432590) (lf 1974385)) (node (node (lf 110512261111941) (lf 16912449571) (lf 110512261111941) (lf 110512261111941)) (lf 16174686377) (lf 14430036119) (lf 1711436586065690684)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 14967070935) (lf 3375401)) (node (lf 1466531) (lf 56630687948871) (lf 136905372803241) (lf 3178845))) (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 62127843418185) (lf 1007715)) (node (node (lf 13892722831) (lf 16644374568) (lf 13892722831) (lf 13892722831)) (lf 6863008549520194945170) (lf 16711950489) (lf 1148555360443678942)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 16980091061) (lf 106993846205060452603936802) (lf 3424565)) (node (lf 125906229502117) (lf 12101424440460528091144) (lf 1941613) (lf 3309923))) (node (node (node (lf 10134560903) (lf 10201423896) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 132505178579089) (lf 1728691)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 1396149973036711974) (lf 68725987057741) (lf 3482023)) (node (node (lf 12550627475) (lf 138553766936676) (lf 12550627475) (lf 12550627475)) (lf 1507504) (lf 61029808136231) (lf 3309887)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 139104396091565) (lf 3342701))) (node (node (node (lf 40133852209157) (lf 13423108168) (lf 40133852209157) (lf 40133852209157)) (lf 26941055115281) (lf 14430134419) (lf 8523849851)) (node (node (lf 10268876947) (lf 14362001475) (lf 10268876947) (lf 10268876947)) (lf 136901614297257) (lf 16980353229) (lf 3522841)) (node (node (lf 10335993998) (lf 16644964464) (lf 10335993998) (lf 10335993998)) (lf 11953940561512599404548) (lf 136904835916005) (lf 3195211)) (node (lf 22542605918217) (lf 14832771277) (lf 110621361578709332567638062) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 14027448463) (lf 1657386792662171696)) (node (node (lf 7379454317793767399556) (lf 98967321215016) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1466419) (lf 2040023) (lf 139105067180221)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 1126003273486450842) (lf 17114587343) (lf 3506473)) (node (lf 55528357437477) (lf 127007486189767) (lf 9150634525732254580904) (lf 3342685))) (node (node (node (lf 10000375941) (lf 10200834072) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 53331750363153) (lf 811059)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125460) (lf 6376104027) (lf 140204243271902)) (node (node (lf 10268893321) (lf 125359358771296) (lf 10268893321) (lf 10268893321)) (lf 12685058221) (lf 1603340847750594596) (lf 3359031)) (node (lf 8412526040113757855906) (lf 13490512069) (lf 68727060930637) (lf 3457381))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 8265082710607389065360) (lf 16712130775)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 101717107859607) (lf 15101305051) (lf 3178761)) (node (node (lf 12684845197) (lf 131956831289446) (lf 12684845197) (lf 12684845197)) (lf 581699) (lf 1612349146650951718) (lf 3293509)) (node (lf 127005338443943) (lf 1794243) (lf 8855504637150434525356) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (lf 11216124826914795126800) (lf 1810581) (lf 8523833403)) (node (node (lf 10268876933) (lf 15301640259) (lf 10268876933) (lf 10268876933)) (lf 136901614280873) (lf 53332690001999) (lf 3326235)) (node (node (lf 14899396750) (lf 17047683198) (lf 14899396750) (lf 14899396750)) (lf 125907571875973) (lf 132506789404873) (lf 3342667)) (node (lf 1333088032240467976) (lf 15906480325) (lf 132507192058031) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 16040845519) (lf 132507192107185)) (node (node (lf 13758505101) (lf 109962437656616) (lf 13758505101) (lf 13758505101)) (lf 3959873587) (lf 16711868569) (lf 1139548160517701820)) (node (node (lf 12282159251) (lf 16644636744) (lf 12282159251) (lf 12282159251)) (lf 1423171021246464044) (lf 6510338141) (lf 3244331)) (node (lf 55528894341157) (lf 127008023109831) (lf 893035) (lf 3408225))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 114912858284177) (lf 2023651)) (node (node (lf 97316511015053) (lf 123157382692916) (lf 97316511015053) (lf 97316511015053)) (lf 846777897163571364) (lf 6376087579) (lf 3195139)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 130307766132901) (lf 3506487)) (node (lf 1368103) (lf 745549) (lf 68726792429613) (lf 3408231))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 1728595) (lf 17114783927)) (node (node (lf 12013756563) (lf 12214689846) (lf 12013756563) (lf 12013756563)) (lf 9076626847213796245654) (lf 15101305037) (lf 3358995)) (node (node (lf 14832607373) (lf 16107044971) (lf 14832607373) (lf 14832607373)) (lf 1630403) (lf 131407143297191) (lf 3293511)) (node (lf 127005875364007) (lf 5436448837) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 16174686383) (lf 1761367) (lf 16980598971)) (node (node (lf 1482901) (lf 1597547) (lf 1482901) (lf 1482901)) (lf 9150418326558640242840) (lf 69825364418639) (lf 3293473)) (node (lf 19328139280) (lf 8412634141899923931268) (lf 128108608430249) (lf 3359063)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 140203773452495) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 53331750412361) (lf 8892402629997261095088)) (node (node (lf 918828891648401540) (lf 126455112319016) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 2040009) (lf 1720444884832075870)) (node (node (lf 14429642887) (lf 125358687682646) (lf 14429642887) (lf 14429642887)) (lf 16980091067) (lf 15101321425) (lf 3178801)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 1941739) (lf 3514795))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 132505178579145) (lf 2056403)) (node (node (lf 936845489248256140) (lf 15772057652) (lf 936845489248256140) (lf 936845489248256140)) (lf 846777897163456660) (lf 14967070875) (lf 3326211)) (node (node (lf 1269907) (lf 15301697636) (lf 1269907) (lf 1269907)) (lf 12617973936) (lf 1044961022799544484) (lf 3178813)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 139104396091621) (lf 3539303))) (node (node (node (lf 22541666164743) (lf 1597475) (lf 22541666164743) (lf 22541666164743)) (lf 1071953480082833550) (lf 1761491) (lf 16712130745)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 136901614297269) (lf 16980386013) (lf 3375385)) (node (node (lf 120958896783500) (lf 16912449643) (lf 120958896783500) (lf 120958896783500)) (lf 55530505183301) (lf 9076843046387410583718) (lf 3457353)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 69826572574767) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 16107044899) (lf 84122371432581) (lf 84122371432581)) (lf 11879686289) (lf 1540282755446358086) (lf 9372081034554964132026)) (node (node (lf 47830433718291) (lf 2031811) (lf 47830433718291) (lf 47830433718291)) (lf 8254890043) (lf 140202833862863) (lf 3211559)) (node (lf 417827) (lf 43435608825863) (lf 136904835899593) (lf 3490135)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 9372026984762366017742) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 385069) (lf 14027448519) (lf 62129856946225)) (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 9076798001593970114710) (lf 1711436586065559612)) (node (node (lf 47832446984199) (lf 117661166649416) (lf 47832446984199) (lf 47832446984199)) (lf 16845873339) (lf 17114587355) (lf 3408169)) (node (lf 1859747) (lf 56630687883271) (lf 132506789159081) (lf 3244381))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 3288702989) (lf 44535388905489) (lf 1007699)) (node (node (lf 11745222791) (lf 138549740404776) (lf 11745222791) (lf 11745222791)) (lf 1482805) (lf 16711753881) (lf 140204511772910)) (node (node (lf 1677910037) (lf 16644751446) (lf 1677910037) (lf 1677910037)) (lf 1548461) (lf 15504023779) (lf 3473717)) (node (lf 125905692565637) (lf 1477220814650114056) (lf 68727060930661) (lf 3375461))) (node (node (node (lf 11208302727) (lf 15771828248) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 132505178546321) (lf 1126035161941164210)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 1396149973036711958) (lf 1567305453124927564) (lf 3514795)) (node (node (lf 14698111123) (lf 139653278580836) (lf 14698111123) (lf 14698111123)) (lf 12617973936) (lf 1612349146651181126) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 1695939) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 14362001443) (lf 40134925950981) (lf 40134925950981)) (lf 62125695672361) (lf 1810643) (lf 8389615707)) (node (node (lf 12147925139) (lf 14362894422) (lf 12147925139) (lf 12147925139)) (lf 12416622761) (lf 1826911) (lf 3195163)) (node (node (lf 122056126677134) (lf 138554572243056) (lf 122056126677134) (lf 122056126677134)) (lf 125907840344261) (lf 128108608659657) (lf 3244363)) (node (lf 26940786647049) (lf 15906513101) (lf 110621361574202983892762670) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 1761433) (lf 139105000063196)) (node (node (lf 10268893319) (lf 13422649416) (lf 10268893319) (lf 10268893319)) (lf 1548349) (lf 9371954918371161194702) (lf 3522857)) (node (lf 29139809902597) (lf 113812943986823) (lf 9150666052579047833768) (lf 3211615))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 62127843385361) (lf 679987)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 6241869907) (lf 1148555360443678942)) (node (node (lf 12416393367) (lf 126458870415456) (lf 12416393367) (lf 12416393367)) (lf 16980091061) (lf 1603336999258325028) (lf 3408183)) (node (lf 8412490009117514285188) (lf 14027399365) (lf 68727060930605) (lf 3506533))) (node (node (node (lf 13355835527) (lf 139648178307096) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 8855378520966094717072) (lf 16712130743)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 16980353243) (lf 3227913)) (node (node (lf 14832328845) (lf 16644882534) (lf 14832328845) (lf 14832328845)) (lf 680003) (lf 131407277777063) (lf 3342661)) (node (lf 100616656707719) (lf 1925339) (lf 9298240007368015970476) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 15301640227) (lf 40134926082057) (lf 40134926082057)) (lf 11879702697) (lf 1613973) (lf 8255135803)) (node (node (lf 1253525) (lf 15302418532) (lf 1253525) (lf 1253525)) (lf 12416524441) (lf 69825498701911) (lf 3211553)) (node (node (lf 122056126677134) (lf 139654889193596) (lf 122056126677134) (lf 122056126677134)) (lf 15369609413) (lf 132506789404841) (lf 3490125)) (node (lf 1333091880732508168) (lf 13758931085) (lf 140203907735759) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 13087408144) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 16040714383) (lf 132507192074417)) (node (node (lf 11610988677) (lf 117659019165736) (lf 11610988677) (lf 11610988677)) (lf 3691405331) (lf 1843401) (lf 139104060407996)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (lf 1423205656064114732) (lf 6510338129) (lf 3260715)) (node (lf 55528894275589) (lf 118211393151111) (lf 909419) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 132506252353743) (lf 2023635)) (node (node (lf 97316510998665) (lf 125356405981236) (lf 97316510998665) (lf 97316510998665)) (lf 846777897163571348) (lf 104576584825608357357961242) (lf 3227907)) (node (node (lf 155035032051730) (lf 16644833376) (lf 155035032051730) (lf 155035032051730)) (lf 1432179320012849198) (lf 130307497435301) (lf 3522871)) (node (lf 30239724216359) (lf 876621) (lf 110016382146554406048989228) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419407) (lf 6107619411) (lf 16577781975)) (node (node (lf 14161240211) (lf 15772074038) (lf 14161240211) (lf 14161240211)) (lf 1107986675685179542) (lf 16980386013) (lf 3391763)) (node (node (lf 103364428988556) (lf 16108052592) (lf 103364428988556) (lf 103364428988556)) (lf 1728707) (lf 9076870068535266394310) (lf 3375433)) (node (lf 127005338427527) (lf 6241787981) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 1925155) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 52232641470535) (lf 17114816731)) (node (node (lf 12147925125) (lf 16107044931) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 12913288357382577635406) (lf 3178789)) (node (lf 1335331) (lf 1630279) (lf 136905372803301) (lf 3408215)) (node (lf 101716705222821) (lf 1695823) (lf 140203773452463) (lf 3441021)))) (node (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 62127843434569) (lf 1085498367919390896)) (node (node (lf 1216014783430647814) (lf 11275165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550856883) (lf 1646745) (lf 1720444884832075838)) (node (node (lf 14429905047) (lf 126458199326806) (lf 14429905047) (lf 14429905047)) (lf 16980091067) (lf 123709958095056) (lf 3211569)) (node (lf 99517145063557) (lf 1646665) (lf 1958123) (lf 3539297))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 114912724066449) (lf 2056371)) (node (node (lf 936845489248256136) (lf 131953475846196) (lf 936845489248256136) (lf 936845489248256136)) (lf 1499191) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 1532059) (lf 15772450916) (lf 1532059) (lf 1532059)) (lf 12617973936) (lf 1062975421309026468) (lf 3277117)) (node (lf 56627600613383) (lf 1695949) (lf 132507057823949) (lf 3178861))) (node (node (node (lf 40133852209159) (lf 1335363) (lf 40133852209159) (lf 40133852209159)) (lf 1450033) (lf 1794259) (lf 16712016057)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 12416639145) (lf 16980353229) (lf 3408153)) (node (node (lf 120958896734348) (lf 16913358972) (lf 120958896734348) (lf 120958896734348)) (lf 42336097181701) (lf 9076870068535266164902) (lf 3490121)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 69826438291535) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 16107462768) (lf 92918464454789) (lf 92918464454789)) (lf 16174686381) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 30238247673863) (lf 16912449603) (lf 30238247673863) (lf 30238247673863)) (lf 4228341787) (lf 15101321423) (lf 3227943)) (node (lf 811043) (lf 56630687899719) (lf 136904835899561) (lf 3539287)) (node (lf 8560118009301034123428) (lf 5302181903) (lf 8855513644349823500462) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f24b8c37f08f9 0x1a524b9c38509da 0x18e416b497589c6 0xa6416942cf859e) (w 0x3c40cf82bc85af 0x25e633286a092ef 0x1ea24bdc6270d41 0x25f63e987a98fea)) (q (w 0x1dd24bfc3ef0139 0x260e3ab89819002 0x18b416449858906 0x1b1c3dc87350a96) (w 0x120c3bd877d0d8a 0x1cb2362c37f037a 0x1fd43f949879002 0x1a0c4c5c7951313))) (q (q (w 0xcd40db82c4931b 0x1bdc38a81990416 0x1ac435b86b30d72 0x96c05646f7800a) (w 0x26462ea869e931f 0x264e3508629058d 0x1b0c36388050e6a 0x11fa361c7790efa)) (q (w 0xa3c16349958c5e 0x2666338868e932f 0x1fc44cdc8010ffd 0x267e4c487d2933b) (w 0x23124d0c60b0d06 0x1a3a4d1c8c31332 0x148c2a349a58c66 0x26a624e88b0934f)))) (q (q (q (w 0x127c48a49ab9182 0x127441d49ad8942 0x26b64d6884b135f 0x9724d8c6710d25) (w 0x1fbc3b249b38be2 0x27c1de86d1136b 0x2292000c0030002 0x1e4a001c2f305de)) (q (w 0xbbe3ff809f9002 0x1b4636587df0c61 0x1dea392c7eb0e49 0x1c823efc7b90fb2) (w 0x195416949b7930e 0x27e04f87749373 0x212a3cdc79d0f35 0x26ee001883105e2))) (q (q (w 0x11f44dec6270d39 0x27063388690937f 0x422373c7ef0dcd 0x12cc09c41098db6) (w 0x1b6e13c821e8967 0x24aa4e1c72d0589 0x1f424e2c6490c9a 0x16f434b49c79002)) (q (w 0x272e31f86909393 0x1daa4e6c7f50fa5 0x82c1de87190f22 0x3ac14e82b6939f) (w 0x274e075801693a3 0xffe1ff8403137d 0x1c6a201c3250d25 0x14ba38dc20b0d7e))))) (q (q (q (q (w 0x19d410f49bf8c5a 0x275e3fa872293ab 0x23f644188fd002d 0x276627285c30d2d) (w 0x1a5a4edc64508e5 0x20043d949dd8b4a 0x1a824f0c7a713bf 0x27842a549e38cd6)) (q (w 0x279e33984be93cb 0x82a4f4c1b500ad 0x271c3ff47198e32 0x5b24e3c6110fff) (w 0xa1410149eb8a02 0x1cb416449ed8b0e 0x1fda4f7c7210d96 0x1fac3fb49f18e4a))) (q (q (w 0x27d64f8868693e7 0xcf24fbc0f713a5 0x1fd438349f984a2 0x12f428749fb8e46) (w 0x5b40b2840f13fb 0x28061b4853c93ff 0x280e1de89b50f8d 0x2fc4064a058bc6)) (q (w 0x1de63f58778940f 0x1d6a504c47d100a 0x28363cb8a0b8fd6 0x1cc2352c6710d49) (w 0xb14398c8050fd6 0x1b45034a0f8d42 0x281e3ab83a900b2 0xb24508c0f902d9)))) (q (q (q (w 0x10ac50386cb0e5a 0x94414786211092 0xb8c0ed8833106a 0x60c4dd81e105d6) (w 0x1b44064a07836a 0x1c543f486b69427 0x8f42e74a15800a 0x1c2250bc5390a7a)) (q (w 0x27fa384c7d50fd6 0x263428d4a1981f2 0x286e2d684c5131b 0x287636087f30d0d) (w 0xaaa4c5c98b0d0d 0x18942964a1f851e 0x288e18786849443 0x101c2078a070cc1))) (q (q (w 0x20ec246839d0826 0x192c1bb8355093a 0x281e2aa855100aa 0x12fa512c4ef08f9) (w 0x14e2513c14109a6 0xa3c1624a298b8e 0xc7c198821e9457 0xcc60c8852e863f)) (q (w 0x1af2516c9870ead 0xa7406c46bd8d7e 0x28be3cd851a8d7f 0x1e743be4a319012) (w 0x7aa519c7350efb 0xa7c10f4a358322 0x28e61878342946f 0x28ee31082370c31)))))) (q (q (q (q (q (w 0x12741ce840f0d59 0x155402a8355091a 0x28ec2e84a3d8c96 0x12741ce4a3b8c32) (w 0x9440fa81da947f 0x290633c821e83eb 0xb8c0c182f103b5 0x24740c888b29487)) (q (w 0x7b40c4853b05d6 0xea43af86c70e1a 0x24942e7806f0856 0x9440e68621112e) (w 0xefc2038a43041a 0x248c24e839d120e 0x1540da837706aa 0x154433f85530aaa))) (q (q (w 0x1dd450c84828aa7 0x1bc1d487570d96 0x1dd628883770856 0x120c50cca330591) (w 0x232a521c103051e 0x223c3ba8a45893a 0x291e1bb84ef1486 0x1cdc1d486c90ec1)) (q (w 0x2464164842b00de 0x237c24e8103051e 0x291e1bb8a471152 0x223446284ef0ee9) (w 0x290a3baca471356 0x236445f8a4789de 0xe74203862112d2 0x95c1288775093a)))) (q (q (q (w 0xd5417182eb03b6 0x1540da818306ee 0x292e24e88949493 0x1c34526c79d0ebd) (w 0x15442aa8a48949f 0x1b922a9c2f10aa6 0x12342a946e58d92 0x192c3308a3d140e)) (q (w 0x1adc00245538aa2 0x1b2c4e146b78d72 0x113622686188d73 0x17424e1c2510685) (w 0x292630d862107ce 0x5a2528c41b0c41 0x1bc1d34a53827e 0x295e1ee868294ab))) (q (q (w 0x60c0ea8a3705a5 0x296e14c82b494b3 0x1c3a52ec2991179 0x1b2439b470f8d92) (w 0x25dc14e80168e6f 0x73410f4977856e 0x298621583a894bf 0x4fc0ae4a6380de)) (q (w 0x1b26364872a94cb 0x82a395c2830679 0x16943414a15942a 0x1c5638a820a94cf) (w 0x14aa534c62d0589 0x1d9c1de4a6b8c4a 0xcb418c821e8ecf 0x25de176897714db))))) (q (q (q (q (w 0x12fa3ebc7d90fad 0x19dc2838a6f8282 0x1c8c3fa86de94e3 0x29d63d4875894e7) (w 0xada53bc033056d 0xbc43304a798472 0x1d763ec875c94f7 0x3541524a7d8dc2)) (q (w 0x10ac218881881ab 0x2a06048815e94ff 0x204252dc2dd14b5 0xb5a541c06f00d6) (w 0x172429d42d785ba 0x2a1e0c786f6950b 0x1ac635986b10009 0x2a1a359c13d02d1))) (q (q (w 0xcc4e94a878322 0xb745368a5b056e 0x1f6438549d38532 0x2a2650c84808e17) (w 0x274a520c5a31481 0x76a4e9c18303aa 0xc324bbc18312ee 0x19c43534a8b853e)) (q (w 0x7d60c181f4951b 0x28fa547c2e31199 0xaba51fc48d06aa 0x101c1ce4a9194e6) (w 0x2a4e1aa8621093a 0x290c35284ef12d1 0x236445f839d081e 0x2a4c1bb8355093a)))) (q (q (q (w 0x2a4c4924a9588ea 0x99c5434a93952a 0x7b407d80ff0666 0x1c3416482c503de) (w 0x1d7c36586c70e5a 0xa3c0378a610eae 0x233445989071256 0x23944338921112e)) (q (w 0x1b2e14782c88d8f 0x127454987750d8d 0x95c5468377091a 0xbac17181f503b6) (w 0x60c325866114f6 0x15542a88055036a 0x123446646c7940e 0x29ee246892a8eeb))) (q (q (w 0x2442543c49d1231 0xf2c4bb4a93893a 0x734246849d073a 0x60c02a89f703a2) (w 0x5c4408497786aa 0x2a5e1b9853c952b 0x94419182eb0679 0xe741e589d29533)) (q (w 0x2a640ed848d093a 0x1540c1835512ee 0x274e0c881ec92ef 0x291e4948a4711b9) (w 0x2fa54cc13d02b5 0x24c05e4a9b80b2 0xab43148686953b 0x1b0636087230fe6))))))) (q (q (q (q (q (q (w 0x274a140c2810179 0x13bc454472380de 0x4f406c4a9f912e 0x1ab44b74aa181d2) (w 0x230c17181b5148e 0x103c1ca85530cc2 0x15542a883770c96 0x28fc4bb86c7140e)) (q (w 0x112a2a8c4a100aa 0x154e05c80bf012a 0x4ca363c98314c1 0x2004382497781f2) (w 0x56a396c72d140f 0x1641d44a478282 0x2a962d386829547 0xc2e18583090c8d))) (q (q (w 0x2a9e2d783130d09 0x1e3a04fc09f0a35 0x13de27b83bd136a 0x1832056c2570159) (w 0x98c3c7c69d0ffe 0x126449a49b58bba 0x2aae24c89389553 0x24ea4dbc9b70559)) (q (w 0x154451e8aad8932 0x2abe16e8660947b 0x14f4558c3ed0a75 0x2ad638481ee9567) (w 0xabc55bc62d0a59 0x18841f3861a9573 0x2af603781ee9577 0x120455fc62b0a8d)))) (q (q (q (w 0xd041398a6c9583 0x10bc1d44ac3868a 0x2b1e055816a958b 0x1a72564c5d50d39) (w 0x1fac40249c7938e 0x1594293855c9597 0x8cc1454acd8c96 0x2b3e1a2834104aa)) (q (w 0x1a144f9c9f30f55 0xa6453b8a5a95a3 0x1bc034881894ef 0xc944af8a6c95a7) (w 0xc6c193821e95ab 0x2b6628086a895af 0x84414d81af0569 0x2b76208860095b7))) (q (q (w 0x273a56fc23b02bd 0x152a570c5df0bc2 0xd544fb4ae38c56 0x2b96293855893ef) (w 0x1834573c7eb0fa9 0x1f443084ae98f6e 0x169c574854895d7 0xd02574c5230baa)) (q (w 0x2bb61a2827515ae 0x1eaa577c6250a8d 0x2b2c3db47ab8fd6 0x271e33289c69597) (w 0x1eca3dcc7d90f71 0x169c34247b3940e 0x2bc61bb8560940f 0x153e353854f05a1))))) (q (q (q (q (w 0x1d6a3d6c7d90f59 0xeac309875b95ce 0x2bce036842f15cf 0x97257ac2510689) (w 0xddc2ae4af78146 0x7541684af9836a 0x2bf609f830c95f7 0xb4257fc4d70d2d)) (q (w 0xd6c2974b018caa 0x2c1609f815a9607 0x244a583c5bd0d21 0x1572584c92506fe) (w 0x1d7c1d440498092 0x267c309475f8f3a 0x1a9a586c6831617 0x190c15a4b0f8c76))) (q (q (w 0x2c4e1ad83aa9623 0xae258ac42f0755 0x9543534b178c86 0x1af635e80049633) (w 0x2c3258dc6510ab1 0x8dc29f4b1d8cca 0x2c8603683aa963f 0xb42591c27514d9)) (q (w 0x76416a4af595ea 0x2c9e1bf854c964b 0x2fa594c0a302d9 0x6a415c4b2b8142) (w 0x2cbe12c82d0965b 0x1844598c75b0751 0x1522599c42f0baa 0x196457d4b358a46)))) (q (q (q (w 0x29e653c82b895f7 0x183259bc1b5059d 0x27343064b398baa 0x94416747f38fe6) (w 0x2cee017815e939b 0x2cf61bf85230a95 0x2cfe40682691091 0x1a9a5a0c0a50831)) (q (w 0x13405c4b439482 0x9a440c4b45808e 0x1441684b479226 0x1ede3f587b69693) (w 0x1fae2df83670a71 0x2a325a5c2551481 0x1a9a5a6c31f04aa 0x149c2ab4b4f8c7e))) (q (q (w 0x27364e6834496a3 0x1a7a5a9c9830751 0x17c45204b558cca 0xd025abc6ad0d52) (w 0x14fa591c3451646 0x2d6e3478b598c76 0xd025aeca410d51 0x18cc3564b5f864a)) (q (w 0x8ec0d746ab8d56 0x105c4c746ad805e 0x25fe018897e931f 0x1ab2056c04d0159) (w 0x61415246ad8302 0x19f62d1867c854b 0x17f2301c59f0c05 0x167c2ff45fd8b3e)))))) (q (q (q (q (q (w 0xe761aa839c8bff 0x76a1bac35306e9 0x60c0ef41db8306 0x7760c181dc83bf) (w 0x1732300c59f0c01 0x16742e745cd8b3a 0x17462ce85d08b9f 0x6aa0d7c181035d)) (q (w 0x6040d841ab8302 0x6ce0c081b28363 0xb5a0d6c1810359 0xc2406a42d78c9e) (w 0xc263278aae81ab 0x16ea557c59f15b9 0x16542dc45bb8b2a 0x16de2ca85b68b73))) (q (q (w 0x7120e3c17b038d 0xd2c1b241c582f6 0xe2e1a6838a86cb 0x17921c4c34d0711) (w 0xd2c1b145e58b2e 0x179e2cb85e686c7 0x14922f1c5970bc5 0x5e40cc45258b32)) (q (w 0x29de16e8a768333 0x2b6a52cc65914b1 0x13d41ff421b8436 0x2b6e1348af287ff) (w 0x2b822a7c6550a9d 0x5e437b4add8b2e 0x1aee35d80048def 0x322002c6b50009)))) (q (q (q (w 0x1b5c06446b58daa 0x1b56388820a8193 0x82a36bc7130415 0x1ce4180420b8e2e) (w 0xc0639d83008e23 0xef2389c7630779 0x1da41de47178eca 0x1cee3b583bc8e73)) (q (w 0xf821dec76d0779 0x1dc420243e18ede 0x10163b984048ec7 0x12da3b2c781096d) (w 0x1e8c29244b78f06 0x1dae3d285248ed3 0x18c2292c7a10a49 0x1f9c318476d8fc2))) (q (q (w 0x1dc63f286308edf 0x1ad2318c7e30c61 0x20043b146b59002 0x1d9640087648ec7) (w 0x1c42064c7f50191 0x1fd43b647118fea 0x10163ec84048edb 0x1b8a369c79d0da5)) (q (w 0x1e741f046e38f3a 0x12de3ce84b687c3 0x1c4a36ac7ed0da9 0x1fb429247138fda) (w 0x163f780048a4b 0x1c5a36bc7ef0dad 0x1fa436747178fde 0x1be63f486f88d9f))))) (q (q (q (q (w 0x1d2a37fc7e90dfd 0x1fa43a9474b8fd2 0x1da63f487688ea7 0x1ce2105c7cb0415) (w 0x1e4437547398f96 0x1bd63c886f48dd7 0x1d523a6c7910e99 0x1e443c547558f22)) (q (w 0x1aee3c886ba8ee7 0x1bb239dc7910e75 0x1d1c38146ed8e8e 0xf1e1e380168e07) (w 0x5a1abc357002d 0x217400b435386a6 0x1e0647a80168e8f 0x5a1a4c349002d))) (q (q (w 0xd6400b435586aa 0xf061e0801686b3 0x5a1e6c3cd002d 0x23bc00b47839126) (w 0x1e4647180168f17 0x5a3cec901002d 0x23e400b47a1920a 0x1e9647380168f47)) (q (w 0x5a3e5c8c9002d 0x20e400b47d991e6 0x1f8e47580168fc3 0x5a3f2c8af002d) (w 0x541e84017902e 0x1f9e43083d0802b 0xf42005c00b07a1 0x21ec3f340118022)))) (q (q (q (w 0x3560c280d487a3 0x1e023a3c1770e8d 0x217c1a4478190f2 0xd660c383588693) (w 0x14923b5c17f0ed5 0x5fc3b4452582fe 0x1e0e42987828ed3 0x1e423c5c8710f15)) (q (w 0x221c3ce479190ca 0x1e8644587a08f3b 0x1e923d1c87f0f45 0x216c3e547a590d2) (w 0x1f6643a87d88f97 0x1f8a3f0c82f0fc1 0x215c3f247e390da 0x5e40780168fcb))) (q (q (w 0x2ae23f3ca59059d 0x64429847e98322 0x6444df82aa8fdb 0xa4c1488a148fdf) (w 0xac4156818f0feb 0x275c3d487ee9003 0x4400a88fc8fdf 0xd4a407c95b0016)) (q (w 0x23f240bc113021a 0xaaa086c113021a 0x1fdc36487ab156e 0x6442d386850ffa) (w 0x20e632c855c8227 0x21764058737058d 0x22e2430c23f0d25 0x1ada449c8b106fe)))))))) (q (q (q (q (q (q (q (w 0x11fc24184590702 0x23263848612915f 0x238e034843103e2 0x238a473c2331695) (w 0x1eb429648e384d2 0x44c15586250e4e 0x1a5a475c5a70322 0x2d341a248ef89c6)) (q (w 0xc7c139834491e7 0xd6c23948f58682 0x23ce479834091f3 0x44e089862911d5) (w 0x198c2b085d30d3d 0xcc15a48eb8c76 0x1a0a10dc21b0536 0x1ea44c4852d0c4a))) (q (q (w 0x240621583aa856b 0x1a5c349823713a9 0x6e40df8a14920b 0x296633886a893ab) (w 0x86e14d821b056d 0x2ae613e8273043d 0x1522570c0fb0d6d 0x2bce29185d5037a)) (q (w 0xe462b083910b21 0xef24f1c4eb13c5 0x4e2210c4210852 0x18fc34a40c7818e) (w 0x25415d85cd1697 0x2d360af86ad0126 0x2cd25b0c5a90c15 0xa6c57e4b63837a)))) (q (q (q (w 0x14841c8855896cb 0x7840da81e30a5a 0x195c30285d30c0e 0x14142318a268723) (w 0x45c06c44638ce6 0x4f414e846588ca 0x2ae4413460781ce 0x16ea513c88312b6)) (q (w 0xb1a5b3c73b0f86 0x2da607d8297852e 0xa6416d811f05a5 0x2f25b5c8db0cb6) (w 0x2840b64b6d814a 0x2d34120897e96df 0x3d434a815f08e6 0x1ab415d4b4d89c6))) (q (q (w 0x2dc627180f502be 0x2d365b8863f1699 0x1aaa5b8c1bd0a95 0x122c48a4b7389ce) (w 0x1a4a5bbc42b16eb 0x133c4074b7987e2 0x270434983f116f7 0x14144074b7d8ce2)) (q (w 0x11745a64b7f8a12 0x2d360f08605124e 0x2e0629185d50a8d 0xb225a6c32f1699) (w 0x443d04b838376 0x3025c2c9630016 0x2caa5c3c0910102 0x10d40604b8980ee))))) (q (q (q (q (w 0x2e2e04880810016 0xb4a5c6c0930171 0x14b44374b8f85b6 0x2b825c8c17902fe) (w 0xe444a74ae181fe 0x1cdc4cd89928723 0x14aa4c9c79f0f26 0x23b447f8b938b4e)) (q (w 0x281a476c34b06a2 0x1cf418a48ff8cca 0xbf617e86d5062b 0xbe419c820b0e85) (w 0x1a0c2cd82fc8e7b 0xc41ba42fd8d16 0x57c2398b9587de 0x166c3414b9781ea))) (q (q (w 0x11742458b969733 0x2e7633486869737 0x14b40f685230721 0x36c09482bb0312) (w 0x2e2447e43919286 0x13444074b9f970e 0x38c07f812a9743 0x1b643a8838b16d2)) (q (w 0x1c4c38b8af30d36 0x1ff4372873709ee 0x38e20087f113be 0x3e431f83910255) (w 0x25b432984870d5e 0xd841ae80e309d6 0x1bc53183ab06ee 0x139c2e9848b122a)))) (q (q (q (w 0x23ec4ac851b0c16 0xc8c4938b6b08ba 0x282c3fe870f0dca 0x1fe43eb87f70f56) (w 0x220417e87fb0f36 0x250c2d3826704c6 0x38e1538b4d12d6 0x106c2158b9f1229)) (q (w 0xe461918b9a8717 0xe2c1c884c101c5 0x209c12f89270c0e 0x122c49340e384d2) (w 0xbf21c5c42b122a 0xad40f7818d036e 0x1f743e9806f0e1e 0x174c245860d122a))) (q (q (w 0x25b4329850b0d5e 0xa9c34186630cca 0xbf64a185a71102 0x1fe43eb838b0c25) (w 0x169c4938b6b05fa 0x2d344a180e312d6 0x45c08e88fc85fb 0x1bc2158ae68717)) (q (w 0x11cc245835b122a 0xbf4260845d01ea 0x249c4b585a701c6 0x1a7a071cb4d1286) (w 0x1c7217ec2470492 0x14c21c8c26d0daa 0x8a42dc44018046 0xd8c35e874e89ef)))))) (q (q (q (q (q (w 0x1d461a580230b73 0x2b9e14c82db056d 0x2bce1a6834b14a9 0xb2a5a6c5990a59) (w 0xb125b4c247048a 0x16545cc4b6b848e 0x5ec0bc81ec9733 0xf5453586829737)) (q (w 0x1042a54ba38b66 0x9241228b34974b 0x2ea61928ae6974f 0xd8a5d2c03f1749) (w 0xf6427b4bab87aa 0x2eb6291852a89ef 0x10025d7c06f03d9 0x47c16c44018326))) (q (q (w 0x18fc3494bb18cb6 0x165c34e4bb38576 0x17a43554bb58b36 0x2ee622e8472976f) (w 0x2d325ddc06f0751 0x8943424b4d8b2a 0x29ac3424bbd8b6a 0x2e3e14c8b8e977f)) (q (w 0xd4a5e0c41d0751 0x28845de4bc3806a 0x840f64a218b6a 0x54008878a978b) (w 0x196c5c74bc78016 0x2f2607b879c971f 0x2b56192888715a9 0x11745e5c0f508e5)))) (q (q (q (w 0x2f0e0c08bc2979b 0x20525e7c6630d5d 0x178a5e8c8d90512 0x13c43504bd38f92) (w 0x2f5e336869e97ab 0x10ec0b3814f0179 0x47405080110a12 0x29421d80bc82cf)) (q (w 0x17ac1ca841897b3 0x2f6e28480a50876 0x2f765ab827f0685 0x1f0e39d87c30b6d) (w 0x1e925efc7cf0bc5 0x248c00a800b0022 0x283650683aa97c3 0x121a5f1c63b0d5d))) (q (q (w 0x13945bd4be588ba 0xc8c2708b9689cb 0x9fc13a8b4296f7 0x2f9e1b083a69687) (w 0x2b9e19180f515cd 0x14aa5f4c1bd03d9 0x16cc1ea868313e6 0x2fae144834293e7)) (q (w 0x148c5b183fd0a95 0x8a42964bed837a 0x2fc62e9869c97df 0x15742ab8259043d) (w 0x1a4c2e2863b0cea 0x10f44074bf38d2e 0x2dec5d044338866 0x10f6191845d172e))))) (q (q (q (q (w 0xf1c5d0c0910179 0x13440b380a50876 0x11745cb843d16f6 0x181c191895b1106) (w 0x111c5cf41678512 0x181c1448167087b 0x249c4b28171104e 0x19d434840e381c6)) (q (w 0x2dee24680e282cf 0x2f0a5fac5ed0abd 0x2c1ba4bc38022 0x2fe639b87bc97ef) (w 0x2e1235cc6b90e09 0x7b25c2c963002a 0x169c3094bfb8e16 0x9fc13a821e97fb))) (q (q (w 0x2836506851a97ff 0x2632600c3230579 0x443d14c038cca 0x1a0a602c957002a) (w 0x9640ed4c078cce 0x2702604c55d0aae 0x12ec33e4b7996f2 0x302e332869c8977)) (q (w 0x2f2606c09502bd 0x9de13b8c0f8146 0x304607a8a6d056d 0xaea609c0a10171) (w 0xaea60ac6ad0c8a 0x2b0c40d447188e2 0x30661918340982f 0x180260bc171182d)))) (q (q (q (w 0x248c60b4c1b8816 0x38c1758b7b10d2 0xd742d9852a81c7 0x2b840e182c88b67) (w 0x2dee38c87150d76 0xd341a583a311c1 0x28f651e8558982f 0x192434c8c1d8aae)) (q (w 0x14de29b8472983f 0x6d4610c0f9059d 0x175433289a09847 0x1754332878e984b) (w 0x309e2de868e8f1f 0xd12479c65511e5 0x30a61a0831d17fe 0x1a12592c6591649))) (q (q (w 0x17a45a14b0b9616 0xdfc5994c2b8ca2 0x12602380489667 0x592616c62708fd) (w 0xdec2a34c2f8146 0x17543514c318bae 0x30d611b86949867 0x25c261bc27d0679)) (q (w 0x69429d4ae395c6 0x192c3304c398b82 0x192c2b586609877 0x155c2a88558987b) (w 0x3106293853a987f 0x4ca621c5770cc1 0x14e2622c0ed00fa 0x1694623c5650a4e))))))) (q (q (q (q (q (q (w 0x45408d87829893 0x193c5a482d69897 0xdfc2414b498532 0x2d3e5a78b00989b) (w 0x772627c1d50bee 0x2ae41a24c5180a2 0x138c4d84c538636 0x97c3064c558656)) (q (w 0x15942938c3e98af 0x15943304c598c96 0x176c34e4c5b8c96 0x3f408086bc98bb) (w 0x317e3b383bd115e 0x1d8a630c237067d 0x26042ed837907fe 0x1f7c2a343ff9336))) (q (q (w 0x310a631c4830ec7 0xd1a4d2c5bd134a 0x148c5c94c659572 0x319e3ef854a9727) (w 0x2b243ffc7ff0c15 0x314c1a04c698baa 0x1aac12a8ad698a7 0x2962635c3450682)) (q (w 0x1ac5994c6d8c92 0x31c60358b1498df 0x2b064c089df1581 0x1a7a639c7570751) (w 0x3c45964c759596 0x31e6291852c98ef 0x120263dc16302b1 0x149c3234c7d8206)))) (q (q (q (w 0x32062e98c5898ff 0x1aaa641c4a1106d 0x96c0b64c858be2 0x112428f4c878d56) (w 0x322e055816c9913 0x6aa646c4fd0d55 0xcac34b4c8f847a 0x324e19586929923)) (q (w 0x1aaa645c4ff1915 0x14343554c958a02 0xca43484c978bde 0x239264cc5c90ce2) (w 0x1c841564c9b891a 0xada64fc6d1193b 0x128447d4ca185d6 0x1c9c3d6852e9947))) (q (q (w 0x1dc63be8770994b 0x155c0eb84150c01 0x4742434ca78aba 0x14ac4be860a9953) (w 0x32b62e581aa9957 0x32be1d3898318f9 0x23b2658c63b183d 0xd2c1a683a314ea)) (q (w 0xace159853a91db 0x14e2659c6490d51 0xd3463e4cb586d2 0x320e6418cb7869e) (w 0x121a65cc28f0559 0x136428f4397872e 0x32f6191815a9977 0x59a65fc5010a3d))))) (q (q (q (q (w 0x9042e741678b7a 0x102420586aa9983 0x331611f85ce9987 0x320a663c49911f5) (w 0x10ac60b87571302 0x23a4463849d11c2 0x305a641cc9b198e 0x238421589711306)) (q (w 0x11bc15c4cc7869e 0xa141a24cc98a7a 0x302641cc8311ee 0x33362228ccb812a) (w 0x2242641c2f11905 0x1dec3ae8c8315e6 0x128441b88c7196e 0x1982463c49d11c2))) (q (q (w 0x231c64d4af385d6 0x320e0488156918f 0x1632463c8c711f5 0x323c29c4c9b83c2) (w 0x32de3208c8f8a7a 0x147a667c5a50c25 0x31844e04cd18836 0x334e37f81c698c3)) (q (w 0x1aba66ac23b0355 0x5141864cd78caa 0x336e237853c99b3 0x180266ec9950591) (w 0x9bc36d4cdf84aa 0x17b4138861a8db7 0xb42670c697063e 0x19442ab4ce38cb2)))) (q (q (q (w 0xf7c25683bc99cb 0xccc19a89ce99cf 0x33ae01a81aa99d3 0x14ec676c5390472) (w 0x1a3c678c63b19df 0x2d02679c5bd1392 0x3d415c4b41886a 0x33de14c82dd19eb)) (q (w 0x2c00880150fc1 0x3ac35f4cf9908e 0x26541634cfb88c2 0x33f64c089870206) (w 0x30164ab800b1809 0x1a1401086bd19cd 0x339e1558687055a 0x301627084d11809))) (q (q (w 0x1a1a3fac7f50559 0x172c29f4cff8626 0x41c5c181989a03 0x1c6438a86bb0df2) (w 0x96c20b85fe8df3 0x341631f8af49a07 0x120a683c5a70a59 0x34261bf8b3d0fbe)) (q (w 0x1d1a685c49d10c5 0x1d1e53b82b70196 0x15cc4318d0910e5 0xd12686c17b0b12) (w 0x21dc536825105ba 0xa64028874702ee 0x193c14c82d105ba 0x219a0bbc2d705ba)))))) (q (q (q (q (q (w 0x128441642d7891a 0x5ec1bf854a8e8f 0x341c437487782fe 0x343e43b88730aca) (w 0x2eba688c5d50a91 0x22025d7c17902f6 0x2c0c239417782ee 0x2b960ea8ae49607)) (q (w 0x11fa689c5a50a59 0x135c34749bd937a 0x345e24c88809a2b 0x342268cc1030591) (w 0x192c444887309de 0x222268dc17b0c92 0x343427384ef18da 0x3322686cd1b0cc2))) (q (q (w 0x68433086350c72 0x40c686886f0afe 0x21ac176817710b2 0x1d1c68582d71a2e) (w 0x343608187469993 0x21dc3dd877d0906 0x21cc68584ef06fe 0x1934325888910ce)) (q (w 0x342a68dc6610c92 0xbac68d4d1d80de 0x21ac0bb88591a37 0x34740f64d1f9a2e) (w 0x40c16487330e16 0x21440bc817d02f6 0x5dc42c8cc91a3b 0x2a3444447478e8e)))) (q (q (q (w 0x277c2a485d30baa 0x15dc382887310fa 0x1bc0718b9b0aca 0x124c24a8863105a) (w 0x345c435817f02f6 0x193468f8cc910a2 0x124e440874710ce 0x184224acbaf10a1)) (q (w 0x174c5b947098e12 0x2e6e398869e8e8f 0x121a664c5850cc1 0x20b268bc6af0c7a) (w 0x1ec439b84a71a32 0x21f443785a70a5a 0x5f40bd85830afa 0x5dc42c817f02f2))) (q (q (w 0x12344338493110a 0x1ea43dc8d0e8b07 0x5fc0bc872f0e66 0x5ec68682c89a1f) (w 0x219c0bb885902fa 0x22146878d0d891a 0x218c24688670926 0x1cdc68644938b06)) (q (w 0x15ac43988770f7a 0x1234433849310fa 0x3442249c58310c6 0x1a722c1c17f02f6) (w 0x21aa433c66509de 0x216424984991a36 0x1944354417782ee 0x5de0bb88808927))))) (q (q (q (q (w 0xe725fac1cd17e9 0x343e2ac8d0d8822 0x182a688c4a11101 0xc3c1a04d1b8ba6) (w 0x5e4690c2ab1a3f 0x5f40bb885513ae 0x2e442d3887c9a47 0x34962bf858510de)) (q (w 0x2202693c36908e5 0x1982691cd2305c6 0x2ebc42882f11a4a 0x218c43b88730c96) (w 0x1ee43858881093a 0x5ec08182c90e66 0x20b4691885902fa 0x342a691c7a91a22))) (q (q (w 0x348c4408707175e 0x349644082e510a2 0x5ec6928d1910b1 0x3466691872f02fa) (w 0x346668c8d111059 0x192c444858310e5 0x30f443945838c92 0x1ed424e886310ee)) (q (w 0x34964408d191a46 0x21f42c18d190cc1 0x348c3da88811a4a 0x21cc2b984948b07) (w 0x20b42c18d0b10ee 0x348c3da87071a22 0x17a460f44959102 0x21f614f82d08b07)))) (q (q (q (w 0x17324eec30f13b9 0x20b2685c3f30482 0xbcc17888591a3a 0xdfc5214d1185c6) (w 0x21cc431882d09de 0x127425088591112 0x198432786490c96 0x21ac0bb885502f6)) (q (w 0x311a42ccd110932 0x18f4239486b88d6 0xd6c27189751113 0x14bc06d830f0b4a) (w 0x1ea415782ab1722 0x2cf43de87b50d92 0x15cc431886f10e6 0x5f40bd85890afe))) (q (q (w 0x5dc42a817f02f2 0x5ee42c8495110a 0xaac2d2830f11dd 0x21cc2b2886f0a5a) (w 0x275c3d489df10ee 0x218c5d787070e0a 0x5f40bd8851093a 0x5dc42a817f02f2)) (q (w 0x20b442c8495110a 0xf5c26441778942 0x5ee32c8ae482f3 0x2a320bbc1771101) (w 0x15ac2c1417d8caa 0x5de0bb82d682ff 0x191a16bc32b13b1 0xc2c06a81410cfa))))))))) (q (q (q (q (q (q (q (q (w 0x160e5658ac8892b 0x20da0bbc1771101 0xd443b545899946 0x1da61a887688cfb) (w 0x3302292c3510a49 0x182427b476b87e6 0x20b616e8b4889ef 0x30fa41bc64915e5)) (q (w 0x192c63f48518c96 0x21662b78bf490ab 0x2c8a431c67116f1 0x16545b3486f85b6) (w 0x21de1eb89f290e7 0x23aa440c659189d 0x88c51048858c66 0xffe27a83fe91d7))) (q (q (w 0x232477c56f19c1 0x1142045c08b000e 0x157a046c453077e 0x33ca228c55b0c6a) (w 0xf5c5d144538aee 0xffe20f83fe8ab7 0x157e4528089104d 0x2766452807b11f9)) (q (w 0xe42198c5230661 0x27ce0bb83110626 0x1a5c5d9863d0a6d 0x3d419784e30d26) (w 0x17cc00a8bc28a6f 0x7ec0fb83af0c42 0xfb40d785cd06ea 0x11cc15b821f006a)))) (q (q (q (w 0x19d43398181047a 0x1a5c2d1863d0c7e 0x3d419784031766 0x284c41d403589c6) (w 0x342c0af41f795a6 0x2852509c697065f 0x91c17c80c5174a 0xb240f582af0556)) (q (w 0x1cdc38786c91456 0x28560bb81bd051e 0x28540f582250555 0x6f4147870f0d92) (w 0x93c35c81ea942b 0x1ae65b181bd174e 0x8c5d280c50d75 0x261c157852f0592))) (q (q (w 0x1c1c38289d70f52 0x148c15f88c7051e 0x28860bb81bd0322 0x1b2450a801b055d) (w 0x285615f88c7051e 0x7c1d083dd06c5 0x28543d8852f0a5a 0x1c643a68a2103da)) (q (w 0x1ae429181bd0a96 0x2d8c2cb8191051e 0x116c3b74acb82ee 0x1d2c1b1445b8cde) (w 0x1dbe1ee866f8ece 0x2b2c3b7845b0b71 0x14b41d083dd0452 0x231c50a87b10a5e))))) (q (q (q (q (w 0x2d8c2cb8bed057e 0x152c0f6803d03d6 0xe860bb8523037a 0x7b222dc197055d) (w 0x19820dfc1bf00ba 0x1a5a2dcc64f05ca 0x260466e476f87da 0x174c5284a15930e)) (q (w 0x116407e848094a3 0x16142dc4ae586fe 0x2d8e65282ae9693 0x7fa5b3c65514b1) (w 0xbec1624b798afe 0x29a42a442c585f2 0x151a17dc249048e 0x2e462918a6986fe))) (q (q (w 0x124a5d1c1030255 0x24fc5e344938ce2 0x2e9e07e847e974b 0x14aa5d7c37f0901) (w 0x2ece315835d0b52 0xeb64fb83ad08e5 0x34224fbc24d0bcd 0x141c4074bc381f2)) (q (w 0x12844ad4bc78a1a 0x2fd62fb86ae97db 0x309261fc4a1126d 0x2ae440c4c4f8b4e) (w 0x328e21584311222 0x3296218842d1225 0x440058015002d 0x136c28f48239046)))) (q (q (q (w 0x9343084cc18882 0x189c62e4ce1848a 0x33ce3d487e898bb 0x182c308822910e5) (w 0x19ac279869c90e7 0x13cc27a89ce9a23 0x10e40054d1982ee 0x19042394d1d8886)) (q (w 0x2b760bb8adc9a47 0x2752400c1771001 0x5dc35849d582ee 0x160bb80048d63) (w 0x1ada35ec1770d79 0x5dc35d46b782ee 0x1c660bb87188d77 0x1c5238dc1770e35))) (q (q (w 0x5dc36a471582ee 0x1b5e0bb86d68dab 0x22ba105c1770415 0x5dc4e748af82ee) (w 0xe460bb8390939f 0x1cf23a8c1770ea1 0x5dc570473d82ee 0x2dee0bb8b7a95c3)) (q (w 0x33a262fc17718bd 0x5dc3fa4ce982ee 0x339e0bb8ce68feb 0x188a0bbc1770df1) (w 0x123444b46f98836 0x212c24789269a4b 0x1234250883c891f 0x2122247c48f1a53)))))) (q (q (q (q (q (w 0x3b447e4d2b8942 0x1c040e240e581ca 0x1ce43c44d2d8d76 0x1c620bcc1790f13) (w 0xe0c2a54d2f8d76 0x24740c888969a63 0x34d6301861c9a67 0x34de11e82310c39)) (q (w 0x1b3603886b10d99 0x6660cc86bb0df5 0x254a37dc42b0c21 0x1f8a69cc6490c96) (w 0x24cc00a800b0022 0x34f635e83bc9a77 0x277c164862d0a91 0x2e6c5154d3f8e6e))) (q (q (w 0x2e6e0e085e1066a 0xaba1f5c3eb0edd 0x20d4147876f8322 0x350642582e31376) (w 0x350e101802903fd 0x3516120823f02bd 0x131a52fc18314bd 0x6626a3c7130f0a)) (q (w 0x66615582ad0042 0x352611f82370685 0x1d9a084c0050211 0x28da6a5c4ed09d2) (w 0x193c16782d30392 0x190c18641c985ca 0x6d457842e58c76 0xa3c08182c6861b)))) (q (q (q (w 0x16742d18690946f 0x35362b1855895e3 0x155a6a7c19103e1 0x16842cf855900aa) (w 0x1d9c3a983889aa3 0x32a61cd8ca88ea7 0x11326a9c1bd1455 0xf2c1e2859f0512)) (q (w 0x19944c8444d8b3a 0x16842ce8cb49323 0x35562468be0996b 0x18641d784990899) (w 0x16742cf85770a72 0x32d21d7c95b0b42 0x271c651844d8afa 0x97c246892309de))) (q (q (w 0x273a10ec21d10f6 0x8744ad457d8b5e 0x24fc1d789570baa 0x21ee24c8932843b) (w 0x345210ec95b043a 0x1f6a651c5a30b3a 0x1bec2158a2f945e 0x32d42268910996b)) (q (w 0xf2c1e28d3b09de 0x175465184c1079e 0x35542d1859d0d1e 0xf1412f821d12be) (w 0xebc4ab83cf0796 0x1a9a10ec93f12b6 0x8744b183af8c92 0x8762cf85a312b6))))) (q (q (q (q (w 0x256a226c1dd05a1 0x328e2d1859f075e 0x1ae411783110e31 0x277c155852d1442) (w 0x1c1c38289d70f52 0xa3c4af819103d6 0x235c57888bd037a 0x97c171833b05d6)) (q (w 0x228410e85230b26 0xccc1178aca8b27 0x275c1478d530556 0x14b438289df130e) (w 0x148c0c887070f52 0xb4462882d28d73 0xf2c1e78d549443 0x1132628c95b078a))) (q (q (w 0x1136327882d0532 0x8644af8ad515e1 0xb2c34d8b3495ab 0x1c144c389df142a) (w 0x6f4081806903de 0x32d42508846996b 0x2ba44ab82891046 0x113446b81bd15aa)) (q (w 0xf2c1e2821904be 0x8744508543079e 0x256c6288ca312c6 0x128e2518932889b) (w 0x2a4a574c32b15e1 0x1c9c38581f100de 0xf142508cf91a42 0xa340c883cf0796)))) (q (q (q (w 0x97c4ad864f1442 0x113445e85430432 0x7aa628c21d1142 0x235c0de8cb58d72) (w 0x113445e819118a2 0x258c450821d04be 0x164c4ad421d9946 0x3bc099421d843a)) (q (w 0x12345998922889b 0x33e424e891100d6 0x208c12f895b17da 0xf141e783cb0506) (w 0xa144ab8ca312c6 0x2974671421d843a 0x7bc0f881b50322 0x199468f8a068b27))) (q (q (w 0x257a411c7071312 0x164c4118a5d95d2 0x167c1d7896304be 0x15945d289570b46) (w 0x15ac1e583c5079e 0x252c2b988a100de 0x164e32f8911043a 0xa3c0f889fb0555)) (q (w 0x22f41878ae98322 0x257e4af8ad515e2 0x7c40c88c191179 0x164c46b895f1046) (w 0x2e94450806f0cbe 0x15ac2b2857312ae 0xf3c1e583c504be 0xebc4b1821d1296))))))) (q (q (q (q (q (q (w 0x164e48885a30b3e 0x21441ce84911265 0x167c2c985571aa2 0x252c32585a10796) (w 0x21442514491843a 0x16842cf84910ae2 0x1a9a10ec21d1296 0x40c50a44918ca2)) (q (w 0x15c608184828947 0x5922c9c06f1625 0x169c30645a3809a 0x33e410e895a9047) (w 0x2fb41e783cb078a 0x14ec6758538843b 0x16842ce8213078b 0xf2e22c876c8427))) (q (q (w 0x29821e7c7690ed9 0xdcc29f491186ee 0x257e082847e9267 0x5b256ac6511519) (w 0x14b2578c051009a 0x25c25f6c22b045e 0x31464c0899b12f6 0xb60ae802d02b5)) (q (w 0x328e0de81911969 0x7c2571c37f15c5 0x277c5714cb580de 0x1c6c3e74ae39302) (w 0x34562ec89ce99f3 0x348651a87b31669 0x192c2ac8d5103b5 0x31e44f08aca9aa3)))) (q (q (q (w 0x167c6a849e18322 0x278210cc5a10432 0x169c08983130622 0x8644a58213127e) (w 0xbac17888bd1142 0x186c4ab8a5d11ae 0xb8c2ce859f043a 0x120c1bf8a928427)) (q (w 0x40c43388050ef2 0x258c49185d509de 0x252c33086490c9a 0x186c4ab85a110a2) (w 0x84c2ce859f043a 0x21ec250884714ba 0x167632786608433 0x84e109821911ae))) (q (q (w 0xd1210cc6bb0e01 0x1d7c3dd421d843a 0x25c43158a688b3f 0x219c40287790f6e) (w 0x13bc28d45a189de 0xe8a3afc42b0c9b 0x2172423c52b14ea 0x2b2242ec6c3132a)) (q (w 0x1edc534487b9412 0x2b2443d88050c56 0x87243dc37f0baa 0xaaa109c2130cbe) (w 0x644683421d8322 0x2b8438a48a18a46 0x235e01981aa917b 0x34f22b8c4ef0ae1))))) (q (q (q (q (w 0xa44155492381ba 0x252e4f98391127f 0x255e27885df0d39 0x11f24b1c0df06c5) (w 0x27861bf845709e6 0x2a824f9c6d50f7d 0x282623082a1022a 0x5d252ec1b505a1)) (q (w 0x1bc1d54a938dea 0x1c540dd86b69543 0x354603186b69a0f 0x355633483110d09) (w 0x177438a4d57939e 0x356e3328ac89ab3 0xe8a6aec3df0c15 0x1b5c37e4d5f86ba))) (q (q (w 0x84c4ad4d61838a 0x137626e8c908427 0x15224adc03102bd 0x17545648d638c4a) (w 0x359e0de8ae29acb 0x1ada6b4c24f0c21 0x1b640704d6b820e 0x93c2a440e18d62)) (q (w 0x8bc30946d98496 0x35be215851a9adb 0x35c602e81010255 0x1af26b9c50116cd) (w 0x9140e34d75820e 0x7c26bbc1ed03e2 0x10c0f64d7980d2 0x35f63a083389af7)))) (q (q (q (w 0x5926bfc60b12a9 0x82c39f4d81827e 0xc9c5ab4d83862e 0xb841674bdd97ba) (w 0x334e66987149b0b 0x35926c3c2e105a5 0x7642ae4b37966e 0x2f1600d8bc49b13)) (q (w 0x362e00d802103e1 0x3636050807300ad 0xfe61fc83fd0c15 0xff46c7c66b0779) (w 0x1bda6c8c6a30d42 0x1bde0c8828f0316 0x1a826c9c0a100ad 0x183a6cac66d05f2))) (q (q (w 0x183e13181ef049a 0x158c2f4852719c9 0x361e32a8d8699cb 0xde41bf873b0cf9) (w 0x99c13187149b2f 0x24fe188893e9b33 0xdfc1de8703038d 0x18a434141c786f2)) (q (w 0x5b420b86ae8e07 0xf601e8d7a9b37 0x120401f803b03d9 0xbc66a403d807a) (w 0x6140c182d0807f 0x35ee2f4849099ab 0x194429385e91a99 0x367632a86a89a9b)))))) (q (q (q (q (q (w 0x1861c08061074d 0x14e26cfc1bd0a99 0x158c29c4da18c76 0xa5e08282969b47) (w 0x6aa174c2e90681 0x149c6d14da58b92 0x87e109821e9b47 0x29223f3c2130fcd)) (q (w 0x84c18f4a498426 0x29b61098a6c863f 0x2b5a50bc213142d 0x84c51d4ad78426) (w 0x21be109886e9477 0x2a561c2131585 0x84c482400b8426 0x2ae61098ab8920b))) (q (q (w 0x52008c2130021 0x84c5f940158426 0x2e2e1098b8a97e7 0x30425fbc21317ed) (w 0x84c5ff4c118426 0x2c8e1098b2297ff 0x23ca614c2131851 0x84c57648f38426)) (q (w 0x31961098c6495db 0x31aa629c21318a5 0x84c47a4c6b8426 0x1b6e10986da91eb) (w 0x3472477c21311dd 0x84c0e44d1d8426 0x84e1098a5e8393 0x22e252fc2950da1)))) (q (q (q (w 0x1b42249c8c50926 0x31408442c18582 0x98c30941098b12 0x297a6d3c60b0bce) (w 0x2bd45104a5f8cd2 0x36ae00587e49b53 0x1f2a18ac6d50629 0xc526d6c00b002a)) (q (w 0x446d543158cd2 0x16c1d44dab802a 0xee01d83a880b7 0x36be00580150f05) (w 0xc746d8c6db0689 0x24401b4db38682 0x36de31482aa9b6b 0x340c0b64db98d0e))) (q (q (w 0x2d7432886ab1b77 0x2a8e20d8aa29b7b 0x36f25fac65117e9 0x1f3c2f34c87990e) (w 0x36fe2d385309b7b 0x36c61a0831b1b61 0x87a6e0c0a30171 0x57c0ad8093027e)) (q (w 0x8e434b4dc3863e 0x371e07c89b89b8b 0x36b26d7c0111b5d 0x17643084dad8022) (w 0x71612581c49b93 0x1f8a6e5c10b0d65 0x1a7a6e6c1150236 0x8b41554dcf8bba))))) (q (q (q (q (w 0x374621b851e845b 0x18326e9ca53043d 0xc7c1a04dd58bba 0x376619583409baf) (w 0xe8a6d0c5bd1b41 0x2ffc1a14ddb87ae 0x46c08a88fc9bbb 0x343e687855c9bbf)) (q (w 0x2abc2ac4de18ae6 0x1f7e3ef8bae9bc7 0x5aa6f2c0231201 0x20246b24de79a06) (w 0x37a63bd877d0f72 0x22e26f5c5731875 0x3206564869d1902 0x23f26f6c0450245))) (q (q (w 0x1562085c10b021e 0x13344074def8bda 0x10e4221880e9be3 0x87c5208b649be7) (w 0x37de56087d09beb 0x203a633cc6718f9 0x5c44134df989fe 0x37f605f88269bf7)) (q (w 0x37fe1ff837918e5 0x87a577c5d515dd 0x29ac5524e018b92 0x14ec1f685ce94d7) (w 0x375617e8dd49c07 0x15f2702c2230c19 0x1246f0457d8b5a 0x3826126869e9c0f)))) (q (q (q (w 0x1832705c141101d 0x253a306c61307f6 0x17bc4074e0d88a2 0x383e02f8b528bdf) (w 0x15026f8c4db1be1 0x203a708c5bf06ce 0x3322709c4f909fa 0x17c45244e158c92)) (q (w 0x11f270bcad7064e 0x174c2284e1986ee 0x38761bf8b809c37 0x387e27a838518c5) (w 0x14f2710c3811a79 0x31d459a4e238c6a 0x38960c48c7898eb 0x389e08a811b0f39))) (q (q (w 0x17541bf8ac118e5 0x38ae125873c9c53 0x146a716ca370592 0x27cc2db4e2f8842) (w 0x10ac04f897093e7 0x182c1ad8c489c63 0x25c431287629893 0x5623b1c87b06fe)) (q (w 0x15fc3304e338282 0x38de1898e2a9c6b 0x1be271ccad7068d 0x60c0ff46f98b4a) (w 0x350c0d94e3b8302 0x37863258de09c7b 0x38fe1c383851a79 0x2fa70dc3771c35)))))))) (q (q (q (q (q (q (q (w 0x1d6c3054e41814a 0x382e70581689c87 0x2a32722c39d0ac1 0x1a92723c6510bee) (w 0xc3c0af46a58bea 0x392e13789049c93 0x139c2778b6712d9 0x8ae1158d8296cf)) (q (w 0x10b41d44e4d85f2 0x39465578c589c9f 0x216642c831f17e5 0x21423b1c5d50ec5) (w 0x277c1d04bf197e2 0x1bde0c786f69ca7 0x2a2250cca1908fd 0x55a72ac1bb0702))) (q (q (w 0x13c1ce4e57805e 0x11fc07c8b369cb3 0x2cde4c089df1336 0x198461d864f11a5) (w 0x39760368b149cb7 0x1ec43d3870f1ca5 0xa3c29181910a5a 0x397e19589b09ca7)) (q (w 0x298230bc6171685 0x105452c4e6180da 0x3022731c6710d4e 0x314c40f4d0d9a1a) (w 0x1bfc6cc4e6590e2 0x3862733cd7703e2 0x219447a4e199302 0x375a734c06f15a6)))) (q (q (q (w 0x270c6f74dd799aa 0xb444fc8a209387 0xbac17188aa9cd7 0x39be2e988509cdb) (w 0x277615889dd0fd1 0xaba738c2590bfd 0x29cc0954e738dee 0x39d619481b294e7)) (q (w 0x87a73bcafd17fd 0x12e44074e79814e 0xc7c4e089b107e2 0x296456a8e630bee) (w 0x41c0dd8a1887e3 0x14e46d2853c95ab 0xdb40d4853c9b4b 0x39ee028855c86db))) (q (q (w 0x273273ec31f0685 0x378c2ae4e7f8222 0x391e723831e9bc7 0x5400580110f21) (w 0x392e72583429d03 0x5ba741c16717fd 0xd9c514416f81f2 0x134e26986929453)) (q (w 0x17b42f583d1043d 0x18ec339867510a2 0x2e12742c5c30b8a 0x87a743c5e90bd6) (w 0x15b448a45c58b8a 0x26c407456d8ad6 0x3a260ad815f0282 0x2c1a745c2310c45))))) (q (q (q (q (w 0x16f4319863519de 0x1c0d54cef8aee 0xf14745853a9d1b 0xf14118853a9d17) (w 0x386e0da8e1a9d1f 0x2fc2620c5631881 0x2a325f8c63b0cc6 0x1ddc01e4e918bfe)) (q (w 0x19d47004e938e0e 0x175462c88429c03 0x18ec1e24e958ba6 0x391c3494e978d1e) (w 0x1a4c70086969d33 0x398c7484e01863e 0x17246e28a849d23 0x347668e8ba09b8b))) (q (q (w 0x2baa25ac4b50275 0x2bae20f83ff0bb6 0x240274dc35b1b49 0x17dc0bd4a4f949e) (w 0x34562eb8d1482f7 0x335e0888dbb19ad 0x2a026ddc18b0555 0x43c07240ed81da)) (q (w 0x41c72a4a8182b6 0x29c12d8e449cab 0x15e47084e458156 0x3a761ed87509c23) (w 0x37d2563c50d158d 0xb7c6d94df594da 0x3a162b58e849d3f 0x365a3a9c34d0ea5)))) (q (q (q (w 0x16542be435186a2 0x365e1a68e3e8afb 0x391268ac5971a29 0x70417d4e3f84ae) (w 0x37fe20f8dfe85f7 0x71a1d0c1910741 0xd346c841c78702 0x21662b788589b23)) (q (w 0xd4201ac5370069 0xd340e343518b32 0x14de5da8d90838f 0x2e8a2ccc32b1c2d) (w 0x101c2ab4ba380de 0x1a5c33a85c49b23 0xe822e2c31f0d26 0xb6270bc9df0e16))) (q (q (w 0x37e2722c6330c7e 0x2ca46e94df989f6 0x152e5fc854a9653 0x2d0628685f51681) (w 0x179a352c6510d49 0x5040b44cf999f2 0x3a8e0c782ae9d43 0x2bd2752c2e11851)) (q (w 0x2a22753c6350c86 0x319e0818c670c5a 0x307a527ca4f03e1 0x3aa629385650bea) (w 0x30765c285f91839 0x147a755c4390a3d 0x1f5c3994ead9bf2 0x149c6768c409d5f)))))) (q (q (q (q (q (w 0x222c2f48b1a9883 0x1a4a58dc183030e 0x12744b64ced8c76 0x3ace24c896c9d63) (w 0x22d275ac4991211 0x1ea44ee4eb78932 0x2fc24eec19113ae 0x3ae64ee86931006)) (q (w 0x33ca75dc10108fd 0x125c49b4cf393ae 0x3afe24c88989d7b 0x21ae2de886b08a5) (w 0x158c2de8c411391 0x133c26f8dae9883 0x46c03b8d929b5f 0x270a760c1d90726))) (q (q (w 0xcac27185c519da 0x30ec17188d910b6 0xd8410c49c38c96 0x4ac4808d7701fa) (w 0x1b7c38387591ae2 0x138c4ee821980de 0x231c46888cb0322 0x270c61d82e31d87)) (q (w 0xb8c33049c38a86 0x192c4e188ab1d8b 0x3b1e1718dd89387 0x23d440c4ec991b2) (w 0x305c10c4ecb90ca 0x10ac27189dd0eb2 0xb8c73281911d96 0x86676481711d86)))) (q (q (q (w 0x124e27384ef0925 0xb8c0b888f51025 0x15ac10c88571156 0x8662a1849d1386) (w 0x198424c82e3119d 0x126446749c38c96 0x864761cec7182f 0x5c447a88108433)) (q (w 0x223c17184991132 0x171c6d64ec990a6 0x1a4c34b85f90ce6 0x216c19584e31c02) (w 0x270c62c866105c6 0x192c76482190aca 0x3b262718c908433 0x20d2765ce471361))) (q (q (w 0x289a10cc2191d8e 0xcac34983430cea 0x864425817109c6 0x3b3e4ee89429d9b) (w 0x3b461a182731209 0xc7c2f68e3f04b9 0x97c16c83430c86 0x274c0f880f9036a)) (q (w 0x277436f87070256 0x250c48a819100de 0x220c23a8c41092e 0x135c32c88a51182) (w 0xeac30487ec9883 0x1439383610f5a 0x3f414886fd055e 0x4ac0f88e671aee))))) (q (q (q (q (w 0x1b7c38387591ae2 0x25644a18ecf0322 0x203a767c06f11f6 0x19cc7568561080e) (w 0x1a4c2e381d504aa 0xcac26e8e010686 0x24dc26b86591106 0x236c2a18ecf0a4e)) (q (w 0x3af448a893709ae 0x3b3449b8c4112ca 0x230442588db114a 0x21844cc42198432) (w 0x60c16a44dd8ce2 0xf6c1b242d5830a 0xd341a78a2490c3 0x3b360ea821e9883))) (q (q (w 0x3b3e04880f302bd 0x13fc769c0a502d9 0x149c2b38a009dab 0x5b420480be9daf) (w 0x15cc2dc4ed9814a 0x350c11e81b28b73 0x3a1434941b383fe 0x3b6e1ce84509d0b)) (q (w 0x36ca76ec0311111 0x16e616f85b91106 0x236c6d9c2f11bd5 0x36aa10cc2190b72) (w 0x68c54b45b98a0e 0x10941f04deb8a4e 0x26fa1f0c5a906ba 0x26fe0cb845b06c2)))) (q (q (q (w 0x22bc22b8bb30ecd 0x13bc1ff8bb388fe 0xf8c1ba4edf9302 0x3b8e14882ac9dc3) (w 0x174c2b0864319c5 0x266c24189bd06ee 0x34b2772c6591302 0x386c4de4ee788b2)) (q (w 0x3ba62b88a151c37 0x3b9a54cc0e91531 0x33f450a847f066a 0x40c15f88c71302) (w 0x3a662718e989dcf 0x3ba2758ceb11231 0x13bc08189811336 0x1cdc40586a09dd3))) (q (q (w 0x3bb63e88d1a9dd7 0x220c19584e31c95 0x12744844e4b9b66 0x11fc22c8e729ddf) (w 0xafc46384ef0666 0x39ce14782c90376 0x209a1f8c65107e1 0x3762778c17118a6)) (q (w 0x86472582bf05ea 0x3b4277ac4991de7 0x204477bc32b09c6 0x214c081812b00d6) (w 0x226c4df8ee69df3 0x28542b885650086 0x275c3d489811dd2 0x13bc77c86df0dba))))))) (q (q (q (q (q (q (w 0x22a24dfc1030a86 0x22644df8ef998aa 0xe9c0038e9a937f 0x15641bb8411073a) (w 0x24b42938565159a 0x39ca74dc39f0c96 0x25a277dc4ef176a 0x251c4358acd1222)) (q (w 0x24f445787149223 0x2b3417c818b031e 0x120c1bb82ad055e 0x3bec4888c6d09ce) (w 0xb240da824b1d36 0x266c3ae876f146e 0x1b844eb89871302 0x2e8c03786df0dba))) (q (q (w 0xafc4638475137e 0x8641478e4b0206 0x2b4a488cef51de6 0x4ac24e88651dee) (w 0x3bec67e49bf8206 0x275c4c389811336 0x13bc4df86df0dba 0x137c74049bf8206)) (q (w 0x24647658e63099e 0x26fc325849d10ca 0x392c4888a4b1dde 0x244677a8ef30432) (w 0x22fc48083611dbd 0xafc4638ee90ad6 0x23124dfc8bb0206 0x2b3445b89bf18aa)))) (q (q (q (w 0x285424181b506ee 0x1d7424c88b50926 0x1b7437087a91302 0x22c45d1806f0dbe) (w 0x2444460888d093a 0x8642a181031c96 0x2260448e408927 0x14da488c0430905)) (q (w 0xd741b0847d0d7a 0x21043908b631302 0x174c37b8c59055e 0xa5c312866d15aa) (w 0x231c350897b0d46 0x13bc1478845057e 0x1a4c235853c852f 0xab4157830f0312))) (q (q (w 0x2104293856517e2 0xd845b146a38ede 0x13bc23f8edf0c56 0x1c9c3d687211302) (w 0x366403386b6937f 0x4141618a3513a6 0xafc46389bf020e 0xccc393870b051e)) (q (w 0x148442849bf8322 0xc7c2d285ed0a5a 0x15ac0c88eb90d1e 0x21242b58bf109c6) (w 0x20ec422882f137e 0x1a8c39387ad093a 0xa3c2778db31062 0x1d7c6ae8872937f))))) (q (q (q (q (w 0x2124688842b07fe 0x210462c886b0ba6 0x20ec15f88c70cfe 0x1c9c3eb8721093a) (w 0x20c435187290f36 0x126441f84ef1b66 0x124c419828f1de6 0x26fc14b48738432)) (q (w 0x1a8c3908873130e 0x126441f84ef051e 0x20cc10c8db31062 0x124c779849d1076) (w 0x1a8e6e28e96852f 0x1d7c30584c10b4a 0x21ac2e988490856 0x2104293856518b2))) (q (q (w 0x1b243eb879b0ede 0xa5c40588071012 0x36cc418849d1076 0x126441f8833051e) (w 0x86624982191de6 0xa5e338882f1d31 0x8662498219109e 0x18f43398bf708e5)) (q (w 0x4400a83528927 0x21ce1b9836f07a2 0x2fdc00a835708e5 0x26fe1e880110016) (w 0xeac1d4835d1c41 0xd341a7847c95a7 0x22bc1fe8bd2869b 0x35da1a7c483137a)))) (q (q (q (w 0x11d42544bd38322 0x11cc212859297ef 0x22bc22a84570ece 0x3344569459388fe) (w 0x334627384f309ea 0x57c6a28ed112fd 0x18f4239832b1abb 0xcac2718ec90d26)) (q (w 0x388610c80db1106 0x25ea725c74906c9 0xd3c4de847f049e 0x6440c581769d2f) (w 0x28544888ee682ef 0x3882488c9810206 0x1c51f4e999b66 0x1884691840706ea))) (q (q (w 0x9c46f785c30b7a 0x1bf45e9836484e3 0xf6c35880050e92 0x298c480875f0702) (w 0x1e4c3ab870500de 0x3b940ea8dd68b87 0x28fe277864b05c6 0x138c2c98a751dbd)) (q (w 0x310451f888f11a2 0x316424183fd176a 0x260427789bd0ba6 0x24122c9cec31336) (w 0x138c772833f03aa 0x232c43282e30656 0x164c1a74905893a 0x26f44bd824f120a)))))) (q (q (q (q (q (w 0x266c277854308fe 0x49c76189811882 0x223a1a7c0db01be 0x150c76388c70b86) (w 0x209417188f48b27 0x5c42c988d910fe 0x164c76388ca8b27 0x37406f8ec3069e)) (q (w 0x3a14648434f893a 0x270c2c9c32b09c6 0x864710834f0ad6 0x21b46ae434f9d32) (w 0x1a4c31e84730656 0x138c06d832b1d92 0x170e71084990432 0xcac77485651425))) (q (q (w 0x1d5c0948900920b 0x18f4239835b120a 0x36c271832b0d26 0x26044cd8e96920b) (w 0x5c476888249387 0x241443f84e30656 0x5c47688818920b 0x127443284e30656)) (q (w 0x86471085c3120a 0x734138434f869e 0x15ac32588ef10b2 0x138c2e285ed093a) (w 0x1884203849284e3 0xcac13a869317e6 0x17b4138886b05ae 0x192c43684e30b8a)))) (q (q (q (w 0x164c24e84990ad6 0x86471080db069e 0x204c1958ed084e3 0x22d442b84e302e2) (w 0x9c61388e210932 0xafc463828f02ed 0x3154138896c82ef 0x159460e8e0085af)) (q (w 0x57c509867307e6 0xcac764869319da 0xb5c271888b0c96 0x164c138821901b6) (w 0xb5c24c82711276 0x137c6d5427198aa 0x10bc02d42d7899e 0xd3e1bb888480b7))) (q (q (w 0x13cc249c45708fd 0x3862c480e08b87 0x184c30885b11ab1 0x16c63b38d99084a) (w 0x11fa42cc45912bd 0x426070810908b2 0x2fc2062c0c501c1 0xcac3498a130aca)) (q (w 0x20fc277899b09c6 0x182a435c0db0932 0x3b2450985a51d2a 0x1f443af84c10656) (w 0x10ac427886b0f26 0x212406d8499107e 0x26b471082710432 0x6dc515421984e2))))) (q (q (q (q (w 0x164c10c486b866a 0x9c47108499107e 0x24da10cc271052e 0x28405d42978936) (w 0x23be65c88da910b 0x23e2482c1071705 0x257e4ee87ef01b6 0x377251fc71b17bd)) (q (w 0x87253ac6930cea 0x19547314b83851e 0x2f7e179884e97a7 0xfc2565c9df1595) (w 0xa4c3a843f19106 0x171c4cc47518562 0x30762868bc709ca 0x120a4d9c0a31365))) (q (q (w 0x2d4c2414c239846 0x31062718a7496a7 0x2c0a6acc4231abd 0x5b2581c4550c56) (w 0x28c76c816513fa 0x31061958c4093fb 0x11c429f4d5d9106 0x209c035891488e3)) (q (w 0x36ae22f86469abf 0x1e426ebc2f11c69 0x33c1524e21893a 0x23ca067c64708e6) (w 0x2f143b74e3585c6 0x31e43d8870f0d92 0x6f414781911ca6 0x3a163178a249ca7)))) (q (q (q (w 0xb4416981b51785 0x26047398cfc9787 0x1b7c36e89d7130e 0x21c472988749ce7) (w 0x324453a85a510a6 0x164e27185930656 0x3352648c1711029 0x1a4c42d863305c6)) (q (w 0x164c271832b14ea 0x186c205800a8b27 0xca419d81ab0c46 0x14e42a0863b160e) (w 0x310c26784df08d6 0x114c2de857719de 0x1ecc4e945938b26 0x39d434847b3967a))) (q (q (w 0x6ce0d981ff1a86 0x14e253ac4e31925 0x324e2de89a508d6 0x11ac4398673184d) (w 0x16f462c8c470bd6 0xb24315854a9a87 0x39cc5d1454b9512 0x152a544c10309de)) (q (w 0x1fb2633cc670c5e 0x18f42d2847306b6 0x18b4689868e9ce7 0x135c4af821d0c7a) (w 0x1a4a4afc1910f52 0x257c1878aff1ce6 0x1ea426b89dd01b6 0x2e445288bba92bf)))))))))) (q (q (q (q (q (q (w 0x374420a861e94a3 0x235c2394d13886e 0x275c4af48d78a7e 0x2cf60de8b3c92bf) (w 0x39ce0c983610a5d 0x6f4633c10318cd 0x6f41bf8c669ceb 0x34f622b8d3c9d2b)) (q (w 0x2ebe5d78ae51862 0x28da74bc63708e5 0xb8c61449b7936e 0x2a445d14e9990da) (w 0x114c31d82b29523 0x16f461389a51392 0x394c45842b38aee 0xf441ab49a5912a))) (q (q (w 0x332431981b287a3 0x6ce2c282f1050a 0xef2027c04f02d9 0x310274dc423083a) (w 0xc941e24eb990ae 0x309c4e4863b0652 0xb8473f4ec38b7a 0x17366a485cc9cff)) (q (w 0xd12763c85901c1 0x189c59b4edf85c2 0x189c3b14b379592 0xb841a0476390f6) (w 0x11cc24f8b9490f7 0xcbc0af89750c7a 0xcbe19584e301de 0x2e565cb8c1502bd)))) (q (q (q (w 0x1fba264c7890991 0x1d460c8821d0ea2 0x4ca3c4c9050d6d 0xd8448047ef80e6) (w 0x21646ba4c1580ce 0x93c2f14d75869a 0xa6c632469d8d3a 0x1504293858e9dcb)) (q (w 0xd6c2d281890a7e 0x1b4590861303e2 0x7f2590c39f04d2 0x175468841fd8506) (w 0x2ece1bc8bb29a23 0x35fa6b5c1051ad5 0x1af26bfc5950b2e 0x3902773c0df01ba))) (q (q (w 0x1d543804e41886a 0x16041b483b08eab 0x18ac23b85468b03 0x2cde4cd8b368a8f) (w 0x3bbe1f383e30a71 0xdfc52a4ef38896 0x3bd6273876294ab 0xb6277bc45f14e1)) (q (w 0x1945f34efb8236 0x4041c3848297cf 0x2e9e22c8ba69dfb 0x3bfe08083871581) (w 0x277c56082c30a99 0x35e61348d789e03 0x155c2ac80550739 0x2ece5d984829e07))))) (q (q (q (q (w 0x3bea47cc63d11f1 0x6a44994efb83b2 0x3c1612a82009267 0x250c4a78e531181) (w 0x12844524f078942 0x3c2e25089149e13 0x3b22783cf071e11 0x3c1e7838f098b4a)) (q (w 0x1e9c4c08c2315c5 0xdfc63c82e116ce 0x253c46088db0322 0x169449b8943114a) (w 0x3c3e4418ea49e1b 0x25b44cc8bd309c9 0x2d9c78789650ec6 0x24dc4a788db1e1a))) (q (q (w 0x13967858f070942 0x269648689a51215 0x2a7c45187631151 0x164c23a8899113a) (w 0x2264452889518aa 0x1d8c2c9884896cf 0x212c41f884f09de 0xcac5094f079d2a)) (q (w 0x3c3606d8f0b89c6 0x254c4218a890b26 0x3c1c4a7892f1292 0x3c244d24a8998aa) (w 0x26962728b671512 0x20cc4588e951119 0x269627289a51172 0x193c33085930b15)))) (q (q (q (w 0x13bc3b14a8985c6 0x3c1e46c88df16cf 0x162c783864f1d89 0x26942728bf70b26) (w 0x3a642c544e598aa 0x233c171864f0cc2 0x13964d284e5126e 0x164c171858b1cb5)) (q (w 0x13944a7892f11a6 0x2a2446544e5934a 0x269427289151212 0x198475c858a89cb) (w 0x23044558e6d0c9e 0x1c72272c9a509ca 0x126442545938daa 0x1394544c49b134b))) (q (q (w 0x3a6624c88a49cb7 0x1d643da827514a1 0x250c2c6895f0b8a 0x12641bf84d71106) (w 0x163672d84e51d32 0x293473980dd19a1 0x1ed43dd87a913ba 0x35cc4b68e1d0ec6)) (q (w 0x256447d806f09ae 0x25942918e9511b6 0x163474c84991286 0x253a2c6c4e51cb6) (w 0x1636272858d0932 0x13942c684991229 0x257e24c88c08b1b 0x20c2272c4e50b1a)))))) (q (q (q (q (q (w 0xd4272458d8942 0x277624d884a89cb 0x862528c0350431 0x13946ae8035065e) (w 0x13942508a50865f 0x3346250821894a3 0x1a82197ca51065d 0x35fa528c66d0666)) (q (w 0x24826b9c9550856 0x2d4270ec959091a 0xb8c1694b518bd6 0x341e0db8d069cb7) (w 0x16da74cc9890d15 0x2b841644eb987ba 0xa3c06e80df1a0e 0xcd40e08c749d8b))) (q (q (w 0x155c02a81da98eb 0x18e457e4f078ab2 0x14046354f098c66 0x6140c386469e1f) (w 0x28c55c8e7c9e23 0x3c4e27c8d9c9cfb 0x122478ac499124d 0x259412f8b329e2f)) (q (w 0x23d46148345104e 0x24544a7896d1cd2 0x39a624c84971106 0x113c73e8a111c51) (w 0x1d8c273851f0836 0x2454613806f12ca 0x253c4b6849709ca 0xf2473482e31106)))) (q (q (q (w 0x1a4c18e8f130786 0x132c20181250432 0x100e0f08f170ce6 0x12644418e9f1149) (w 0x2d7a201ca890806 0x125c27244cb85b6 0x163a272c4cb0432 0xb8c19d88731a26)) (q (w 0x1a3457a88d70d46 0x3a7c2018329063e 0x132c31f863b0c66 0x100e31e84d7092e) (w 0xd0c413825f18dd 0x25b448a89651da2 0x12644e4884b129e 0x19c426b84970806))) (q (q (w 0x139453a84cb0432 0x126444144039d3e 0x7c2201c4030997 0x64403789d3048a) (w 0x100e2018f1689cb 0xf1231ec4110c3d 0x3b32346c53b0476 0x1a8e29385610306)) (q (w 0x100c252812513b9 0x12962688ef68807 0x235e2d785a70331 0x27760e1838718cd) (w 0x192c29385650aad 0x19d418e8cd89513 0x339402a8d4c95eb 0x33661898dba984f))))) (q (q (w 0x2a5a084cec70211 0x1a0a689c1a9162e 0x2c8218ac68b062a 0x1f142dd4b21885e) (w 0x10a45b045bb8e36 0x35362b2853c96c3 0x87c52083030a9d 0x22041a283410466)) (w 0x220614f8bfe8a9f 0x39a65108dbb868a 0x39f633486670af9 0x74fcd150c15)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,12416393256),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(22,120958896783493),(26,2072757),(29,12101424440460527722503),(30,103374078441400680801665031),(31,98967322140813),(36,9076843046387410083975),(39,122059146576007),(45,12101573059248230899719),(48,12101455965657785245703),(68,7674777890298770301073),(69,900812294652559497),(70,1080987069898621072),(79,1544788004811014224),(86,113260906021007),(98,108099036849946628),(99,155037179535383),(100,126033542186047456325828627),(103,5071211535724672334564730135298228),(106,100067639189659),(112,108097937136992260),(113,8412530502476195242009),(114,136349710721158),(118,990895282383364229),(132,103366625956763014963183620),(133,136349710737540),(134,1116993323170717828),(137,4612194980714644938793),(179,1139543212245352635),(183,122056126611479),(187,421967749017621098016838501415330152333316),(188,307041169708493862060008505410),(189,9408884439714383716527),(190,140204713033911),(191,1148554810352263394),(204,51177306242105847302383458256748167174),(213,810742502202318980),(214,1026919682631073957),(215,1026915284316102788),(216,1026919682362613892),(217,76473745654666869259706534),(223,10920936384940078211079),(226,10847144917140509089798),(227,2150158273491089243907087965470759),(228,9187302802008508219542),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652230),(250,833265998501306502),(251,900803498021822473),(254,6789163018732612755592),(261,1806001728584532012),(265,1040433780048076967),(268,1139537711398584407),(269,8412562077158187901096),(270,11363649245956354228265),(271,102266259734690),(277,4575269945379467411493),(278,11363685274753373192237),(312,9335092931777203462169),(315,1085481871150817420),(320,8892267487367984693388),(331,16644251744),(338,837769598330101906),(345,9335174030110769250472),(346,15385147566807594008612),(352,124826092322162295106363431),(354,1396149423549374502),(359,101167352037526),(362,1107986675685154966),(363,1139532215585505332),(370,124807187751066),(372,12617949337),(375,3137889),(381,13209264929289064030255),(382,1720444884831576111),(384,126941712344346214680379418),(388,136904768413877),(389,1108009767241474203),(390,9076870067985173766183),(394,940872212773726118147833315372),(399,139100905914530),(407,1139536063473451095),(408,13134545706772720951337),(420,80273342496835),(422,188022797295683),(423,115461677079144870290448446),(424,30226798351064124178899015),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1459208065542299652),(434,1459221259950268420),(438,8560320698774204096645),(442,1026932878649892996),(452,12027736546106405347334),(453,136353871487108),(456,33853833920188962826453008),(459,74357129229057803783684231),(462,963883583378350214),(464,7261835529744121302002566739337220),(470,66498668616648501276983430),(471,140204511797486),(478,15053020595190753755202),(480,923326993851793540),(482,71335183677961894102401192),(483,932334193106534532),(485,15385134050510213890067),(486,986377388634980484),(487,126045163959114853190877234),(488,65894242622850078675615876),(496,129661463572743782413180940),(501,139101979844796),(504,140204713115879),(508,1657386792527716423),(511,15237582624165011775561),(512,13134568224769045602309),(513,16980385975),(514,128452427041132916653998094),(528,123314603042287727034376258),(537,1117025213370474697),(542,9150670538582864838801),(550,101165338640520),(552,1071984270166769830),(553,76473745654667421699965096),(557,11363649242107861958661),(561,16980336855),(562,968371786755506323),(568,584376917884796147473245946020),(583,704536),(584,140204511707367),(585,1540282755714834454),(586,628949711360424914528582926491),(593,15237433991081509568537),(594,2089179),(601,155037380861970),(602,155037515333659),(603,129661795582611912733114394),(605,1144052860663341242),(612,37480611536681379444654146),(613,1843363),(617,139104999923900),(622,140204712886445),(626,89464237222577361268318233),(635,1639378441399312433),(658,213861857525859),(667,123324527485173324740878398),(675,13208364209366274596947),(677,31133049903827740552118294),(679,9408888943310991188130),(680,1121523314164293729),(681,594278926303840326245927731336),(685,14021128846212858519629),(687,1117003217700716560),(694,132506789404744),(696,103367843486942513972305945),(702,309519165997544756919495245870),(704,8449545644995675234440),(705,13245334269153927553118),(708,548888),(710,136900472274968),(713,1373656164356964396),(716,77077913376036608451936418),(718,136904768422071),(719,1616836251590639624),(720,38388006954235494054682697),(721,91819556913287),(728,539068416266718458408634578121970246172713),(729,13134644785966536564809),(731,13429734148748914294828),(732,9408843893572164288564),(733,307042076882518952194490089516),(737,1540300897656692758),(738,1139543211641258146),(742,131957302001868),(743,1135039063399170220),(744,1135037413527748780),(753,13503521126143398363182),(754,13503584177088541343790),(755,13503584176538181550126),(759,9408956502806651158732),(766,1144046262788341966),(767,1080995317645164718),(768,1144046262788145326),(769,1144045712428351662),(771,14429888659),(774,1657386792527716400),(775,911213333594141958286417928200),(779,9408947495606993428642),(792,1909593318791725106),(798,8892393607403165769904),(806,12987079838376689066064),(823,262470492037476336092465086468),(830,222108194734179),(838,71335183677961894102368397),(846,7748786679091591283086777245089855),(849,609138438938101360918879723692),(850,1148557008704356559),(853,17114710238),(854,125355601207437),(856,1751936540138848260),(857,14899396755),(858,124824616366432827151122451),(859,1787965337157812228),(860,89767428043307229095829545),(861,1823994134176776196),(862,1842008532686258180),(863,7748447747163028619411),(864,15385147558008749203476),(865,12655038443398636167190),(866,31133308234815862091358230),(867,12654975394653858742280),(868,3547445),(869,1396146124611698710),(870,178283314408939000453610389508),(871,3252489),(872,1860053722890649650),(873,3514641),(874,1751958533056086060),(875,1769972931565568044),(876,1612345298024652847),(877,102266461036706),(881,3514649),(882,3547417),(883,3219739),(885,3318043),(886,3350811),(890,3318049),(891,421971238626495623837783361260723659489286),(892,1085495065357164625),(893,13577312605487772540976),(895,3252519),(897,1711436585126035507),(900,1337631219118637104),(901,3481897),(903,3547433),(904,126035017979635242799349786),(905,14352044320389790793794),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(913,89464237222577360865640473),(914,3449141),(917,103366442426513),(918,2548009),(920,3137847),(923,3547447),(924,14794766178158820032578),(925,14942340130748496445506),(926,4649056922774018572332),(931,17113669727),(933,3252549),(934,3318085),(936,8458527406315127535696094236581894),(937,262474119257666047147497807878),(938,2679079),(941,3023177),(942,3481929),(943,106390158108042179981795401),(945,4685981958111276752969),(946,124826092304153396034289690),(947,14610298737421724516418),(948,218259904036963),(949,138554573168781),(950,1878068121400131634),(951,11363649242107862130708),(952,1544801748974714930),(953,3318109),(954,136901412175926),(956,3449175),(958,3514711),(960,80273342496875),(961,756685010740740136),(964,8052884161770641888638880475922436),(965,1026900988382969956),(967,38388006967749042118574128),(968,900800198816596040),(973,3514721),(974,1134987379439861884),(976,1143994578694602878),(977,1080944183911415920),(978,963850593599782998),(980,3416421),(981,3449189),(982,3481957),(985,255046176679795866753950859272),(987,3449191),(988,3481959),(993,2271899778577775274351287710793772),(997,819735405523927094),(1003,3481969),(1004,1035908187637710950),(1007,13245226163519336554518),(1008,684627416702812184),(1009,1008886589873487968),(1010,810728206269186100),(1011,1040432681274671254),(1012,107605761626495690282967060),(1013,8892375604550803497161),(1014,13134568224770857803817),(1015,6789090952341408063623),(1017,1715933587817988144),(1018,51177427936563469212387987540404125700),(1023,1724940787072729168),(1024,51177427936563469212387987541813526534),(1031,136354073264332),(1035,7268841412844082880644),(1041,13577366650333441073200),(1046,136901480063111),(1051,140204444549301),(1052,8560329705973257527462),(1059,32644723813294625893433412),(1064,9187550532977523703905),(1066,9224493560170953719986),(1068,1540282755446136851),(1070,115759333124481663594061846),(1072,1459221261091119108),(1073,140204712763580),(1075,14093884498193632993367),(1077,11437553313092724973609),(1079,132503433552034),(1081,125908712800453),(1083,4612235513113841639501),(1085,12617965721),(1086,1107988325019869350),(1088,1085468127524167842),(1090,936828446482432135),(1092,138003474841748),(1097,8486403092793753395252),(1104,107599010140683813456879657),(1111,983027757818548728225922727940),(1118,2150098843603716468584700197396484),(1123,1491011),(1124,1337631218984419376),(1131,419248647526212502388084480795719975976966),(1137,34156139337704901708029969),(1139,9408970012502665863330),(1141,14021128846212858257453),(1142,9298185895992430764099),(1143,11364311342172256772116),(1145,1148557005549920418),(1146,139100570271889),(1148,138003474448453),(1150,136349240836228),(1151,14020097521898996146236),(1152,12101573072442572177416),(1154,11437373169107428777991),(1160,8376949633909195151582347344945156),(1169,17614096554156082120614521895129235460),(1177,1062975421308903557),(1183,1387177408666705956),(1189,51177813416250324855320107964411707408),(1195,14093884496543895789647),(1197,990900232534524037),(1199,15100969012),(1201,97925795618181276881854485),(1208,12618036868861838114889),(1209,12618036870511105556559),(1210,139105000063164),(1211,828746454008922135),(1212,1720444885033271358),(1213,1720444882952806462),(1214,3023205),(1215,108313439240333),(1216,3383639),(1217,2810185),(1218,1481735960290443286),(1219,3383607),(1220,3416445),(1221,1589839396126556220),(1222,37783433354953239219109968),(1223,131401304367238),(1224,14093884498193834369086),(1225,13023973324872827199510),(1226,1540282755446104086),(1227,1396149973036736534),(1228,140204713017564),(1229,3383679),(1230,3137917),(1231,3121521),(1232,37783433377478385121067088),(1233,8707854093673433104436),(1234,15100739608),(1235,1612349146651205702),(1236,136901277843508),(1237,12080185396),(1238,589848),(1239,136899398795288),(1240,140204712886460),(1241,9408924941870836269201),(1242,38387896287284599256899625),(1243,215420307399717210549720915988),(1244,1148519072331612310),(1245,12415467544),(1246,115465033918161135642271766),(1247,68916889267324277317238932),(1248,140204713017532),(1249,68623971425745345577507974570825662468),(1250,136905774579798),(1251,38388006967750141026107440),(1252,1139543212245614780),(1253,139104060145843),(1254,101167352111254),(1255,262470492037476332793191841836),(1256,103366442524819),(1257,10920927384338228887560),(1258,2150190453584585897409895756611588),(1259,3416373),(1260,9150490364358582894632),(1261,120959433859220),(1262,463918594066161671),(1263,3383655),(1264,12618144960200965808201),(1265,1720444883154198590),(1266,1607841698397339686),(1267,9335052421375286984858),(1268,7305586271207541497895),(1269,140202833264782),(1270,8892235968219517862024),(1271,1391642524783001622),(1272,3121461),(1273,277331515939669825596911108140),(1274,1391681012522254396),(1275,13503584176538181550119),(1276,103366442475687),(1277,2531625),(1278,628941247698870792181978898568),(1279,9371954913422083276942),(1280,1044961022799585444),(1281,13540387581146570522690),(1282,2271904730338006202848682145497134),(1283,14020088513050473963580),(1284,1499283),(1285,3449161),(1286,29319919527915765965029384),(1287,38387896201690914952200230),(1288,14899331095),(1289,9335133490566693093524),(1290,15237433991081509568534),(1291,76171182117838041390874820),(1292,28412966863738020437475350),(1293,37783433377471237355864141),(1294,1878069772278267964),(1295,1387141674270367780),(1296,74357424237336549335089320),(1297,1711471770639220844),(1298,12618144956902162448454),(1299,136351925542928),(1300,9335097462319832735945),(1301,1396149973036736550),(1302,2695479),(1303,1661881595122647120),(1304,1724931989905834064),(1305,2810167),(1306,10920927384338698674214),(1307,11437373172956055117849),(1308,1441853),(1309,76171219038349435975893196),(1310,616568497283720817802066059390),(1311,277332120402588641210264829996),(1312,1148555905367113890),(1313,28412966809694825110355993),(1314,136901412061238),(1315,120960977436820),(1316,76171219038349435975631020),(1317,136900472537128),(1318,3514697),(1319,279803768023152502811975254024),(1320,1720444882952609847),(1321,14899699862),(1322,99135717629532080812924953),(1323,14020088513049064480837),(1324,140204713099486),(1325,1121499673590669476),(1326,1107986675685277735),(1327,15237573608719084118071),(1328,12101573072442572193800),(1329,99136086609449551411879961),(1330,120958897053836),(1331,1711498158918287452),(1332,13208364209366475923529),(1333,940942028867029695485570678852),(1334,103915996954786),(1335,1126021967399051474),(1336,140202498285778),(1337,1391626030229389320),(1338,2072826),(1339,1121499673590669445),(1340,828761849185280148),(1341,139654687866966),(1342,2695449),(1343,900799097895395409),(1344,9150575955842388140183),(1345,756683907134595081),(1346,9335097462319832473764),(1347,139654687866952),(1348,1121527164602982598),(1349,1126003273486491802),(1350,140204713099502),(1351,1121513967375269942),(1352,1764750391388116592179034271719444),(1353,27179876368),(1354,756683908745330713),(1355,1044961022799282309),(1356,14765490323),(1357,936845489248256009),(1358,936845491127328910),(1359,9371909852130196578344),(1360,12101424440460393652249),(1361,1477295585937137734),(1362,14020088513050473963612),(1363,14020088513050473570349),(1364,136905304703072),(1365,138555176222816),(1366,139654687866976),(1367,1144046262788087982),(1368,8560320698774472663204),(1369,1044961022799618212),(1370,1661854653530554376),(1371,1603340847750209572),(1372,102266460979345),(1373,1085498367650930864),(1374,10920801280799883444249),(1375,1612349146651058246),(1376,15237506057473788264470),(1377,101167217787025),(1378,12101573059248230899720),(1379,140201625510042),(1380,14093884496544566927454),(1381,1022569606016082725675769102377),(1382,1121523316177813670),(1383,1080995314557845648),(1384,1607853794636169276),(1385,3657466509065925752195006043365936717879115780),(1386,28412966863738020437499911),(1387,12685000866),(1388,140204511772897),(1389,4169450589554852831249),(1390,314470321470415540720478142508),(1391,990895283725705364),(1392,14647012062339038109700),(1393,15237474527328594370598),(1394,12618036865012607426579),(1395,1499317),(1396,30527590802285351592599560),(1397,4685981949314176983088),(1398,16174743714),(1399,13208440781556264263750),(1400,14899536007),(1401,136905708339381),(1402,139100771729555),(1403,1071953480082833553),(1404,9076843046387409543207),(1405,1040432681274720431),(1406,137451571470514),(1407,139104060448956),(1408,1148519072331612326),(1409,13135072653769861390372),(1410,120958897053844),(1411,1139548160853319868),(1412,8855401035659521876039),(1413,37783433377477283730128944),(1414,37783433377477284535599152),(1415,140204243271907),(1416,1022420481855627428),(1417,1477288985042165768),(1418,12101573059248096681992),(1419,1022418282630906004),(1420,1148555360443179183),(1421,1085495069048594558),(1422,38388006967749041380261936),(1423,8449626707038779580580),(1424,500950148459655933253255014664144809173009),(1425,132503500660898),(1426,8523224525002509566087),(1427,13208364209365737611302),(1428,999893686149103761),(1429,936845489248206983),(1430,8449437547608159715461),(1431,9076874545743393079471),(1432,1661872247864344584),(1433,314470925933311835585707646984),(1434,1612349146651205670),(1435,1022594089789506730268404990039),(1436,13577375657532561612848),(1437,990895283188695173),(1438,108202661339699891323461673),(1439,8855121781692070961176),(1440,9408879922918737887377),(1441,9408947495607328972962),(1442,792725353370058887),(1443,8855337954475728314409),(1444,136905372393641),(1445,1139540462862303411),(1446,195720251220004),(1447,9408947493954437701798),(1448,74357830281905344760897734),(1449,28412966854740718129430536),(1450,1720444885033402430),(1451,9408947495606255190178),(1452,1130533264211607716),(1453,9335115476717939490980),(1454,9408947485157673500834),(1455,16980050101),(1456,13577312605488041173069),(1457,30528992813381748808515604),(1458,137451571470517),(1459,4685981958111478079561),(1460,1396146124343336982),(1461,11437229051170506792998),(1462,936862533758886028),(1463,122055858200711),(1464,13208332681418425950249),(1465,17114710111),(1466,16644759624),(1467,1117010912671965265),(1468,75264081708555524902273188),(1469,3456759802610970293228846808983953707041439748),(1470,1148557009845076156),(1471,136354408882380),(1472,13208440776058035019846),(1473,11363649245956488470569),(1474,1144034165945630846),(1475,936859235224002693),(1476,936859235224002695),(1477,8043699260974079025285),(1478,792728651904958600),(1479,118209782390934),(1480,13208364209366677250121),(1481,13134644792563942072388),(1482,68916889186249586876154004),(1483,8412706204991721275573),(1484,208915598762076),(1485,4686022490505305563183),(1486,1711436584052031547),(1487,9150521919795161612433),(1488,936845489248256133),(1489,84628017435285879810891796),(1490,1026940575633997924),(1491,1540282755445891091),(1492,139100503318676),(1493,1459210814321369092),(1494,1603340847884836932),(1495,267918644973839529901292241562628523247377052640264196),(1496,118209782366374),(1497,484618917284410936155224662267531169546244),(1498,210015244607582),(1499,140203907670238),(1500,120960709066900),(1501,12101424440460527869977),(1502,14020088513049668231213),(1503,114861087508179586625601596),(1504,12101501004952929615880),(1505,4989928379747691696418005302566985),(1506,1333088032240345093),(1507,140204377366732),(1508,9297974246605583335548),(1509,120960373522613),(1510,120960709066933),(1511,1148553160883421307),(1512,819752446477123600),(1513,140204712779959),(1514,14093884496543492988990),(1515,1720444884026376251),(1516,1085481321462112396),(1517,1085494518219399313),(1518,1148553161084747938),(1519,1144051206965936152),(1520,981902380337037398),(1521,1148553160883462366),(1522,1108007568553853078),(1523,12101519016052702519301),(1524,10920936392636995239944),(1525,16174776465),(1526,1603336999258267693),(1527,13134536697922923634724),(1528,945862059296734858826667008094),(1529,5132058769069541985837987443212450),(1530,1148555359436914863),(1531,1117015866313211991),(1532,2941239),(1533,1914052384171261960),(1534,13577366650332836921392),(1535,132503634845858),(1536,101167217803412),(1537,38388006945224996063772752),(1538,131956228079728),(1539,1711436585126035547),(1540,609136625549358428175966994566),(1541,1720444885033402462),(1542,990904630581035153),(1543,936845491261546636),(1544,828761849185288354),(1545,792713258406576263),(1546,99136086627477144262221829),(1547,136901412257846),(1548,1507509),(1549,1144046262788169902),(1550,1148557009845264607),(1551,9408961004756541432034),(1552,101167352037399),(1553,103369946803080334246723623),(1554,38388006967749042118557776),(1555,1148550411634647175),(1556,139104395657378),(1557,1148550411634221218),(1558,1540298698834763798),(1559,96217603424401),(1560,13208377720165357969481),(1561,14093884491596093440062),(1562,9335178522162772713645),(1563,103366442459281),(1564,8892375604550803300525),(1565,136904768807096),(1566,136905372786872),(1567,15033639008),(1568,16980517026),(1569,1121531563320582328),(1570,828746454143213701),(1571,1121526065091354820),(1572,911199133069738041490151178309),(1573,824251100920053800),(1574,12618036868861838041110),(1575,38388006967746293205270608),(1576,124826276812127629019258942),(1577,12349358225),(1578,2089213),(1579,1657421977235603564),(1580,1121527164602982497),(1581,136904701681848),(1582,14093884491595489370191),(1583,465523892125557326400555437718122614956036),(1584,1148557005818364077),(1585,33249260510085932839911446),(1586,846778996876394641),(1587,3800421130838347137049),(1588,38387896287284599861264464),(1589,140202632216738),(1590,140204713124062),(1591,314470925933311835585707712529),(1592,12101573059248096747537),(1593,1855527031841275912),(1594,38387896273771052065546287),(1595,1031425481885761669),(1596,1603340847884836900),(1597,1004423673317326988),(1598,12617964804669589348377),(1599,9224480049372071608498),(1600,63475687685751986537701670216299954228),(1601,846761402274291845),(1602,140203907596463),(1603,9408920463559774978198),(1604,1085491220154384529),(1605,123708951093398),(1606,140203706294479),(1607,70126147164355531113824388),(1608,819734303528632345),(1609,76473745654669071571763384),(1610,17114710241),(1611,17114734799),(1612,140204712960173),(1613,9150634525732254580777),(1614,1855516035382657044),(1615,36875853429412795251048468),(1616,1121499673456427156),(1617,38387195256937462955900969),(1618,1080973868241920017),(1619,5152341178370962201361577613508743),(1620,9076838537839242788999),(1621,34156213174253781957345348),(1622,71637304344289428509073540),(1623,215426352508498191853126098952),(1624,9408970018003512787175),(1625,140204511797470),(1626,10920801280799883427865),(1627,70126147096801536703266948),(1628,1387141674270367764),(1629,15101313232),(1630,120958427021460),(1631,140202833838288),(1632,132506252460237),(1633,17114472655),(1634,1135039063399170237),(1635,60450460408816211336028227),(1636,1121531563320213673),(1637,936861434247258248),(1638,1085480221950484616),(1639,1657454962584191024),(1640,1139547610426015831),(1641,262474118076966323544475885574),(1642,135252279746723),(1643,77078245453459833969107097),(1644,11363757328498919055401),(1645,1044961022799282325),(1646,103374594981762691779313686),(1647,1144046262788145329),(1648,1657386790648406055),(1649,1040432681274720422),(1650,1148550411634647238),(1651,34714098371530974360876913147404806476809793323014),(1652,2576128490155799620174094440783916),(1653,887308094182588581),(1654,139103456428220),(1655,76473745681695617137934504),(1656,75868803088981791937560744),(1657,15385071001762416369684),(1658,101167217918116),(1659,136901480063140),(1660,311994441502579288907440308268),(1661,99516138307731),(1662,15237433991081979469849),(1663,14020088513049064284205),(1664,8449626711987856973988),(1665,131957436235919),(1666,1130538758749741231),(1667,2150098843603716459575852614696964),(1668,31133566520765789206003734),(1669,131957302001805),(1670,40878608940755437874414784485063458950),(1671,609136625549358436973267959942),(1672,14093884491596093415511),(1673,8560320675683117465733),(1674,279808000370424893023302664236),(1675,77078097870495646521802902),(1676,2576128491667288936085707345477676),(1677,1657456062096048208),(1678,8302016714654820188293),(1679,1507389),(1680,33249260523574189116170278),(1681,124809335308436),(1682,136900472651816),(1683,1031445275041407124),(1684,16710811672),(1685,136905304703000),(1686,252559716987521837668862312452),(1687,262463237744553761983627837444),(1688,13208332681418627137543),(1689,8412679160296561352741),(1690,5152328797761643523430703074508974),(1691,8892402627796626940069),(1692,136905774579814),(1693,1008926177124515936),(1694,2150150844642001512495151921020932),(1695,130881457479341079802462230),(1696,93094114090236391240957972),(1697,9335174030110903541857),(1698,130306893258900),(1699,32040076413534073967444034),(1700,1941677),(1701,119687567288493311217205314),(1702,9187519006130528878756),(1703,10920927384338698674184),(1704,119988322751631005075972102),(1705,11437445230550093045801),(1706,1711436585125765173),(1707,517249969098023311461261407400700556984364),(1708,12101519029247312207942),(1709,14093884498193834369118),(1710,16980574449),(1711,1117002668414541833),(1712,262474118076930293647676858374),(1713,1612356293946564646),(1714,115465624213973144219402278),(1715,124825391327875845084078121),(1716,13577312588992816218159),(1717,14647106643980540108804),(1718,13577312588992682000429),(1719,12987016787982040137801),(1720,10330568516986596392967),(1721,1657456611449118793),(1722,123625283051928447866822660),(1723,732949363068065805943653335046),(1724,10920981420936351916049),(1725,140204511731943),(1726,1765480327390117934),(1727,202326246514768),(1728,12550586510),(1729,4575269945379467411500),(1730,100616455266454),(1731,1148518522240049302),(1732,74357498236005667501957255),(1733,1333091880732368901),(1734,7305658334849832984711),(1735,123315119627687931564097602),(1736,74357719601440902302277839),(1737,7305658333200229924999),(1738,1720444882952626235),(1739,262474421489161483201370275844),(1740,14610330271413866733609),(1741,9408965512753544028310),(1742,140204511576247),(1743,13208364209364596613161),(1744,9335183037310225391812),(1745,1085497268072390852),(1746,626467786025566774630070681732),(1747,7464832944337904382840132212473897),(1748,9076834013346746745000),(1749,1126035161941237938),(1750,981897982156128310),(1751,1139532215585407016),(1752,12349415586),(1753,16711999657),(1754,7231862348606625349765),(1755,1387176309222187044),(1756,114859316620739711664037924),(1757,1085468677548433570),(1758,15053110678729783885870),(1759,13134644792563807584292),(1760,792729751416569992),(1761,9335043388883439091857),(1762,9335097462319832858797),(1763,1148519072331612183),(1764,13577312601638340788271),(1765,14899421331),(1766,1008906931979452512),(1767,14093884496544566591535),(1768,1085491220154384591),(1769,999894786331918486),(1770,115465993148859566883962927),(1771,136905708314793),(1772,2072760),(1773,12101482989454908506180),(1774,132503769137314),(1775,136351724003460),(1776,616563963369094323334083297414),(1777,628947897750361596845895303334),(1778,99136086609449548123275269),(1779,1080995317645295770),(1780,12655038453846748413990),(1781,1044962122512277637),(1782,7896026202252887867529),(1783,74357830281905344559308966),(1784,136354543149262),(1785,1117016417277452433),(1786,1148517422460141730),(1787,13614192578987347722262),(1788,136354543165644),(1789,136349106315289),(1790,9150521906048984481808),(1791,4685981949314176983048),(1792,1139536614571491490),(1793,623994323909329235073576566948),(1794,13577312605488510509093),(1795,41377211416042006888446679762555158665),(1796,14093884496541143916583),(1797,1117014767204663446),(1798,9150657044827889516646),(1799,12654826762671814287367),(1800,1085493418036633764),(1801,1148554259522642124),(1802,1148554810351878313),(1803,8621046651157975999391358970568708),(1804,1860096053819924562),(1805,63477573957288180182837350397078986774),(1806,876630),(1807,38387453520385335926317078),(1808,1121476580557750344),(1809,1112516666678870180),(1810,1603372184301789285),(1811,1135007721545826428),(1812,314470925933311839435676106760),(1813,4649056922774018555943),(1814,421971072473048145111643598972307040837654),(1815,8276094662233603991441755194736706),(1816,279805582297442758076450619465),(1817,120960977109132),(1818,1148557009911996578),(1819,38085775481295445602770983),(1820,101166882341026),(1821,1044936280432255139),(1822,4706083584322330994628697534021797),(1823,74357461319992925010387087),(1824,932355635596632200),(1825,1481746407194722384),(1826,138000991568022),(1827,1148557008704086178),(1828,120956212314173),(1829,1747451636101980164),(1830,4575269946479180365861),(1831,12101501001654192971784),(1832,628948804444721803116825395297),(1833,3984960646211910934569),(1834,26297162171439285639913479),(1835,846767449990922373),(1836,963883583378350223),(1837,1121531559427850390),(1838,12101573059248096878609),(1839,17114833116),(1840,99136086609449551411879953),(1841,140204713099471),(1842,125356674416656),(1843,49183728018801218013165088064927760390),(1844,609139345595369913512967340194),(1845,74357424255351497935962280),(1846,136901613240372),(1847,9187523510829667180641),(1848,1080995317645164711),(1849,13134536697924534214661),(1850,3800421130838347161625),(1851,9224457507731011936418),(1852,837764099563708551),(1853,74357498236005667501695111),(1854,37783470270965980770877486),(1855,12282355865),(1856,981897982156275784),(1857,9335137994713928704162),(1858,12618144956902162350131),(1859,8892407130847169839230),(1860,9150575965740274655380),(1861,596758434119231254397359390888),(1862,810742502202318983),(1863,71335183677961894102442152),(1864,9408979023553634287790),(1865,15348082927576656674823),(1866,3800421132487614603289),(1867,135804451586196),(1868,1878069771338743868),(1869,123314344747334449559576642),(1870,3431418694817707868166),(1871,61146779985817524438604509915531132972),(1872,14899962006),(1873,11363433067675876753413),(1874,1139543209158131865),(1875,124806919282863),(1876,1148554809681158351),(1877,1013431976714690705),(1878,1117016417411662028),(1879,3023159),(1880,17046683720),(1881,17047494782),(1882,136902620217416),(1883,136901278040116),(1884,13429734148748914237484),(1885,12617996332616565071879),(1886,16644644960),(1887,136900472733736),(1888,1040442027123286151),(1889,9335137996365947961512),(1890,540419908405385789073630399235132445892629),(1892,2072812),(1893,1148557008704340130),(1895,120958896709765),(1896,1139531664621584529),(1897,122059683446929),(1898,123708950888593),(1899,127008962584740),(1900,932341889956454536),(1901,589329584920738304981307015302),(1902,1130524462682316933),(1903,12282364057),(1904,1026935627428962436),(1905,1387141674538803220),(1906,6936804533564043706513),(1907,15089733919008555704326),(1908,1022608598670229528097451335705),(1909,1400689311288639550),(1910,1855614445700350032),(1911,1044961022799651021),(1912,1116993873530069017),(1913,594281345004146902877802709192),(1914,8227819876156455968841),(1916,139099496235048),(1917,1108012514208530567),(1918,12618036868861837647879),(1919,15237506057473787895815),(1920,124825649622825273462874167),(1921,609138438975003871660595593416),(1922,72241877799447149084442760),(1923,609138438975003871658447847592),(1924,16577429691),(1925,139104328908948),(1926,139104328908821),(1927,140202833543330),(1928,137455463973027),(1929,1148555359034237111),(1930,15101247574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd02763c5d318c5 0x6d46844ecd95ae 0xefc1f18d349def 0x26de14789b69a6b) (w 0x3c5e0c181870ab9 0x38ea647c577191d 0x11747884e3b850a 0x60c7288acc9e23)) (q (w 0x2fe459e4e51842a 0x12844414f199aa6 0x3a463248e909e37 0x20ba78dcf1b105d) (w 0x19c47884f1d8942 0x60c0078d0e9e23 0xf6c6ed4d0f830e 0x3c463298f109bb7))) (q (q (w 0x61c0c085bd0a7d 0x104c20b8d169e3f 0x280268bc16d0ca6 0x3c860c381810af2) (w 0x2b022cfc42f0b3d 0xd12610c5d51842 0x6045594f238512 0x2ace29d85cf030e)) (q (w 0x3c009800911f9 0x3c9e24687a49e4b 0x2ec2794c48d1e49 0x222a795c183030a) (w 0x338c58087d916ce 0x3c00481850026 0x3cae79588690306 0x3cae79582e31e49)))) (q (q (q (w 0x1f2a796c3790905 0x3c00480131e56 0x192c68d85609e57 0x346e21581870306) (w 0x1d9c43a85a911fa 0xddc1bf83790fa6 0x120c45787a908ae 0x240098bb308fe)) (q (w 0x217e43c885f001e 0x101c53084131535 0x346c00b8377073a 0x169c309825f04d2) (w 0x37843c1832f110e 0x60c00780090026 0x11d4215839f030e 0x1dec3eb875d0a52))) (q (q (w 0xbc40fe48799106 0xea4429801700b2 0x3c6c1bf8b3d02e2 0x2400988790fb2) (w 0x10ac0c18181001e 0x220c3bd87b90eba 0x378444141fd9e56 0x61c0c1800f065e)) (q (w 0x1f4c68d487988ea 0x169c29588830f52 0xd8443a8879110e 0x217c315837706fe) (w 0x14a40fe847f0906 0x3aa41ce41fd873e 0x60c0078e51159a 0xa0c1788b7890bf))))) (q (q (q (q (w 0x5c473a801710a6 0x217c3ec8f1b06fe 0x3c00480130c0a 0x3cac1cf81830302) (w 0x60e0fe887108ea 0x61c0c0820f1565 0x4c0c188fc830f 0xcba0c1c00f0012)) (q (w 0x11d44418db310be 0x60c0818f1c83fb 0x2400988fd1e56 0x2c4c5dc4183801e) (w 0x9aa107c0db0252 0x60c79345938b26 0x220c00780130012 0xfae19583ea8307))) (q (q (w 0x343a42fcf290f49 0xc3c43a83410cbe 0x26244ef8a071722 0x198c30587d30fa2) (w 0x19243558cb30ba6 0x123443484ef1116 0x60c273842b073e 0x24009878b0b4e)) (q (w 0x4c47e8887001e 0x23f2438c00f0012 0x21e63d28875891a 0x2a6e00780090026) (w 0x1f643c18e951e35 0x2a6c44185650afe 0x3cac00780090026 0x61e3028871030e)))) (q (q (q (w 0x217e44584ef10bd 0x21a40fe8e911105 0x2f5a0fec2151e22 0x7f442f48718666) (w 0x18141cf8183030e 0x60e00780090026 0x301a0c3c74f06c5 0x2adc22d41fd8986)) (q (w 0x116e0cb89d70f52 0x60c42fc49d10c9 0x385c39341839e4a 0x21b254dc28f0e42) (w 0x34ba0c1c1830932 0xbec5bd486d81ba 0x6040c28cf485f7 0x60c47e418190ae))) (q (q (w 0x60e00780130012 0x1aec22b84f31d75 0x1dcc06f80dd098e 0x1dce1548dbe830b) (w 0x16943b58e490d09 0x2ade08f8b289567 0x1802589cc31139d 0x2ca62ae855704b2)) (q (w 0xa446cc805d1aa1 0x1dbc51a81ed0526 0x202c6b2405d8322 0x2de639987370f72) (w 0x1aac1a288e70681 0x2e46049815691cf 0x36da603c49d11f9 0x30c65538313032a)))))) (q (q (q (q (q (w 0xf1c1e68c071d01 0x2f2a603c1830782 0x20dc5944bcb8982 0xd64302864b0ae6) (w 0x33d60c183c706aa 0x2ebe4c089df175d 0x1e9c3458bed0629 0x27740e08baf0fe2)) (q (w 0xd841ae810318ce 0x169c291842b108e 0xc561538bcb06fe 0xc54423c4991a75) (w 0xd2441b857f0f16 0x1f8467a87d9180e 0xf1c43a8be10942 0xd5c3c083cd0782))) (q (q (w 0xc563ce818306a6 0xc543d08b67108d 0x2f846038cf50fb2 0xf341e083c710ea) (w 0xc561768b5f0306 0xc541a4cae70f95 0x5c45618016862b 0xd541ac8c090cbe)) (q (w 0x34ec25087e1062a 0xf341e083c70932 0x6ba423c64b0306 0x29e410b8b2f0d46) (w 0x192c07a8cf71822 0xd54423829905ba 0xd22423c183062a 0x211c3ec837f1cea)))) (q (q (q (w 0x21d45f084a10fc2 0x60c1e683c1078e 0xc5618a8783180e 0xd260d585cf0a7d) (w 0x14fc423c23915bd 0x8c458f4a799a8a 0x2c7e178834495bf 0x1f840b880170506)) (q (w 0xf1c24c8d3b0942 0x2ebe0c183cd0782 0x197c5e5cd1f0225 0x15943c5832f0f3a) (w 0x2d9c3ec864b1652 0xd541ac86050f42 0x1e0c18a87e5073e 0x34ec43a8be1175e))) (q (q (w 0xf341e083c70932 0x399a67acc070306 0x274c530860b0a8a 0x1f4c0378d711746) (w 0x1f8436f87070eb2 0x1e0406d80ef19e6 0x34ec215887517c2 0xf341e083c70932)) (q (w 0x1f940c88c070306 0x15165d78783062a 0x1c6c1bc837f1b79 0x1f4c3078a610c16) (w 0xad403787070eb2 0x11cc25084c10fc2 0x44c18983110a8a 0x2f841ab83530f02))))) (q (q (q (q (w 0x126469d842b10ea 0x60c1e683c1078e 0x64467a8699180e 0x2ebc3c183150fca) (w 0xb8c5a745458b4e 0x12843f08e750f96 0x1f642ff81dd06fe 0x285c1a48565041a)) (q (w 0x181433f8545174a 0x21d45f0835306b2 0x1e0c67a8649180e 0xf1c1e08315175e) (w 0xa921a4c183079a 0x159474882171c6a 0xcbc3388da50c8e 0x33d432483490f3a))) (q (q (w 0xd643028315175e 0x21d45f0835706a6 0x60c1e683c1078e 0x29a218acc07073e) (w 0x37544e743498baa 0xf3656f8342878f 0x120218ac31511f9 0xb6c59645458c4e)) (q (w 0x1184185460f8532 0x19dc6d5478199f6 0x1f962ed8c0a8f07 0x12596c49d065d) (w 0x1dc4424b4f81ba 0x275c4c48db8910b 0x2ebe3128686974b 0x1adc0818d4b08fd)))) (q (q (q (w 0x3b9415b40e181c2 0x5c441582eb01ea 0x213c24c893b1116 0x33d61ca8b50980f) (w 0x33ee4a98e951231 0x23142508323180d 0x6f43654c0792da 0x346e2d382b48d97)) (q (w 0xcfa548c28f1521 0x254c74a88df05c6 0x8c411e8239188e 0xcc23781b10356) (w 0x2464246892b054e 0x34be454884f093a 0x1036060840d0171 0x103469dc1711055))) (q (q (w 0x213c26884e10016 0x6b40d880290462 0x126449d82a70d5a 0x193c1718c428363) (w 0x222c1718c529a8b 0x149c7438a169aa3 0x237a6b2cc590aca 0x35944a98e951aa2)) (q (w 0x134427081711056 0x24ec23581b109c6 0x2464246892b0932 0x6c6454884f093a) (w 0x3a5446f82e31b51 0x191422f8d6512a6 0x213c45484730c6e 0x1234495849d1232))))))) (q (q (q (q (q (q (w 0x35444238cea9aa3 0x16fc29c48479276 0x9cc56b4ceb8aee 0x238c4158ecf0182) (w 0x3bcc014802f0b4a 0x6244458cb70a72 0x32de45489691276 0x254c74a8da911bd)) (q (w 0x33ac65b865f0aca 0x11cc69186370c8a 0x22a442383bf06de 0x24ac24e8919109e) (w 0x8e40af4847891a 0x211c35681ad0473 0x6c46978499054e 0x1c3c6bc882a8d5b))) (q (q (w 0x2984171876111ea 0x25a474a837f11be 0x86419782b312a6 0x24ac03781b10d5a) (w 0x24ec24e848d1232 0x624445884f0932 0x6c645482a712da 0x1ab60de837f0a95)) (q (w 0x6c64b684a10361 0x1a0a423c4a112d9 0x26043fe88f58a8a 0x314a65bc7210d92) (w 0x222c0b8882b05e2 0x1caa556c84f155a 0x211c556472b95ae 0x281a0d8c96d0362)))) (q (q (q (w 0x1b243fc82ab0c52 0x169c63c87b10f5a 0x6c60d88c06955b 0x301e169829f043d) (w 0x30225f4c06f17d1 0x10340054d2f9cf6 0x2a6a8c4e109a2 0x341a6b2c4e109a2)) (q (w 0xf541b24d718622 0x35362938d4c9b4b 0x27926d4c50510e5 0x27962918331037a) (w 0x8744f283611535 0x116469e49e5851e 0x14bc3b681931a7b 0x9446c941938f52))) (q (q (w 0x94605089ff13fa 0x36de11282230561 0x149c69c8a3d1511 0x2a263258dd6947b) (w 0x26042518af90905 0x31245504af98206 0x39b457c87570fa2 0x192c61d8a89111a)) (q (w 0x174c21585650a4e 0x2b3c3534db998b2 0x36f666888b8959f 0x3e408181c91155) (w 0x22e4449852318c6 0x128419788330432 0x174c16b84dd093a 0x31b45468e6309ce))))) (q (q (q (q (w 0x22cc461864910ae 0xb5a0e4c8b7091a 0x16e216bc6491cc6 0x268c2e38c6d1cc6) (w 0x192434c81c905ae 0x2de466e41c99186 0x36f216bc1bd1bd2 0x310c26ec8bf16ce)) (q (w 0x230c4d581c9118a 0x22fc5b388b88b73 0xcbc5a484dc9127 0x724462864f0b72) (w 0x137646189ab073e 0x324c45b8ef70365 0x161441986350206 0x2d9c45f84a11992))) (q (q (w 0x13bc4d58cd11172 0x137445581c9118a 0x33bc44941b39186 0x6cc19785b919a2) (w 0x26ac1cf81c9118a 0x138c15941b39186 0x7244628b67117e 0x26ac1cf88c3065e)) (q (w 0x6cc17888c31b7a 0x6cc24688b28367 0x72622282768367 0x16720d9c1b31d6d) (w 0xd0a26ec8ab1cda 0x9d4301459d9446 0x320445b45b98c32 0x1e4c4c4899b154a)))) (q (q (q (w 0x6cc332875f0f2a 0x18660b888128c07 0x20ca449c98b0a35 0x314c40984a102e2) (w 0x215c4af88b51187 0x39cc5d948b59182 0x2b3424e88b71162 0x6f41bb862b1172)) (q (w 0x128c241847f036a 0x1e543c987a91302 0x257e08188bb115a 0xd8460a81930eb1) (w 0xde4313862b18be 0x120c4ca847f0376 0x64e08189810946 0x29841fc8a031b4d))) (q (q (w 0x169c0c987570fa2 0x3a5445c8db9116e 0x6cc45d88ad00de 0x146c26284c31352) (w 0x23044af81b30d32 0x64c21589aa8327 0xbcc41982f1111a 0x18620c9c8c11cda)) (q (w 0x2b5c5ae834304fa 0x22c474a88b90bee 0x64c27386ab093a 0xbc4446864910ae) (w 0x39b445982f31066 0x21420c9c8c1116a 0xd0a30cc649161e 0x34fc3f848b195ae)))))) (q (q (q (q (q (w 0x64c75b495f8ffa 0x16641a141939182 0x5fc615856b0a4e 0x3a544d4459990ae) (w 0x64c45f85991172 0xbcc4198e6d1166 0x230445a82f1111a 0x16662858bdc8327)) (q (w 0x64a440c881067d 0x188a0c9c8c1091a 0x10ac30545b98b72 0x26561428b1e916b) (w 0x36ec5e149a39182 0x13743278577116e 0x30f445c8e951156 0x20cc4d1888d10ae))) (q (q (w 0x123445984ef0942 0x13760c988c51182 0x2b5c19385ed1491 0x217642e89789157) (w 0x22ac45bc5ed18b1 0x204c144834315ae 0x197c74a88b902e2 0x22cc41984dd1cda)) (q (w 0x19fc42b848d0942 0x268c44688c10366 0x204e0a0816a89bb 0x2faa4d1c27515ad) (w 0x13744d549a9861e 0x280e133861289bb 0xcd467487d10afa 0x22e442e8ee90666)))) (q (q (q (w 0x40c6ff84c50986 0x22cc277860316ce 0x26ac215806f091a 0x39b432f888d1066) (w 0x22ec45682f105e6 0x23040d98193118a 0x230a0c9c4dd117e 0x64e460819310ae)) (q (w 0x21720d9c3790ae1 0x302a26ec4ef0206 0x1540fa46038ba6 0x3ada02ac5570ab2) (w 0x3a0a0c9c8c10326 0x33d20fac275063e 0x16fc6d148338cae 0x196c243485790e6))) (q (q (w 0x17c35b488d823e 0x47c0b448ad80ca 0x3394613839c9167 0x22ee6f386ae9173) (w 0x1aa245fc6531cc5 0x30dc3f348c18ca6 0x20ce2b188329187 0x146a34ec69d0d41)) (q (w 0x11ca462c4f1083a 0x26ae1b4846101d2 0xcda0a2c14508c9 0x1a84605824f1b2a) (w 0x119639d87450cca 0x38ca350c4d114dd 0xdc45dc474589a2 0x29be05080bc9447))))) (q (q (q (q (w 0x9cc55c8ad714c9 0x2a361b98bb894cb 0x2efa1cbc11d072d 0x2d3a587c7a91312) (w 0x18fc1684b1f81be 0x221621f88849693 0x5925a7cd811571 0xa7c09f82d9015a)) (q (w 0x2de600f836296bb 0xe4e32c83931b11 0xa6415b82cd0d7d 0x1afe0ea82d8859b) (w 0x1fac1ce4bbf8cb2 0x10445578119002a 0x3441c855905b2 0x11843238a410cf6))) (q (q (w 0x4c32c85270532 0xb323f5c211042e 0xc2c18387eb01d6 0x149c32c84610c8e) (w 0x3ac15d42cd8532 0x69429d823f060f 0xa6429381d5043e 0xb623f5c2cd0026)) (q (w 0x19643f582990196 0x14ec11f82ba982b 0x19cc00a423f834a 0x12ec1d64a299452) (w 0x34c1ce86471452 0x87c0bd8bbf0232 0x15642088c15047e 0x4c16687eb1072)))) (q (q (q (w 0xa642938659001a 0x21fc7908d0e81a7 0x14c16c417b8306 0xa642aa839d047f) (w 0x23f2166c5eb0cb2 0xd4a1d6c1d90352 0xeb225dc53d152e 0x15740ec84bb0612)) (q (w 0x5ec29380d3059a 0x6a425d42cd8cb2 0x15642ab81d906aa 0x19640bd80d30a4e) (w 0x155618a87a2875b 0x20e23d1c4bb0352 0x149c3d181d9047e 0x19640bd80d30532))) (q (q (w 0x8fe18488fc82f7 0x5ec166839306da 0x5ee0698527075a 0x34c25d81a9047d) (w 0xc2444140d38a4e 0xe6c6c440d381a6 0x149c0bd80d30cb2 0x5ee0c1887e81a7)) (q (w 0xa6432c86bf043d 0x60e069856302f6 0x60c0d2832d0575 0x196407582990f02) (w 0x3bea08ac1150a4e 0x69468041838cb2 0xb3614c8182847f 0xc262fa87830021)))))))) (q (q (q (q (q (q (q (w 0xb342aa80f70c1d 0x34e08a80d30ac6 0x14e208ac2e10679 0xdb62e582cd90e6) (w 0x21cc1668cad1a99 0x7121c9c5650a4e 0x28f21c4c3890eaa 0x43c3f743ad8aca)) (q (w 0xb1c0e282c88977 0x16dc1b083a2838b 0x165c39d83ff07f6 0xfec01d86b68b6f) (w 0x115c22c89cf0b6e 0x1f14605848308fa 0x1c6438d87151a32 0x302a01dc99b1302))) (q (q (w 0x5aa1fdc979049e 0x299406045b7827e 0x1afe58d817a8c1f 0x5ea3aacf1f02f5) (w 0x15a46f547819e42 0x1e8e71d817a8f07 0x5121d6c5430759 0x3dc68941458546)) (q (w 0x1f1633b8f1281ef 0x2d423f5c64f1cb5 0x117c35047ef8ac6 0x20e62868d168d43) (w 0x1a8a2ddc5950b75 0x10c1c446a38cb2 0x21fe2cb8a3e8713 0x321a1d0c28f0741)))) (q (q (q (w 0x177c70f4a2982f6 0x28fe1f68d34947b 0x5e2457c34d115d 0x3c5c5f9417987ae) (w 0x2d4607a8b949637 0x2eca3a8c9d70ea1 0x2ed4232434d869a 0x2c860f08b2088cb)) (q (w 0x1552044c2870111 0x13cc34e4b958016 0x2ece6c787cf077a 0x2efe33384ad0d0d) (w 0x1eac30982230a59 0x18ac3fc87d70fee 0x2fce16d82d08447 0x7aa60ac6651549))) (q (q (w 0xe643f74b6b96d6 0x192c2938ceb0022 0x221604a88848fdf 0x2d8a613c09302b9) (w 0x7b454d801f0036 0xa3c0de86b9143e 0x2bb261bc1910a46 0x348c29e4c4385c6)) (q (w 0x320618f897498db 0x93e125824f0a99 0x321e1d48da5074d 0x4aa649c5071d41) (w 0x1ac6388a7d94fa 0x2af439682ca995b 0x1dbc06f83a08597 0x1ee4385872f13ae))))) (q (q (q (q (w 0x332616483a18e66 0x1faa592c11b1649 0x133425f4cd181f2 0x5c441444bf8282) (w 0xe7402989fe899b 0x2abe55784111c7e 0xb5a66ec39d1811 0x22ea16bc10309de)) (q (w 0x2fba45dc6770282 0x34141454bef831a 0xd141a08233159e 0x2b3e2f486188467) (w 0x141e33b85070d51 0x55a672c18f0d79 0x50e05b8ab90286 0x2f32677c4a112d5))) (q (q (w 0xca46304cf589c6 0x9041f985d098c3 0x340627783fa8ba3 0x1d3638c874d1755) (w 0x34162ec81b90a91 0x2ecc1da855b15a5 0xde45e0455b8d7a 0x28865978a209783)) (q (w 0x18b431787df16e1 0x189c50e47df8d5a 0x3aa445c4a1d8f2a 0xa060498280965f) (w 0x1a0a689c5f704b9 0xf66262851b07b2 0x2e2614484471711 0x8ce6d88c530465)))) (q (q (q (w 0x22e2501c5af1405 0x130c50248b9992e 0x11c0ef4d1787b2 0x1844114859283bf) (w 0x4fc6324d358c16 0x1c3c5b54d3f82ae 0x37425b5c1b70e6e 0x222453a44fd89fa)) (q (w 0xc9619281929b03 0x2b5a52bc3db14ad 0x131458e4d8990d2 0x3ae0758bc89b1f) (w 0x30e25e4c49d122d 0x2bda6cac5270ac6 0x9f41a14af78bda 0x19dc35443218642))) (q (q (w 0xccc3884da38ca2 0xd3214ac66d052a 0xaf2388c7a91302 0x370266dcb1119b6) (w 0x291a6d2cad714ca 0x12844204a4789a2 0x36e6286816a9b63 0x30be0a68c2f15ad)) (q (w 0x25ee4bd8c5d19d1 0x2b2262ec5b71571 0x5c44124aef95de 0x198466a854e9b77) (w 0x17c471c4dbd8caa 0x28844a6829f17fe 0x36f632a8cd51b7a 0x335412c8e690bfd)))))) (q (q (q (q (q (w 0x207a12cc6550a86 0xd126e0cd451e46 0x37046dd8dd19572 0x3e4631852302e2) (w 0x288414f8259059e 0x33546de854306fe 0x195420a85d309ce 0x28861758b2284b3)) (q (w 0x3b94650485f90be 0x244a591c0f50646 0x64c42f8dbd893a 0x1a6034839090bf) (w 0x370607980e90aa9 0x33226ebc48d1249 0x33644a54cc9837a 0x1c3c364817103e2))) (q (q (w 0x21ac16280689297 0x30dc0f685950452 0x394c65186b90742 0x1a60de828f0322) (w 0x241a114c8651885 0x5c440c42c5891a 0x1f0a35ccbeb0743 0x115c3428cd907b2)) (q (w 0x1fc43908793070a 0x40c50a8a431432 0x2384246890709de 0x6f4332828f121e) (w 0x1f0c18786b88f87 0x8a4465890d00d2 0x127444a885f1b7a 0xcee19d88aa8f87)))) (q (q (q (w 0x19fc43285290d72 0x185474746b98ada 0x17b456b83430c2b 0x1ae44858c590a4e) (w 0xa9c3e18c3d0ada 0x127442f8dbd10ca 0x1f0e2f483ac8d73 0xebc66186771d01)) (q (w 0x21945a186211576 0x2b5a455c5770c92 0x190c57e4b4390ca 0x9fc5ff86151482) (w 0x17c443282a70686 0x15dc45585f11686 0x22c213fc9191216 0x2432455c8650be2))) (q (q (w 0xc3c0bf821d1536 0x18c1d783430c76 0x2a6e14488ab051e 0x243439381bd17f5) (w 0x18ec187817f043a 0x64414783af0686 0x206414488ab1536 0x1ae413f891902e2)) (q (w 0x36f411488cb112a 0x36f44ca885f093a 0xa1419583468453 0x102c740427f85e2) (w 0x133c26f861b0c46 0x15dc76181f50b7a 0x9fc1628865065e 0x36f424e8229122e))))) (q (q (q (q (w 0x33644f88cfe8453 0x3ad411489ac84ff 0x12741624229893a 0x1ae61478cc8858b) (w 0x32e225fc4fb097d 0x8a44b2485f8622 0x2040488da490cb 0xb6e16d81929157)) (q (w 0x15521e5c2930795 0x39aa08cc1210232 0x21bc0c941219102 0x11c02282ce90df) (w 0x26560798b049103 0xcda54dcae70325 0x2b5c5824ae78e82 0x2132582c27517fe))) (q (q (w 0x1b5c5734b4399de 0x149c7018d4c95cf 0x2a725fdc1ab0aca 0x83460d8601082e) (w 0xdb61b68dac9837 0x2334664caf30431 0x159432584a1091a 0x36b6029816c99df)) (q (w 0xaaa491c0df1245 0x201436487791d0a 0xdb26dec8671016 0x19de42d8a410cee) (w 0x8441b682a51b55 0x3374006800717f6 0x33bc325849d0cee 0x3aa434c87c31512)))) (q (q (q (w 0x149c60b88510bee 0x8e21b6c48d0aca 0x14ec1e2868d08de 0x1a1426085a50a72) (w 0x22d446542398d0e 0x306a33bc681093a 0x205474783c51d16 0x1a0c20d81710b4a)) (q (w 0x20243cd86650c9a 0x174c43388031312 0x2fac40a468d91be 0x19dc46c87c382e2) (w 0x8e441a830f0d1a 0x1f5c3328a8905e6 0x219c4018989100e 0x159429388510ba6))) (q (q (w 0x316c60b836d11be 0x8e63ba8cef11ba 0xdb611c8565106d 0x174c2158c491201) (w 0x19de2b2852710a2 0x29b410f829b1941 0x19dc46c85ed1872 0x20144038a0b0fae)) (q (w 0x1bc1b688df10ce 0x3d441a88cb119a 0x216c250849d091a 0x21442e98cef11ba) (w 0x223c2b28527182e 0x66211cc2391512 0x21320ccc2ad01ba 0x102c225436d8942))))))) (q (q (q (q (q (q (w 0x1d743eb86768897 0x1a361718c5a8cef 0x8e227cc4f91b45 0x126448d42398d1a) (w 0x155415089b88d1b 0xc5240bc17b102e 0x240245acecf1532 0xd8406f845b0eb2)) (q (w 0x128441a4c3980ca 0x10c5318c169893 0x29344e9893f1cce 0x1ec43d7870f0d92) (w 0x23540c981910a5a 0xbac447806f0b4e 0x23246bc4cef91a2 0x10c53148c984d2))) (q (q (w 0x1c1c3ac89d31cce 0x273a6d1c19100de 0x37fc2778dab936a 0x379c18488de9bcf) (w 0x35406b809506ae 0x57c42888cd08e6 0x12341ad8ecf02b6 0x130426280db0cbe)) (q (w 0xad467987ed03fa 0xc4c6d187a91312 0x44c40a830f0622 0x64424c88cf11c6) (w 0x189429082eb0326 0x192c2a1806f19de 0x223c46a88c702f6 0x234446c85a71b66)))) (q (q (q (w 0x233206bca450472 0x2374246849d065e 0x31246d9823901ae 0x33be5e5888e81af) (w 0xc8c10d8c651921 0x86e4688cef0326 0x2372648c7ff10cd 0x1234466832f0436)) (q (w 0x5ec46784a1106a 0x127411c88d91b66 0x60a06bc49901ae 0x2c942aa421b8c8a) (w 0x2bec5368a7713a2 0x29de14c82dd02f6 0x320a2a7c54f1875 0x31942aa813f01e6))) (q (q (w 0x5c44128a090306 0x24d457d817b15ae 0x2c9669580d70932 0x139c2778cb312d1) (w 0x32cc12c83ae9877 0x2f0468b868684b3 0x1e6c3fe886707f6 0x1ca4364899b0eba)) (q (w 0x199415587210e4e 0xc3c6328dba9907 0x5ec12c89691906 0x1bc61d895511ee) (w 0x34ac45181911146 0x25042a1849d1226 0x18fc1468b2d12ce 0x64c49a8b25053e))))) (q (q (q (q (w 0x36cc06b849914ee 0x35c1718dd70472 0x23de5e08ad284b3 0x121a592c2e301ad) (w 0x123a1cac3950a12 0x38c0c9448f88ea 0x2c940b88e6481c7 0x7f447b4b2d8472)) (q (w 0x1ea44c48a4d169a 0x1c046bb87070e1a 0x1bc07e81010d76 0x3f4629881a81fb) (w 0x1234592817b0a86 0x10ac11c867f11da 0x6442d388e31872 0x86c23940fd84b2))) (q (q (w 0x130406d835b116a 0x1ea415a8cf31b7e 0x150c70e881b1b46 0x169c471848d01ae) (w 0x44c188830f0322 0x260c1a6421b84b2 0x14540fe80dd11ee 0x1ea44c482b519e6)) (q (w 0x1bc21581911b46 0x44c18885a71872 0x35fc4be8b4c8e03 0x23b407e821b0e02) (w 0x64411c85430cfe 0x20a207ec2590856 0xa9c138817118a6 0x10c733421b824a)))) (q (q (q (w 0xabc02e8a630522 0x1b844eb870b0eba 0x1bc0c8812b0dbe 0x387447289291e1a) (w 0x2c940bd85430436 0x9642468b2d01fa 0x3c2c494405d8472 0x1c2c4e940fd81b6)) (q (w 0xb3c3b781b50e4e 0x3e40378cd1051a 0x2c9406b805d024e 0x314c40c405d965a) (w 0x9c448b85a711c6 0x2cb40c8805d120e 0x2c9412c817b024a 0x20ea02ec2a7091a))) (q (q (w 0x2f2c1b6421b8942 0xa2a380cd29065e 0xcf4767815f046a 0x23b6079817b15ae) (w 0x36cc592805d0e01 0x1746d882590472 0xcba02ec49d0472 0x129e44b8219094e)) (q (w 0x130c4c083ff18bd 0x23fc4c687f1098a 0x153c54f88a90cca 0x169c448889f02f6) (w 0x20c444b88950856 0x312c26088ec8e03 0x19944618217131a 0x204454f88a918ca)))))) (q (q (q (q (q (w 0x20c40bd81710a9e 0x20c461c8701061e 0x127444a842b0942 0x129c45385a701ae) (w 0x964592848d054e 0x36cc11c805d1136 0x17453b819280bb 0xa64608405d81ae)) (q (w 0x20fa253c29915f6 0x5ec253454f8942 0x35e45498718894f 0x1c060c8870709ca) (w 0x2bec3f588ed1b99 0x36fc1ad84730c8a 0x130406d88990322 0x1c043d482b519e6))) (q (q (w 0x24c408983130622 0x20fc24e89090322 0x129c0c988990942 0x9642d38db301ae) (w 0x126411c805d125a 0x864246891a84b3 0x129c25082591272 0xb8c24c805d01ae)) (q (w 0xb8c61e405d81ae 0x96646780d780ba 0x330426d809918f5 0x1242253c4bf0016) (w 0x5fe0bf85e90c76 0x237a12cc49904b1 0x96402e856b159e 0x2934739855a89b7)))) (q (q (q (w 0x1ea44c483cb1336 0x274c38387050e1a 0xde41c08451036a 0x1bc332854306ee) (w 0x5c45f783908ab7 0x1ea42728cb5127e 0x1dfc3bb870f0d92 0x2144290855b144a)) (q (w 0x231c02e856b0c0a 0x8e4468819111aa 0x334a2adc25909b6 0x274c49f803d177a) (w 0x26243bc84e5196a 0x200c402870f0d92 0xf603781911016 0xf443385d30ab5))) (q (q (w 0x8e446888d50a86 0x312426d866504b2 0x2bcc0c9403d8eea 0x1742b5803d0ab7) (w 0x192c2ad403d8c96 0x1f0a2adc05d0ad6 0x136c2778c83061e 0x96402e86050a86)) (q (w 0xf431788d5118e 0x1bc11c88d10322 0xf662487750ab6 0x291401e8db3111d) (w 0x12841768218807b 0x15ac3308239065e 0x237402e849d0c96 0xf606b8775007a))))) (q (q (q (q (w 0x8c1d5825f0df1 0x6e00d8d8b0802 0x176325856b15e5 0x124a06bc29d060d) (w 0x1f3c6d3423989d2 0xbac60042598e36 0x149c2b2853a860f 0x19a40898ab3128e)) (q (w 0x33640db8d070e7a 0x37406f896f0592 0x64c10c828f146e 0x1b244c48ba3060e) (w 0x1d843ac87370dca 0x11bc42781031542 0x126449d842b0942 0x6c44b082bf118e))) (q (q (w 0xf41ad849d1232 0x9bc0ff449392d2 0x36cc45444db839a 0x316452444938926) (w 0x156e2b5820d0bda 0x1be61478b6b1295 0xeac581842301c1 0x1d843bf87b100c2)) (q (w 0x2a4406e80df0df2 0x1bc15f88c70322 0x191c181834280c3 0x192c2ad821f0cf6) (w 0xdbc2e08e870c2a 0x251c29383ad0a76 0x11bc23488a900c2 0x36cc427896f1276)))) (q (q (q (w 0x12840c982190932 0x124c302856b15e6 0x2584445803d0c96 0xd6c24e89190362) (w 0x262453543ad94f6 0xeb2249c5a70f52 0x139412c43ad88d6 0xc4c18887070fa6)) (q (w 0x64c0c88113056a 0x169c4b082eb17be 0x2324629882a84b3 0x213c18381930322) (w 0xfdc12c84a108da 0x25bc5c2842b0b4e 0x138c26884e11276 0x22a4445854309b2))) (q (q (w 0x251c24e89191b66 0x13040d883ad1a9a 0x4fc55c834284b3 0xc3c06d882b02b6) (w 0x6440898a9111c6 0xc1a272c5a71116 0x1394183c19301ea 0x1264250893b109e)) (q (w 0x1234495832f12de 0x127448c803d04b2 0x6c41d68d4d128e 0x38212ccdb31152) (w 0x184581835d1caa 0x36c14782bf118e 0x1dfc54880df01ba 0x1bc0c886f90f62))))))))) (q (q (q (q (q (q (q (q (w 0x28ec21d8d3a80c3 0x13442708b851d0e 0x24ec197896f00c2 0x12645ef81931256) (w 0x15ac61e8af3091a 0x36cc454825912d2 0x24644b0803d0c96 0xeb46a68947093a)) (q (w 0x32c435740e18362 0x146c30584e70ba6 0x96632587950fa6 0x3244568a7d11ed) (w 0x352c1de86ed0276 0x27c23f40c989da 0xaa41ae86270192 0x35540fe8aa50d16))) (q (q (w 0x9644c482b50926 0x231c21585a71872 0xf41478103057e 0x214457c8eec813f) (w 0x1f42064c03d0c96 0x317a09dc7d30e22 0x35542c942599e5a 0x1ddc3d4898911d6)) (q (w 0x184c305824904b2 0x4ee2d38c390276 0x28dc1648e370559 0xa3c08187350e52) (w 0x130c3338892875b 0x191e5538d5689cb 0x266c368822312f5 0x214429086470fe2)))) (q (q (q (w 0x32442e985dd0bb6 0x10ac4c684c3098a 0xf414782bf118e 0x88e2d384ef0cca) (w 0x1b4633a82a310a9 0x84c10f8f050ab1 0x149c30a80548df3 0x153e24c854e8c2b)) (q (w 0x2922380c5f51919 0x15602a8f07041a 0xafc46383131ae1 0x300a3bac2ab0e23) (w 0x112c59547c389de 0x97c59f8c4706de 0x13bc64889c70b4a 0x343402485d30a22))) (q (q (w 0xafc1cf847518b2 0x192c2b28527007a 0x1284418842b0c0a 0xe4a225c54f1b66) (w 0xa94428c3090786 0x20dc5fd88558422 0x19fc22580e11d52 0x31646868007001a)) (q (w 0x149c23a8db30a9e 0xf415f8565073e 0x3322225c6050c96 0x2b5c0ad48938c96) (w 0x11ac2378469092a 0x2bcc5978c8f0bda 0x224c426844b1092 0x159462c8d0d000e))))) (q (q (q (q (w 0xf415f864b0a4e 0xe7c250882f1b66 0x422225c54f08ea 0x1de45058d410036) (w 0x201438786c90f52 0x39da00dc80b1006 0x174c02a83430c86 0xafc325886717e2)) (q (w 0x13bc426803d1b66 0x1284417833b0a9e 0x6c39b890480ab 0x153c27780551016) (w 0xf4147839f065e 0x20c422588410326 0x6e2508c3d1b66 0x153c00d8acf01c1))) (q (q (w 0x182c2908e6e8037 0x1ccc3d487d70a5a 0x13b442c40558e5e 0x131420086b70e76) (w 0x260438a871903fa 0x1ea44c482b519e6 0x1f743e987d116d6 0x241430c85d30c16)) (q (w 0x384188831300aa 0x10ac2d382230226 0xafc463801b1092 0xcbc426854f108a) (w 0x64401e828f073e 0x20c422588410326 0x212200dcdb30942 0x6c2b5865f1796)))) (q (q (q (w 0xcbc42688310326 0x112c4208db3073e 0x239c659401b8942 0x23dc42c84e700ab) (w 0x26244c08a0b03fa 0xd843e987d10faa 0x2cfc0fb8adb0c26 0xafc4638ac3101a)) (q (w 0xbac1cf882f108a 0x42642485a70856 0x7de260832316a1 0x7dc08487c301c1) (w 0x174424842b0b4e 0x2104197884d0036 0x36cc418803d0896 0x34a42a7839f0942))) (q (q (w 0x33b42a88dee8037 0x192c1958b1b0b8a 0x6c4d7405d8ad6 0xe345a0401b8942) (w 0x7de5588d4c8213 0xafc3258d0d183d 0x28c0b541fd807a 0x37d45368b90871b)) (q (w 0x1006073813d071a 0x337c300825b0179 0xf4600583d08897 0x15462f588730fdd) (w 0x171600a80111729 0x14ae29587ad0c61 0x7de2b2852703ed 0x232201ac0350325)))))) (q (q (q (q (q (w 0x2abc2ac4619885e 0x63465a47c38aba 0xbac5918810831b 0x64c1758c188fdf) (w 0x224e6528824905f 0x13a426186671319 0xde44c28bc0915b 0x2ef40c648c389da)) (q (w 0x3d607a8192831b 0x64a1e8c01107a1 0x176c2be4837906e 0x1a4c25c85c491a3) (w 0xb22473c67110c6 0xb120b7c28f02de 0x49441782a704e2 0x197c3e148eb8036))) (q (q (w 0xcac6208ced0682 0x192c16481b509c6 0xf434c8869051e 0x144441782a704e2) (w 0x23ac1cf801b024a 0x6d4161834e8f87 0x1d744e98a6314ea 0x1c84393899b0e16)) (q (w 0xa3c49280fd0ede 0x1bc01e891d0cfe 0xa9c1388db3112e 0x6c4758125105e) (w 0xa9c13888691882 0x1f0c00d8125105e 0x49415382710d1a 0x1a321a7c82f0036)))) (q (q (q (w 0x49441782a704e2 0x138c02e468d8036 0x36cc44b876f01fa 0xd3c39789d70d1a) (w 0x21a433f803d051e 0x20bc1538271123a 0x3b2a02ec01b024a 0xa9c138886909c6)) (q (w 0x38400d8125105e 0x3a340ed405d80ba 0x316c07ecacd03e6 0x2f842e484110bf2) (w 0x133c26f8c471a9a 0x316401e82bf08d6 0xa9c13884991236 0x17400d8125105e))) (q (q (w 0x10442fc80fc869f 0x20bc153803d057e 0x1c3c18cdc81fb 0xc0c184468d8a4e) (w 0x266452c88e70b8e 0x3714325821f0c02 0x31fa184c5650a4e 0x2f823c1c45f0ce6)) (q (w 0xa943c182cd0b8e 0x37840068309042e 0x3f434681ab03e6 0xafc3258c5b1b8a) (w 0xa9c1388869007a 0x149c00d8125105e 0x3164475839f0aca 0x17424c891b1a86))))) (q (q (q (q (w 0x49441782a704e2 0x225a07ec34f0036 0x1ccc0e9875d1542 0xc2c368816f06a6) (w 0x17e4566821f036a 0x192c20a8411082e 0x10ac62c8869007a 0x246c4758d43124a)) (q (w 0x20bc15382710932 0x2a1454b801b024a 0x11a41ad85270aca 0x5be02e80fd1a9a) (w 0x34152831d0d25 0xf415f864b19ba 0x149c1cf882f054e 0x239c30041f38aca))) (q (q (w 0x1be2181c2170606 0x7cc18182131c0e 0x19cc3c180d513ce 0x2a14234816f17c2) (w 0xd3c07e81f71a9a 0x126448d8c591a86 0x21a402e85270aca 0x9c401e82bf0c96)) (q (w 0x6c092882f054e 0x4aa02ec8eb073e 0x17206ac7350dc6 0x49c164405d891a) (w 0x275c4c3876f01fb 0xa3c4e987070e0a 0x29cc3b7416f80de 0x133c26f85c483e7)))) (q (q (q (w 0x37c03181f283ef 0x1fb41ea86128427 0x1b243ba82c88607 0x33a2184c28f0e6e) (w 0x1bc0f9430b8bb6 0x136a1a7c0dd03e7 0x8340e6826f1c7a 0x21fc188868687ab)) (q (w 0x2f5434f818d0a2a 0x266c38587fd12f2 0x1c9c36481b70586 0x7cc3b7816f0e42) (w 0x4e20c6c665051e 0x1c94180899b13c6 0xc4449f83330e42 0xd0a09cc665051e))) (q (q (w 0x136e574830184be 0x1c544e9872d10d5 0x4e426d83130e22 0x5ba09cc1910dd2) (w 0x37c09c86b70376 0x4e6037818d01ba 0x141c003839317c1 0x192c7548db31a1a)) (q (w 0x20bc153803d057e 0x31642b28527093a 0x63624684991236 0x2b5c2378a470aa1) (w 0x20bc15385ed191e 0x2a24686800710d2 0x126448d8c590aca 0xafc293848d093a))))))) (q (q (q (q (q (q (w 0x306a1c9c64b007a 0x2abc6538bfb18ba 0x343400380a10726 0x5c440d818d1512) (w 0x6c01e82bf0c96 0x127402e882f054e 0x31642b2852710d2 0x63624684991236)) (q (w 0x123424c8acf1235 0x4e444b43938ad6 0x384576833b05e2 0x150c302856b0726) (w 0xf441782bf118e 0x2484434805d1252 0x241c00d84991236 0x12340c6891d093a))) (q (q (w 0xbc41ea872a8273 0x27c465c43938ae6 0x1ffc6e743d58d0a 0x1c62237c3350bba) (w 0x355430586130492 0x275c4c487d71862 0x136e2d3872f0e66 0x5bc38880fb069d)) (q (w 0x314c17888970226 0x21a414781711036 0x24a42d38c391242 0xf40c6891d00ba) (w 0x246c4178139124a 0x1234483801b0932 0x36cc44f4139893a 0x378c2088850831b)))) (q (q (q (w 0x844152820d159a 0xa9c02e800717f6 0x1594686800d105e 0x149c09c8475093a) (w 0xa9601e82bf0c96 0x22bc22c84b50d69 0x1bac548818f02ee 0x231c38a87191d8a)) (q (w 0xb240db8981057e 0xd3e1478103130e 0x351a208c4991261 0x321c22b890106f2) (w 0x19f43a48a5f06ca 0x16b406e86bb0d62 0x355465c818f0d0e 0xd3c188893f0cd2))) (q (q (w 0x261c3ae8cd9120a 0x1b7437089d71312 0xa3c15f88c70dbe 0xf741b2445980de) (w 0x1d743eb8e5d0c26 0x131a1eec269085e 0x1fe46aa86870b5a 0x19a4188817507ba)) (q (w 0x13142d689a087bb 0x10ac46185e70ece 0x1d2452f845707ba 0x1bbc3e387870cfa) (w 0x2c7c35b86bb0d62 0x261c51b89050666 0x1bc14782bf118e 0x2e8c06f80dd0206))))) (q (q (q (q (w 0xf76334820908b2 0x130c48087131c95 0x19f43b844b59186 0x115c5df86bb08fe) (w 0x1e1464384c70702 0x7ba2a8c6870e92 0xe040dd8bbb0c12 0x16b425a85510d62)) (q (w 0x1c143ab8d550d0e 0xc4433483dd0fe2 0x1bc14782bf118e 0x2e8c06f80dd0206) (w 0xe0464343dd88b2 0x7bc6cc874b0d6e 0xd3c68387050eae 0x12d603782bf118e))) (q (q (w 0x62c66c89fb1969 0x37425a455184ce 0x11641ee8ba301be 0x26821eec28f0aa2) (w 0x6c21580c90a2a 0x149c2b284110272 0x16542cd8597127a 0x6c01e854307ba)) (q (w 0x6ca1eec82f0272 0x2a9c26189cf0ef2 0x146c1ec8333100a 0xcd443387f10f26) (w 0x199477484ef09ba 0x6ce21582bf118e 0x3bcc0288b4f017d 0x204415280490142)))) (q (q (q (w 0x3846d981fd1d52 0x159462c85d30366 0x11d424e864b0a4e 0x18141ee818d02f6) (w 0x4e401e882f0a22 0x207a0c6c01b02e2 0x5c40c6889b0726 0x18140bd882f054e)) (q (w 0x3afa0c6c3dd0036 0x6361ee818d1b66 0x32428a809f153d 0x227c24c88990856) (w 0x11d400d882f1b66 0x3260c685a70272 0x27c27384c50275 0x88c45680e11966))) (q (q (w 0xafc463842b02e2 0x4e4417803d0206 0x18ec0c685a70036 0x36cc75f889f0192) (w 0x204432f8c52813f 0x15cc24c889902e2 0x6c302817b013e 0x35cc2638b98813f)) (q (w 0x1ea43d687d30ff2 0x1e1c1db83bb169a 0x6ec06e86b71a0e 0x154410981f30622) (w 0x27c0c8811302de 0xa3c15f88c7031a 0xf400d81390206 0x216204fc82f0c0a)))))) (q (q (q (q (q (w 0x6dc683873d09de 0x1cbc3bb8a370592 0x40c14782bf118e 0x3a743158ad48193) (w 0x1fb429680dd0a2a 0x3243d48cf3056a 0xa3c10984991212 0x6c09c890f0206)) (q (w 0xc441898191007a 0x169c089849d105e 0x2e32064c09f105e 0x2840288bfb169e) (w 0x343415280070092 0x24240b88c591032 0x242c29385650932 0xafc32581e10192))) (q (q (w 0x6c01e882f054e 0x4e423a849d00ba 0x12604f860502f6 0x12740248db31129) (w 0x1c440b74049813e 0xde43b384ad0d12 0x18ac72a84810d6e 0x1fb4296835d0c4a)) (q (w 0x1dfc3d887fd069a 0x84c0c880dd0612 0xafc46385a703e6 0x215204fc103051e) (w 0x1a3466e8bfb001a 0x19dc399400d9d52 0x1bc15281b50592 0x40c417828f03c2)))) (q (q (q (w 0x245c00d8605007a 0x2aac62c8139093a 0x229a064c05d0092 0x17402480c91b66) (w 0x1d643d485308193 0x1d9c56985a906ba 0x260448282390d6e 0x10ac15f88c7130e)) (q (w 0x97c51c413b9186 0x1c143908d4f1706 0x84c0c880dd0276 0x36cc453806f03e6) (w 0x245c4ae80c9128a 0x20bc14780491556 0x4e4081849d00ba 0x2faa024c03d0036))) (q (q (w 0x20a4144855b15ae 0x2aac443896702e2 0x326024801b00ba 0x97c30a8d4f103d) (w 0x7841538beb0686 0xcec45b8ad68277 0xf441782bf0276 0x124114806f00ba)) (q (w 0x192c24e86611a1e 0x4ee09c84750036 0x1c547628a33115d 0x37c08182bf118e) (w 0x25542b5813a831b 0x1241148ba3031a 0xf409c882f02e2 0x1c143908cd90036))))) (q (q (q (q (w 0xf4417828f0dba 0x84c4e1413b8192 0x15ac2b289131282 0x231c2a1813b1dd2) (w 0x40c24e828f057e 0xcd419984ef0092 0x324417813909ba 0x228a09dc03d0036)) (q (w 0x636024856b0ae6 0x17c4578a330389 0x3b6a0d9c10300ca 0x2ecc0da85d307ee) (w 0xe044048a4310ce 0x22bc35b877d0072 0x231c2a1871b0e2a 0xccc0818475057e))) (q (q (w 0x1fc41ec84dd066a 0x3ba43c984ef0cca 0x1a120ddc0df01ba 0x4aa0fec313045a) (w 0x40c2a181bb0366 0x1bf438a86dd09de 0x1fc439081fd0dae 0xcd414786651dd2)) (q (w 0x36cc44f84dd0666 0x20bc09d818d0452 0x4e424e801b007a 0xd3a09dc0c90092) (w 0x2b5a0d9c28f19b2 0x12541a1816b1c7e 0x3534293861508d2 0xaac5c18189125a)))) (q (q (q (w 0xf414782a7057e 0x1984687882f00ba 0x4e423a864b093a 0x38409d8db31132) (w 0x1c4418081e88377 0x2264037830f0552 0x30220f4c0df01ba 0x12545668d2f0b46)) (q (w 0x149c241846906ee 0x62449684e71a9a 0x7a41558b830376 0x1c2c371877d0256) (w 0x1cbc399873513ae 0x192c02e82a7057e 0x40c6d9889900de 0x3242088499051e))) (q (q (w 0xf400d882f0272 0x1c520ddc0e10276 0x231c66c8cb91d8a 0x22c20f4c28f057e) (w 0x88e29386151bde 0x374388825f15d1 0xcec0f982130686 0xb240da8223125a)) (q (w 0x198444c806f0376 0xa9c15f84991b66 0x40c02e882f051e 0x4ec208801b007a) (w 0x192c68780c901c2 0x2aa409c8475093a 0x6ee070813b0092 0x1240dd856b1551)))))))) (q (q (q (q (q (q (w 0x4ec75a80e10276 0x1aaa070c0e1093a 0x3014286813b8bea 0x126449a806180c2) (w 0x15940c689551282 0x12401e882f0ad6 0x6c09c80e10192 0x228c4aa8060831b)) (q (w 0xf441780e11b66 0x12406481390036 0x149c0068c588037 0xafc325801b1282) (w 0x11d424e805d054e 0xf4417818d0092 0x2b3c09c80e11b66 0x382006c18d01c2))) (q (q (w 0x1240068aa902fe 0x64a006c0490452 0x65c3a6401b85da 0x31d46348bad1aaa) (w 0x1ea42ea85a718f2 0x200c4c48665154e 0x2a0c727403d9ab6 0x18fc5e140499022)) (q (w 0x192435583af09ce 0x17c456b405d85c6 0x2274302822900ba 0x214c171800d0242) (w 0xc8c0c9405d8c92 0x32623a8d2480c3 0x214c24184e717b9 0x2fac4d98ad681c3)))) (q (q (q (w 0x40c14782c9036a 0xbac56141218512 0x5c440881210326 0x214c070877f0e6e) (w 0x3444e837f0c92 0x225c08186050452 0x226a070c4991132 0x3844478d4500ba)) (q (w 0x176064858d112e 0x268a064c2eb0325 0xcbc69240e190a6 0x8a429488a7073e) (w 0x102c6d741218c0a 0x16f40fa86230c36 0x48444d85770566 0x662090c853114e))) (q (q (w 0x7f45f581c3061e 0x64c408828f1486 0x1b244c482eb02e2 0x15c43bf877715da) (w 0x1284277837f1062 0x226c6a2888f1a4a 0x3444e88531122 0x22a433286050452)) (q (w 0x4e6090889900ba 0x292469285d30b41 0x197c33f800d113a 0x181411480e1064e) (w 0x22a444c81390a52 0x2a5202ec12100ba 0x17444c89bb17d6 0x17624c885315da))))) (q (q (q (q (w 0x3492070ca311ab5 0x3444e8a4b16ce 0x17445184991132 0x9aa09ccef90243) (w 0x5fe30586130bb2 0x31f424187470a8d 0x314c171888f0206 0x1de450587b70092)) (q (w 0xdfc09088a910a6 0x1284418848d112e 0x126444c849d112a 0x64a024c00d113a) (w 0x198c0b887ef0c8e 0x146c26184c5075e 0x174c2ec85d716e6 0x22a4429889f0c16))) (q (q (w 0x4e4453842b0242 0x127444a84a11062 0x17445184991132 0x1fdc448800d113a) (w 0x63602487d50f2e 0x197c286863b0599 0x141c62986ab075e 0x192442981711022)) (q (w 0x128441881211152 0x226c2d284991132 0x4e4453818d0b4e 0x318a0ccc05d1146) (w 0x223c1e281030a42 0x1fbc171865f064e 0x5c44088c530686 0x123444b837f10a6)))) (q (q (q (w 0x169444e84a11062 0x97c0c685a71136 0x22540cc85d30df6 0x126444c8139114e) (w 0x3424e80490faa 0x33c20ddc05d1146 0xd0c65982eb0cbe 0x97c0dd84e718d6)) (q (w 0x226c0cc85d30df6 0x1f540c685a50b4e 0x225409c88a70092 0x1744518853093a) (w 0x48445484991132 0x1761918b648093 0x2d8a090cded017d 0xa246654139832e))) (q (q (w 0x66608b86b2831b 0x3cc51141bb8a16 0x84e5b48d6883e7 0x22d2111c50d1b35) (w 0x8b62708095168a 0x4aa152c50d1da5 0x1192032c06501be 0x272159c97919d2)) (q (w 0xf0c5238745064e 0x16ac702852c85d7 0xdc43a289be85db 0x35940488bb9151a) (w 0xd3e33483ca8647 0x184214ec29d0325 0xeaa1c9c5dd05fa 0x64a1dbca57084a)))))) (q (q (q (w 0x66c0c9432d865a 0xae615c81928337 0x64a15bc2b70325 0xc640c942dd85ba) (w 0xaee15d81928633 0x64a15ec2bd0325 0x39c0c940f181e2 0xb9e173819281cf)) (q (w 0x64a0cfc19f0325 0xa6c0c942998532 0x6860d081928537 0x64a0d2c1a50325) (w 0xa9c17a41a98352 0x6ae15381aa85eb 0x64a0d6c2a70359 0x2b0c0c943bb94b6))) (q (w 0xf765888192878b 0x64a208cb170325 0x2e3c0c944598c0e 0x12065d4819288cb) (w 0x64a24acbcd0325 0x20b40c944b5972e 0x14c6650819289bb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,12416393256),(2,1769950938648330244),(5,119860593524869),(6,2040039),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,136901614182452),(22,120958896783493),(26,2072628),(29,309073252423276170384538187657179788771233073170071596),(30,21104030014092485154350854717103857717),(31,98967322140813),(36,16711483432),(39,122059146576007),(42,1148554809076809890),(45,12101573059248230899719),(46,16778748085),(48,1548340),(50,10330505473188882989061),(52,314470623701919972427928248345),(68,8892267506063440683153),(69,900812294652559497),(70,1080987069898621072),(79,20771479608898340068388040859938267161),(86,113260906021007),(98,108099036849946628),(99,155037179535383),(100,16711622708),(103,5071211535724672334564730135298228),(105,127008962437301),(106,1400633229484130312),(107,103366241058963),(112,314474553079777631738687881296),(113,8412152194057900466201),(114,136349710721158),(115,10000425012),(117,1135006621899997308),(118,990895282383364229),(120,10000310324),(122,1220660),(123,1044961019980849285),(126,11437229051169768415253),(132,1148544912465666193),(133,136349710737540),(134,1116993323170717828),(137,4612194980714644938793),(138,103366375375001),(140,1080982120351064196),(144,4340950693250418919928809309479054),(156,30528992813381748808384517),(157,140203236507855),(161,56826044398954177753129097),(162,118210050556051),(179,1139543212245352635),(183,30528070417631267571154969),(187,421967749017621098016838501415330152333316),(188,37480611536681379645997122),(189,1966243),(190,140204713033911),(191,7464679435843839591967667626770448),(192,12349366324),(193,127005875388551),(194,551314261484843848226273820464185927213077),(195,1837510434241421316),(198,1085481873164083336),(201,1474612),(204,14899929235),(205,95119098552372),(207,92919806599220),(208,125905424130100),(210,125905692565556),(212,125905155432500),(213,774711505958502453),(214,1026915284316102709),(215,1026915284316102788),(216,17047003262),(217,562197647966791730944219014152751562432537),(221,17114521747),(223,10920936384940078211079),(226,767611684168060962188527058950),(227,2150158273491089243907087965470759),(228,1085480221883375756),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652233),(244,422001312795365075836505977658005979996185),(249,120960709140613),(250,1139543212245262498),(251,139104328851662),(254,114859316620756203868667949),(261,1806001728584532012),(263,99140034744109929777537045),(265,911217564834384499353651109910),(268,1139537711398584407),(269,136902620020760),(270,11363649245956354228265),(271,102266259734690),(273,1148555360443424918),(276,16711024712),(277,4575269945379467411493),(278,7564011843719093428337),(281,9408947495053949329570),(284,1540284404982276118),(287,8449626711987857039533),(295,1612345296145604655),(296,628941247698866274838120562823),(300,465523892125557326400481637227177852452868),(312,9335092931777203462169),(315,1085481871150817420),(319,37783433282871452972195881),(320,1085481871016599694),(330,15385156547615750807578),(331,16644251744),(332,12282388532),(333,12550823988),(334,12013690932),(338,140201625305233),(345,519972560685190729869383577904118933987372),(346,15385147566807594008612),(347,846777896961998900),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(352,124826092322162295106363431),(354,16710811720),(357,180757986115227590320183255062),(358,8707908163813708087502),(359,101167352037526),(362,1107986675685154966),(363,314470925933356879279032705049),(365,12416639028),(366,136901614297140),(370,124807187751066),(371,12416524340),(372,12617949337),(373,120406456533124),(374,111234309995293603084910637),(375,3137889),(378,9150418326557834805301),(381,32704555895081563765100676978835830029307414200324),(382,1720444884831576111),(384,1540145),(385,7464808181607925262507409217552425),(387,16711450676),(388,71947000835518941093781409164471451652),(389,21103786620225480697436294949592555564),(390,9076870067985173766183),(394,80273342496881),(396,12685107252),(399,139100905914530),(400,12148121745),(401,7933027803179441594501),(402,16980090932),(406,12684992564),(407,1139536063473451095),(408,13134545706772720951337),(413,623994626140793147029099847842),(420,108203546837467422681391177),(422,59157582676319694354885823030704128004),(423,126035128822244115048996883),(424,30226798351064124178899015),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1459208065542299652),(434,1459221259950268420),(438,138555176222744),(442,1026932878649892996),(452,30830486416546752706707495),(453,136353871487108),(454,122057535996049),(456,33853833920188962826453008),(457,115465993148859566883733551),(458,9076838533990616522902),(459,9076798001593970188423),(462,963883583378350214),(464,900799096821448729),(470,8681183309035657821822893972201492),(471,140204511797486),(475,940933566386332928225162371080),(477,1121499673590530100),(478,15053020595190753755202),(480,923326993851793540),(482,101165942579252),(483,34897455101275552221723189660698893114725278105644),(485,15385134050510213914643),(486,1031448572636659885),(487,126045163959114853190877234),(488,981900731069595794),(490,37783433354932895636430868),(492,114860939934234693262360653),(494,1022420481855488052),(496,129661463572743782413180940),(501,16980222149),(504,140204713115879),(508,1657386792527716423),(509,1720444885033271343),(511,15237582624165011775561),(512,9408839376225822728337),(513,16980385975),(514,128452427041132916653998094),(518,932341889620869256),(520,1022418281489924148),(528,123314603042287727034376258),(537,1117025213370474697),(542,9150670538582864838801),(549,76775645059159007155069068),(550,101165338640520),(552,1071984270166769830),(553,76473745654667421699965096),(556,14429610036),(557,15385071001762416197637),(561,16980336855),(562,118209782136884),(567,38387896287284598317441071),(568,584376917884796147473245946020),(576,139100503048244),(583,1761304),(584,140204511707367),(585,15385147569556373078084),(586,120960709066804),(593,15237433991081509568537),(594,2089179),(595,619042865725302621208216502405),(601,155037380861970),(602,8412706204991721275444),(603,129661795582611912733114394),(605,828746454008995975),(607,137454054760658),(612,37480611536681379444654146),(613,1843363),(614,1134986279256858649),(617,139104999923900),(621,1000349550337257283003001471029),(622,136901479686196),(626,4612122919274396909628),(635,1639378441399312433),(636,140203236532443),(638,1148550411231920335),(643,17114775771),(658,213861857525859),(661,36876222449883555029352498),(664,1121499673254854708),(667,123324527485173324740878398),(674,1540298698364862486),(677,31133049903827740552118294),(679,16710893592),(681,594278926303840326245927731336),(682,131951194325124),(687,1117003217700716560),(694,132506789404744),(696,103367843486942513972305945),(702,309519165997544756919495245870),(704,8449545644995675234440),(705,13245334269153927553118),(708,548888),(713,32038674262801896899411984),(716,1148553161084690594),(718,1711464623813640300),(719,13245271191818223099912),(720,38388006954235494054682697),(728,539068416266718458408634578121970246172713),(729,13134644785966536564809),(731,14899699854),(732,76775681939149551442723022),(733,37480722248663321169739820),(737,1540300897656692758),(738,131956026753228),(742,131957302001868),(743,1135039063399170220),(744,138554371768461),(753,13503521126143398363182),(754,13503584177088541343790),(759,9408956502806651158732),(766,1144046262788341966),(767,1080995317645164718),(768,1144046262788145326),(769,1720506457818898526),(774,1657386792527716400),(775,8117504230224869556360),(779,9408947495606993428642),(780,34156139229618510651138065),(792,1909593318791725106),(798,8892393607403165769904),(803,4237311749177297981555786200275051154778791982),(806,12987079838376689066064),(823,262470492037476336092465086468),(830,222108194734179),(838,4990047236500454996152754202132613),(846,945896811412547764048678862926),(848,16779034843),(849,71939609694265668510605484),(850,1148557008704356559),(853,17114710238),(854,31133049917338539434254358),(856,1751936540138848260),(857,14899396755),(859,1787965337157812228),(860,31133566345106709893292054),(861,1823994134176776196),(862,1842008532686258180),(863,127558852305022),(864,15385147558008749203476),(865,12655038443398636167190),(866,31133308234815862091358230),(867,12654975394653858742280),(868,3547445),(869,11437445226701668032534),(870,178283314408939000453610389508),(871,3252489),(873,3514641),(874,1751958533056086060),(875,1769972931565568044),(876,1612345298024652847),(877,102266461036706),(881,3514649),(882,3547417),(883,3219739),(886,3350811),(890,3318049),(891,421971238626495623837783361260723659489286),(893,13577312605487772540976),(895,3252519),(896,140203236532431),(897,1711436585126035507),(900,1337631219118637104),(901,3481897),(903,3547433),(904,2535563662182935433296210846433284),(905,14352044320389790793794),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(913,89464237222577360865640473),(920,3137847),(923,3547447),(924,14794766178158820032578),(925,14942340130748496445506),(930,14698053772),(933,3252549),(936,1032472520945181810018459394054),(937,262474119257666047147497807878),(938,139103590449315),(941,3023177),(942,3481929),(943,106390158108042179981795401),(945,4685981958111276752969),(946,124826092304153396034289690),(947,14610298737421724516418),(948,218259904036963),(949,138554573168781),(950,1878068121400131634),(951,11363649242107862130708),(953,881451091072472774498098520085),(956,3449175),(958,3514711),(960,15369576611),(964,8052884161770641888638880475922436),(965,1026900988382969956),(967,38388006967749042118574128),(968,900800198816596040),(973,3514721),(974,1134987379439861884),(976,1143994578694602878),(977,127555698237603),(978,963850593599782998),(980,3416421),(981,3449189),(982,3481957),(985,255046176679795866753950859272),(987,3449191),(988,3481959),(994,140202833830071),(997,819735405523927094),(1003,3481969),(1004,1035908187637710950),(1007,31133049917346786107006998),(1008,684627416702812184),(1009,1008886589873487968),(1010,14093884498193834295375),(1011,1040432681274671254),(1012,107605761626495690282967060),(1013,136901480038550),(1014,13134568224770857803817),(1017,1715933587817988144),(1018,51177427936563469212387987540404125700),(1023,1724940787072729168),(1024,51177427936563469212387987541813526534),(1031,136354073264332),(1033,14899961998),(1035,631421962853566745937617928324),(1041,13577366650333441073200),(1049,1085494519158989007),(1051,140204444549172),(1052,140202162643094),(1059,17046904958),(1067,8892371100950639263949),(1068,1540282755446136851),(1070,38388006882169101574660118),(1071,11363757331797789548564),(1072,1459221261091119108),(1073,140204712763580),(1074,16107044936),(1077,11437553313092724973609),(1078,17613609726801040847736056702350442500),(1079,132503433396276),(1080,1720444884026351671),(1081,125908712800453),(1082,118207298977924),(1083,4612235513113841639501),(1084,80273342496854),(1085,12617965721),(1086,1107988325019869350),(1087,33854018585804027250196524),(1088,101167351799943),(1090,112713431916679),(1092,138003474841748),(1094,999917328870719671),(1097,8855337954478413062225),(1104,107599010140683813456879657),(1109,8117472719872025829509),(1111,119998505593084561550655492),(1112,11812585634),(1113,122060220588186),(1114,990895281846403185),(1116,9408924972111030304968),(1117,9408947495057036656859),(1118,2150098843603716468584700197396484),(1119,140204712845519),(1120,140204511576279),(1121,3579060206902842671112),(1122,12987079838376689000521),(1123,1491011),(1124,34156139261143708042731537),(1128,2576175538829833561149505236582446),(1131,419248647526212502388084480795719975976966),(1137,34156139337704901708029969),(1143,11364311342172256772116),(1145,1148557005549920418),(1146,940937797626638517488289628182),(1148,138003474448453),(1150,136349240836228),(1151,14020097521898996146236),(1152,12101573072442572177416),(1160,8376949633909195151582347344945156),(1169,2150158270771006118239077379776518),(1177,1062975421308903557),(1183,1387177408666705956),(1195,14093884496543895789647),(1197,990900232534524037),(1199,14056914436754229215254),(1201,97925795618181276881854485),(1208,12618036868861838114889),(1209,12618036870511105556559),(1210,139105000063164),(1211,828746454008922135),(1212,1720444885033271358),(1215,108313439240333),(1216,3383639),(1219,3383607),(1220,3416445),(1221,1589839396126556220),(1222,37783433354953239219109968),(1223,131401304367238),(1224,14093884498193834369086),(1225,13023973324872827199510),(1226,120958897053829),(1227,1396149973036736534),(1228,140204713017564),(1229,3383679),(1230,3137917),(1231,3121521),(1232,37783433377478385121067088),(1234,15100739608),(1235,1612349146651205702),(1236,16174424125),(1237,125908846977171),(1238,589848),(1240,140204712886460),(1242,38387896287284599256899625),(1243,26296424243129542303227924),(1244,1148519072331612310),(1245,12415467544),(1246,115465033918161135642271766),(1248,140204713017532),(1250,136905774579798),(1251,38388006967750141026107440),(1252,1139543212245614780),(1253,139104060145843),(1254,101167352111254),(1255,262470492037476332793191841836),(1256,103366442524819),(1258,2150190453584585897409895756611588),(1259,3416373),(1260,9150490364358582894632),(1261,120959433859220),(1262,463918594066161671),(1263,3383655),(1264,12618144960200965808201),(1266,255046176163273525740431646761),(1268,7305586271207541497895),(1269,140202833264782),(1270,8892235968219517862024),(1271,1391642524783001622),(1272,3121461),(1273,277331515939669825596911108140),(1274,1391681012522254396),(1275,13503584176538181550119),(1276,103366442475687),(1278,628941247698870792181978898568),(1279,9371954913422083276942),(1280,1044961022799585444),(1281,13577366650331427348521),(1282,2271904730338006202848682145497134),(1283,14020088513050473963580),(1284,1499283),(1285,3449161),(1286,29319919527915765965029384),(1287,38387896201690914952200230),(1288,14899331095),(1289,9335133490566693093524),(1290,15237433991081509568534),(1291,76171182117838041390874820),(1292,28412966863738020437475350),(1293,37783433377471237355864141),(1294,1589839394113216572),(1295,1387141674270367780),(1296,136905372377250),(1299,136351925542928),(1300,1148549861274386582),(1301,1396149973036736550),(1302,2695479),(1303,1661881595122647120),(1306,10920927384338698674214),(1307,11437373172956055117849),(1308,1441853),(1310,4685936919365754150934),(1311,628946386297930151885222052014),(1312,1148555905367113890),(1313,28412966809694825110355993),(1314,136901412061238),(1315,14698381460),(1316,76171219038349435975631020),(1318,3514697),(1319,279803768023152502811975254024),(1320,1720444882952609847),(1321,14899699862),(1322,99135717629532080812924953),(1326,1107986675685277735),(1328,12101573072442572193800),(1329,99136086609449551411879961),(1330,990889235673391244),(1331,1711498158918287452),(1332,13208364209366475923529),(1335,936845489248239751),(1336,140202498285778),(1337,1391626030229389320),(1338,2072826),(1340,8449626720234194182292),(1343,900799097895395409),(1344,9150575955842388140183),(1347,139654687866952),(1349,1126003273486491802),(1350,1031445275376517253),(1351,1121513967375269942),(1355,1044961022799282309),(1356,14765490323),(1357,1499188),(1358,936845491127328910),(1360,12101424440460393652249),(1361,1477295585937137734),(1362,14020088513050473963612),(1363,14020088513050473570349),(1365,138555176222816),(1366,37783101291044111051563044),(1370,1661854653530554376),(1371,8191322743263783567505),(1372,102266460979345),(1373,1085498367650930864),(1374,10920801280799883444249),(1375,1612349146651058246),(1376,15237506057473788264470),(1378,12101573059248230899720),(1379,140201625510042),(1380,14093884496544566927454),(1381,1022569606016082725675769102377),(1384,1607853794636169276),(1387,12685000866),(1388,140204511772897),(1389,4169450589554852831249),(1390,314470321470415540720478142508),(1391,1031448572636569773),(1392,14647012062339038109700),(1393,15237474527328594370598),(1394,12618036865012607426579),(1395,3910993502292410744876),(1396,30527590802285351592599560),(1397,4685981949314176983088),(1398,16174743714),(1399,115465624213973144219402310),(1400,14899536007),(1402,139100771729555),(1403,8892371071810695118993),(1406,137451571470514),(1407,139104060448956),(1408,1148519072331612326),(1410,1085488468354941076),(1411,1139548160853319868),(1412,8855401035659521876039),(1413,37783433377477283730128944),(1414,37783433377477284535599152),(1415,15385147566807593812028),(1417,3991987215781190081523141789265487285484634156),(1418,12101573059248096681992),(1420,1148555360443179183),(1422,38388006967749041380261936),(1423,14499438108649850052614),(1424,61151141169391593414703951042989858833),(1427,13208364209365737611302),(1428,628947897750361596845895565510),(1432,1661872247864344584),(1433,314470925933311835585707646984),(1434,1612349146651205670),(1435,1022594089789506730268404990039),(1436,13577375657532561612848),(1437,990895283188695173),(1438,108202661339699891323461673),(1441,16912449560),(1442,792725353370058887),(1443,8855337954475728314409),(1444,1130538758749741222),(1445,1139540462862303411),(1447,797226204553945230),(1449,28412966854740718129430536),(1450,1720444885033402430),(1451,9408947495606255190178),(1452,1130533264211607716),(1453,9335115476717939490980),(1454,9076725928604957065360),(1455,16980050101),(1456,13577312605488041173069),(1459,4685981958111478079561),(1462,936862533758886028),(1463,122055858200711),(1464,13208332681418425950249),(1466,16644759624),(1467,1117010912671965265),(1468,1459208065542299657),(1469,3456759802610970293228846808983953707041439748),(1470,1148557009845076156),(1471,136354408882380),(1472,13208440776058035019846),(1473,11363649245956488470569),(1475,936859235224002693),(1476,132504641216647),(1477,8043699260974079025285),(1478,792728651904958600),(1481,13134644792563942072388),(1485,4686022490505305563183),(1486,1711436584052031547),(1487,9150521919795161612433),(1488,936845489248256133),(1489,84628017435285879810891796),(1490,15385147558008749203492),(1491,1540282755445891091),(1493,1459210814321369092),(1494,1603340847884836932),(1495,1711436584522055740),(1496,118209782366374),(1498,210015244607582),(1499,140203907670238),(1500,120960709066900),(1501,12101424440460527869977),(1504,12101501009351378804744),(1505,4989928379747691696418005302566985),(1506,1333088032240345093),(1507,140204377366732),(1508,138555176222792),(1511,1148553160883421307),(1512,819752446477123600),(1513,140204712779959),(1515,1720444884026376251),(1516,1085481321462112396),(1517,1085494518219399313),(1518,1148553161084747938),(1520,981902380337037398),(1521,1148553160883462366),(1522,1108007568553853078),(1523,12101519016052702519301),(1524,89464311009554755215458329),(1525,16174776465),(1526,1603336999258267693),(1529,1107986125795246246),(1530,1148555359436914863),(1531,1117015866313211991),(1532,2941239),(1534,13577366650332836921392),(1535,132503634845858),(1539,74355727132373220223893654),(1541,1720444885033402462),(1542,990904630581035153),(1543,936845491261546636),(1545,792713258406576263),(1546,14020097521898996146268),(1547,136901412257846),(1550,1148557009845264607),(1552,8377090783557078043452415968731206),(1553,103369946803080334246723623),(1554,38388006967749042118557776),(1555,990895283725615249),(1556,139104395657378),(1557,1148550411634221218),(1558,1540298698834763798),(1559,851269400082391181),(1560,114859316620751259287593005),(1561,14093884491596093440062),(1562,9335178522162772713645),(1563,38387195256940211869229097),(1567,15033639008),(1568,16980517026),(1569,136905372393634),(1570,828746454143213701),(1574,12618036868861838041110),(1575,38388006967746293205270608),(1576,124826276812127629019258942),(1577,12349358225),(1578,2089213),(1579,1657421977235603564),(1582,999896434928132238),(1583,465523892125557326400555437718122614956036),(1584,140204712591533),(1585,33249260510085932839911446),(1586,846778996876394641),(1587,3800421130838347137049),(1588,38387896287284599861264464),(1589,140202632216738),(1590,8560320695475333529748),(1591,314470925933311835585707712529),(1592,12101573059248096747537),(1593,1855527031841275912),(1595,1031425481885761669),(1596,1603340847884836900),(1597,1004423673317326988),(1599,9224480049372071608498),(1600,1139548160517324962),(1602,140203907596463),(1604,1085491220154384529),(1605,123708951093398),(1608,314474553079809162983594713168),(1609,17114554518),(1610,17114710241),(1611,17114734799),(1612,140204712960173),(1613,9150634525732254580777),(1614,1855516035382657044),(1615,36875853429412795251048468),(1617,38387195256937462955900969),(1620,9076838537839242788999),(1621,34156213174253781957345348),(1622,34154847935006555813085201),(1623,215426352508498191853126098952),(1625,140204511797470),(1627,93394131737687874263891990),(1628,1387141674270367764),(1629,15101313232),(1630,120958427021460),(1631,140202833838288),(1632,132506252460237),(1633,17114472655),(1634,1135039063399170237),(1635,60450460408816211336028227),(1638,1085480221950484616),(1639,1657454962584191024),(1641,262474118076966323544475885574),(1642,135252279746723),(1643,77078245453459833969107097),(1644,11363757328498919055401),(1645,8560320677882342318244),(1647,1144046262788145329),(1648,1657386790648406055),(1649,1040432681274720422),(1650,123615100264526885496700934),(1651,34714098371530974360876913147404806476809793323014),(1652,2576128490155799620174094440783916),(1653,9187564042126802657476),(1657,15385071001762416369684),(1658,139102650925237),(1659,136901480063140),(1660,311994441502579288907440308268),(1661,628943060570866151695617171481),(1662,15237433991081979469849),(1663,14020088513049064284205),(1664,14093884498192760496175),(1665,131957436235919),(1666,13208377720165357707305),(1667,2150098843603716459575852614696964),(1668,31133566520765789206003734),(1669,131957302001805),(1672,14093884491596093415511),(1673,9408879905874562564238),(1674,279808000370424893023302664236),(1676,2576128491667288936085707345477676),(1677,15385147569556373078052),(1678,8302016714654820188293),(1679,1507389),(1680,33249260523574189116170278),(1681,124809335308436),(1683,1031445275041407124),(1684,16710811672),(1685,136905304703000),(1686,252559716987521837668862312452),(1688,13208332681418627137543),(1689,8412679160296561352741),(1690,7464206541842064321420503518871568),(1691,8892402627796626940069),(1692,136905774579814),(1694,262469585527588075255755751428),(1695,6936804523116602728588),(1698,136905372770487),(1699,32040076413534073967444034),(1700,1941677),(1701,119687567288493311217205314),(1703,10920927384338698674184),(1704,8154253593838028390533),(1705,11437445230550093045801),(1706,1711436585125765173),(1708,12101519029247312207942),(1709,14093884498193834369118),(1710,16980574449),(1711,1117002668414541833),(1712,262474118076930293647676858374),(1713,1612356293946564646),(1715,124825391327875845084078121),(1717,14647106643980540108804),(1718,13577312588992682000429),(1719,12987016787982040137801),(1721,1657456611449118793),(1722,123625283051928447866822660),(1724,10920981420936351916049),(1725,140204511731943),(1726,1765480327390117934),(1728,139102986469524),(1729,4575269945379467411500),(1730,100616455266454),(1731,1148518522240049302),(1732,117660429172822),(1734,7305658334849832984711),(1735,314474553079800149735885086768),(1736,74357719601440902302277839),(1737,7305658333200229924999),(1738,1085494519158710445),(1739,262474421489161483201370275844),(1740,14610330271413866733609),(1742,140204511576247),(1743,13208364209364596613161),(1744,9335183037310225391812),(1746,8117418661831949516936),(1748,1031446924644434117),(1749,11602029745596728857628841806401344117648094756905),(1750,122059146510471),(1752,136904499298328),(1754,7231862348606625349765),(1755,1387137825576951828),(1756,140201625337998),(1758,2576175537922622588514282166984740),(1760,16107348102),(1761,9335043388883439091857),(1763,1148519072331612183),(1764,13577312601638340788271),(1765,14899421331),(1768,102266930741393),(1769,999894786331918486),(1770,115465993148859566883962927),(1772,2072760),(1773,1477231810236194886),(1774,132503769137314),(1775,136351724003460),(1777,628947897750361596845895303334),(1778,99136086609449548123275269),(1780,12655038453846748413990),(1784,136354543149262),(1785,1117016417277452433),(1787,13614192578987347722262),(1788,136354543165644),(1789,136349106315289),(1790,9150521906048984481808),(1791,4685981949314176983048),(1792,1139536614571491490),(1796,14093884496541143916583),(1797,1117014767204663446),(1798,9150657044827889516646),(1799,12654826762671814287367),(1800,1085493418036633764),(1801,1148554259522642124),(1802,1148554810351878313),(1804,1860096053819924562),(1805,63477573957288180182837350397078986774),(1808,1121476580557750344),(1809,1112516666678870180),(1810,1603372184301789285),(1811,1135007721545826428),(1812,314470925933311839435676106760),(1813,4649056922774018555943),(1814,421971072473048145111643598972307040837654),(1815,8276094662233603991441755194736706),(1816,279805582297442758076450619465),(1823,74357461319992925010387087),(1824,932355635596632200),(1825,1481746407194722384),(1826,138000991568022),(1827,1148557008704086178),(1829,1747451636101980164),(1830,4575269946479180365861),(1833,3984960646211910934569),(1835,846767449990922373),(1836,963883583378350223),(1839,17114833116),(1840,99136086609449551411879953),(1841,140204713099471),(1848,1080995317645164711),(1849,13134536697924534214661),(1850,3800421130838347161625),(1852,837764099563708551),(1854,37783470270965980770877486),(1855,12282355865),(1860,9150575965740274655380),(1865,15348082927576656674823),(1866,3800421132487614603289),(1867,135804451586196),(1868,1878069771338743868),(1869,123314344747334449559576642),(1870,3431418694817707868166),(1871,61146779985817524438604509915531132972),(1873,11363433067675876753413),(1874,1139543209158131865),(1875,124806919282863),(1877,1013431976714690705),(1878,1117016417411662028),(1879,3023159),(1880,17046683720),(1881,17047494782),(1882,136902620217416),(1884,13429734148748914237484),(1886,16644644960),(1888,1040442027123286151),(1891,72237118192657723724185622),(1892,2072812),(1894,12349456546),(1895,120958896709765),(1896,1139531664621584529),(1897,122059683446929),(1898,123708950888593),(1899,127008962584740),(1900,932341889956454536),(1902,1130524462682316933),(1903,12282364057),(1904,1026935627428962436),(1905,1387141674538803220),(1907,15089733919008555704326),(1908,1022608598670229528097451335705),(1909,1400689311288639550),(1911,1044961022799651021),(1912,1116993873530069017),(1914,8227819876156455968841),(1918,12618036868861837647879),(1919,15237506057473787895815),(1920,124825649622825273462874167),(1921,609138438975003871660595593416),(1924,16577429691),(1927,140202833543330),(1930,15101247574),(1932,255046176679795871702692831273),(1933,1335320),(1939,1121476580557750358),(1940,1761443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64a2a3ccbd0325 0xa9c229455198ee 0x156e67b819288a7 0x64a174c2e90325) (w 0x2d7c0c9456593a2 0x9c615382708ad7 0x64a067c2a7019d 0x24cc0c9447188e2)) (q (w 0x3de07b81928ae7 0xfa10cc2a70431 0x34c0c9403f854e 0x8fe11f819281a7) (w 0x64a153cbf30325 0xc840c9458d99ea 0x166e66d81928643 0x64a06bc0d70325))) (q (q (w 0x36540c940eb81d6 0x100620081928b47 0x64a2d5ca210325 0x2b5c0a1405d80ba) (w 0x50e144817b04e6 0x1aea0c9c18f0e21 0x182438c83a906fa 0x1a1c34586691cfa)) (q (w 0x179e4e68ecc86fb 0xc360f7830d0751 0x1712303c18b0561 0x14f2304c4d109c2) (w 0x36c69181890cbe 0x18561478cb90556 0xa3c164886b1179 0x15dc6d08b068c97)))) (q (q (q (w 0xabc438822a8cbf 0x248439b880b055a 0x3804121867f051e 0x197c49285d510d2) (w 0x1a5c2d28e53123a 0x2a3c17888970192 0x26c4495800d123e 0x238c48d46778656)) (q (w 0x1bdc7688c8b1036 0xccc07c80fb01fe 0x21a44908a2b0592 0x26c4495828f11ca) (w 0x1ad619586970b4a 0x1ad433b80db1b01 0x38042e3892517c2 0x19cc729891d0cbe))) (q (q (w 0x138c34b86930b4a 0x2a3c0de80c910d2 0x3448f82f1112e 0x28b4480465f8656) (w 0x114c03789250d6a 0x247448d82c51c02 0x19cc729849917c2 0x3b242718a750b4a)) (q (w 0x6f4064886907d6 0x247c1788897151e 0x246a1f5c35b001a 0x18c32544539202) (w 0x18e0f581ed04ce 0x218a0f5c3330ded 0x398c2838be10656 0x197a33bc92b138a))))) (q (q (q (q (w 0x1ad61f5872f13ae 0x8a21f5c3eb0cbd 0x1c9c3858be900c6 0x3ec07f86f707d6) (w 0x1ad451582c90666 0xa3c47289210cee 0x225c54781bd0192 0x18e006891f05e2)) (q (w 0x1c2c5f4849d120d 0x247c17888970e4e 0xb121f5ca8f001a 0x1264229465f80de) (w 0x1d243ae83d306ca 0xa945f082c50d62 0x197c0f782691036 0x141c07c87270e16))) (q (q (w 0x28ac0f589c51256 0x6440c7892111ca 0xb2407d80ff07d6 0x6f41478721130e) (w 0x3448f82f1112e 0x1502229c0c9151e 0x16fc12f862307c6 0x325c0378be103de)) (q (w 0x114c49282290aee 0x7ac49589c50a0e 0x3fc1f581891a66 0x1c2c51582c901f6) (w 0x24843908727130e 0x6f4064828f11ca 0x247c1788897151e 0x2aec5f043eb801a)))) (q (q (q (w 0x24ac2838c970be2 0xd0c38a8d890666 0x225c66c8921048e 0x18c49483eb05e2) (w 0x97c54780c9051e 0x1524312859c848f 0x188431185d30b4a 0xbc444b81bd0836)) (q (w 0x18c494800d123e 0x26244928577151e 0x114e39987b90e5e 0x19a414a84b30d11) (w 0xd0c38a85e5061e 0x14f429085490492 0x2eec1ad8eb906f6 0x1d743dc84530756))) (q (q (w 0x354c39787331312 0x1ba43e087c9048e 0x24840c4818f15c2 0x247c66c81bd11ca) (w 0x225c114806f001a 0x24a41f580fb05e2 0x2a3c064828f00c6 0x97c49285770a52)) (q (w 0x261c4ef82fa848f 0x2fa4157870501be 0x23944908247127e 0x24a414783eb19b2) (w 0x225c11480c900c6 0x3ec006891f05e2 0x49c1574247951e 0x324547828f07d6)))))) (q (q (q (q (q (w 0x16fc439854085f7 0x24ac2838c9717c2 0x28ac17d818903d6 0x91c0f78705130e) (w 0x3240de88e51242 0x8a4037800d123e 0x3fc07d82f1112e 0x19744928577151e)) (q (w 0x24fc565870481f7 0x6f448e8d330e46 0x3fe44b828f19b2 0x5c41c882431161) (w 0x21a449084991236 0x1c2c0f7825f19b2 0xa3c164806f0e66 0xfac07f80fb037a))) (q (q (w 0x247c54780631252 0x225c11480c9001a 0xe0c5dd424785e2 0x9b438f8453000a) (w 0x824095817101ba 0x97c24c82471236 0x1b8c5f481ef031e 0x1ccc39a870b0eba)) (q (w 0x1bc07f80fb0592 0x247c0de88e50452 0xa3c1f58cd9001a 0x225c0318929151e) (w 0x185207dc0c905e2 0x98c1ad837d0982 0x2fa40f789010552 0x1ccc4c4870b0eba)))) (q (q (q (w 0x6f447289210e5e 0x3448f828f19b2 0x3f406e80df00de 0x18c49483eb037a) (w 0x3ec54780c9051e 0xbc444b800d123e 0x2af42ec870881fb 0xb2207fcd990e2a)) (q (w 0x63c07f8ae101aa 0x3f465c82af0622 0x1264037891b0856 0x6f44728921058a) (w 0xfac66c800d123e 0x18c4948a8f051e 0x3ec06482f1112e 0x35606f8ea280c7))) (q (q (w 0xbec35c80631239 0x2a3c064800d123e 0x34ca07dc2f1112e 0x32417880fb00c6) (w 0x28ac199864a80c7 0x2fa407dc18f0316 0x1c8439389870e16 0x28409e83c081fb)) (q (w 0xa940b68169101e 0x5ec32a8ddf1176 0xa6c18c82ba81ff 0x91e208853c8413) (w 0x9b620d84311bf9 0x2ab2154c65317c9 0x203a17dc313032a 0x120a18cc4b907ca))))) (q (q (q (q (w 0x266c4c08a151c36 0x209c5138b8c86fb 0x15e429c42118422 0x20f21b3c3670b7e) (w 0x249a031c06305e6 0xcf2179c91f001a 0x49469443c184e6 0x34a449343e5924e)) (q (w 0x198430b834487d7 0x249c324886900c6 0x90401b4453924a 0x23ba0d3c1a70a7e) (w 0x34143fa424185c2 0xab40c5818f0c5a 0x98c6e444b38562 0x1336266884c8a93))) (q (q (w 0xf46230845f07a1 0x38322cec63517c5 0x209a2f2c1b5037a 0x26b4030817117d6) (w 0xe7c24e8497126e 0x9d42f9861c8c2b 0x1384219880f15ae 0x15e43c0853309a2)) (q (w 0x2db44134533893a 0x203c56b827502e2 0x9d626881550866 0x26b43c0853306ce) (w 0x127424b8937073e 0x384413a893686cf 0xe7c4d6878106ce 0x17ba13ac49d092e)))) (q (q (q (w 0xd9e5ab86a70972 0x2e7c19e8a0905e9 0x209c40780890512 0x263420d817109a2) (w 0xd9c4b6866509de 0x150431d85a50b82 0x1e047118e111402 0x26b42bc849f06d2)) (q (w 0x249c24b8937073e 0x138c4b584c10916 0x9d613a8615093a 0x2241448b8b0355) (w 0x203c2198171104e 0x5c405e88268113 0x8c469b823b082e 0x1384219880f0112))) (q (q (w 0x24dc30a827509a2 0x12741cf89ad092e 0x3a45cf40898af2 0x349c2308b9e8463) (w 0x209c22382890462 0x24dc1cf89ad02e2 0x2260448497093a 0x159c45282d7129d)) (q (w 0x25941b483b10b02 0x3af424f884b0112 0x253a118c48b124e 0x22940d582d71dae) (w 0x127c425808912ca 0x9d624589271d7a 0xd9e4c0899b1379 0xa0c05c81530685))))))) (q (q (q (q (q (q (w 0x3d408d88db04ea 0x504693896d02ca 0x17141e8821114e2 0x1c050888500ee) (w 0x3af40b888270112 0x22d205cc49f1096 0x236a108c5551156 0x46c4a7896d05ae)) (q (w 0x2d3c2b388a5178e 0x2e7c1d8858118ba 0x1dc05c8435071e 0x1e0410880a1110a) (w 0x209c044896506d2 0x127c4258ebd02e2 0x236a03bc48b124e 0x2dc11880b99536))) (q (q (w 0x14fc0ab896d007e 0x4fc1728bc7081e 0xa0c62e85cf0636 0x2945cf827d1572) (w 0x11b427084e3086a 0xda43c080770c12 0x3af40b888270112 0x8c201fc49f1096)) (q (w 0x36e462e896d081e 0x236c09e8781017e 0x182405284351412 0x209c044803f1356) (w 0x127c4258ebd02e2 0x2f40aa834280ef 0x10d405280770286 0xfc07489ab0c12)))) (q (q (q (w 0x22475e8171104e 0x119201fc49f1096 0x2afc23e40778232 0x175c1c2898113be) (w 0x13bc4de40b789da 0xd9a08cc99b1302 0xaea0a1c4ef0baa 0x13846064155834a)) (q (w 0x138c1958ece82af 0x12602488a48423 0x358a118c4230745 0x2c4a122c2fd048a) (w 0x13fc75542758db2 0x37cc6af8e2885fb 0x310475689650836 0x25b40818271129e))) (q (q (w 0x315448a8883124e 0x126c1e483bf092e 0xda624c848909ae 0xe3e48a8c4d124d) (w 0xda624d83691349 0xd0a1d1c4991ab9 0x1264493832f0db6 0x2bfc34985c70cea)) (q (w 0x135c1d1817b092e 0x37dc30543b18656 0x147c355841b0ba6 0x113c28f43c99c26) (w 0x9743b184e70146 0x25941e485fd12da 0xdfc63381b50206 0x12436d894f122a))))) (q (q (q (q (w 0x2454425894f1d2a 0x169478a8219092e 0x1a4c18f831d0d1e 0xda41d885c50ce6) (w 0x12641d1817b09ae 0x36420bdc49b0912 0x5ec01a43698816 0xe8e2e385c482f7)) (q (w 0x61a1d8c49912c9 0x14b400f85a90d7a 0x160c5c0401f8a5e 0x4fc685815c830f) (w 0x57633a84e312ea 0x261c4cd8e091455 0x3cc19143c9866a 0x12cc4ea8d308647))) (q (q (w 0x18b41488293031e 0x37621e8c2ad0562 0x1ffc34f440f80c6 0x8161028048882f) (w 0x122232c0610579 0xa7415c41a18342 0x11f653f889288db 0x2dba259cbf916e1)) (q (w 0xada25cc8fd0216 0x2c6419f44d78c7e 0x9a4599433f843e 0x24ec4978909103a) (w 0x184174452f926a 0x1e603c804885d3 0x14ce3e589e50f15 0x24da2b3c9ed0091)))) (q (q (q (w 0xbe45eb4579801a 0x2a9c13a89908b03 0x26244ef899b1aaa 0x131426187d30fa2) (w 0x169c2918c250c16 0x9d62ea842b0cca 0x160e2d684c51849 0x265a010c0210189)) (q (w 0x2d6434a40c59dd6 0x132e26583528b83 0x23f22f7c49911f9 0x3ca41a945fd8452) (w 0x128447e46158f4a 0x192e78d83528c3b 0x19761a9849d1105 0x1ea419882dd0301))) (q (q (w 0x295474a875910b6 0xd4c1ad800d0fb2 0x23f432586150f16 0x5a0c0c65d0f22) (w 0xdd451f828702e2 0x15542c2864b042a 0x220c00681810092 0x132c3f1869906a6)) (q (w 0x8561a98883093a 0x85444582f11c29 0x15540c080491106 0xbc43d1418186a6) (w 0x6042bb8353042b 0x35142aa43318aaa 0x3a5479343758302 0xcc402483750f96)))))) (q (q (q (q (q (w 0x1e440068f1b0fb2 0x23f40c083530f02 0xcc624c87e28303 0x155447e85850429) (w 0xe7c1978878842b 0xc542fe81810eaa 0x155210ac79d042a 0x8563ce82151882)) (q (w 0x9c2197c5870091 0xa8c57a4271824a 0xc66204831886a7 0x215a1bac6550a0d) (w 0x11140c64409877e 0x132e33888c0831b 0x301a153c299054d 0x165c67c42d585aa))) (q (q (w 0x16562ca89f28b0f 0x19ba2cbc5971409 0x2446a8434b8696 0x100600984008bfb) (w 0x2342122c2490489 0x128412042498bba 0x5de0c781768483 0x122181c5a90605)) (q (w 0x9e402445858b0a 0x9ee13d804884f3 0x1220cdc19b0091 0xa0c024426f84de) (w 0xa1614280488507 0x1222bfc57f0091 0x15a4024457b8af6 0x15be2b780488ad3)))) (q (q (q (w 0x1222bac5750091 0xb7c02442f185e2 0xb9e173804885bf 0x122143c2870091) (w 0x21c02441f983f2 0x20e0418048810f 0x12203fc07f0091 0x1ec024407580ea)) (q (w 0x67e0cf804880f7 0x1220fdc1fb0091 0x73402441cb8396 0x74e0e98048839b) (w 0x1220e8c1d10091 0x68c024419d833a 0x21604280488347 0x1220e7c1cf0091))) (q (q (w 0x7fc024401b8036 0x80e101804883ff 0x76a024c2010091 0x7840ee41db83c2) (w 0x6be0f081ae83bb 0x6b20d5c1e10355 0x78404541ad83c2 0x8060f0828a8117)) (q (w 0x163a145c1e10b21 0x7842c5458f83c2 0x7860f082f48b17 0x2c82159cbb50565) (w 0x68429e42f58c0a 0x14f411e81aa8b23 0x7442ae45398a72 0x185600183448b53))))) (q (q (q (q (w 0x16a2325c57b0b21 0x15dc29c45a98cb2 0x1afc1aa85568cbb 0x1e841ac85550bd2) (w 0x155e16f82ce86ab 0xd562aa856f06a9 0x197e14282df0689 0xbc4171865d0a65)) (q (w 0xa245f58345061e 0xd640c08171002e 0xdfc2aa861d0fc2 0xc54114800d0fb2) (w 0x198200bc8750f4a 0x23f2299c58505e2 0x5e2f787e3002e 0xd522f7c6490cc1))) (q (q (w 0x8f40ff43558ca2 0x174c0da861b1492 0xa1411485a11a12 0x17bc3c587a109de) (w 0xc542c2801b0c96 0x19fc1ac81810aaa 0x343ec8017042a 0x60630e87e10206)) (q (w 0x1f840c08e951c41 0xcc400687d90c3a 0xb7466a886e8303 0x6043e5864f002e) (w 0x3c9c47e81818aaa 0xd543d0421591fa 0x2c7c3778174847b 0xdfc0328d2c862b)))) (q (q (q (w 0x7415740658086 0x338a00ec0df0256 0x73c10a433185be 0x19cc19584d2839f) (w 0xd662ef89a686ab 0x134e00684a11085 0x13042718d1b12d5 0x2ff4509896a8c37)) (q (w 0x1f743b780db0c36 0x1c1c387830f13ae 0x18141348d4f15d2 0x14a4216806d051e) (w 0x1eec577461b8322 0xb7c580461d9012 0x2c10a464b83a2 0x1502005c0150022))) (q (q (w 0x30200ac5bf06de 0x4ac02c8d5f0506 0x40c15787290dc6 0x14c3f3465d851e) (w 0x14e2d482df073a 0x16a6142857b0c45 0x29a44b685d30d4d 0xb7c46d466f8692)) (q (w 0xabc187828f068e 0x1ef436480db0562 0x18ec31a89270cde 0x357c56243478a42) (w 0xa0c5268671904e 0x348c33783470f76 0xb3431a863b0a42 0x126c42583c3077e)))))))) (q (q (q (q (q (q (q (w 0x1224493894f06fe 0x125c48a84d506de 0xfcc1f485a912ca 0x357c2cf46738932) (w 0xdfc141866f104e 0x148431d8635122a 0x126c4258d23068e 0x13541b78489124e)) (q (w 0x16a44b28497122a 0xd1e24c83f307d2 0x14fc0fd81f90689 0xfcc1b7894f068e) (w 0x24520fcc6730932 0x32fc4b641fb8ce2 0x201c28f84e71ab6 0x19bc5ad87b912d6))) (q (q (w 0x14fc5ac86350a42 0x16a44b281f90312 0x249c4a783f307d2 0x245426a836f0912) (w 0x5a20fcc499092e 0x32c65f896d1dea 0x118423980cb819a 0x1d42df821512ca)) (q (w 0x110c06083f500fe 0xdbc24489270506 0x126424b891509aa 0x27841228646819b) (w 0x25b43328c6f1bfe 0xf9c2e3896b197e 0x23ec4ac83d30b4a 0x6d42ab88da848b)))) (q (q (q (w 0x38a42a680f90206 0xd1e4a7837f0baa 0x28a42e980f91581 0x14741a3896d192a) (w 0x253c1bf824507ea 0x277c4c0842f0c0a 0xd244b6454d9336 0x147431a85210d52)) (q (w 0x6741fa853f16b2 0x26244ef854d0b96 0xdfc0fd87590eae 0x357c4138915129e) (w 0x11042df85a8833b 0x14fc03083dc8a9b 0xfd40fc81a105ce 0x19ba0fcc36f09aa))) (q (q (w 0x14fc5ac86350a42 0x6743ab81a113be 0x7e46f983e903f6 0xdfc24d884b0786) (w 0xdbc2448927129e 0x259424b891509aa 0x25b20cec4990a9a 0x1d5c4ef8cbf068e)) (q (w 0x209c6af81fb085e 0x33448a894f06fe 0x6741f385c70ed6 0x249c24b854d12ca) (w 0x126c42584d50912 0xf12066c499129e 0x3a5446d888305b6 0x125c48a849b1096))))) (q (q (q (q (w 0x8520cec499129e 0x29ba065c9150196 0x348c06581f994ca 0x122449388830a72) (w 0xa40138c6c8197 0x220c0ce80cb0c1e 0x1224493894f092e 0x388c15340278932)) (q (w 0x2af40c481b5048a 0x26044ef899b1af2 0x1d643ab870f1312 0x209c0fd82690ec2) (w 0x1dac4b2858f004e 0x1bc1bf85bf07ce 0x33474a88db0806 0x125c48a849b1096))) (q (q (w 0xdbc2448927129e 0x35e2013c49909aa 0x1d842a0870f0312 0x209c30281fb0b1e) (w 0xbc0d58a9a8053 0x5241728ddc8197 0x32c29f8d2302a6 0x259422083f50136)) (q (w 0x236c1bf88830052 0x126c42580cd1d2a 0x249c4a78497122a 0x126426a836f0912) (w 0x2541fa4029804e 0xdbc01380290886 0xf3410f402789aa 0x1aac33c85f715ae)))) (q (q (q (w 0x32ba014c5271b3a 0x15743a7837706ca 0xd5c01c81d30d7a 0x11cc31b845508c2) (w 0x36c09480df01ba 0x23ec49388830cba 0x14c46d409b922a 0x172c0c481a30136)) (q (w 0x164429e85c70ed6 0xefc2b482cd1dde 0x10241b7852907a6 0x377a04dc5270786) (w 0x7e410a40cb81e6 0x126444180cd9412 0x115c2798e188293 0x184c6a380570fa2))) (q (q (w 0x37fc58e81d91c7e 0x2d744b68215043e 0x10bc65f8ddf1412 0x524413808b04d2) (w 0xefc1fa85a50b96 0x23ec441895907a6 0xf0c20489650a4e 0x2454288809b00de)) (q (w 0x212c138896b092e 0xdbc24489270936 0x9c32c849909aa 0x14fc11d81aa8293) (w 0x26c293814907e6 0x126424d884b004e 0x13541b78489092e 0xfcc017853e8293)))))) (q (q (q (q (q (w 0x22c079803682a7 0x32fc22586a2833b 0x10241df8ecf0636 0x54c1fa85cb0786) (w 0x9161b784d50a4e 0x67465f85351651 0xe740a983f5048a 0x149c1df8149000e)) (q (w 0x125c04d83c30812 0xdbc244849b1096 0x9c32c849909aa 0x14dc3a183368293) (w 0xe4c68c871b0416 0x199449f8aa703f6 0x26244cd8a4d0fba 0x1c34387896d13ae))) (q (q (w 0x7c401487070e0a 0x209c29f82690312 0x106c28e8df307ce 0x25641e982bf0292) (w 0x259429388fb1106 0x26c03783c30812 0x9c44b58497122a 0x1224493849b1096)) (q (w 0x126401384d506de 0x275c49f81b28053 0x6240f887070e0a 0xf9c413853f04d2) (w 0x1bc4ac83c31be6 0x8ec01781aa8293 0x3a5a105c53f07ea 0x14d40d5868d0066)))) (q (q (q (w 0x2b5c5328c0e8067 0x126c26a819d1d9e 0x1dac24c8883092e 0x10bc3328b0a833b) (w 0x32fc413896d04d2 0x11841ab830f03f2 0x2594441847302be 0x6ae3b585a512d6)) (q (w 0x1b744eb885f0365 0x6ac06d8ba30dbe 0x82c2e58033033a 0x25ac01488db0292) (w 0x249c4ac83bf04e2 0xf0c20489650a4e 0xdbc24480270136 0x212c24b891509aa))) (q (q (w 0x57a014c4990936 0x1dac019c0f500c2 0xa41e184090b8e 0x392a0a4c4d5004e) (w 0x90c6ff87130002 0x25b42e180b318e2 0x26043698a4d043e 0x1c14386805d197e)) (q (w 0x209c134842f1af2 0xf4c07a80951112 0x23ec44189590a52 0x1bc1e1840912ca) (w 0x8fc24b89150136 0xa406988db0206 0x1224493849b1096 0x149c29f81890932))))) (q (q (q (q (w 0x5241fa808f004e 0xca000c36f09aa 0x1354014800107d2 0xa607a84648003) (w 0xce06e8293055d 0x2dc202ec2e115d9 0x1b244ef87fd175e 0x68c54b408f8e42)) (q (w 0x354a04dc5690a4e 0xa7c19840b38966 0x80c13c826f043e 0x52069c57503a2) (w 0xa840e740158aee 0x8520a4c9b9059e 0x5b409e813f1cf2 0x93451a419d82d2))) (q (q (w 0x35f20d1c2631046 0x30c46aa81ab8dae 0x182445a41cf8b4e 0x8fe1888ee28407) (w 0x16b449f8ce50779 0x195443e42458afa 0x9c603a8c12849b 0xac2149c5850bdd)) (q (w 0x65429642a794e6 0xc4c2da8ad10b6a 0xb362778efc832b 0x166216dc4070c79) (w 0xc9434842e58ca6 0x140c1d189988663 0x7de45f84cb03ee 0x19e42fb8279043d)))) (q (q (q (w 0xd1e35486ab0686 0xe4e4a88e9511b9 0x1965d380650905 0xe8e38084f90b89) (w 0x1944325863f15b1 0x2400780168787 0x35462f43cd8026 0xf764b8862f08ae)) (q (w 0x5c16c80f3094d 0x29c31d86430c82 0x75412e8e3f0156 0xf3450488b10bda) (w 0x20c00b40ab8cb2 0x8946b6407980f2 0x20e4649800a8107 0xb660da8b26844b))) (q (q (w 0x2a087c10f131d 0x3c10a43cd814a 0x8ca004c0130012 0x1a0474f400f85be) (w 0x2a009c4c3098a 0xd2a119cc93054a 0xa0c02443f38032 0xfd6141833c8093)) (q (w 0x112e1a2826f1d99 0x8f2232cc3f107d 0x30211ec07b010a 0x364a13dc09304f6) (w 0xe6c0e98075023a 0x16e1c0805a8937 0x3612253c0ef12ed 0x34720bec17d1ce2))))))) (q (q (q (q (q (q (w 0x95c0ee44b39572 0x3c459d82ba84af 0x55619681548997 0x365a196c1d90aa9) (w 0x13a427244d587b2 0x338466981c70622 0x71e1c0837f0856 0x1b54292834f0d61)) (q (w 0x98c0c783650e92 0x71c3918abd03da 0xdfc2158a0300de 0x19e454541c78702) (w 0x9cc55c816115ae 0x95a05dc0c10176 0x5b466b8e45009a 0xba441a404d8222))) (q (q (w 0x9ce1478cd884af 0x2e721a7c2e91081 0x1fc2aa45038622 0x133c005451d80ea) (w 0x56409e8016899f 0x138404a807500fe 0x9c200bc287199a 0xc8c0058215012a)) (q (w 0x12c02285528a43 0x14960798a8c808b 0x2ee229ac0ef1819 0xf3405f454190e6) (w 0x10ec00540bf999a 0x2fe1438ccd017e 0x244c5a3847d0c21 0xcf431f8c34850f)))) (q (q (q (w 0x294284816c879b 0x16522a9c11f08fb 0x1bea2aeccd9043a 0xaba2c8c5dd04c6) (w 0x203a2ccc2ad1c9a 0x15fc33041f383e6 0x20cc204880e8b3f 0x16fe2848da88b53)) (q (w 0x1e3c4e3841f0af9 0x110c00545c58baa 0x330400545cb8872 0x6f407e44fd89fa) (w 0x3ec398895681fb 0xa3c11f82af139e 0x9cc3328b9b037a 0x18745268a6281f7))) (q (q (w 0x5b424284188bdb 0x94c12a808d0a12 0x171c1a18ed10016 0xcac1aa8e010d2e) (w 0x27e45a442538012 0x95670082e30d26 0x175420b43558656 0xd560048354882f)) (q (w 0x179a12ac00904a9 0xf2242c009023e 0xc4c303403d84ea 0x9ac05883a884eb) (w 0x1c7420f837b080a 0x17542e286d5139e 0x356c4028a0b100e 0x2a9c6db87f28163))))) (q (q (q (q (w 0x8fc05844058b5e 0x356c40586c9080a 0x34d2058c6650baa 0x397c46f440580d6) (w 0x18fc73886a68b8b 0x248a2f7c9b9059e 0x94a1bdc37b0706 0xcac24589c90982)) (q (w 0x2462042538982 0x37045a28bb08707 0x238c0af8827144e 0x6441c189651a16) (w 0x18fc33a82531286 0xcac7648a750b4a 0x123442589370982 0x94c0f08dd884a7))) (q (q (w 0xe5c10a4253891a 0x38041378342872f 0x9c2303c0090656 0x37040b88827144e) (w 0xcac68584c102be 0xe0c53a86751d92 0x852303c4c10c0e 0x148231acdc1151a)) (q (w 0x118c141851d1db2 0x4746fd832b1532 0x8544ad8bb88a3b 0x181c49b45219b82) (w 0xd9601283648c0f 0xd4e0518353043d 0x123442582530c0d 0x9b413d835284a7)))) (q (q (q (w 0x209c2af8283173e 0x106c2158431122a 0x3b4c407426d8012 0x9ee231811f16fe) (w 0x26c31a838b0d65 0xd4e22e86571952 0x121646d82df0909 0x2a9c605830b12f1)) (q (w 0x1e543c989891336 0x2e6c058430b8cca 0x37042a040b18cca 0xd4c24d85090a0a) (w 0x2014505820e86a7 0xd4c4a78d5b0162 0x130401f89150856 0x13142618171104e))) (q (q (w 0x2c64b2895911f6 0x180a107cb7712c9 0x7343f8825d1336 0xc3c56b88ff0146) (w 0x24141849b116a 0x97401e894e84bb 0x5c441380b11286 0x259447d89590982)) (q (w 0xf64b58515090a 0x2c62468515126d 0x212c15f81e11de1 0x1edc1e8425d8012) (w 0xdec34085af0d92 0x17b4634880b100a 0x199426184c51ab6 0x52c0b243538856)))))) (q (q (q (q (q (w 0x180466f8343014e 0x14242df85611772 0x32a429381d90736 0x18d448a8353129e) (w 0x23ec4ac84c1007e 0x196c4b2869908ba 0x2d3a053c11f1412 0x209c1a188b50142)) (q (w 0x64408988e3061e 0x47c05389430b4e 0x236c00489650982 0xf44b580b104ba) (w 0x123449b884b04a6 0x2bb419d8342807b 0x1fc6d240a78012 0x2c60048ecf0122))) (q (q (w 0x4f454c8c2f02b1 0x204a0a5c00901d2 0x1d40c680bf16fe 0xe2c0a582150142) (w 0x1d60b888270162 0x24da05fc327184d 0x32a203ac4c100ea 0xccc43641d98cae)) (q (w 0x283c13980fb01aa 0x19940de80fd1736 0x14140ec40fb851e 0x223207ec45d0b52) (w 0x2540fc425d809e 0x37ec0fcc009088a 0x236c12e8b7f06a7 0xe407e894f01f6)))) (q (q (q (w 0x245422e88fb12b2 0x3ee292838b007e 0x3a40cc85bf1771 0x3ee29280fb042a) (w 0x6d47678af715ad 0x253c0b8816f104e 0x3ec4a1860500d2 0xdee00480f3160a)) (q (w 0x5b40a0841303e5 0x236c08f888d1166 0x7ce5ba845d06f6 0x253c034825d11b5) (w 0x7cc1c5821503b2 0x3ec4a1860508ba 0x130426284c30a2a 0xdc0e4808a80d3))) (q (q (w 0x122c56b8327035a 0x3cc04c837102be 0xd4c10a40378012 0x3ec0348b7f006e) (w 0x130c01e80750a2a 0x212c129896b098a 0xde24684c1126e 0x190c5bf83ef019d)) (q (w 0x6640ac86390c7e 0x282409e814501b2 0x130401b80e9022e 0x37ea01bc48d08ba) (w 0x123449b884b0162 0x13c154403d8982 0x142c0dd838b042a 0xdc4b6803d009f))))) (q (q (q (q (w 0x6346af403d891a 0x22d4413406980b2 0x64408988c9061e 0x1c29289430b4e) (w 0x25942158007809e 0xb94260896b16ea 0xdc4b6884b007a 0x24246893704a6)) (q (w 0x5ec20188da806f 0xde2448036807b 0x250a007c009001d 0x1d7418640758226) (w 0x494247408b8e16 0x148201bc037019f 0xcac2458a990a3a 0x1032074c93709c6))) (q (q (w 0x5b41c5809100fe 0x212a03fc283014a 0x267428140e981d2 0x13c467489cf1322) (w 0x309407085af09d6 0x256401b820f0b06 0x19944b28b9b11f6 0x52c10a40e1929e)) (q (w 0x45e05880fb8716 0x13843048b7f00fd 0x5c4413849b022e 0x3a44b580e11096) (w 0x1fc30440e1926e 0x209c285804f0162 0x25b4425893702e2 0x32e2070c48501c2)))) (q (q (q (w 0x134400540e993ea 0x28408b414589c2 0x1fc005881309a2 0x7e408b407f96fe) (w 0x5c4413807f09c2 0x1fe425893701c2 0x38618883130e29 0xafc08bc1e10679)) (q (w 0x3341f38b4a82f7 0x9ec11680951762 0x2845a7817b11b6 0x209c10888b50716) (w 0x212c19584e302e2 0x5ee004807f126e 0x164450180411001 0x1f4c364812b14c6))) (q (q (w 0x1b043fe86df0eb2 0x1994215806f0d0e 0x2943048a648083 0x6360048b4f016a) (w 0x142428283190a81 0x2adc05e894301b6 0x30bc08980410146 0xd0c1878ad7064e)) (q (w 0x314c0f0811f031a 0x5ec4b58171104e 0x23ec4ac803712da 0x24dc48a896500fe) (w 0xcf2020c0091096 0x5ac62e81e102a2 0x182411280a5023e 0x209c285800709c2))))))))) (q (q (q (q (q (q (q (q (w 0x10462a896b02e2 0x24dc42589150856 0x122c004896500fe 0x2dfc27081f8800f) (w 0x47c191821504ba 0x10622e8a090aa6 0xdc074811f91b6 0x24172896d0cca)) (q (w 0x104144811682a3 0x5c44138151061e 0x1fc003838312d6 0x106245884b126e) (w 0x3f419184d101f5 0x7ba07dcbdb0b52 0x262438585030722 0x1b2c5cd872f0e66))) (q (q (w 0x1994147827f037a 0x341c3fe850281fb 0x250c0c8816f0612 0x9fc07e894f01f6) (w 0x23ec4ac8037051e 0x199448a806f0c0a 0xb944b68c4112d6 0x209c08f8009104e)) (q (w 0x37406f8171024e 0x212c02089370916 0x1e244800700fe 0x290201bc009043d) (w 0x2456b40418012 0x3ee004886e80ff 0x2ae207ec009063d 0x241ab41178012)))) (q (q (q (w 0x5460048bfe823f 0x23ca0b7c0091855 0x24632417b8012 0x6ee0048c528333) (w 0x2f720e4c00918d5 0x246e941f38012 0x83e0048ea483f3 0x370a10fc0091c8d)) (q (w 0x2476842258012 0x94e0048f0e845b 0x183a12ec0090c2d 0x240fa427b8012) (w 0xaa60048c4283eb 0x2bb2172c0091901 0x2469f43098012 0xc8e0048b04863f))) (q (q (w 0x31721a9c0091b49 0x2461743578012 0xcee004833a86f7 0xf121cdc0090b55) (w 0x246ee43c58012 0xf9e0048c2887a3 0x152201c0090bcd 0x246e840558012)) (q (w 0xcfe004833e881b 0x112a0cec0090339 0x241a3444b8012 0x176004805c868f) (w 0x332069c00901a5 0x2425940cd8012 0x2600480ba890b 0x1bea003c0cf000d))))) (q (q (q (q (w 0x2ee2ea81bd156a 0x33e4358eaf0b21 0x122e03682690175 0x123e25d8c4511f9) (w 0x152413181b91569 0x126e68289ce8373 0x1a259c2f10b3d 0x38ac1634007891a)) (q (w 0x7fc0ef82048977 0x2cc3128a0e83bf 0x134628884a88167 0x376c6a344eb800e) (w 0x2b0425684f50eae 0x253c2ea837f0ec6 0x40c48a895911f6 0xe72278c007124e))) (q (q (w 0x2ca4300825b1b5a 0x2a6212dc3691e06 0x74c0e688fd00fe 0x26c205840708a2) (w 0x12fc43941d38ad2 0x147c12d81d30c66 0x11a42b48527000e 0x15a40008a171bf2)) (q (w 0xda0e9c03d0a4e 0x50405f867b071a 0x3ab4407844f097e 0x37c48840bf9bf2) (w 0xc3c47f83d50fe2 0x96e2d386650686 0x1d643d48773161d 0x209c6af8b15195a)))) (q (q (q (w 0x1c4938103122a 0x16c6b043698b4e 0x1fc4390875703fa 0x21744888a190666) (w 0x11bc6a384f3095e 0xda421783db06c2 0x40c1478665104e 0x25640038927122a)) (q (w 0x169c278854311f6 0x24544938d5f1bfe 0x117c05f41fd800e 0x139c28f85cb0886) (w 0x25ac49382fd04b6 0xa0c0038965007a 0x150c0e9894303fa 0xf44b584c109e2))) (q (q (w 0x25944b684eb126e 0xb6461040bf9096 0x7f61bf85d513be 0x156410685f900a5) (w 0x15a432c81d11bc6 0xb7c22540538a4e 0x2fe05f88db05b3 0xf44a78b67126d)) (q (w 0xbf600389270432 0xf7c1eb8e431bb5 0x256447d8d4686c3 0xdfc3b184ad06c2) (w 0x37fc4a78b670baa 0x24540378007124e 0x35540d943619096 0x1d643ab86c91312)))))) (q (q (q (q (q (w 0xf6c1eb8aa10ec2 0x1da4070436987be 0x1cdc364876d03d2 0x1dfc3bb83350666) (w 0x13cc25785c310ba 0xa3c08183691a8e 0x7a60378dff0cca 0x37e445a8ddf16dd)) (q (w 0x1a1418783699d9e 0x2b6c3ac88271312 0xf7c1ed83d70756 0x25b433284c107a6) (w 0x61433e438d91b6 0x2b9c148823f0c62 0x201c3938aa712f2 0x177404587f90ef6))) (q (q (w 0x9a421789c70ba6 0x150c0f4866500de 0xc6c2428dde830b 0x203c1b480a51daa) (w 0x13040c288270002 0x351c25784f30956 0x149c46d8659071a 0x14a42a181e9126e)) (q (w 0x2594037896d1bfe 0x23ec4ac8007124e 0xbf44b5836109d6 0x245405f896512da) (w 0x13146d541859096 0x7a633284ef0986 0x3b3c1b480950199 0x209c18dcdf3019b)))) (q (q (q (w 0xe346a384ab0c32 0xc4418981e9126e 0x169c08988db061e 0x6144a18191013e) (w 0x1bc17e896b1bfe 0x256447d8915017e 0x249c4b689651096 0x32aa05fc4c1000e)) (q (w 0x13240bc83df07b6 0x3e40da855682f3 0xa3c2e18b3511b6 0x20143b687790f6e) (w 0x19ac2578d111006 0x1c493896d0baa 0x23ec0bc41858a46 0xd8629185d512b2))) (q (q (w 0x1874313877d12e5 0xda62778385030e 0x24dc1b4818506c1 0x249c4b6896b007a) (w 0x61601f8943000e 0xbb41488d051b05 0x1db43db87d70ea2 0x201440383870f52)) (q (w 0x12bc68881871006 0x6140bc83b50cd6 0x250c277852306d2 0x253c01f89370baa) (w 0x23ec4b58219007a 0x1c493896d12b2 0x14646344179873e 0x25b42778665129e))))) (q (q (q (q (w 0x6162d38007124e 0xb7c06981710abd 0x209c141825a830f 0x150c0c388db02e2) (w 0x13bc01f8943030a 0x25944b68007124e 0xdc4ca8dde830b 0x1fc19e827903f2)) (q (w 0x1cc45aa418785be 0x338a12dca3703f3 0x34c04289d90542 0x3af2042c2df03a2) (w 0x259405f8179030a 0x7a475e41859096 0x169c08983110626 0x2564003892712da))) (q (q (w 0x258c3f641d191f6 0x200c3a487a919e6 0x13d44da8c0b0daa 0xc4c0e883b30bb6) (w 0x250c2d381130622 0x5e43328185007e 0x212c4ac80bf073e 0x1c493896d12ca)) (q (w 0x5e6000880e817f 0x50c77387210b31 0x61608189dd066a 0x1c841668ee70559) (w 0xb7c1258b371bd2 0x19b40c288db066e 0x23ec5648c330c52 0xf449b84ef12b2)))) (q (q (q (w 0x616003892712d6 0x3b9c35b81970561 0x1b243bc82cd174e 0x65e277880b100a) (w 0xcdc39089df0db1 0x18a43368c37043a 0x65c5648c33030a 0xf449b84ef11f6)) (q (w 0x148c003892712d6 0x50c3d38bec830b 0x50e291810319d2 0x50c19b8207062d) (w 0x13bc2ea8c330b02 0x23ec39c87430e7e 0xf449b836912b2 0x9b4326414392d6))) (q (q (w 0x24dc0a188090f36 0x34820a1c96b007a 0x160419b82630496 0xb5c27785d51866) (w 0x7c27b81f0832f 0x6fc0198c790c9a 0x1c3c36487a90f36 0x65c40588031012)) (q (w 0x1efc0c281430322 0x1ce438983bd0e86 0x148c4ac88fb0ece 0x245401f894306d2) (w 0x249c4b5803d126e 0x28bc5b0401f800e 0x45c5cf41438852 0x138c0ae841b1532))))))) (q (q (q (q (q (q (w 0x1e6c413864d0656 0x2594688880902e2 0x7c01f803d126e 0x13bc01f89430286) (w 0xf417e8937122a 0x253c2ea80bf1096 0x1c493896b0432 0xcda00fc96d12ca)) (q (w 0x317c06f8cb9047e 0x1ce43a183fb12f2 0x3b9c23d812a8287 0x2bc035805b03f6) (w 0x1c48a892711f6 0x1fdc50587fd0dca 0x1ff4364814302ea 0x1e6c3af899b1302))) (q (q (w 0x1ce437983bd0ff6 0x1fc41ff895911f6 0x25b433280bf0d0e 0x245400389271096) (w 0x200202dc01f12ca 0x2eec5018381062a 0x28dc46d805305ea 0x23ec6ea860b0d36)) (q (w 0x10942d6866512b2 0x249c4b6891512ca 0x40c1be406b800e 0x249c2b4805311b6) (w 0x1a8c46d415d92da 0x136453c82f714a2 0xd7c06d86bb0e32 0xddc1c0880106b6)))) (q (q (q (w 0x5745dd8a031542 0x182c03585d3174e 0x1cdc4ac88fb1baa 0x26043fe86c90e1e) (w 0x1fdc50587f11336 0x1d7c49b87f90fae 0x199434387fb0f36 0x16b4003892712da)) (q (w 0x149c48a8965084a 0x2c7c074406b9286 0x9ac16c871f11b6 0x31c41d5822700be) (w 0xf846ea8b1d0fda 0x16b4212806b06ba 0x212c4a788fb00b6 0x1eac50587f11336))) (q (q (w 0x1fec3fc87d70fee 0x25b400f86650d0e 0x16e48a8965017e 0x40c19a81f90389) (w 0x155446d8039051e 0x1c493809b00a6 0x25944b685dd129e 0xcd40db82ca8073)) (q (w 0xeaa02fc2630206 0x1c3c50581f106ca 0x1ae30887dd0faa 0x10bc066c0cd104d) (w 0x17c46d806b0836 0x2a6401c806f04c6 0x177437f874b09b2 0x13bc68c8767126e))))) (q (q (q (q (w 0x249c4ac88fb09ea 0x1c48a896512da 0x10146ff40399286 0x33a419a8249083e) (w 0x1f4408180c50d06 0x14c0ae88db0fe2 0x2594493895911f6 0x1c48a896d0cca)) (q (w 0x10bc215817480bf 0x177413186f3138e 0x1bc6ff89cf0e72 0x256447d803900be) (w 0x253c4b2896d124e 0xe64a18007122a 0x346467485dd04b5 0x17e189831109ea))) (q (q (w 0xc4c188830f0071 0x16c00f80bf1096 0xffc3eb83c68073 0x2a943f887f91336) (w 0x256447d80390b4e 0x19944b280bf124e 0xc44003891512da 0xe600f805b0626)) (q (w 0x1ae4a784d903a5 0x3b3c2b080c30659 0x209c2e986590d6e 0x236c1bb838106be) (w 0x2eec55082f51342 0x23ec03581b30b62 0xecc188830f12b2 0x1b2438787f1084a)))) (q (q (q (w 0x1f5c3fb8a0b0ffa 0x1d7c49b84d90ff2 0x16b434187fb0f36 0x24544b2896d0cca) (w 0x253c2938007124e 0x1ae00f80bf1096 0x375463887ed0b25 0x1ac4a1835d163a)) (q (w 0x266c50587ab0fae 0x1a0c3f887f70ff2 0x256401c85ad084a 0x25b43328965017e) (w 0xc4c188884b122a 0x3af201cc01f00b6 0x16e00389271dd2 0x212c02d808511b5))) (q (q (w 0x250c55287f100b7 0x15d44b68665007e 0x1ae01f89430226 0xc4c02f87e50565) (w 0xd8c3a580e08187 0x1fa43f681a301be 0x1ac06188db010a 0x1b244cd87ab0fae)) (q (w 0x1fc43fb87f90e1e 0x250c2d38aa50ffa 0x212c4ac88fb007e 0x25b43328007124e) (w 0x7c4b280bf073e 0x16c4b6406b929e 0x1a0c3f8805b8aea 0x25b433289650b5a)))))) (q (q (q (q (q (w 0x2594089801f017e 0x21600f803f1286 0x37c3158e930d6d 0x1fa429680331b32) (w 0xc4402d81910606 0x23ec01f8943010a 0x1c493884b12b2 0x1ff43648989129e)) (q (w 0x1f5c3fb87ab0fe2 0x1ac2d686830ff2 0x25b433289650072 0x4da019c0bf003e) (w 0x40c19b87410dce 0x2e9c4bc83fb05fe 0x26044cd87650b86 0x115c27986650fe2))) (q (q (w 0x38201cc007124e 0x170c19a8777079e 0x19941478103018a 0x2b9a02dc45709e6) (w 0x13cc4cd897907f6 0x209c26c831a80d7 0x1d7c49b84ab05ea 0x1c143ab87930fa2)) (q (w 0x16c46d805300d6 0x1a1c67f8943061e 0x245401c8c150a06 0x259405f884b12b2) (w 0x25b44a7801f0cca 0x14e00389270066 0xfc4a180391549 0x212c01980530cca)))) (q (q (q (w 0x25944b6801f017e 0xaac0f18b388067 0x236c16782df048a 0x40c31681b5049e) (w 0xd24593899101f2 0x3bfc56087d715ca 0x1b244c089df1336 0x1a1c3fe87f10ff2)) (q (w 0x1754332895911f6 0x1d8c27a84f306fe 0xe60038927122a 0x17c2be84251849) (w 0x13d427986651736 0x106c06640538622 0x1bc0dc82631666 0x1d8c2738243030e))) (q (q (w 0x16e5b3893709b2 0x2b9c2be8425082d 0x212a02fc665139e 0x17c003892700b6) (w 0xc44189805311b6 0x13cc27a8039061e 0x256447d89150ec6 0xe64258007124e)) (q (w 0x31e443b80250695 0x169c2918c4f1726 0x19944ac803f1286 0x1eac6ad84f5073e) (w 0x249c3f887f71336 0xfc4a14053800e 0xe4029805b982a 0x25b405f801f0066))))) (q (q (q (q (w 0x262402d405392ca 0xe40298d111006 0x2fc00389270066 0x7e4b2896d003e) (w 0x7c019cc5512d5 0x1aac2fb807e8073 0x44c029c651068e 0x1c0427c81791286)) (q (w 0x253c4b28515126e 0x139c029405b89ce 0x1b8c109806480bf 0x261c4c084a30fae) (w 0x26dc39087270e52 0x3b9a032c1031972 0x1e3424180651c1e 0x351c2638379083e))) (q (q (w 0x236c081895911f6 0x13ac032c007124e 0x1ae425891512ca 0x351c1bc841f16a5) (w 0x23ec035806f09a2 0x40c48a896512b2 0x1c493884b11b6 0x13141d1893680d7)) (q (w 0x7c02d806b07a6 0x38b202dc94f0072 0x94a035c103051e 0x145449b805f03c2) (w 0x96202fc94f003e 0x275c371877d003a 0x1ac00ec72f0e6a 0x40c14784c5010b)))) (q (q (q (w 0xa3c04240bf8626 0xf4c1d140858206 0x17c05f8937010a 0x23ec46d805b0626) (w 0x7c34c892712b2 0xe44258007122a 0x44a1405b929e 0xe8c1e1811300bf)) (q (w 0xe44b284eb126e 0x107c5984085803e 0x97c6a3860d06f2 0x3c1a183d300de) (w 0x1a0427589370746 0x23ec02d8085061e 0x24544b2892712b2 0x194401c884b000e))) (q (q (w 0x17a02dc01f129e 0x161c62b405f940e 0xc3c18886810686 0x2a9c12583a300be) (w 0x1cdc4c487d7146e 0x11fc3bf87770ef6 0x236c14781031432 0x1a644b28007124e)) (q (w 0x3704444405f929e 0x32fc31f83e30306 0x2161d1865115b2 0x12b4257893700be) (w 0x16c1dc84c30cce 0x7c4a780391096 0x27c4a1405b8982 0x25641d180530002)))))))) (q (q (q (q (q (w 0x24544b28007124e 0x27e00384a880bf 0x1b0407487771859 0x1eac1a640c38206) (w 0x1a2c3f887f71302 0x37c00089430b4e 0x17c2738e130186 0x7c4b28959013e)) (q (w 0x16c4a78039122a 0x249c42588db0206 0x275c0d9405f800e 0x14c5d186df0dba) (w 0x236c003892712b2 0x57c1f483a280a7 0x14e28f805301b6 0x7c273809f09b2))) (q (q (w 0xc44187884b122a 0x1cdc03540cd8072 0x7a09bc3130f3e 0x24dc26c80530a02) (w 0x256406681371ade 0x245400f869912ca 0x212c46d805b129e 0xc441878007124e)) (q (w 0x212029c03900be 0x7c4a7809f09b2 0x1df42a2405380a6 0x16e08180e9075a) (w 0xea42d68e990eb1 0x16c7738129077a 0x27741bf895911f6 0x24542158007124e)))) (q (q (q (w 0x26243be88f480b7 0x15f402fc72f0e6a 0x16c188831300d6 0x23ec27484ed0a2a) (w 0x319c0e0810312b2 0x2454003892706fe 0x7ec0a6827080b7 0x1d5c06881230686)) (q (w 0x2b044f5816b04de 0x330c2e98d030bfe 0xdfc2a18cbf192a 0x236c74a810312ca) (w 0x249c02989151096 0x136400f8937000e 0x236c02d893709ce 0x7c34c803900a6))) (q (q (w 0xeb202dc84b12ca 0xdfc21583a90252 0x376c2588064810b 0x37446b868b0d0a) (w 0x2141a1830f1972 0x26243ae81fb0506 0x1ddc3bd877d0d92 0x23ec02d838f0efe)) (q (w 0xe400f869912b2 0x3a54081828f06fe 0x236c003892713ba 0x24544b280531096) (w 0x1c3c6a789428073 0x113c3b08269004e 0x37cc66183a9104e 0x3c65d806f0836))))) (q (q (q (q (w 0x249c1bf85431096 0x195448a8965000e 0x7c029809f0f8a 0x7c04f85010072) (w 0x136c02182c8801f 0x1314289873b0ea6 0xe2451b4027851e 0x44c3fe87370592)) (q (w 0x169c081828f0d16 0x1abc2e98b608073 0x1a0c01286630696 0x262424982b50fae) (w 0xc4c035872f0e66 0x40c34c80270072 0x13b427484e70b4e 0x182c4cf8d54804f))) (q (q (w 0x28dc12589f70672 0x1d0c3e384db0592 0x144c39c87170e76 0x169c081828f098a) (w 0x12201cc4ed09d2 0x5c40da88270abe 0x15d40c487370592 0x1a2c0898a1f0ffa)) (q (w 0x249c46d8103051e 0x1aa024c5a7000e 0x32dc024831300be 0x256447d80270072) (w 0x253c328839f0d32 0x249c2d388db0206 0x221445a4027800e 0x209c0848609101e)))) (q (q (w 0x12944b2830f02e2 0x9e01389648073 0x10c28c84db0591 0x130c147873b0ea6) (w 0x92c0e74043898a 0x26242518cfd00a7 0x1f743e987d10d92 0x169c1fc804280b7)) (w 0x16c081839f11f6 0x1c493869911b6 0x4392b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15369773261),(1,12416393256),(2,1769950938648330244),(3,1761333),(4,77076695670209027729621128),(5,14631420108),(6,2040039),(7,1117024662406234165),(8,119860593524871),(9,500916415587222887709215670744273933254700),(10,1121528813736009892),(11,8892253962825206505512),(13,136901613223976),(14,3467910173715340959178941938939006758993207318),(15,1144050660901322805),(16,166646381895917574),(19,2843682612801557110027326915574748768790552601),(20,12349374516),(22,120958896783493),(25,17114792060),(26,2072628),(27,12483674284),(28,631424382291837644609321148441),(29,309073252423276170384538187657179788771233073170071596),(30,16980574433),(31,16644874441),(32,140204578291884),(33,190836309286773952782830916794906159682930497414406169),(34,594278926303840326246330409095),(36,28136672125478806552739786740625547487580260835353),(38,77077876473537962840367145),(39,140204377301124),(41,63144577093940101678641795301426765863),(42,140204444467384),(45,502277711451819791442537339942782787559449),(46,16174735513),(48,1548340),(49,136903560470614),(52,9150670540783497715721),(53,6287858970061661975259238466158617),(58,74961813094416700242567209),(59,1080982120350908468),(60,689131016530862120),(61,110510113611816),(63,1548462),(65,1657386790648520749),(67,84122371432488),(68,16175112393),(69,70620227338165436563151446210335023112),(70,1080987069898621072),(71,765084727010671615886188011561),(77,127008962027560),(83,9298244508218663141552),(85,596756922703634750789217812533),(86,113260906021007),(88,120956010930216),(89,21103583754028601479540343600329334822),(91,15237519568273341603919),(92,16643440692),(93,2576145825246059492003441606467592),(95,94295812791104397439008370262570317359314862921392153),(97,2535533960992348309336601695297556),(98,38387896201690914952224790),(99,155037179535383),(100,16711622708),(101,136351724003477),(103,314470925711887846411140980777),(105,8523301086746266107944),(106,11363433067675876794373),(107,103365100068916),(112,14610384314609596538926),(113,8412152194057900466201),(114,136349710721158),(115,10000425012),(117,1134989028707237940),(118,990895282383364229),(120,10000310324),(122,1220660),(123,1044961019980455988),(125,16174735412),(126,16980091054),(127,631424382291833152560337920132),(132,1148544912465666193),(133,136349710737540),(134,1116993323170717828),(135,1076444433715691663),(137,4612194980714644938793),(138,103366375375001),(139,12483698833),(140,15237582622516415488022),(143,116008275722372),(144,4340950693250418919928809309479054),(155,7160002588761782540030148795080729),(156,30528992813381748808384517),(157,140203236507855),(161,19184919587726165213961657579010302335683354442044934571073561),(162,1810638),(164,9408668240538688847912),(165,120956346589329),(168,16174760113),(169,8449626711987856711813),(170,1031422182813761588),(171,112712559526033),(179,1139543212245352635),(183,140203907670193),(187,51509734987502575441508606129801043986),(189,140204712591543),(190,631425893449107662050713346198),(191,7464679435843839591967667626770448),(192,1121476580557750359),(198,131953274830993),(201,2535563662182935433296210846588946),(202,4612235513113841410093),(204,103366576767121),(205,95118829191208),(206,122057334636676),(207,90718635196456),(208,125905154768936),(209,911213334036886345598858813481),(210,125905692565556),(211,69219341984059481622904965),(212,125905155432500),(213,4649056922773817245740),(214,1026915284113858601),(215,1026915284114505769),(216,17047003262),(217,562197647966791730944219014152751562432537),(220,4169428075403597389832),(221,1507473),(227,171562331702812975095863241117752873751840027120813927238205775897),(228,17114579128),(229,96218475716648),(230,127005338427432),(236,1040453574143393927),(237,819750800901324841),(238,1035923583015108649),(239,574473698252265859756737200168),(240,9150418326556760252457),(244,11602063196714526653570982657240880483337656172585),(245,421971238626495625348940635779010127872006),(249,140204243296478),(250,139104396026033),(251,1148557009308393687),(254,1022594089789506730268404932681),(255,8560118009300832780328),(256,8855234388183684874281),(257,8855365000267647991921),(258,8560118009300698333224),(260,102815344263220),(261,4787215711312213236697871264686121),(263,139104395649177),(264,16979730565),(266,9798992004),(268,1139537709519003701),(269,136902620020760),(271,140204712976573),(273,1148555360443424918),(274,1139531663681945745),(276,16711024712),(277,4575269945379467411493),(278,139102986403985),(280,12101501003853417988164),(281,140201423978641),(284,1540284404982276118),(286,8523301065852458090536),(287,1387177408666705940),(288,11364027599452813828116),(291,70126147029240944149037108),(292,314474553079813667132507963450),(294,1148520721666203814),(296,628941247698866274838120562823),(298,76473745677185419836883127),(299,100059182432280),(302,1148553161084838065),(311,11879702568),(313,11363757329598632009769),(314,11363757328498583478292),(315,1085481871150817420),(316,11879686184),(317,990906276962730120),(319,37783433282871452972195881),(320,1085481871016599694),(321,11879456808),(322,16174686248),(323,911196411842562968386049474601),(325,9150666052578913615913),(329,1148554810351878184),(330,15385156547615750807578),(331,16644251744),(332,12282388532),(333,12550823988),(334,12013690932),(338,140201625305233),(339,18135842811234582790307848),(340,16712081591),(347,846777896961998900),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(352,124826092322162295106363431),(354,16710811720),(358,103367843513969610435272711),(359,101167352037526),(362,9076626847213527859350),(363,314470925933356879279032705049),(365,1085497266461532336),(366,136901614297140),(367,12416639016),(370,139105000063150),(371,12415565864),(372,1253428),(373,120406456533124),(375,3137889),(376,16711622696),(377,14362132566),(378,7464738912279247193402483138699281),(381,4612194981816908029997),(384,1540145),(387,16711450676),(388,1974456),(389,480499806122379202895107205605555138125877),(390,446499651826177397732060062507843207897096),(396,136354408931537),(399,846777894948708492),(400,11611021364),(401,132505916547220),(402,16980090932),(407,132506789158952),(408,139105000063028),(413,76171219011327288455700665),(415,77078245480458339573235884),(423,125351036878872),(424,30226798351064124178899015),(425,990895831602266248),(426,9335174032859548319927),(427,122057670140046),(428,13208440770560342483014),(435,15237582622516214161430),(438,138555176222744),(442,17114554551),(445,103913916342413),(446,1022608598670229526448183894038),(449,2072817),(453,136353871487108),(455,103372308125991632708026390),(456,33853833920188962826453008),(457,623991299749632836744430034969),(458,9076838533990616522902),(459,74357129229057803783651460),(461,16712081460),(464,900799096821448729),(465,1148549861878800588),(470,8681183309035657821822893972201492),(471,140204511797486),(472,16107970672),(475,940933566386332928225162371080),(477,1121499673590530100),(478,15053020595190753755202),(480,103366442475665),(482,12349218868),(484,15237582629110666403887),(485,15385134050510213914643),(486,9335043396581497135277),(488,16174776506),(490,37783433354932895636430868),(492,114860939934234693262360653),(494,31243031957005462884253126987209399862195376168985),(498,14362550358),(499,16980517048),(501,14362001432),(504,140204713115879),(505,40200694617296899001614405),(506,103366442229800),(509,1720444885033271343),(512,1148539960636350516),(513,12349530262),(516,1085494519159013581),(518,12483756177),(519,139104932773974),(520,1022418281489924148),(528,123314603042287727034376258),(537,1117025213370474697),(542,9150670538582864838801),(549,1507368),(550,101165338640520),(553,140202094755926),(556,14429610036),(557,15385071001762416197637),(561,16980336855),(562,15033171992),(566,828752501322965044),(568,584376917884796147473044504628),(574,118211392749713),(576,139100503048244),(581,314470925933356871582451310609),(583,74960189907059350239854737),(584,140204511707367),(586,120960709066804),(589,3991987215781190081523141863065974379204935721),(593,15237433991081509568537),(594,2089179),(595,101165338525719),(601,136905708314664),(602,8412706204991721275444),(603,129661795582611912733114394),(604,9150584943799652458628),(605,6287858970060702717543058422161430),(612,37480611536681379444654146),(613,990895284060987444),(614,1134990678645768289),(615,139103053660364),(616,1117010368755073121),(617,16710942744),(618,34714588987925342034605839717266166789459553697796),(619,1130506872912248884),(621,1000349550337257283003001471029),(622,136901479686196),(626,4612122919274396909628),(629,1117002668952002613),(638,9408924968812025708762),(641,1711436584052023349),(643,17114775771),(661,36876222449883555029352498),(663,42207857213996080662117167804149211144),(664,1121499673254854708),(665,136905708412968),(666,990904630581076113),(667,123324527485173324740878398),(668,70126147164355527891656745),(674,1540298698364862486),(675,120956615032884),(677,31133049903827740552118294),(678,1085493419378843688),(679,16710893592),(680,1031425481684066356),(682,131951194325124),(685,136901479923764),(686,419248647505930095806747381927993737068585),(687,1117003217700716560),(690,103366442246196),(691,8892235968219316289576),(693,16980049972),(694,132506789404744),(695,132506789404712),(696,103367843486942513972305945),(697,1062975421308510260),(700,15503982688),(701,132506789388328),(702,309519165997544756919495245870),(703,136904835899432),(706,136905372803112),(708,548888),(709,8855486620552901754921),(710,139102650925108),(711,9150666052579047833641),(714,33853944789819433645621292),(715,277332120254960645426268094510),(717,8560320677882342178868),(718,140203706310878),(720,38388006954235494054682697),(721,1085494519158644788),(728,539068416266718458408634578121970246172713),(729,13134644785966536564809),(731,14899699854),(732,76775681939149551442723022),(733,37480722248663321169739820),(735,125909048418501),(736,76473265985273360310304932),(737,1540300897656692758),(738,1139531664218636342),(742,131957302001868),(743,1135039063399170220),(744,138554371768461),(753,13503521126143398363182),(754,74962182511230063470780455),(759,631423777828923336449724965014),(766,995392284404023429),(772,16107937998),(778,11812413480),(781,5030317386683448703493744760266769),(794,8855468600655961276550),(803,4237311749177297981555786200275051154778791982),(805,1148544910854864936),(806,12987079838376689066064),(815,16174735400),(830,222108194734179),(838,4990047236500454996152754202132613),(846,945896811412547764048678862926),(848,16779034843),(850,1148557008704356559),(853,17114710238),(854,31133049917338539434254358),(856,1751936540138848260),(859,1787965337157812228),(860,31133566345106709893292054),(861,1823994134176776196),(862,1842008532686258180),(864,15385147558008749203476),(865,12655038443398636167190),(866,31133308234815862091358230),(867,12654975394653858742280),(868,3547445),(869,11437445226701668032534),(870,178283314408939000453610389508),(871,3252489),(875,1769972931565568044),(881,3514649),(886,3350811),(890,3318049),(891,421971238626495623837783361260723659489286),(897,1711436585126035507),(901,3481897),(903,3547433),(904,2535563662182935433296210846433284),(906,1783483730447679532),(908,1819512527466643500),(909,1842030525603495980),(920,3137847),(923,3547447),(925,14942340130748496445506),(930,14698053772),(933,3252549),(941,3023177),(942,3481929),(943,106390158108042179981795401),(947,14610298737421724516418),(949,138554573168781),(950,1878068121400131634),(958,3514711),(964,8052884161770641888638880475922436),(973,3514721),(980,3416421),(982,3481957),(985,255046176679795866753950859272),(988,3481959),(1003,3481969),(1007,31133049917346786107006998),(1011,1040432681274671254),(1013,136901480038550),(1031,136354073264332),(1035,631421962853566745937617928324),(1051,140204444549172),(1059,17046904958),(1068,1540282755446136851),(1070,38388006882169101574660118),(1072,1459221261091119108),(1073,140204712763580),(1074,16107044936),(1077,11437553313092724973609),(1081,125908712800453),(1085,12617965721),(1087,33854018585804027250196524),(1088,101167351799943),(1090,112713431916679),(1092,138003474841748),(1104,107599010140683813456879657),(1111,119998505593084561550655492),(1114,990895281846403185),(1116,9408924972111030304968),(1121,3579060206902842671112),(1122,12987079838376689000521),(1123,1491011),(1137,34156139337704901708029969),(1148,138003474448453),(1151,14020097521898996146236),(1152,12101573072442572177416),(1199,14056914436754229215254),(1208,12618036868861838114889),(1210,139105000063164),(1212,1720444885033271358),(1215,108313439240333),(1216,3383639),(1219,3383607),(1220,3416445),(1221,1589839396126556220),(1222,37783433354953239219109968),(1224,14093884498193834369086),(1225,13023973324872827199510),(1229,3383679),(1231,3121521),(1236,16174424125),(1238,589848),(1244,1148519072331612310),(1245,12415467544),(1248,140204713017532),(1250,136905774579798),(1251,38388006967750141026107440),(1252,1139543212245614780),(1253,139104060145843),(1255,262470492037476332793191841836),(1259,3416373),(1261,120959433859220),(1262,463918594066161671),(1263,3383655),(1264,12618144960200965808201),(1266,255046176163273525740431646761),(1268,7305586271207541497895),(1271,1391642524783001622),(1272,3121461),(1274,1391681012522254396),(1275,13503584176538181550119),(1278,628941247698870792181978898568),(1279,9371954913422083276942),(1281,13577366650331427348521),(1284,1499283),(1285,3449161),(1286,29319919527915765965029384),(1287,38387896201690914952200230),(1288,14899331095),(1290,15237433991081509568534),(1292,28412966863738020437475350),(1293,37783433377471237355864141),(1294,1589839394113216572),(1295,1387141674270367780),(1299,136351925542928),(1300,1148549861274386582),(1307,11437373172956055117849),(1308,1441853),(1310,4685936919365754150934),(1313,28412966809694825110355993),(1314,136901412061238),(1315,14698381460),(1316,76171219038349435975631020),(1318,3514697),(1319,279803768023152502811975254024),(1320,1720444882952609847),(1321,14899699862),(1326,1107986675685277735),(1328,12101573072442572193800),(1329,99136086609449551411879961),(1331,1711498158918287452),(1338,2072826),(1340,8449626720234194182292),(1344,9150575955842388140183),(1347,139654687866952),(1350,1031445275376517253),(1355,1044961022799282309),(1356,14765490323),(1357,1499188),(1358,936845491127328910),(1360,12101424440460393652249),(1361,1477295585937137734),(1363,14020088513050473570349),(1365,138555176222816),(1374,10920801280799883444249),(1376,15237506057473788264470),(1379,140201625510042),(1389,4169450589554852831249),(1390,314470321470415540720478142508),(1391,1031448572636569773),(1393,15237474527328594370598),(1394,12618036865012607426579),(1395,3910993502292410744876),(1396,30527590802285351592599560),(1397,4685981949314176983088),(1400,14899536007),(1406,137451571470514),(1412,8855401035659521876039),(1414,37783433377477284535599152),(1423,14499438108649850052614),(1434,1612349146651205670),(1438,108202661339699891323461673),(1441,16912449560),(1454,9076725928604957065360),(1459,4685981958111478079561),(1468,1459208065542299657),(1469,3456759802610970293228846808983953707041439748),(1470,1148557009845076156),(1471,136354408882380),(1473,11363649245956488470569),(1475,936859235224002693),(1476,132504641216647),(1485,4686022490505305563183),(1487,9150521919795161612433),(1488,936845489248256133),(1489,84628017435285879810891796),(1490,15385147558008749203492),(1493,1459210814321369092),(1494,1603340847884836932),(1499,140203907670238),(1501,12101424440460527869977),(1504,12101501009351378804744),(1505,4989928379747691696418005302566985),(1506,1333088032240345093),(1507,140204377366732),(1508,138555176222792),(1511,1148553160883421307),(1512,819752446477123600),(1513,140204712779959),(1516,1085481321462112396),(1523,12101519016052702519301),(1525,16174776465),(1530,1148555359436914863),(1531,1117015866313211991),(1541,1720444885033402462),(1547,136901412257846),(1550,1148557009845264607),(1553,103369946803080334246723623),(1558,1540298698834763798),(1576,124826276812127629019258942),(1578,2089213),(1584,140204712591533),(1585,33249260510085932839911446),(1593,1855527031841275912),(1596,1603340847884836900),(1597,1004423673317326988),(1599,9224480049372071608498),(1602,140203907596463),(1604,1085491220154384529),(1608,314474553079809162983594713168),(1610,17114710241),(1611,17114734799),(1612,140204712960173),(1613,9150634525732254580777),(1614,1855516035382657044),(1615,36875853429412795251048468),(1617,38387195256937462955900969),(1621,34156213174253781957345348),(1625,140204511797470),(1628,1387141674270367764),(1631,140202833838288),(1632,132506252460237),(1634,1135039063399170237),(1635,60450460408816211336028227),(1638,1085480221950484616),(1639,1657454962584191024),(1651,34714098371530974360876913147404806476809793323014),(1652,2576128490155799620174094440783916),(1653,9187564042126802657476),(1657,15385071001762416369684),(1661,628943060570866151695617171481),(1664,14093884498192760496175),(1665,131957436235919),(1667,2150098843603716459575852614696964),(1668,31133566520765789206003734),(1673,9408879905874562564238),(1674,279808000370424893023302664236),(1679,1507389),(1684,16710811672),(1685,136905304703000),(1692,136905774579814),(1694,262469585527588075255755751428),(1698,136905372770487),(1699,32040076413534073967444034),(1700,1941677),(1701,119687567288493311217205314),(1706,1711436585125765173),(1708,12101519029247312207942),(1711,1117002668414541833),(1715,124825391327875845084078121),(1717,14647106643980540108804),(1719,12987016787982040137801),(1721,1657456611449118793),(1722,123625283051928447866822660),(1725,140204511731943),(1729,4575269945379467411500),(1730,100616455266454),(1731,1148518522240049302),(1734,7305658334849832984711),(1735,314474553079800149735885086768),(1739,262474421489161483201370275844),(1742,140204511576247),(1743,13208364209364596613161),(1752,136904499298328),(1754,7231862348606625349765),(1758,2576175537922622588514282166984740),(1760,16107348102),(1763,1148519072331612183),(1765,14899421331),(1775,136351724003460),(1778,99136086609449548123275269),(1784,136354543149262),(1788,136354543165644),(1789,136349106315289),(1791,4685981949314176983048),(1797,1117014767204663446),(1810,1603372184301789285),(1811,1135007721545826428),(1815,8276094662233603991441755194736706),(1816,279805582297442758076450619465),(1823,74357461319992925010387087),(1824,932355635596632200),(1833,3984960646211910934569),(1835,846767449990922373),(1836,963883583378350223),(1840,99136086609449551411879953),(1849,13134536697924534214661),(1850,3800421130838347161625),(1854,37783470270965980770877486),(1855,12282355865),(1860,9150575965740274655380),(1866,3800421132487614603289),(1867,135804451586196),(1869,123314344747334449559576642),(1870,3431418694817707868166),(1875,124806919282863),(1878,1117016417411662028),(1880,17046683720),(1881,17047494782),(1882,136902620217416),(1884,13429734148748914237484),(1886,16644644960),(1888,1040442027123286151),(1891,72237118192657723724185622),(1900,932341889956454536),(1902,1130524462682316933),(1903,12282364057),(1904,1026935627428962436),(1907,15089733919008555704326),(1920,124825649622825273462874167),(1924,16577429691),(1932,255046176679795871702692831273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b244c48053146d 0x120c3bf87770e6e 0x1a644ac80431486 0x1c49388db0206) (w 0x1a2c4f880488087 0x9c02180390b4e 0x253c4b2803f1286 0x125c007402792d6)) (q (w 0x212c0138039926e 0x253c10c800f003e 0x80a013c007124e 0x10e41381091d82) (w 0xa8416f823d01a5 0x10a024c6990c96 0x644089830f11c6 0xfc4a185a70092))) (q (q (w 0x25ac007801f1096 0x249c013894f0432 0x9e01c8965000e 0x182c1ea83111a29) (w 0x1df423f85190c4e 0x169c081805b075a 0xbec28a84c50986 0xef42eb8caa8073)) (q (w 0x3747738e9d0842 0x130c26289dd0072 0x250c75e85230b4e 0x25944ac88fb007e) (w 0x9c019839f0d32 0x7c0078007124e 0x2de409c40399096 0x352c367874b00e2)))) (q (q (q (w 0xf4c720880e8087 0x16441382830086 0xeb4371812b02e2 0xa3c1cf895911f6) (w 0x10e00389270206 0x19a40b8826b1619 0xb2451b81c10356 0x1aec210871f09b6)) (q (w 0x37c06e8ee7163e 0x256447d84e90086 0x1ae429185a7051e 0x249c17d89dd0206) (w 0x10e01f8943000e 0x5c4397845b0d99 0x1df4035812b10b2 0x40c1d680c30dc6))) (q (q (w 0x115c29540498b4e 0x5fc2108bab0cce 0x2c7c3a7871f02e2 0x16c02480df1dce) (w 0x256447d84a50086 0x169c147839f0d32 0x277408186b90a46 0xcc01f894305f6)) (q (w 0x259475e8007124e 0x212c00f800f004e 0x19a432340398072 0x1eb42ec8d150ff2) (w 0x148c2d38bad1956 0x2c46ef81488087 0x1f4c009404985be 0x1240898cf30622))))) (q (q (q (q (w 0x23ec0b88519104e 0x14e17d85a70982 0x1ddc68a89891aa9 0x3746cb848318c6) (w 0x256447d805301be 0x131426185230b4e 0x14e003892705f6 0x371c1b580f313b5)) (q (w 0x16e07c82df0292 0x17e38387d30345 0xc4405b89cf0f52 0x16c45081130f4e) (w 0x256447d82fb00a6 0x249c01f89430982 0x145426284c3000e 0xe446d803312ca))) (q (q (w 0x212c00f800f004e 0x3fa029c00f1d7a 0x145c413804307e6 0x150c4ac88fb02e2) (w 0xbec27684e909ce 0x10e4b28007124e 0x10d4040809104f5 0x203c0b8882701fe)) (q (w 0x150c1cf804307a6 0x244004404389ce 0x3fc21a82a50102 0x250c25280428013) (w 0x246fd4043807e 0x139c2a180430c12 0x9c01c88db0066 0x26425800f003e)))) (q (q (q (w 0x17c38d82391c5d 0x1ea418889810f36 0x228408987a70f5e 0x377c76c404385f6) (w 0x12414185fd0c12 0x5c441380430abe 0xfc4a1895911f6 0x10e4b28007124e)) (q (w 0x22d415288850021 0x44c471830f104e 0x250c2d3805b0322 0x4625280f9007e) (w 0x209c33184311319 0x4430482a50446 0x169c32a804301f2 0x259401f89430066))) (q (q (w 0xe446d80530012 0x3c425801f004e 0x12a2004c00f1d7a 0x46003800f807a) (w 0x1b7c4eb8a391971 0x10dc756401f8256 0x6545bd4027877e 0x1dfc19985230e6e)) (q (w 0x15341c780c51286 0x23ec28f8ead09ce 0x2e6c147800912b2 0x249c48a8e950cca) (w 0x212c06e80df000e 0x1d1476e86a08067 0x11046fc880f05d6 0x7c06d80330073)))))) (q (q (q (q (q (w 0x212c74a82851abe 0x9c0038927122a 0x7a021c00909b2 0x1124756803300d2) (w 0x3a5414284d90086 0x1c493894f1096 0x244b6896b122a 0xea42138adc8067)) (q (w 0x1d7411f827513c2 0x1b844eb89811582 0xdfc09586df0dba 0x148c763404380de) (w 0x44a18c9b1492 0xdfc28f8ead09ce 0x12648a894f09b2 0xc8c1a183270072))) (q (q (w 0x23ec413804301b6 0x212c0038915124e 0x1364013896b129e 0xc9c02440398012) (w 0xe4144844917d6 0x24dc01988db0cbe 0x249c008800909d6 0x3222008c96d000e)) (q (w 0xce6af80691bf2 0x36c49b80171bf5 0x1a42f8801f192a 0x12941a1880f00fe) (w 0x249c4258e95050a 0x2464b8915000e 0x37c42208cbe802f 0xdd440784a9192e)))) (q (q (q (w 0x4464b801711b6 0x460038009129e 0x236c26c8033003d 0x5e00482851096) (w 0x2400fc1e10611 0xa1404d80a68067 0xbac40740398ade 0x13640138cc11912)) (q (w 0x188c2e8815e8087 0x13ec20484410676 0x136401c80431bf2 0x249c10c80db0612) (w 0x242b78285000e 0x2d7200bc033002e 0x54419180270196 0x1c05584d90512))) (q (q (w 0x24dc00b80338cb2 0x46004801109d6 0x38fa00bc07f0679 0x330470540398c86) (w 0x277c1ac83dc8087 0x1ec43d386c91302 0x6442dc85a50a5a 0x44a18c9b0a46)) (q (w 0x37e44b683d30882 0x9c02184e70a02 0x23ec4a7837f09b2 0x1c48a892712b2) (w 0x197c01980091096 0x3e400484eb126e 0x212c008810311b6 0x188a008c007124e))))) (q (q (q (q (w 0x157c22380c10ba2 0xcbc4258171104e 0x241c18089050a 0x1ae44a140278022) (w 0x440048089004e 0x249c42588db0206 0x4475e894f000e 0x15b414280a6804f)) (q (w 0x8640048089073e 0x2400f8007124e 0x209a00fc011004e 0x244258171087a) (w 0x9c1448dfa804f 0x260048a091096 0x209c2238289173d 0x24008402782e2))) (q (q (w 0x260088ebd003e 0x4626c84a509f9 0xd0200fc9810b85 0x25ac1a2826f01fa) (w 0x27fc2098e588067 0x2400180328087 0x21645288d068093 0x32744c0899b142a)) (q (w 0x13bc147818b031e 0x99c1ed8ce880a7 0x22bc03381f11202 0x170c528875f0b62) (w 0x1d743eb879b058e 0x261c4c0899b0e16 0xac439087270e52 0x13bc147837900a6)))) (q (q (q (w 0x1b2402982b080b7 0x13bc02d84830efe 0x42c0eb8d8c80a7 0xcac07688b5044a) (w 0xbd43af88270982 0x1c143ab87930fa2 0x19c6f2405b81b6 0x1d743eb85b1115e)) (q (w 0x29440f58a1f0e4e 0x266c16385c310b2 0xe0402d89871302 0x253c02fc37706f2) (w 0x14c277828f0d5a 0x25ac00482e111b6 0x23ec4ac8007124e 0x16c097804280cb))) (q (q (w 0x253c03284831302 0x13bc34c828f0d5a 0x2417088db00a6 0x249c4b589150a22) (w 0x19647d8959000e 0xa2c5c1837d0e41 0x13bc03280699286 0xa3c356894f12ca)) (q (w 0x249c00482e111b6 0x25b2032c915000e 0x1ab44a7806507e2 0x2417088db051e) (w 0x1c493891512d6 0x17c00440658092 0x13bc14786ad129e 0x1c493896b00a6))))))) (q (q (q (q (q (q (w 0x42a02fc8fb12b2 0xbd402188270422 0x1c3c3ae87d700b6 0x120c3bf877b1302) (w 0x1ab44a7800900be 0x14c2778699051e 0x249c4b589150a22 0x1a447d8959000e)) (q (w 0x1ab44a7896509de 0x24540038927051e 0x25b410f834080a7 0xa3c356894f00a6) (w 0x1c493891512d6 0xb92024c0650092 0xca431f833d046e 0x19643f381d505a6))) (q (q (w 0x25b41678b67129e 0x12446d817b0222 0x25ac004892700ca 0x12648a8965000e) (w 0x124029c49f0011 0xa3c0de854a8093 0x25ac1c1804880b7 0x9bc0e68d128093)) (q (w 0x5c13c803680bf 0x17e0b0813f00be 0x19445fa863b1c7d 0x24001844a80cb) (w 0x1162fd804480d3 0x26244c08c2d0d0d 0x1ae6b787950f26 0x1fc04c8ac7101d)))) (q (q (q (w 0x17c085802d02b2 0x59401c80d8805b 0x118454c813d00fe 0x1294016813300f2) (w 0x240778651000e 0x564193897e805b 0x4f42308a9908e6 0x17e14286148073)) (q (w 0x1c6553899f1405 0x37fc57581e71b79 0x1c467485db06f2 0x217403584e5098a) (w 0x20621584ef0cca 0x3a2404b80a90aa9 0x19403f803702be 0x372c0978a5302da))) (q (q (w 0x333c29f408581de 0x1f5c50f818903c6 0x11fc3bf877b0d92 0xdbc23984551432) (w 0x3bc04284e7178e 0x149c4b2842b0982 0x236c14786ad129e 0x249c48a800905c2)) (q (w 0x7940454097800e 0x1b241648a1f03c6 0x1a1c3fe87f90e6e 0x194414786af0cc6) (w 0x27e30480848137 0x1ac273809b0bea 0x253c293842b012e 0x44c4a1828f0d5a))))) (q (q (q (q (w 0xb8446d808112da 0x249c4b289150012 0x25e47d8959000e 0x256447d808111b5) (w 0x1c493896d122a 0x21ec73f807e814f 0x259400480a70157 0xdfc02d88da814f)) (q (w 0x1c493894f009a 0x2bf401b404d8012 0x22243228bf500fe 0x17d404d405b88e6) (w 0x69c02d84c10c12 0x3bc099810b06e6 0x259408989430a4e 0x25942158009009a))) (q (q (w 0x26e48a80a7012e 0x26c46d81110899 0x57a04dc009012e 0x1fc00b8037046a) (w 0x4b40b68a5300ca 0x1940ed40b181de 0x2bc40968d8702da 0x282c53083770ac2)) (q (w 0x18fc33186870fee 0x18242fa859d0d5e 0x259448a80b10982 0x26c032c0590ca2) (w 0x245400384e7009a 0x1a40538009012e 0x26408540c18092 0x26c0998bc718f6)))) (q (q (q (w 0x26e00480a7012e 0x1c48a80650099 0x30e0538009012e 0x24541bf86c7071d) (w 0x39f430540c5924e 0x6dc4fb876d0fae 0x11fc50c87770ef6 0x19f41b7847308aa)) (q (w 0x23ec14781131286 0x32e3e68007124e 0x4443f383271d11 0x3144a780cb11b6) (w 0x1cec0618bc70a1a 0x3bc04d80591186 0x139403584c1098a 0x244ac88fb0182))) (q (q (w 0x24542158007124e 0x29c34c809712ca 0x1d204bc04900d2 0x1244b28097007e) (w 0x2edc4b6407580d2 0x157204bc4e709de 0x1c843c9868507b2 0x131413f409b8fe2)) (q (w 0x120c1fe859710fe 0x26c4c081190472 0x199442e83350666 0x3b8430f40a7851e) (w 0x203c444837107da 0x1a9c07784a5028a 0x17a40b780c18ca2 0x29c4b68c971172)))))) (q (q (q (q (q (w 0x253c04b860511f6 0xb8446d828f0d5a 0x1c49389150012 0xa2476f40c38612) (w 0xdfc5718c72818b 0x1d402980c28197 0x38c2024c04900d2 0x1d6215851b143a)) (q (w 0x4cc03c80870071 0xe600484c101de 0x1d242d2886115b5 0xbc1b986b10b82) (w 0x172404e402f8032 0xa542dd40878b8e 0x2b6c110875907be 0x22241ad897f1202))) (q (q (w 0x250c017808712ea 0x23ec413806d0c36 0x1a40678107020a 0x56c09a815f122a) (w 0x24493804901de 0x25ac00384e30656 0x3364fe82248187 0x1c3c14a86f703e1)) (q (w 0x1d7c3cf87950e6e 0x209c061806d04d2 0x41c082895911f6 0x56c09a8069122a) (w 0x12417088db01de 0x138c1958009124e 0x332068c96b000e 0x138c07780d1031a)))) (q (q (q (w 0x2402480f90a22 0x25b44b2800712d6 0x1cc03e811e81a3 0x2409880d081a7) (w 0x326460e8a2881a3 0x25ac62a80d081b3 0x2fac4fe80fc81a3 0x6f405940db8512)) (q (w 0x25aa059c28f06fe 0x2424f80d10706 0x31c14a880281a3 0x33a44e786ed12f2) (w 0x16b46c740c7877a 0x1b41348dff018e 0x3a621584ef09ca 0x31c00280671bfd))) (q (q (w 0x19340b984c50dde 0x13bc2158107020a 0x26242628686800b 0x3a400287950616) (w 0x199406784e500e2 0x5da002c42b09de 0x7c467381b70cd2 0x1c3c364898903de)) (q (w 0x39843b087590e6e 0x41414784ed08f6 0x3a6134806d020e 0xdfc6b387571cc1) (w 0x1fc2fb849081e7 0x82c444876b02be 0x1c0428bc706de 0x3f6293800901de))))) (q (q (q (q (w 0x35bc2fa808b0f31 0x149c07e84c10c12 0x3a4079894f0ca2 0x2bc0368269011a) (w 0xb8446d895911f6 0x10ac288867f0012 0x25940898943122a 0x21ca057c007124e)) (q (w 0x2a5c29e8555028e 0x23c2ce8a1f0312 0x250c4a7858f1a06 0xd4a079c9650226) (w 0x18240ab80950262 0x209c15280ef0466 0x25b400480f9015e 0x256447d8965000a))) (q (q (w 0xb8446d8069024a 0x245406880090092 0x31ca057c007124e 0x10b4036837f1ace) (w 0x1f34401869c81ff 0x11e41a8873b0eda 0x29442ca410986f2 0x266c1e482730d0a)) (q (w 0x1d643ab86c91312 0xa3c08483a90ec2 0x2f0406341198cca 0x1c9c13282610eba) (w 0x1b408c8b8315d2 0x13bc07f842d09ca 0xcd42cb8dbc818f 0x17946b58a0f031e)))) (q (q (q (w 0x23ec1fb85eb0ece 0x13bc302828f12b2 0x253c3328007124e 0xdcc74b868c8233) (w 0x23ec26280c6823f 0x24544b6860512b2 0x249c00482e111b6 0x262c3264129800e)) (q (w 0x249c48a842d0252 0x4a64b68665000e 0x1f34390899b0d39 0xde4084873b1706) (w 0x5040b24109851e 0x14e410a88730142 0x3e40218119023e 0x42400480ef0a22))) (q (q (w 0x256430284ef0cca 0x249c48a896d11f6 0x158c29388db000e 0x16d401d4119929e) (w 0x1d743fe8a510d0a 0x1c9c364899b0792 0x4644a18b830e42 0x236c4ac88fb0212)) (q (w 0x249c2778605122a 0xee4b68665000e 0x2cc5cd83330135 0x1994277828f1ace) (w 0xee0a5803a8137 0x3e426084c3098a 0x25b404d8129104e 0xb8446d89150c0a)))))))) (q (q (q (q (q (q (q (w 0x2ce00389270012 0x266c50f8a510ded 0x1ff43f887370d92 0x199405981098d0e) (w 0x256447d896d09de 0xb8446d8107020a 0x2ce00389270012 0x17c464b88b90181)) (q (w 0x3332060c34300fe 0x253c07f88270262 0x1fc64284e70182 0x1294191880f0686) (w 0xb8446d84c101de 0x30664b8927122a 0x1efc1de8eb90461 0x293435886bd0d16))) (q (q (w 0x1ed43dd818f1312 0x23c6cf8273143e 0x1aac4a789e50ba6 0x13a4276809708f6) (w 0x4144ac88fb09ce 0x1c4938605020e 0x198c4fa8b82812f 0x1c45c8d7b1286)) (q (w 0x199c35e8e9a8233 0x9043438bc50a36 0x23c3f887050f26 0x253c1bf81bd1ace) (w 0x2cc06080970232 0x41c082895911f6 0x245400482e111b6 0x1a40578007124e)))) (q (q (q (w 0x5da047c0d10092 0x23a04bca1f14a2 0x2a64247408f80a6 0x3e419580ef0186) (w 0x24024896b011e 0x266c04b40af8982 0x1e7c3c987370d92 0x13bc06780af1ade)) (q (w 0x414034891512b2 0x25e00389270092 0x250c18e861b144d 0x25b406c83450682) (w 0x1a402480f9012e 0x25ac4b28915011e 0x19641e682d2812f 0x2d9c4a787e70652))) (q (q (w 0x2594003892712da 0x2be27180f9122a 0x31845e987e702f9 0x25ac04b88db015e) (w 0x23c02480f90012 0x7b40108cb8812f 0xea43b0870f0d92 0x2be083837f037a)) (q (w 0x1c3c50585f70619 0x57c3ee87d500fe 0x82c2d2876b0c26 0x34c413808d04d2) (w 0x2f1c1b7847308c2 0x253c32885270162 0x3bc0998059015e 0x144407c81250982))))) (q (q (q (q (w 0x2433f89150856 0x249c4b281131286 0xa9407940af800e 0x5a40b688270142) (w 0xdfc03a84e701d2 0x3e44ac88fb129e 0x1c4938965122a 0x1b040108ba480eb)) (q (w 0x1942738d6f0f2a 0x49403a80ef0266 0x41c4b2891501f2 0x2bc00389270012) (w 0x256447d800512da 0x1a40248009024a 0x249c4b28915011e 0x22002c097000e))) (q (q (w 0xac40b40218156 0x3bc09984731102 0xae6c386450982 0x16002802111b5) (w 0x23ec063803b104d 0x181404d82bf12b2 0x25ac26084c50986 0x3e448a896d07ce)) (q (w 0x19940848007124e 0x256447d896d09de 0xf9c4b58107020a 0x3fa010c007124e) (w 0xc144a7816909ce 0xa240a8816f104e 0x3e401083450682 0x860038927122a)))) (q (q (q (w 0x32a01dc20f12d5 0x209c4a78065885a 0x5c24781b503aa 0x1645048323059e) (w 0x13bc26080ef0266 0x1401088db12da 0x3e4034808f122a 0x1c49380090092)) (q (w 0x88417f86d6802f 0x1f9c22b84b70f8e 0x2b8c4a785970bc6 0x231421182cf036a) (w 0x25e460583fb0c9a 0x1fc43fd899b0f36 0xec33280170d0e 0x256447d896d09de))) (q (q (w 0x249c48a80f90012 0x8446d8605000e 0x124034808f000a 0x253c0368064802f) (w 0x1aa46bd882709ce 0x1954062863f036a 0x236c00b8d871b0a 0x249c48a80050042)) (q (w 0x12407c8009000e 0x16029808f00d2 0x1f5c19980831b05 0x863bd86c3002f) (w 0x15c41381d70449 0x15544078adb0152 0xd6c01883ef07be 0xde423984c90262)))))) (q (q (q (q (q (w 0x11fc241845506ee 0x2a640af80210472 0x23ec26080ef148e 0x13bc002830f12b2) (w 0x253c00180cf0856 0x236c4b5896516ce 0x249c48a800905c2 0x264a010c96d000e)) (q (w 0x5e2778799002e 0x5c3af812f0041 0x1c493800512b2 0x25b44b280cf0856) (w 0x2417088db0006 0x1a040f44017922a 0x1e4c00f82488043 0x271c010875f131a))) (q (q (w 0xc4c1a1825f15d6 0x23ec00b86650622 0x13bc002830f12b2 0x10ac003892712da) (w 0x24001891512ca 0x3b40178826802f 0x7e4a184c111f6 0x9a44ba88f9149d)) (q (w 0xbe413808700da 0x3b400f861b104d 0x24077815f122a 0x7e2608005061e) (w 0x10c50780a913d1 0x222417c88730262 0xbc4ba822b0cc6 0x209c30d8943010e)))) (q (q (q (w 0x291c07c828f09de 0x7c2aa80ef02be 0x5c082810712d6 0x25644b280cf1532) (w 0xc3c28880030982 0x2417088db000a 0x25b40038927122a 0x63403980cc805f)) (q (w 0x2a6400f8555005e 0x1418784c101de 0x3e400189650a22 0x236c00b8107020a) (w 0x1c493800905c2 0xb0c29b401f92d6 0x28340f68a6106be 0x1c640bb86bb00ce))) (q (q (w 0x1f5c52880830e36 0x1cdc387899b1416 0x1e7c3c987970f32 0x33c21584ef0ebe) (w 0x3242017c107020a 0xc4c34080210bb6 0x5c017801f0622 0x256447d89650856)) (q (w 0x249c4b68915000a 0xb8446d8003000e 0x7e1c180178012 0x203c04c810b0339) (w 0x33a41fb850f1d12 0x57c4b6895911f6 0x107401183a4805f 0x19c0c782af06f2))))) (q (q (q (q (w 0x1c443648a0b139e 0x4144058805036e 0xbc42e8979141e 0x23ec26084c3098a) (w 0x199414784ef12b2 0x3bc52383130622 0x144448a830f0012 0x8e003892712da)) (q (w 0x266c5058bc10d39 0x10b432687930f2e 0x5cc27786c500da 0x1c6c38c87cf0dea) (w 0x24544ac885d066a 0xbe4b6866509de 0x3fc32682ef0d39 0xda018c4ef085a))) (q (q (w 0x209c049807304a2 0x1aec00c82150062 0x23ec38d87190f9e 0xb8446d851112b2) (w 0xee4b68927122a 0x10e680873110d5 0xfdc2878e890339 0x57c0ad813f0076)) (q (w 0x3bc52385111532 0x256438c86bb0032 0x53c0b2401991f6 0x209c1448bd9014a) (w 0x640a283f70062 0x41c021871b0f9e 0x8c01780f9020a 0x25ac33283110626)))) (q (q (q (w 0x236c00b8605003e 0x4944ac800305c2 0x2454002830f0012 0x5e003892712da) (w 0x5e00b8d1f0009 0x1a9406c80f90099 0xc00ccbc70b9a 0x2df44e088630012)) (q (w 0x5c4b58005061e 0x64019401f922a 0x27044318915003e 0x25ac002830f16fa) (w 0x25ac5be8c97002e 0x6600b8005061e 0xc3c2608a810071 0x7e0048003000a))) (q (q (w 0x294c357810f0b6d 0x253c0a2802c8047 0x26042538007071e 0x139c2868d6f0f26) (w 0xa8c03c801f0046 0xdc09f8afd1e12 0xfd413782790082 0x5c48a830f067a)) (q (w 0x25940048003000a 0x7e26080848007 0x1ccc2be81b70591 0x1b4134808b161a) (w 0xb609d809e8047 0xbe6e580ed0971 0xc48a802d0099 0x1c27380170012))))))) (q (q (q (q (q (q (w 0x7bc0c981f0805b 0x9a473087610e1e 0xa940a2403180da 0x11ec0188827005e) (w 0x139c01680f9020a 0x249c48a830f12b2 0x25940028019000e 0x2417088db0006)) (q (w 0x3f44a1402d802e 0x14d4413808d0c36 0x1c260801f178e 0x5c48a830f0a22) (w 0x259400280190cfe 0x2417088db0006 0x1cdc25d8a14803f 0x7c6b7879f0f26))) (q (q (w 0x24544ac86c5129e 0x6418980170d32 0xc4938965000a 0xb8446d828f000e) (w 0x4a017c02d0012 0x7c4a78d670fa2 0x64189831111f6 0x10ac0038927000a)) (q (w 0x236c4b289150006 0x4e016800905c2 0x7c40f781b702ed 0x14d200fc06d04d2) (w 0xa9411980338c12 0x1cdc387801f104e 0x4140098d6f0f3e 0x2564016802f01f2)))) (q (q (q (w 0x641888017061e 0xc0038927000a 0xb8446d8965122a 0x2b7c10040138012) (w 0x273c56d824306b6 0x256447d84c50d02 0xb6293882712ca 0x57c11a897f00b5)) (q (w 0x17d45e78022805f 0xb4077802f028a 0x209c30d89430a4e 0x10ac189831111f6) (w 0xcf427684e912ca 0x19441478013061e 0x240028019009a 0xc48a8007124e))) (q (q (w 0xc7a011c01709ce 0x294c02580b501ca 0xbe19e819906ae 0x8c082847b0061) (w 0xc4b2891512b2 0x1c493802f104e 0xc3c00c801309ce 0x88a011c009000a)) (q (w 0x361c0b680ad0c7e 0x236c32a8111059e 0xc3c273802f0046 0x4c0048005002e) (w 0xb6261802c8047 0x1c3c4c08859003d 0x7e3cf87930e6e 0xb4309875b1781))))) (q (q (q (q (w 0x253c00f8d6f0d02 0x1b430d80ff1286 0xc4c1888959104e 0x1c49380050032) (w 0x259448a80030856 0xca00cc25f0046 0x640178bc70a1a 0x1400b830f067a)) (q (w 0x11ca00cc0130012 0xd6c11180ef0c12 0x361c506863f0c8a 0x259421581110056) (w 0x24540368655122a 0x31fc0d68db4803f 0x3b403e846708d6 0x14408680e503ba))) (q (q (w 0x19e4126829f05aa 0x209c51383c104fa 0x236c32a8115003e 0xc00980230032) (w 0x240028017061e 0xf4478481f28007 0x3fc4a7401389ce 0xd0c5f5816f104e)) (q (w 0x17c02e88db0026 0x249c48a80170006 0x141878009000e 0x514191400380a6) (w 0x22002c343192e 0x25ba001c003052e 0x259c5e4895116ce 0x234a004c00d1252)))) (q (q (q (w 0x4e00684d30206 0x20ac40e8b671031 0x5e40d88251042 0x105463180f90bdd) (w 0x18fc6ce83af0ba6 0x192400685231786 0x213a00cc2e306fe 0x1284422401f8942)) (q (w 0x1b2c5d1890c8047 0x1c8439489870dc6 0x2642015c1031972 0xb62ea899b1e02) (w 0x6f465c810313dd 0x103c494402f851e 0xce178844a8063 0x8b400b40398006))) (q (q (w 0xcac2718c5502e2 0x34497895109a6 0x171200bc003000e 0xee74a88cf16ce) (w 0x242448c82d71195 0x162c330403b8076 0xec17182550083 0x138c53a8c550c66)) (q (w 0x133201dc00d0656 0x245c1c982e30376 0x1c018803b1556 0xc250800d0072) (w 0x315400f403b802e 0x119441d836d16ce 0xc425080170076 0xc24e80070006)))))) (q (q (q (q (q (w 0xb8c1aa8040802f 0x18cc0198e9511b2 0x259c1cf84e314ea 0x5c4a688651a56) (w 0x1c0018031001a 0xee21a800a802f 0x5e0018499002d 0x206a020cd470d0d)) (q (w 0xc03181710376 0x11403f4043800e 0x5b41a1813d0246 0xb8c681811702d6) (w 0x32cc0e486ab0cf2 0x3427384ef12a6 0x4c04088d2808b 0x126006894911e2))) (q (q (w 0x63c36f83cb0d79 0x12e77382a70256 0x11e43f5828d193d 0xd44773804b01f2) (w 0x12e1c0806f077a 0x1b244c0899b0285 0x12c53187610eae 0x23c408984e50092)) (q (w 0x199450d800d1292 0x71c53140498856 0x1b2450587d70366 0x1e4c3cb87990e1e) (w 0x1d7c506879f0f2a 0x286c02483110042 0x23c43328dff00e2 0x1bc215800d1292)))) (q (q (q (w 0x743c487668043 0xac26280df01ba 0x252447884e500d6 0x76147890d0856) (w 0x4dc6b784c3017d 0x4c46988c3003a 0x11401081bb05c6 0x49400381711042)) (q (w 0x2434037894911e2 0x76001800d002e 0x151406a81010d6d 0x1c542be86830e06) (w 0x8627485150a06 0x240c015c2e300a9 0x862738021118e 0x331c6b784c507b9))) (q (q (w 0x2b946b98a030042 0x260405b87db0f32 0x29343ae86c91312 0x6e43b087590eae) (w 0x2d9c215806f14c6 0x45c51c402186fe 0x1f5c28a82870d0e 0x6f4365895f0e66)) (q (w 0xb8c2e988cb0206 0x198c33c81c90d56 0x13bc48c84e71966 0x115c26a40458042) (w 0x3743f887930c4e 0xbc50a8a1901be 0x232c1478103037a 0x5c440c81bb05c6))))) (q (q (q (q (w 0x6ec1d0402f921e 0xbc73a88cb05c6 0x772017c0450042 0xa7c0c682d10236) (w 0xb8c0cc833d042e 0x126a024c00d0c9e 0x18ac22b87b907b2 0x1ccc3f887930c4e)) (q (w 0x6f436584a31432 0x124465828f0206 0x243c1c281711032 0xc3c022802111c2) (w 0x11601783130622 0x232c0b880491031 0xbc18780451cea 0x5c001801d0042))) (q (q (w 0xc24e80390086 0xedc1878040803b 0x14bc3f887570092 0x199427984f503fa) (w 0x24bc49888e90d32 0x861718909001a 0xb8c01080551275 0x242474a88cf00de)) (q (w 0x86273800d125e 0x1c3c4c08c231579 0x9a45dd87610eae 0xb8c0dd881d085e) (w 0x24bc74a88cf06fe 0x12744848021001a 0x5c003801d1236 0x209200bc0390006)))) (q (q (q (w 0x236417181710376 0x2c24006894d1cea 0x2494001800d129a 0x5c49a849d000e) (w 0x112a00bc0030072 0x284200ec0171376 0x1aac14786ad1a06 0x139c02a82e3106a)) (q (w 0xd4a010c00d1086 0xd0c304805906f6 0x20340c682a514c2 0x359c07f80f90eae) (w 0x213c1bf828f0d5a 0x3a9c0a9402f96ce 0x21cc6e0818102b2 0x58c03f86090016))) (q (q (w 0x100c1a0850d0236 0x20d41718a090056 0x213c01084a5005e 0xae006884316ce) (w 0xac41a80191081 0x2d9c4278021005e 0x12844d6800d1086 0x5c23283eb0006)) (q (w 0x5c695801d000e 0x5e00184990006 0xc2200cc6490965 0xc00b800700c6) (w 0x861788308803b 0x4c41089a9014d 0x13bc463860511a6 0x5c1c1839302e2))))))))) (q (q (q (q (q (q (q (w 0xe4001800d003a 0x1464533861e8027 0x26243ae8bbb0836 0x1a1a015c7770ef6) (w 0x1d743fe8bbb0a32 0xbe15687270d92 0x1adc628872101a9 0xc4418980e115ce)) (q (w 0x120c3178127005e 0xac166897115ca 0x23545e885d30bc2 0x4c74a837f0b42) (w 0x5c41c183930cca 0x5c3028003001a 0x7427788c70072 0x5c30280030452))) (q (q (w 0xae74a8c168027 0x4c017c499125d 0xe2020c003001a 0x104001801d0056) (w 0x181400182290026 0x111405e4013802e 0x1fc00580a3012a 0xa241a18c970a0e)) (q (w 0x254c69c81711042 0x4c00b8003001a 0x2c4398cea8083 0x111413b807e8087) (w 0x5c440a8beb012a 0x192464b85070016 0xc0208e9511be 0x4c01c801d002e)))) (q (q (q (w 0xc006802f0027 0x7400180130056 0x5c30282290072 0xaa400140138006) (w 0xd12009c013002e 0xe4200ec66104ba 0x328c1178333066a 0x279407f8e531e32)) (q (w 0xdfc01180170c0a 0xfac277800309a6 0x20d2015c0070026 0x5c009802b0552) (w 0x2a8c06d402b8006 0xa242bb85bd0c46 0xdb44d4809a8083 0x3e440687570082))) (q (q (w 0xa3c35680ff1ace 0xac6d88d45106a 0xdfc28880170c0a 0xc00f84ef09a6) (w 0x1284003801307d6 0xa4a015c0390006 0x4c00180171376 0x1ecc6d840398056)) (q (w 0x35ac31d80670086 0x16242738d4b1966 0x6f4011800707d6 0x2c1e9801309a6) (w 0x325c00186490a0e 0x62400a4041802e 0xc3c4f28a1f1b62 0x359c406872117d6))))) (q (q (q (q (w 0x141c005804101fe 0x5c14786ad192e 0xc269837f0c92 0x1e009800707d6) (w 0x1c41a82e30039 0x4c0018649002e 0xe4001802b0942 0x4c2a78013135a)) (q (w 0xc7420640038006 0x76410a40078682 0x56229892a8027 0xea00bc4df099d) (w 0x16fc1cb401d887e 0xae22e8873151a 0xa245c48b870429 0x14040084039888e))) (q (q (w 0x291c0ab800a8023 0x10600182e88077 0xa644dc85511c4d 0x11b410a40438006) (w 0x7fc102804701d6 0x6842bd828501ee 0x4a022c00305ce 0x4e22e83730b7e)) (q (w 0x18d401d811d08f9 0xc27180f508b2 0x120407880768093 0x136246896a8097) (w 0xc02682e70ad5 0xc641c5848680a3 0x69401b85f30c3e 0x18ec16d857308e2)))) (q (q (q (w 0xcc44e580170c66 0x16f40fa89c902ce 0x5e001832508ba 0x209a025c0030095) (w 0xc944a7848b0092 0xf449b803f122a 0x5c02588db12ca 0xf6001804d00a2)) (q (w 0xaa024c6570729 0x3d42c6845908c6 0x13401e865709c6 0x7dc4b6402b8006) (w 0x123402680170056 0x25ac01f800e802f 0x22007c0170082 0x2aac00b80450032))) (q (q (w 0x2f240074009801e 0xe4c16e80428033 0x213400b80310032 0x24007800d0082) (w 0xe4c114402b8006 0xf600686051a8a 0xf44b38b670031 0x2544004802b12de)) (q (w 0x34020884d1556 0x2600b800f0062 0x3e4218b671359 0x2600180350011) (w 0x219200bc0030069 0xba4425401985ae 0xc030803a8057 0xae001802a806b)))))) (q (q (q (q (q (w 0xee00181a9152d 0xa941ab84010241 0xd400e850d014a 0x7600180f5094a) (w 0xf614e80e70571 0xa600182e70051 0xf2021c12517ed 0x684014403d8006)) (q (w 0x17e401b40458006 0x4fc1cc80930832 0x57c27f8439014a 0x136401a8547116a) (w 0x12e00180f500c2 0xa045d0838b0339 0xd45bf80a50876 0x5c4413828902ae))) (q (q (w 0x184244893701ea 0x2ea01ac02b0006 0xc030806f0602 0x2a5c32182ba809b) (w 0x1344b6804f0352 0x245402285430b1e 0xac244893701ea 0x18401a8965007e)) (q (w 0x35242e7404d8006 0x1384024838b0ae6 0x11640098495028a 0xd4004845d0cfe) (w 0xc026894f0a4e 0x4942684013924e 0xfc015801308ea 0x12f42f5800a806b)))) (q (q (q (w 0xa242248c890c42 0x1842a3815f013a 0x149c2d185630076 0xac0098e95129e) (w 0x136401f8915008a 0x3d401a89370002 0x170c674400b8006 0x16b439b8981058e)) (q (w 0x2a8456d87610eae 0x55453c828d06b6 0x209c04e842f0442 0xafc4638dff0096) (w 0x2594081806f12b2 0x1840af876b0ae6 0x24dc07a800109b2 0x2433f800b006a))) (q (q (w 0x4c74a894f0a4e 0xfc48a80450056 0xe8c4b6403b8006 0x24dc000800b0076) (w 0x4c74a894f006a 0xfc48a80450056 0x3dc02382148003 0x15ec142820503fe)) (q (w 0x2e00181a1007a 0x600180010171 0x123400040139a52 0xdbc662853a806b) (w 0x2433f82470822 0xe6c00040098006 0x18419e403b8006 0x241c03780bb04be))))) (q (q (q (q (w 0xa6c19f403d8006 0x1840d2853109ae 0x406480f5060e 0x24ac4e2803f8006) (w 0x126424e891b007a 0x233448f89250192 0x4c01d8045006a 0x4e0018001001a)) (q (w 0x2a01ac37f0fbd 0x2e00180010036 0x19c0f68025074d 0x5ca012c7570e0a) (w 0x359c0128d6b0de2 0x6f41bf84ef01fe 0x9441b801e804b 0x15dc10d800b006a))) (q (q (w 0x134c00988c70112 0xfa012c0030002 0x2d9c00f80358c92 0x134c0128d2b135a) (w 0x208200fc0010026 0x960648171078a 0x181400582291d2a 0x4c00f8001001a)) (q (w 0x3d4004400b8006 0x68400d857f0b36 0x26001800b0002 0x33ea00dc49d0001) (w 0x3a5400c801b006a 0x4c00f8001001a 0x92004c0090016 0x7c0048003001a)))) (q (q (q (w 0x153c00040098002 0x3a5400d8eb48017 0x114009800b0002 0x34004802f0012) (w 0xd446f40098002 0x236400d88cb16ce 0x3446980130076 0x2460b80010012)) (q (w 0x137410a40098002 0xb7414c85511412 0x600180010012 0x322004c003056d) (w 0xc15d400b8006 0x6600182bc8027 0xa6200dc00301e9 0xc14d401f8006))) (q (q (w 0xbe00183ba804b 0x12d201ac00301f5 0xc071403b8006 0xfe001855a807b) (w 0x1592022c003106d 0xc18340478006 0x12e00183208093 0x2a6a026c00301ad)) (q (w 0xc16e404f8006 0x14e001839a80a3 0x82202ac00300c1 0xc17340578006) (w 0x16e001819e80b3 0xd3a02ec0030335 0xc12b405f8006 0xe00184ca80c3))))))) (q (q (q (q (q (q (w 0xba004c0550011 0x159a017c30f0312 0x16c00c406380b2 0x72c0314019842a) (w 0x1740ef405b80f6 0x16402a834080c7 0x66023801880cb 0xda004c01b0011)) (q (w 0x6402e802500b6 0x6c01480550012 0xf4032401980b2 0x4020884b126e) (w 0x22014c48d004b 0x249401bc5330c72 0x11e014802505e2 0x1ea4024ce250091))) (q (q (w 0xb14215860b0fa6 0x246c02385d50b4e 0xa401882f3123a 0x20f2012c001004a) (w 0x246c01283e5007a 0xef2012c0010052 0x356473989e11aea 0x1d5c3d38d090efa)) (q (w 0x2cf46b381bd0f76 0xa61bf852309de 0x11d44b280190951 0x9a00cc0250082) (w 0x6ba013c0551532 0x2f640268a9d0122 0x209c1448039014a 0x10cc013814502e2)))) (q (q (q (w 0x400d8055148e 0x11d401589650952 0x6600c80250082 0x1614524820d00c5) (w 0x174c2ef8029050a 0xafc1c18b430b42 0x8c2c4800b001a 0x8e000805f09a6)) (q (w 0x18400f864f1785 0x134c695805f0046 0x4114800b09de 0x8400b89668047) (w 0x5c400388208043 0x3401083931d2a 0x8c15f82290016 0x34f2003c019004a))) (q (q (w 0x1d743b685b317ce 0x1ddc3bd828d0f52 0x15c451e81c30012 0x253458485231a12) (w 0x13bc23a89551282 0xafc4638103073e 0x3418480010cca 0x1c01182290016)) (q (w 0x2362003c0250032 0x1c0298021809e 0x128400740078032 0x12742c5400f801a) (w 0x4fc72b81ae8033 0x6c1a1811700ae 0x5c4413804b00aa 0x8e000802b00ca))))) (q (q (q (q (w 0xb5c0b881bb1041 0x2c007800d0066 0x234c5b38a44801f 0x8c007800d009e) (w 0x24e2003c007004a 0x24da007c007002e 0x3a5401b4017800e 0x9449a800b08ca)) (q (w 0x8a4003800d125e 0xd4467400b802e 0x2e00389350016 0x2cd44c884770581) (w 0x277c4cd802d06ce 0x1754291800f0cca 0x24b449b800d125e 0x1c23281030016))) (q (q (w 0x12200bc001004a 0x3c2d380170f4e 0x24b449b800d125e 0x5e000800b000e) (w 0x17544ef8a5d1669 0x2c496800d125e 0x233c3278051003e 0x40038937002e)) (q (w 0x23fc0178c78803f 0x233c00f87f10f4e 0x24dc006892f002e 0x24b4007800b0b4e) (w 0xea003c001000e 0x8ec0d7400b8c8a 0x6c0af80030026 0x136401d86450002)))) (q (q (q (w 0xe0008055092e 0x15426c800b0011 0x16400384970002 0x3ac4003c0070006) (w 0x15400d80048013 0x194000803c800b 0x1600280088017 0x16002849d12c9)) (q (w 0x1600282291229 0x260038847109d 0x2a007c0530055 0x2e1cf80530086) (w 0x24bc2468e950029 0x2c46789370af2 0x1940038005001e 0x3a5401e400b806a))) (q (q (w 0x2592007c00100ca 0x4e00588490942 0x3c4a6800d12c9 0x2c49a80050026) (w 0x3acc002c00b0042 0xec40028011000e 0x3c4a94005800a 0x2e003893b11be)) (q (w 0x194000803d126d 0x25b423a801c801f 0x5c44138125122a 0x3c49b80070056) (w 0x3a008c04f0056 0xe7c015812517ee 0xe03280030022 0x2c543400f8932)))))) (q (w 0x1c001800d0012 0x1c00181b1007e 0x181400c8044800f 0x4001800d000a) (w 0x3c003400180ca 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h44 h52 h58 h59 h64 h78 h79 h95 h96 h106 h108 h122 h128 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1972 37),Z2856⟩,⟨⟨Z180,(R Z4011 u60 60),Z180,Z180⟩,Z1224,(R (R Z2194 u44 44) u59 59),Z3178⟩,⟨⟨Z521,Z4100,Z521,Z521⟩,Z1470,(R u79 Z2418 79),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,Z2689,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3911,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2019,(R Z2910 u128 128)⟩,⟨⟨(R u79 Z331 79),Z4029,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1277 121),(R u108 (R u106 Z2265 106) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,(R u96 Z1537 96),Z2488,Z3563⟩,⟨Z924,Z1822,(R u101 (R u85 Z2745 85) 101),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2051,(R u121 Z2942 121)⟩,⟨⟨(R Z405 u80 80),(R Z4047 u60 60),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1352,Z2329,Z3331⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4144,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2593 u122 122),Z3608⟩,⟨Z954,(R u101 Z1890 101),Z2792,Z3813⟩⟩,⟨⟨⟨Z151,Z3992,Z151,Z151⟩,Z1188,(R u121 (R u106 Z2100 106) 121),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4079,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R u96 Z1426 96),(R u106 (R u78 Z2373 78) 106),Z3436⟩,⟨⟨(R u79 Z761 79),Z4160,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1728,Z2646,Z3660⟩,⟨Z989,Z1931,Z2824,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R u101 Z1986 101),Z2875⟩,⟨⟨Z186,Z4015,Z186,Z186⟩,(R u96 Z1228 96),(R u108 (R u106 Z2250 106) 108),(R Z3183 u58 58)⟩,⟨⟨(R Z533 u15 15),Z4105,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1490 85),(R u79 Z2426 79),Z3510⟩,⟨Z883,Z1788,Z2693,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),Z2025,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1305,(R u108 Z2274 108),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u16 Z576 16),Z4131,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u96 Z1541 96),Z2541,Z3569⟩,⟨Z929,(R (R Z1843 u44 44) u52 52),Z2765,Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2057,(R u121 Z3026 121)⟩,⟨⟨Z429,Z4052,Z429,Z429⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2354 u14 14) u42 42),Z3339⟩,⟨⟨(R u78 Z702 78),Z4148,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1659,(R (R Z2616 u52 52) u59 59),Z3632⟩,⟨Z967,(R u101 Z1895 101),Z2797,Z3821⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,Z1201,(R u108 (R u106 Z2145 106) 108),(R u57 Z3112 57)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4085,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R u96 Z1432 96),Z2383,Z3445⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z4164,(R (R (R u79 Z773 79) u80 80) u95 95),(R (R (R u79 Z773 79) u80 80) u95 95)⟩,(R u106 Z1752 106),Z2677,Z3666⟩,⟨(R Z1010 u28 28),(R u101 Z1935 101),Z2837,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u78 Z284 78),Z4020,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1242 57),(R u108 Z2255 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z544 79),Z4109,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1507,Z2435,Z3517⟩,⟨Z898,Z1799,Z2699,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z359,Z4038,Z359,Z359⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),Z3317⟩,⟨⟨(R u108 Z611 108),Z4135,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u78 Z1546 78),(R (R Z2567 u52 52) u58 58),Z3575⟩,⟨Z933,Z1867,Z2769,Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2062,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1389 u95 95),(R u106 (R u78 Z2362 78) 106),Z3384⟩,⟨⟨(R u78 Z707 78),Z4152,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u37 (R u1 Z1678 1) 37),Z2630,Z3644⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),Z2804,Z3826⟩⟩,⟨⟨⟨Z164,Z4002,Z164,Z164⟩,Z1215,(R u106 Z2161 106),(R u121 Z3132 121)⟩,⟨⟨(R u78 Z502 78),Z4089,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u96 Z1438 96),Z2390,Z3471⟩,⟨(R u16 Z795 16),(R u106 Z1756 106),Z2681,Z3680⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1939 101),Z2841,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u85 Z1068 85),Z2009,(R Z2906 u128 128)⟩,⟨⟨(R u78 Z291 78),Z4025,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1265 121),(R u108 (R u106 Z2261 106) 108),Z3211⟩,⟨⟨Z554,Z4113,Z554,Z554⟩,(R u96 Z1527 96),(R u16 Z2450 16),Z3524⟩,⟨Z906,Z1810,(R u37 (R u21 Z2719 21) 37),Z3761⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,(R u85 Z1107 85),Z2046,(R u121 Z2938 121)⟩,⟨⟨(R Z400 u80 80),Z4043,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3322⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4139,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R (R Z1577 u15 15) u32 32),(R Z2588 u122 122),Z3591⟩,⟨Z943,(R u37 Z1879 37),Z2777,Z3789⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R Z1393 u95 95),(R u106 (R u78 Z2368 78) 106),Z3412⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4156 u60 60),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2642,Z3653⟩,⟨Z982,(R u37 Z1908 37),Z2813,Z3830⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,(R u96 Z1219 96),Z2185,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,(R u21 Z1449 21),Z2411,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2685,Z3719⟩,⟨Z1028,(R u37 Z1959 37),Z2851,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1040,(R u37 Z1974 37),Z2858⟩,⟨⟨Z181,(R Z4012 u60 60),Z181,Z181⟩,(R u96 Z1225 96),(R (R Z2195 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,(R u85 Z1478 85),Z2420,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),Z1775,Z2690,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3913,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),Z2022,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1280 121),(R u108 Z2266 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z562,Z4128,Z562,Z562⟩,(R u96 (R u78 Z1538 78) 96),(R u57 Z2490 57),Z3564⟩,⟨Z925,(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2746 85) 101),Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2052,(R u121 Z2943 121)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1358,Z2332,Z3333⟩,⟨⟨(R u78 Z650 78),(R Z4145 u60 60),(R u78 Z650 78),(R u78 Z650 78)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2594,Z3610⟩,⟨Z956,(R u101 Z1891 101),Z2793,Z3816⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,Z1189,(R u121 Z2102 121),Z3105⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4080,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R u96 Z1427 96),(R u106 (R u78 Z2374 78) 106),Z3437⟩,⟨⟨(R u79 Z763 79),Z4161,(R u79 Z763 79),(R u79 Z763 79)⟩,(R Z1734 u42 42),Z2674,Z3661⟩,⟨Z990,(R u101 Z1932 101),Z2829,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z192,Z4016,Z192,Z192⟩,Z1231,(R u108 (R u106 Z2251 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4106,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1493 85),(R u79 Z2427 79),Z3512⟩,⟨Z894,Z1791,Z2696,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),Z2028,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1310 u28 28) u58 58),Z2276,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4132,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u96 (R u78 Z1542 78) 96),(R (R Z2562 u52 52) u58 58),Z3570⟩,⟨Z930,(R (R Z1844 u44 44) u52 52),Z2766,Z3778⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3937 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),Z2058,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3341⟩,⟨⟨(R u78 Z703 78),Z4149,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59),Z3635⟩,⟨Z968,(R u101 Z1896 101),Z2798,Z3823⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R Z1203 u32 32),(R u108 (R u106 Z2154 106) 108),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z495 106),Z4086,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1433 96),Z2385,Z3447⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z4165 u60 60),(R (R (R u79 Z774 79) u80 80) u95 95),(R (R (R u79 Z774 79) u80 80) u95 95)⟩,(R u106 Z1753 106),Z2678,Z3668⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1936 101),Z2838,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u101 Z1997 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u78 Z287 78),Z4021,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1245 57),(R u108 Z2257 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z546,Z4110,Z546,Z546⟩,Z1518,Z2437,Z3519⟩,⟨Z899,Z1801,Z2700,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),Z2043,(R u121 Z2935 121)⟩,⟨⟨Z376,Z4040,Z376,Z376⟩,Z1325,(R u37 Z2285 37),Z3318⟩,⟨⟨(R Z612 u80 80),Z4136,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1566,Z2574,Z3577⟩,⟨Z934,(R u37 Z1873 37),Z2770,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),Z2063,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1390 u95 95),(R u78 Z2365 78),Z3397⟩,⟨⟨(R u78 Z714 78),Z4153,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u101 (R u65 Z1692 65) 101),Z2636,Z3645⟩,⟨Z972,Z1905,Z2806,Z3827⟩⟩,⟨⟨⟨Z172,Z4003,Z172,Z172⟩,(R u96 Z1216 96),(R (R u106 Z2168 106) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4090,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R u96 Z1439 96),Z2394,Z3472⟩,⟨(R (R u16 (R (R Z798 u14 14) u15 15) 16) u32 32),(R u106 Z1758 106),Z2682,Z3684⟩,⟨Z1017,(R u101 Z1941 101),Z2842,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),Z2011,(R Z2907 u128 128)⟩,⟨⟨(R u78 Z293 78),Z4026,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 Z1268 121),(R u108 (R u106 Z2262 106) 108),Z3231⟩,⟨⟨(R u79 Z555 79),Z4124,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z920,Z1811,(R u37 (R u21 Z2720 21) 37),Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3928,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2047,(R u121 Z2939 121)⟩,⟨⟨(R Z401 u80 80),Z4044,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3325⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4140,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u96 Z1643 96),(R Z2589 u122 122),Z3593⟩,⟨Z944,(R u37 Z1885 37),Z2778,Z3791⟩⟩,⟨⟨⟨Z148,Z3986,Z148,Z148⟩,(R u85 Z1171 85),(R u57 Z2083 57),(R u121 Z3041 121)⟩,⟨⟨Z459,(R Z4062 u60 60),Z459,Z459⟩,(R u96 Z1421 96),(R u78 Z2370 78),Z3424⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4157 u60 60),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1712,Z2643,Z3654⟩,⟨Z983,(R u37 Z1910 37),Z2814,Z3831⟩⟩,⟨⟨⟨Z177,Z4008,Z177,Z177⟩,Z1220,Z2188,(R u121 Z3150 121)⟩,⟨⟨Z515,(R Z4097 u60 60),Z515,Z515⟩,(R u21 Z1452 21),(R u79 Z2412 79),Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2686,Z3721⟩,⟨Z1030,(R u37 Z1961 37),Z2852,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z1983,Z2859⟩,⟨⟨Z183,Z4013,Z183,Z183⟩,(R u96 Z1226 96),(R u108 Z2205 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,(R u85 Z1481 85),(R u79 Z2421 79),Z3508⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2691,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),Z2023,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z335 79),(R Z4031 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1282,(R u108 Z2268 108),(R Z3258 u128 128)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,(R u96 Z1539 96),Z2511,Z3566⟩,⟨Z927,(R Z1840 u44 44),Z2753,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2053,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1363 u28 28) u59 59),Z2343,Z3335⟩,⟨⟨(R u79 Z656 79),Z4146,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2613,Z3611⟩,⟨Z959,(R u101 Z1892 101),Z2794,Z3817⟩⟩,⟨⟨⟨Z156,Z3994,Z156,Z156⟩,Z1194,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨(R u78 Z486 78),Z4083,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1429,(R u78 Z2375 78),Z3439⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z4162 u60 60),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,(R Z1737 u42 42),Z2675,Z3663⟩,⟨Z992,(R u101 Z1933 101),Z2830,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z193,Z4017,Z193,Z193⟩,Z1235,(R u108 (R u106 Z2252 106) 108),Z3193⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,(R Z1496 u95 95),(R u79 Z2428 79),Z3514⟩,⟨Z896,Z1797,Z2697,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),Z2029,(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u108 Z600 108),Z4133,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u78 Z1543 78),(R (R Z2563 u52 52) u58 58),Z3572⟩,⟨Z931,(R u108 Z1846 108),Z2767,Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),Z2059,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1375,(R u78 Z2359 78),Z3351⟩,⟨⟨(R u78 Z705 78),Z4150,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59),Z3639⟩,⟨Z969,(R u101 Z1898 101),Z2802,Z3824⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,(R Z1206 u32 32),(R u108 (R u106 Z2156 106) 108),(R u57 Z3118 57)⟩,⟨⟨(R u78 Z496 78),Z4087,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1435,Z2387,Z3449⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z4166 u60 60),(R (R (R u79 Z775 79) u80 80) u95 95),(R (R (R u79 Z775 79) u80 80) u95 95)⟩,Z1754,Z2679,Z3670⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1937 101),Z2839,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u101 Z1998 101),Z2889⟩,⟨⟨(R u78 Z288 78),Z4022,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1248 57),(R u108 Z2259 108),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z550 79),(R Z4111 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1521 u14 14) u32 32),(R u16 Z2439 16),Z3521⟩,⟨Z901,Z1808,(R u37 (R u21 Z2710 21) 37),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2044,(R u121 Z2936 121)⟩,⟨⟨Z382,Z4041,Z382,Z382⟩,(R Z1336 u122 122),(R u37 Z2291 37),Z3319⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,Z1571,Z2580,Z3578⟩,⟨Z936,(R u37 Z1875 37),Z2771,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),Z2064,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1391,(R u106 Z2366 106),Z3401⟩,⟨⟨(R u78 Z717 78),Z4154,(R u78 Z717 78),(R u78 Z717 78)⟩,(R u101 (R u65 Z1698 65) 101),Z2639,Z3649⟩,⟨Z980,(R u37 Z1906 37),Z2811,Z3828⟩⟩,⟨⟨⟨Z173,Z4004,Z173,Z173⟩,(R u96 Z1217 96),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4093,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,Z1444,Z2399,Z3473⟩,⟨(R (R u16 (R (R Z801 u14 14) u15 15) 16) u32 32),Z1761,Z2683,Z3716⟩,⟨Z1020,Z1957,Z2849,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),Z2016,Z2908⟩,⟨⟨(R Z296 u69 69),Z4027,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u108 (R u106 Z2263 106) 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4125,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u96 Z1530 96),(R u108 Z2466 108),Z3545⟩,⟨Z922,Z1813,(R u101 (R u85 Z2736 85) 101),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2049,(R u121 Z2940 121)⟩,⟨⟨(R Z403 u80 80),Z4045,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3327⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4142,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2591 u122 122),Z3598⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2790,Z3792⟩⟩,⟨⟨⟨Z149,Z3990,Z149,Z149⟩,(R Z1180 u95 95),(R u121 (R u106 Z2093 106) 121),(R u108 Z3088 108)⟩,⟨⟨Z462,Z4063,Z462,Z462⟩,Z1424,(R u78 Z2371 78),Z3432⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4158,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,Z1724,Z2644,Z3656⟩,⟨Z985,(R u37 Z1911 37),Z2815,Z3832⟩⟩,⟨⟨⟨Z178,Z4009,Z178,Z178⟩,(R u96 Z1222 96),(R (R Z2191 u44 44) u59 59),Z3155⟩,⟨⟨Z516,(R Z4098 u60 60),Z516,Z516⟩,(R u21 Z1456 21),Z2416,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1772,Z2687,Z3722⟩,⟨Z1036,(R u37 Z1970 37),Z2853,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u101 Z1985 101),Z2863⟩,⟨⟨Z184,Z4014,Z184,Z184⟩,Z1227,Z2222,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z532,Z4104,Z532,Z532⟩,(R u85 Z1482 85),(R u79 Z2424 79),Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2692,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1079 21),Z2024,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z343 79),Z4032,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1288,(R u108 Z2269 108),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u16 Z566 16),(R Z4130 u60 60),(R u16 Z566 16),(R u16 Z566 16)⟩,(R u96 (R u78 Z1540 78) 96),(R u121 Z2516 121),Z3568⟩,⟨Z928,(R (R Z1842 u44 44) u52 52),Z2764,Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2056,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2351 u14 14) u42 42),Z3337⟩,⟨⟨(R u79 Z657 79),Z4147,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2615 u52 52) u59 59),Z3613⟩,⟨Z962,(R u101 Z1894 101),Z2796,Z3820⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,Z1195,(R u108 (R u106 Z2144 106) 108),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z491 78),Z4084,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u96 Z1431 96),Z2382,Z3443⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4163,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1750,Z2676,Z3665⟩,⟨Z1001,(R u101 Z1934 101),Z2832,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u101 Z1995 101),(R Z2882 u52 52)⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,(R u57 Z1239 57),(R u108 (R u106 Z2253 106) 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u79 Z543 79),Z4108,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1500,Z2429,Z3515⟩,⟨Z897,Z1798,Z2698,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2281 37),(R Z3263 u95 95)⟩,⟨⟨(R u108 Z601 108),Z4134,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u78 Z1545 78),(R (R Z2565 u52 52) u58 58),Z3574⟩,⟨Z932,(R u108 Z1855 108),Z2768,Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2060,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),(R u106 Z2361 106),Z3353⟩,⟨⟨(R u78 Z706 78),(R Z4151 u60 60),(R u78 Z706 78),(R u78 Z706 78)⟩,(R u37 (R u1 Z1677 1) 37),Z2627,Z3641⟩,⟨Z970,(R u101 Z1901 101),Z2803,Z3825⟩⟩,⟨⟨⟨Z161,Z4001,Z161,Z161⟩,(R u96 Z1213 96),(R u108 (R u106 Z2158 106) 108),(R u57 Z3124 57)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4088,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R u96 Z1437 96),Z2388,Z3470⟩,⟨⟨(R (R u79 Z776 79) u95 95),Z4167,(R (R u79 Z776 79) u95 95),(R (R u79 Z776 79) u95 95)⟩,(R u106 Z1755 106),Z2680,Z3677⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1938 101),Z2840,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z2892⟩,⟨⟨(R u78 Z290 78),Z4024,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1251 57),(R u108 (R u106 Z2260 106) 108),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4112,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1524 u14 14) u32 32),(R u16 Z2444 16),Z3522⟩,⟨Z903,Z1809,(R u37 (R u21 Z2716 21) 37),Z3760⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,(R u85 Z1106 85),Z2045,(R u121 Z2937 121)⟩,⟨⟨Z391,Z4042,Z391,Z391⟩,(R Z1337 u122 122),Z2299,Z3321⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z4138 u60 60),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R (R Z1574 u15 15) u32 32),Z2586,Z3579⟩,⟨Z941,(R u37 Z1876 37),Z2776,Z3787⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1392 u95 95),(R u106 Z2367 106),Z3403⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4155,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2641,Z3652⟩,⟨Z981,(R u37 Z1907 37),Z2812,Z3829⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,Z1218,Z2181,(R u121 Z3143 121)⟩,⟨⟨(R u106 Z505 106),Z4095,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1447,(R Z2408 u15 15),Z3488⟩,⟨Z830,Z1765,Z2684,Z3718⟩,⟨Z1026,Z1958,Z2850,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R Z2909 u128 128)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4028,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1274 121),(R u108 (R u106 Z2264 106) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4126,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u78 Z1536 78),(R (R Z2485 u80 80) u128 128),Z3546⟩,⟨Z923,Z1818,(R u101 (R u85 Z2742 85) 101),Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2050,(R u121 Z2941 121)⟩,⟨⟨(R Z404 u80 80),Z4046,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1341,Z2325,Z3328⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4143,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2592 u122 122),Z3602⟩,⟨Z946,(R u101 Z1889 101),Z2791,Z3810⟩⟩,⟨⟨⟨Z150,Z3991,Z150,Z150⟩,Z1182,(R u121 (R u106 Z2096 106) 121),(R u108 Z3098 108)⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,(R u96 Z1425 96),(R u106 Z2372 106),Z3433⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4159,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,Z1725,Z2645,Z3658⟩,⟨Z988,(R u37 Z1913 37),Z2823,Z3833⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,(R u96 Z1223 96),(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨Z520,Z4099,Z520,Z520⟩,(R u21 Z1461 21),(R u79 Z2417 79),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2688,Z3724⟩,⟨Z1037,(R u37 Z1971 37),Z2855,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
