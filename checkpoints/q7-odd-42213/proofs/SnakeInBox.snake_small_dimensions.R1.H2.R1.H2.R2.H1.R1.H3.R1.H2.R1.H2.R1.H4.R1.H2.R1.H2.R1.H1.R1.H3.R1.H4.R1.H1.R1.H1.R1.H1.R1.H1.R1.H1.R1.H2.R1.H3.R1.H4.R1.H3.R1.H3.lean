import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s2753376 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243495) (lf 50583239802948) (lf 3178773)) (node (lf 13892722831) (lf 4094124083) (lf 14832804045) (lf 3178845)) (node (lf 1476558856) (lf 35738154827808) (lf 495452590436827174) (lf 1335403)) (node (lf 55528357437477) (lf 7315529805) (lf 16980599003) (lf 14227955796))) (node (node (lf 2483200005) (lf 26941189333009) (lf 423386199232135190) (lf 3326247)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 140202833862875) (lf 3260781)) (node (lf 14832328845) (lf 1630403) (lf 16980484301) (lf 1925160)) (node (lf 6912548903) (lf 6375989263) (lf 9335178535360133824700) (lf 139653010145376))) (node (node (lf 4765048839) (lf 434227) (lf 6376087635) (lf 3277117)) (node (lf 1220629) (lf 12953559221) (lf 1843297) (lf 105562780467216)) (node (lf 14966841495) (lf 12027664488512300269574) (lf 2105553) (lf 13087801408)) (node (lf 385059) (lf 14027448465) (lf 17249067261) (lf 385059))) (node (node (lf 9731907719) (lf 9002857885867424759972) (lf 12839366271999406669900) (lf 3342663)) (node (lf 1237015) (lf 8523341871) (lf 6913040483) (lf 12885426211)) (node (lf 15100813457) (lf 876621) (lf 2023603) (lf 819267)) (node (lf 7315234853) (lf 6107603027) (lf 3260675) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 9003002018649834406084) (lf 3195163)) (node (lf 927837190414786694) (lf 8254906427) (lf 53332690034775) (lf 3162463)) (node (lf 155035032051730) (lf 7121298999747529801888) (lf 893035) (lf 17046683683)) (node (lf 55528894341157) (lf 6241755149) (lf 16846119099) (lf 123159664394326))) (node (node (lf 11074084997) (lf 35737416605713) (lf 9076770979996205891734) (lf 3260715)) (node (lf 1812111379) (lf 68723570810925) (lf 15101321431) (lf 3211631)) (node (lf 14832607381) (lf 55531042021381) (lf 1957999) (lf 12080144436)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 69827243663423) (lf 16912449636))) (node (node (lf 11208351879) (lf 417811) (lf 14967087323) (lf 3244351)) (node (lf 3556941829) (lf 16980123837) (lf 53332555735073) (lf 117657408552976)) (node (lf 999903581619568790) (lf 14430036103) (lf 1007699) (lf 12885721152)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 17249067201) (lf 10994736881380318609442))) (node (node (lf 1207006484530044932) (lf 9002857885867424645268) (lf 139103322218715) (lf 3260747)) (node (lf 5838659591) (lf 12953575599) (lf 55531981545509) (lf 1597603)) (node (lf 15101075617) (lf 745539) (lf 9224480056518695862450) (lf 876611)) (node (lf 12685025453) (lf 6107586579) (lf 3227913) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 11879702671) (lf 9003002017000365523092) (lf 3326235)) (node (lf 2951695242168969052168) (lf 16845873339) (lf 69825498701903) (lf 3293535)) (node (lf 1532059) (lf 9445602264933327044768) (lf 1941739) (lf 548904)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 68727664902236) (lf 15772336214))) (node (node (lf 13221798021) (lf 106114751783057) (lf 14564384981) (lf 3211569)) (node (lf 3422740499) (lf 11658900736126696718380) (lf 140202699612375) (lf 3342703)) (node (lf 990895282853200020) (lf 13758931077) (lf 13503516619794991923246) (lf 123157382692916)) (node (lf 26940786647049) (lf 16040714383) (lf 69827176415294) (lf 16912449638))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 1810525) (lf 3195205)) (node (lf 10182981059645083369476) (lf 16980091053) (lf 53332488618016) (lf 9664552976)) (node (lf 4362346513) (lf 14564335813) (lf 679987) (lf 138551351017536)) (node (lf 1532079) (lf 123709085556881) (lf 141304224555201) (lf 1532079))) (node (node (lf 13758472325) (lf 4161159206) (lf 16980353243) (lf 3211601)) (node (lf 14429642899) (lf 17114325167) (lf 55531914428452) (lf 14362632278)) (node (lf 319523) (lf 1679555) (lf 17114783959) (lf 16912449603)) (node (lf 15906218149) (lf 14295916691) (lf 3195149) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 51682885648454) (lf 3326245)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 12913288357932669026382) (lf 3342691)) (node (lf 12550627475) (lf 581699) (lf 68726792429645) (lf 15033172008)) (node (lf 1368103) (lf 7449747535) (lf 9445872513900345131228) (lf 15033221216))) (node (node (lf 1543626759) (lf 12953460909) (lf 6376104027) (lf 3326257)) (node (lf 10403094675) (lf 12685107381) (lf 14967038159) (lf 9663963152)) (node (lf 12819062935) (lf 1630279) (lf 16040714415) (lf 15772057652)) (node (lf 26391030824968) (lf 53331750395921) (lf 9445881521099733975230) (lf 17046683755))) (node (node (lf 1140924421) (lf 32988906012692) (lf 53332555767885) (lf 3342661)) (node (lf 12147925125) (lf 4362592303) (lf 9445746397716005191840) (lf 327715)) (node (lf 1319057) (lf 972891882010476680) (lf 2007251) (lf 14362001475)) (node (lf 3288703013) (lf 1712273) (lf 3187075) (lf 3288703013))) (node (node (lf 1216014783430647814) (lf 1515700) (lf 139103322218701) (lf 3342673)) (node (lf 1543675913) (lf 35738356162593) (lf 61029808365607) (lf 1335396)) (node (lf 1466531) (lf 1053962173398220994) (lf 8389615675) (lf 117661971955796)) (node (lf 3288719399) (lf 1744981) (lf 3162383) (lf 3288719399))))) (node (node (node (node (lf 286727) (lf 3154436111) (lf 50583239802900) (lf 3195157)) (node (lf 113811198713999) (lf 8254890043) (lf 16980353237) (lf 3277149)) (node (lf 2147663880) (lf 106115557171377) (lf 56631426072614) (lf 1925283)) (node (lf 29139809902597) (lf 6241755205) (lf 16980598971) (lf 15772319828))) (node (node (lf 4630683653) (lf 35737416622097) (lf 9076798002144061571270) (lf 3162411)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 15101321435) (lf 3309933)) (node (lf 10805747853) (lf 1728707) (lf 16980484269) (lf 16912449576)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 9445872510601273245884) (lf 835684))) (node (node (lf 10134560903) (lf 3959857203) (lf 8255168603) (lf 3309885)) (node (lf 3556941843) (lf 139101174472885) (lf 53332690051153) (lf 9664225296)) (node (lf 14966841487) (lf 12027736546106338197510) (lf 2105521) (lf 116561118134336)) (node (lf 483375) (lf 15101206735) (lf 141304359002337) (lf 483375))) (node (node (lf 9731907717) (lf 9002857885867424759956) (lf 12839492374438441861196) (lf 3162443)) (node (lf 188435) (lf 11732696719620923932718) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 15101075617) (lf 647235) (lf 2056403) (lf 1597540)) (node (lf 4094009357) (lf 5704933395) (lf 3293443) (lf 4094009357)))) (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 8117540287063797563540) (lf 3244315)) (node (lf 44533509398537) (lf 4501284810151336230938) (lf 69825498701915) (lf 3211615)) (node (lf 155037179535378) (lf 9445602264933595545776) (lf 909419) (lf 17046986878)) (node (lf 55528894275589) (lf 14832771277) (lf 2072701) (lf 14362116182))) (node (node (lf 11074117765) (lf 35737416572945) (lf 9076798002144061472918) (lf 3309867)) (node (lf 3422724115) (lf 11658630518499585720364) (lf 140202833862863) (lf 3244399)) (node (lf 14832607373) (lf 11953868503918561476612) (lf 69826438291535) (lf 13087703092)) (node (lf 26940786663461) (lf 14027448463) (lf 69826438225983) (lf 17046683748))) (node (node (lf 13355835527) (lf 12550840499) (lf 14832853147) (lf 3277119)) (node (lf 5704425477) (lf 12685058221) (lf 53332622934096) (lf 123154966773776)) (node (lf 999903581619568782) (lf 118211393151111) (lf 1007667) (lf 12885737536)) (node (lf 1433773) (lf 1712333) (lf 141304358772929) (lf 1433773))) (node (node (lf 9731940485) (lf 4228276247) (lf 15101305051) (lf 3293515)) (node (lf 712727) (lf 140200686117039) (lf 59930162274341) (lf 14227767331)) (node (lf 123708011454609) (lf 876635) (lf 16980549845) (lf 1925187)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 3293449) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 9003002018649834291348) (lf 3178789)) (node (lf 2951695242168969035784) (lf 12819325107) (lf 69825364451415) (lf 3318163)) (node (lf 1794203) (lf 9445602263833815416992) (lf 1958123) (lf 1597480)) (node (lf 98967590576290) (lf 1695823) (lf 68727664902204) (lf 138552827412566))) (node (node (lf 1543577607) (lf 12953460911) (lf 15101272279) (lf 3244337)) (node (lf 5570224147) (lf 106115557187765) (lf 14967070935) (lf 3252619)) (node (lf 990895282853200012) (lf 14295801989) (lf 13503584176538449985582) (lf 12080414772)) (node (lf 26391030841380) (lf 8781650092566125265038) (lf 69826371108926) (lf 17046683750))) (node (node (lf 1122313) (lf 33538661834789) (lf 53332555817045) (lf 3227973)) (node (lf 12147925139) (lf 1564735) (lf 141302345441441) (lf 15771762704)) (node (lf 6509830161) (lf 1777861) (lf 67076786634802) (lf 139650862661696)) (node (lf 1532067) (lf 14027432081) (lf 17248821441) (lf 1532067))) (node (node (lf 13758734477) (lf 4161159190) (lf 123709890928845) (lf 3244369)) (node (lf 14429642887) (lf 1144019871287689390) (lf 486444291670442020) (lf 15033172003)) (node (lf 417827) (lf 1794253) (lf 2056315) (lf 16913031292)) (node (lf 15906349229) (lf 14698602707) (lf 3244301) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 51682885648406) (lf 3211559)) (node (lf 7674566190327676371080) (lf 1548349) (lf 12913288357932668993614) (lf 3178861)) (node (lf 14698373275) (lf 680003) (lf 68726792429613) (lf 819240)) (node (lf 3154452519) (lf 6375989319) (lf 9445872513900345131196) (lf 15033262176))) (node (node (lf 2617368583) (lf 11879686289) (lf 6241869907) (lf 3178813)) (node (lf 14161191059) (lf 139100906021045) (lf 17114587351) (lf 10939924496)) (node (lf 12819062927) (lf 56630687948871) (lf 140203773255855) (lf 138550545711156)) (node (lf 385069) (lf 1513254010252525584) (lf 9445881521099197104318) (lf 17047576702))) (node (node (lf 2751537157) (lf 29140413874196) (lf 68725987057749) (lf 3162439)) (node (lf 14295408773) (lf 8523358271) (lf 9445746397716005126304) (lf 1335336)) (node (lf 1581217) (lf 647245) (lf 2007219) (lf 14362894422)) (node (lf 4094042157) (lf 15101206673) (lf 3195139) (lf 4094042157))) (node (node (lf 9731956871) (lf 1573049) (lf 15101305037) (lf 3162451)) (node (lf 2214780937) (lf 35738289143856) (lf 61029808136231) (lf 835619)) (node (lf 1859747) (lf 1679437) (lf 8523833435) (lf 123159530176596)) (node (lf 4228259887) (lf 51132995624981) (lf 3211535) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 46734747664404) (lf 3227925)) (node (lf 13892706439) (lf 4228341811) (lf 16980353229) (lf 3293533)) (node (lf 2147647496) (lf 106115557171361) (lf 60480052314150) (lf 16912449571)) (node (lf 55528894308389) (lf 7315497029) (lf 17114816731) (lf 138552693194836))) (node (node (lf 4630814725) (lf 35737416605737) (lf 8191327264458147414166) (lf 3195179)) (node (lf 1204243) (lf 68723839311925) (lf 123710025162959) (lf 3342701)) (node (lf 12684796045) (lf 1613893) (lf 15906480301) (lf 17046683688)) (node (lf 6912598055) (lf 14027448519) (lf 2089087) (lf 876644))) (node (node (lf 11208302727) (lf 3557187603) (lf 6376087579) (lf 3326269)) (node (lf 5704425491) (lf 12953559213) (lf 53332690051105) (lf 13087408144)) (node (lf 855771900466610318) (lf 12027736550504384708614) (lf 1153052362329948336) (lf 117660629778496)) (node (lf 876591) (lf 123709085573265) (lf 141304359002305) (lf 876591))) (node (node (lf 79174032212100) (lf 9002839869819446395028) (lf 12839492372788973043788) (lf 3195211)) (node (lf 5838659603) (lf 12953575611) (lf 59930162520133) (lf 548899)) (node (lf 12953329809) (lf 745551) (lf 2056371) (lf 835651)) (node (lf 7315365933) (lf 6107619411) (lf 3326211) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 9003002018649834406036) (lf 3277083)) (node (lf 1771031555610981269512) (lf 12819341499) (lf 53332690001999) (lf 3244383)) (node (lf 155037179789339) (lf 9445602264933595545760) (lf 876643) (lf 12080021544)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 68727732019293) (lf 14362132566))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 3326251)) (node (lf 5570207763) (lf 11658900736126696767532) (lf 15101321423) (lf 3285391)) (node (lf 846764701211852940) (lf 11953940561512599404548) (lf 69826438291503) (lf 116560312827956)) (node (lf 22542605918217) (lf 14966972615) (lf 69827176546398) (lf 876646))) (node (node (lf 11208417415) (lf 12148170899) (lf 14967070875) (lf 3350935)) (node (lf 5704687637) (lf 139100905971885) (lf 53332622934048) (lf 9664495632)) (node (lf 999903581619536014) (lf 1630405) (lf 811091) (lf 12885778496)) (node (lf 1417379) (lf 14027432081) (lf 17249050849) (lf 1417379))) (node (node (lf 11611021453) (lf 3422871575) (lf 139103053766869) (lf 3342667)) (node (lf 5838659603) (lf 17114341567) (lf 59380406698052) (lf 14228414548)) (node (lf 1335331) (lf 12175328519692063703106) (lf 16980549813) (lf 1597547)) (node (lf 12684992677) (lf 14430150867) (lf 3326217) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1761367) (lf 3227941)) (node (lf 114908697043081) (lf 12819325083) (lf 69825364418639) (lf 3342687)) (node (lf 14698111123) (lf 1597507) (lf 2056427) (lf 14227767336)) (node (lf 94569074278532) (lf 5436465223) (lf 68727664771132) (lf 139652339056726))) (node (node (lf 2617319431) (lf 11879702673) (lf 15101272277) (lf 3260721)) (node (lf 3025491222364862709779) (lf 12953559227) (lf 17114587355) (lf 3187075)) (node (lf 990895282853150860) (lf 117111747289221) (lf 17114718415) (lf 12080431156)) (node (lf 22542538801160) (lf 1712209) (lf 9445881521099734106334) (lf 16912449643))) (node (node (lf 1140924423) (lf 33538661720085) (lf 68725987057755) (lf 3260741)) (node (lf 14295408787) (lf 4362592315) (lf 9445746397716005191888) (lf 138548129792016)) (node (lf 6510092321) (lf 14564237449) (lf 2023669) (lf 14227767363)) (node (lf 1053944579064430754) (lf 1843409) (lf 1157564759124213952) (lf 1053944579064430754))) (node (node (lf 918828891648401540) (lf 3355754518) (lf 139103322218709) (lf 3260753)) (node (lf 117657878806662) (lf 1581121) (lf 59380406452260) (lf 15033720928)) (node (lf 811043) (lf 1695939) (lf 8523849851) (lf 17046683715)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 3260685) (lf 8707709976289488437388)))) (node (node (node (lf 1409392645) (lf 1450033) (lf 47834259308566) (lf 3260711)) (node (lf 7674638247921714299016) (lf 35738222026805) (lf 12913288357382577635406) (lf 3195245)) (node (lf 10403094669) (lf 811075) (lf 13429720636300764741676) (lf 835624)) (node (lf 56628003282983) (lf 7449731143) (lf 9445872513900345000124) (lf 15772418144))) (node (node (lf 2617434119) (lf 12953460881) (lf 8255152219) (lf 3195197)) (node (lf 10403111059) (lf 16980091067) (lf 17114587343) (lf 9664004112)) (node (lf 12819030159) (lf 56630151012359) (lf 16040960177) (lf 139650057355316)) (node (lf 483373) (lf 15101206735) (lf 9445881518900173848766) (lf 139654889193596))) (node (node (lf 2751602697) (lf 32988905898004) (lf 68725987057741) (lf 3211591)) (node (lf 14295670933) (lf 69823350956079) (lf 9445746397715736690848) (lf 12080021539)) (node (lf 1843361) (lf 630851) (lf 2056439) (lf 15033172035)) (node (lf 7315267629) (lf 1728595) (lf 3227907) (lf 7315267629))) (node (node (lf 96216999387271) (lf 1531963) (lf 16980386013) (lf 3277139)) (node (lf 2214764553) (lf 35738289143840) (lf 60480052543558) (lf 1335398)) (node (lf 1351717) (lf 5436448837) (lf 8523833403) (lf 14227898452)) (node (lf 3288719375) (lf 46734814781461) (lf 3244303) (lf 3288719375))))) (node (node (node (node (lf 1335429) (lf 4228243471) (lf 50583239688212) (lf 3277077)) (node (lf 13892968591) (lf 4228341787) (lf 1826911) (lf 3342685)) (node (lf 1269787) (lf 141300197728441) (lf 1925227) (lf 16912769148)) (node (lf 55528088969221) (lf 7315628109) (lf 17114816699) (lf 139652204838996))) (node (node (lf 2508919334607006007301) (lf 26941055115281) (lf 9076798002144061571222) (lf 3244331)) (node (lf 1543675923) (lf 68723839311917) (lf 140202833862871) (lf 3162479)) (node (lf 14832279693) (lf 55531042086981) (lf 1135037413930401964) (lf 105565196386356)) (node (lf 6912532487) (lf 14966989007) (lf 69827243663455) (lf 1925220))) (node (node (lf 13355786375) (lf 483379) (lf 4501428942933745877018) (lf 3211583)) (node (lf 46732801122323) (lf 139101174472877) (lf 53332689952801) (lf 116557896908816)) (node (lf 999887088542466190) (lf 14430101703) (lf 1007715) (lf 123158187999296)) (node (lf 876603) (lf 14027448465) (lf 17249067233) (lf 876603))) (node (node (lf 1207006484530069517) (lf 9002857884217955877012) (lf 123709890978005) (lf 3244363)) (node (lf 188423) (lf 140200686117051) (lf 59930162520101) (lf 1335363)) (node (lf 15100813457) (lf 876623) (lf 1728691) (lf 1597542)) (node (lf 11879686309) (lf 5839151123) (lf 3350935) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 9002984002601856041108) (lf 3293467)) (node (lf 2951623176328392572936) (lf 12685107379) (lf 69825498701911) (lf 3277151)) (node (lf 1269907) (lf 9445602264933595480224) (lf 1007723) (lf 12885426216)) (node (lf 88255274414894044026257412) (lf 15906611405) (lf 68726792364093) (lf 14362173526))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 123709622509781) (lf 3178801)) (node (lf 1812127763) (lf 11658900734477227950124) (lf 17114603743) (lf 3309935)) (node (lf 990879889287708812) (lf 14295867589) (lf 13503584176538450182190) (lf 117659824472116)) (node (lf 26940786663433) (lf 16040845519) (lf 69827176546366) (lf 1925222))) (node (node (lf 13355901063) (lf 12550824083) (lf 9224371956933029675162) (lf 3178821)) (node (lf 46732801122309) (lf 16980091061) (lf 53332622835744) (lf 9664512016)) (node (lf 1318945) (lf 1712327) (lf 811059) (lf 15772155968)) (node (lf 1532077) (lf 15101206733) (lf 17249050817) (lf 1532077))) (node (node (lf 13758505101) (lf 4228177943) (lf 14832853205) (lf 3178833)) (node (lf 5838659591) (lf 17114325179) (lf 59380406698020) (lf 14362001443)) (node (lf 303139) (lf 1695949) (lf 16443416757) (lf 1925315)) (node (lf 11611185293) (lf 14698586323) (lf 3178765) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 52232641372183) (lf 3260709)) (node (lf 114910844559501) (lf 16845889723) (lf 12913153249393756520526) (lf 3309923)) (node (lf 14698373275) (lf 565315) (lf 1941613) (lf 14362001448)) (node (lf 98967120789636) (lf 6376005711) (lf 68726725247036) (lf 15033204832))) (node (node (lf 4764803079) (lf 106114751766673) (lf 1794139) (lf 3309873)) (node (lf 10134659219) (lf 139101174472891) (lf 140202699579599) (lf 3219847)) (node (lf 10805764239) (lf 954875284410613892) (lf 17114718383) (lf 12080472116)) (node (lf 26391030841352) (lf 53331750412305) (lf 9445881521099734106302) (lf 16913358972))) (node (node (lf 2751537159) (lf 32988906012708) (lf 68725718605909) (lf 3293509)) (node (lf 117110136283283) (lf 69823350956091) (lf 8302034753247350751392) (lf 139647641436176)) (node (lf 53330676293649) (lf 1777873) (lf 2056437) (lf 14228676692)) (node (lf 1417261) (lf 15101206673) (lf 3162371) (lf 1417261))) (node (node (lf 1215997189231337478) (lf 4161060886) (lf 15101305045) (lf 3293521)) (node (lf 2214780949) (lf 35738356260913) (lf 61029808365639) (lf 819235)) (node (lf 1351843) (lf 1794243) (lf 8389615707) (lf 17047249022)) (node (lf 1433647) (lf 14698569875) (lf 3326221) (lf 1433647)))) (node (node (node (lf 4630618117) (lf 35737416622121) (lf 51682885550102) (lf 3309863)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 123710025195735) (lf 3244397)) (node (lf 12684845197) (lf 1614019) (lf 13429788191944845393964) (lf 876584)) (node (lf 2751782919) (lf 7449862223) (lf 9445872513899808129212) (lf 138553498501216))) (node (node (lf 4764917767) (lf 1466419) (lf 6241869851) (lf 3244349)) (node (lf 7748434236364146507923) (lf 106115557138605) (lf 9371954918371161194702) (lf 98965710602256)) (node (lf 14966513807) (lf 56630687883271) (lf 17248936113) (lf 12885450816)) (node (lf 876589) (lf 1712335) (lf 9408965512754617893054) (lf 876589))) (node (node (lf 9740061023700435124228) (lf 6936804533563976614036) (lf 68725718556749) (lf 3227975)) (node (lf 117110136283269) (lf 8523341883) (lf 9445746396616225063072) (lf 12080930868)) (node (lf 12953329809) (lf 745549) (lf 2023635) (lf 15033983072)) (node (lf 4094009381) (lf 5839167571) (lf 3252619) (lf 4094009381))) (node (node (lf 11745239183) (lf 4228358203) (lf 139103053717709) (lf 3342675)) (node (lf 2147663892) (lf 35738289045536) (lf 60480052543526) (lf 1925155)) (node (lf 29140078370853) (lf 6241787981) (lf 17114833147) (lf 14227914836)) (node (lf 7449485359) (lf 51132995510293) (lf 3326223) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fa3dfc4830b41 0x156c13447c1819a 0x15d42d8425f84be 0x1f0e1ef841a84d3) (w 0x1f162c885490801 0xb9e17382eb03a9 0xeca175c5490b61 0x84c256814d009e)) (q (w 0x15bc19b47c7841e 0x168c2ab859e8f93 0x168e06682588b3f 0x12dc21147cb8482) (w 0x153c13a47cd8ae2 0x66c13847cf8a06 0x189c0c681c905c2 0x17742ec85df0c26))) (q (q (w 0x2220c6c0050bae 0x3ac07f40898432 0x157c2b185b48433 0x1f4e2a582728fa3) (w 0x102a3eac5510835 0x1032205c4130ab2 0x90413944138ac6 0x15ac2bf85988faf)) (q (w 0x1f6e1ef84028fb3 0x4b23eec571084d 0x10aa3efc10f01a6 0x103a212c4250abe) (w 0x37e06f842b8666 0x1d4230ec6ad0c39 0x7523f0c79f02c6 0x13f23f1c2e505d2)))) (q (q (q (w 0x17142ce47e589c2 0x1adc33247e78afe 0x1a0c35686a08fd3 0x1fae1ea84d48d43) (w 0x1fb6161856d0fcd 0x16b23f7c34900a1 0xcbc20447f18a92 0x1fd62bf859a8fe7)) (q (w 0x16c23fbc3490849 0x1adc30447f985b6 0x81c10182708c13 0x81e197840a8407) (w 0x19aa3fdc24104b5 0x7241b6862b0d26 0x1ffe1a480128ffb 0x18b60e485e70c59))) (q (q (w 0x532400c3ed0819 0x153c278480385da 0xb3c2b6859c900b 0x20262c181d4900f) (w 0x202e24285210b3d 0x102a406c3490851 0x203e197848101aa 0x120c408c57f100d)) (q (w 0x1ffe19087fe9027 0x16c240ac5170b3d 0x160422748178af6 0x206e23c84d49033) (w 0x72240ec5510809 0x12bc26e462b8c56 0xfdc08a844e903f 0x58c2578802822b))))) (q (q (q (q (w 0x208612082589007 0x1652411c481040d 0x121c3fc48258aea 0x20a616d82fe904f) (w 0x12fa415c2db04e1 0x5340a283ad089a 0x12fe2a58594889b 0x1062416c2d304e1)) (q (w 0x1fa4354482f891e 0x20ce298883186da 0x16d241ac54b0ff1 0x1acc2ee48378afe) (w 0x20ee00286271073 0xaee15d82cd03a9 0xdb400288390ccd 0x20f612082569073))) (q (q (w 0x13ba41fc6b30ccd 0x11c422748418a8e 0x90413848438226 0xaf416881d4908b) (w 0xb460c284f0857b 0x5340a3829505e5 0x17962f385e4852b 0x13b22f3c5170b21)) (q (w 0x422423c4010a9a 0x42620180a98152 0x9c2424c5810ad1 0xa942ca484b8a96) (w 0x213e0aa84cc909b 0xc022c3c58703a9 0x3ac20f4851854a 0x1f8a42ac48f10a7)))) (q (q (q (w 0x56c1898311058a 0x21662ba859090af 0x1242dc2a50f95 0x100a2eec5df0bba) (w 0xc3a2efc25b0aa2 0x41242ec215041a 0x4440a4485f82aa 0x218e02e810290c3)) (q (w 0x1ac2432c0e104ed 0xe142c848678c5a 0x21ae066840690d3 0x722436c0cd0ff5) (w 0x152c12c483b9076 0x213642682a5019a 0x9c2313c6270391 0x15242c8486f8a9e))) (q (q (w 0x152c2c848718806 0x21d62a384ec90e7 0x752333c66706d9 0xae40ea42b38566) (w 0x15242ca48778596 0x44c22748798802 0x21f62c284b510f7 0x96a0f6c1ed04c5)) (q (w 0x8fc133487f819a 0x220e2a585b09103 0x12442c4531071 0x10722ebc5d90bae) (w 0x14542c345d981d6 0x5bc0b9887e8b0f 0x222602e86c8910f 0x3fa445c0e70205)))))) (q (q (q (q (q (w 0xb5c433488d8182 0x16b42d882090a62 0x223e120827490cf 0x224620e855104e9) (w 0x4c2449c0c90209 0x1b404f4895821e 0x226625f8258912f 0x1c9244dc0eb1121)) (q (w 0x99244ec717091e 0x44c098489f847e 0x228e05c81469143 0xc02452c45b0b29) (w 0x1fa434548a78456 0x22a624e87e986da 0x972159c2bf0565 0x22ae1528185019a))) (q (q (w 0x102a456c4a909ad 0x153c27748af864a 0x13f2459c25b1163 0x52a45ac41d0a9a) (w 0x1fc05048b7810e 0x10cc1ea83589173 0xad416281d49177 0x22fe25785b8917b)) (q (w 0x19c4328c6b70ca1 0x92c0ca82609183 0x5f412f41cf839e 0x14ac29687fc9187) (w 0x231e2a68502918b 0x1f8a464c3c909bd 0xc4e18683130472 0x137a465c4a909b9)))) (q (q (q (w 0x231c20e48cd88f6 0x233e0888298918f 0x230a468c32509e1 0x44409848c38182) (w 0x17962f2800491a7 0x28246ac4a70849 0x138427f48d780f6 0x7b60f6826491b3)) (q (w 0x1d423eec4a70fb9 0x14a42df48db8b9a 0x138428148dd85a6 0x238604083b291bf) (w 0x11602280490131 0x752024c4750819 0x16ba15bc2c7056e 0x14dc2c348e38aea))) (q (q (w 0x194a472c5bd0b72 0x20fe196836d107e 0x161c0ea82ef0b71 0x16ec2ae85bc91cf) (w 0xac0f781948b77 0x2261d880888057 0xcda015c1770055 0xc7c3e441ef863e)) (q (w 0xec62888526866f 0x65a0cac1770329 0x5dc0c9419782ee 0x147e284851e8327) (w 0x6a228ec5090a39 0xc6c1f541a982e2 0xcb618b832c87d7 0xd121a0c3190681))))) (q (q (q (q (w 0xc641a143458632 0x149e28585328687 0x14ba195c3170655 0x142c298452f8a16) (w 0x138e28684e28a63 0x73a0c7c16f031d 0x142c46241cf83a6 0x84610887c683a7)) (q (w 0x120c6c16f0319 0x176c00245338bc6 0x162f080048b7b 0x7222edc6230391) (w 0x18a40e445e18c4a 0x178e331836c8393 0xdb2311c66506d9 0x19ac1b646258cd2))) (q (q (w 0xdb6336836c8c53 0xfaa331c67d07d5 0x19ec1f546658cfe 0x19a634c84e287d7) (w 0x17e2271c69709c5 0x1ad432d45f98d6a 0x19ae35a86888cb7 0x176a336c6b50d4d)) (q (w 0x1ad42f145db8d6a 0xfae35a83ea8bc7 0x180a2f8c6b70be1 0x1adc31e46038d6e) (w 0x19ee35b869c8c7b 0x17822dec6b70b79 0x1adc31145e18d6e 0x17a635985e88c47)))) (q (q (q (w 0x1852302c6b30c09 0x1acc32946158d66 0x197e359865e8ca7 0x195230bc6ad0c2d) (w 0x1ab42fa46558d5a 0x18d635686348beb 0x1233ac6ad0ce9 0x1ab40e440058d5a)) (q (w 0x189635686248393 0x183a2f5c6930bd5 0x1a4c32b460f8d26 0x19de34986768caf) (w 0x1a4233ec6930d09 0x1a4c299467f8d26 0x18a634986288a67 0x18622ffc64d0bfd))) (q (q (w 0x193430846198c9a 0x188632686208c23 0x19122f6c64d0bd9 0x19342fb46458c9a) (w 0x18e632686388bef 0x4a326c76f0025 0xc8c009437586ea 0xc7e18f80128647)) (q (w 0x4a342c76d0025 0xc840094315862a 0xdc61b880128643 0x4a1bbc3770025) (w 0x1d8c00946898e26 0x1a4e3ab80128d23 0x4a34bc7410025 0x1ddc00946998ee6))))))) (q (q (q (q (q (q (w 0x1a9e3ad80128d3b 0x4a356c7670025 0x1cac00946b38ebe 0x4e36280128d6b) (w 0xde2008c01106f1 0x241bc46b78dd2 0x3600683788013 0x19321bcc7030d6d)) (q (w 0x1c04342464d8e06 0xc5637383148d0b 0x138a334c1750cd1 0x1b6c34444e382ea) (w 0x1a4637c86908d13 0x1a5a349c6ed0d25 0x1c1c34c46978dc6 0x1a76385869c8d33))) (q (q (w 0x1ab2353c6f10d4d 0x1bd435946ad8dfa 0x1ad636f86b48d67 0x22ca009c6bb0025) (w 0x61427a46b7830a 0x61440282568d8b 0x914121883a8dd3 0x97412c81830e07)) (q (w 0x7741c287fc8e27 0x1cae27784f10a12 0x12ac3a0c3c309a9 0x1d6e19284108eaf) (w 0x9ca3afc5290b5d 0xb41304763847e 0x73e0e7824b0ecf 0x16423b6c02b0269)))) (q (q (q (w 0x20e23b7c4ef0a8e 0x9ca3b9c3e307c2 0x7ac40447779162 0x20ea0f5c59f0b3a) (w 0x16e23e3c19d0346 0x73c13147c98afe 0x8c40ea41cf8496 0x14c0514805846e)) (q (w 0x20260be802b0372 0x4ca459c0e30bb9 0x68427f48c5890a 0x6cc0c0862a91d3) (w 0x23ae170826f05be 0x40240bc48b102d 0x42a476c1b704de 0x6bc13b40af815e))) (q (q (w 0x68446c48ef8202 0x23ce12588ce91e3 0xc3c40288f58b06 0x40c13781b691ef) (w 0x23ee071883891f3 0x6ca47ec2471075 0x20ea47fc17102de 0x6040c3819f018a)) (q (w 0x23b60dc81b711da 0x160425983f31085 0xfd407880be9087 0x34c087824d07eb) (w 0x240e03586911203 0x23aa482c15f0d99 0x16c02b80e30a66 0x9ca475c8f901fe))))) (q (q (q (q (w 0x2426201890781ee 0x131c2d882eb0a96 0x1d8c133490b8992 0x101a3b1c0c101ee) (w 0xf84201490d870a 0x15f4145810b08a6 0x190c315860d0562 0x38c1368533000a)) (q (w 0x67c0cd87630202 0x6dc0be8181030e 0x15b42c582510372 0x31407385e48ec7) (w 0x243e08281030196 0x244607180c501fd 0x244e02d80570bc9 0x9ca487c911121e))) (q (q (w 0x18b42f2824701c6 0x61c0c0819f0336 0x9ca48ac1b9036e 0x246607189178492) (w 0x244e48c89131229 0x2456229848b0999 0x15c448dc4bb0f91 0x247e2b887c8923b)) (q (w 0x1dd427685170fe9 0x248618b831d0ec2 0x13c2491c55104e5 0xc743b084051186) (w 0x1902461c31b062e 0x247a492c2af0392 0x171425d892785da 0x109c079831e9253)))) (q (q (q (w 0x652495c561049a 0x24ac133880903ce 0x114419984cd090e 0x10c41f6840d081e) (w 0x13bc0c3832a9257 0x564360492d89da 0x24c6218840c925f 0x15b4241893381ba)) (q (w 0x794492493587da 0x24e60d08502926f 0x1f3249dc0dd0819 0x11fc3f9493d868e) (w 0x3400886968fe7 0x3ec0da493f8012 0x5cc0b782751283 0x67c13a494382e2))) (q (q (w 0x32c0cf88fc928b 0x2464477827704e6 0x24006869c91df 0x18c05149478f76) (w 0x18446b494980d6 0x253622884029297 0x253e030807b0fdd 0x17144a8c2ed061d)) (q (w 0x25563a687b912a7 0x9a4abc3c10145 0x61c02d80cb0652 0x5d427786f692b3) (w 0x39c459495b82de 0x4024aec2751167 0x2574135824901a2 0x9ae30281b5030e)))))) (q (q (q (q (q (w 0x1342302c0f30fed 0x164c3da47f788b6 0xaaa4aec5090a1e 0x25862ed895f8c76) (w 0x3142ee49638506 0x100c313819f0196 0x152c2a4857904ea 0x165413f896092cb)) (q (w 0x7d24b2c8ef12ca 0x36409a8191071e 0x1a4448181d50012 0x20403f81130222) (w 0x1be40a6814900f6 0x1a62481c9010f4e 0x9ac138496780f6 0x13bc0d881ab0c4e))) (q (q (w 0x25a62a585470af2 0x9fc17181c90c95 0x1644287896292d7 0x143c2c849638b2e) (w 0xfb42b7893292db 0x16542bb88a892df 0x9fc2d74971904a 0x25ce31488a90c56)) (q (w 0xcaa406c0f31019 0x25d60dc84f500b6 0x10924bbc2470aa5 0x3cc1a4800d0972) (w 0x1204199869112f3 0x10c4206840f08de 0x16524bdc7a707da 0x15c42df497d8af2)))) (q (q (q (w 0x37e2b780de92ff 0x23bc31882df0bc1 0x23be0ee8509045e 0x26060fd81ff0b5d) (w 0xc9c20380f711dd 0x260411786310c46 0x54c0aa81dd0a12 0x15cc2e7859a9307)) (q (w 0x10024c2c2cf0ada 0x260a4c3c31b062e 0x132c4c284910916 0x260e4a18517130e) (w 0x26160fd81ff0b65 0x147c3528639045e 0x7744c18381098e 0x112263c15302aa))) (q (q (w 0x1ec07987ef00da 0x23dc34e87e300c2 0x1b5c2e783d91292 0x2404167870b0f76) (w 0x260e2e287f4808b 0x145c10e84c7008a 0xb3c0a9814f0ada 0x24044a58696898f)) (q (w 0x262636083d91292 0x5540a7821d098e 0x15cc3af44c782a6 0x5c401e85d68ebf) (w 0x3142758103036a 0x100c200805d0196 0x178c33b83e10776 0xe5c28f869b0d46))))) (q (q (q (q (w 0x261c26884cd0702 0x252c34c498b8a12 0x1b5448083d91292 0x53c0a984c7131b) (w 0x131e10e81dd1316 0x1f8c1bc834711c1 0x151428885210a46 0x24224c5c3d90b9e)) (q (w 0x108a484c54b0a92 0x15742b1834f06ae 0x1f8c291859b0a8a 0x14a44c586d30d76) (w 0xc3c16989090b5e 0x53c2b688430b9e 0x173c187498f859e 0x121c265890b05a6))) (q (q (w 0xb3c0a9814f131e 0xb3c4a980449217 0x54c0a7890b008b 0x54c0aa814f1312) (w 0x254e29485449217 0x71411749898b5e 0x243c33c498f837e 0xdb24c9c3bb1323)) (q (w 0x142c2d74995921e 0x243c1b6850f132f 0x56c2e7830f05a6 0x6d24ccc915059e) (w 0xa2c2a9826f09d2 0x190431582b1048e 0x1429984450886 0x56c4aa80e71152)))) (q (q (q (w 0x13a617a82cf04a2 0x260c29182e7123d 0xff44cc84e892ab 0x8840828103018a) (w 0x8744c9805d044e 0xff61cb8329064e 0xeec115874d1329 0x9ec12f44e99322)) (q (w 0x40c01e81b49323 0x9bc145499980ae 0x40c0da82b10c56 0x17411582270442) (w 0x14cc32086790776 0x153c4cc80050bca 0x3144c8817d09de 0x111422184030182))) (q (q (w 0xff4274836b07c2 0x256c4c38251059e 0x131c4238329064e 0x242c26884cd072e) (w 0x54c4c643fd843a 0x24544ca4445829e 0x56c4a844e98f6a 0x13a43de898d8b92)) (q (w 0x264a274c3970582 0xe5c27487510456 0xff422284d1099a 0x131c4ad8847064e) (w 0x18c21fec987043a 0x131e117851f0cf6 0x101a274c1dd0702 0x1a6c28f499b81ee)))))))) (q (q (q (q (q (q (q (w 0x7741c0899d8bc6 0x16c0da499f8a12 0x8bc19581f91343 0x1a9435186390cae) (w 0x77427583850a3e 0x2676284899c9347 0x1b1c169875f1315 0x173c49a830f0b36)) (q (w 0x114161856d1086 0x1f8a3afc153029e 0x148c49a830f0dda 0x262e28882c30b9e) (w 0x1d7a4d2c7e3061d 0x1d0a3afc14f1316 0x225a4d3c155126a 0x1bb43c187e30286))) (q (q (w 0x173c49a830f0d8e 0x121c26583b50586 0x54c0a789a70ebe 0x26724d3c4450ebf) (w 0x212c4c049a983ba 0x2542425c1fb03f2 0x14c42d649518b92 0x26b62a384e11357)) (q (w 0x26be11785db0c5d 0x269a4d8c02309e9 0x19ba4d3c3fd043a 0x9c24d9c3bb0bc6) (w 0xc7449649b585be 0xeec33886510c46 0x153c0d58270936f 0x263a4dcc4ed09ea)))) (q (q (q (w 0xeec4db86790c72 0xc3c16989b906fa 0x87442584e90b9e 0xb7c4d7498f85ea) (w 0x13d44dc81d91377 0x13a44dec9b706fa 0x57c42586b90da2 0x122c16182f5131e)) (q (w 0x77428f46b9872e 0x13844a887b2931f 0x194433d898f125a 0x87416183bb0ce2) (w 0x7ec31a822e937f 0x13d44dc868f03b2 0xd7c1be8381093a 0x1a3e17a8397137e))) (q (q (w 0x57c36b85cf124d 0x1a3e35c84870d1e 0x176c0d582471369 0xc5c18e869b09e2) (w 0x14244ce851f0dca 0xcac2f286588d73 0x26fe18b8023136b 0x143418e81871071)) (q (w 0x256c4df84ed09ea 0x122c05380e70d72 0x260c49a87869073 0x2706161856d0a2e) (w 0x270e2eb860101a1 0x13b427a831d030e 0x20e44e0895b137e 0x41408180a701ce))))) (q (q (q (q (w 0x17411382210772 0x13341cb82510d1e 0x1434496468f89a2 0x194433d898f136e) (w 0x109a4dbc3bb0ce2 0x26e24e0c3ed0862 0x6ac4c0882b1376 0x256c2a7854703b2)) (q (w 0xdf41c084ed09ea 0x40a4ddc9b706c2 0x20e61dc81051072 0x26ec02e82270442) (w 0x20da4ddc3970916 0x6bc13a49c58b82 0x8c08249c78206 0x61c02d84f51393))) (q (q (w 0x271c07180e70b7a 0x263c4ad892d0a9e 0x19c41b486510cf6 0x12724e5c3bb136e) (w 0x39c345c5bd0d16 0x153c0c389c701c6 0xe0427684f512b6 0x272c1ae835f06fa)) (q (w 0x15c44e049cd872e 0x1d0c3a980e1139f 0x273402e822b0206 0x13441fe868f1376) (w 0x1a3e4d384cd090e 0x13ba440c17d1101 0x170448f49bb8a1a 0x14a4478874a939b)))) (q (q (q (w 0x1d4c2e08571106e 0x174113883893a3 0x212c2458397137a 0x1c143da82f5044f) (w 0x1dc41cb848b133e 0x26f629885ae9073 0xb6c4dc837d1395 0x267c41c87510456)) (q (w 0x20e63b883970916 0x6bc4e9c54f0a05 0xce408189c70f62 0x10c44e0842301c2) (w 0x20e43de857107da 0x1334243868f0f0a 0xff61fe89a709a2 0x1464117863906d9))) (q (q (w 0x16444c081db0a12 0x15d4412848b0922 0x7ec0fc82768d1f 0x8ba4b2c9651073) (w 0x16f40da863103f2 0x39c203832909d6 0x259407d80f701c6 0x258a4d3c98703ba)) (q (w 0x16440ed890903f6 0x14244d349098b2e 0x55412889431212 0xa042a949a782a6) (w 0x1b943b4831d135e 0x1a3c4c081db0636 0x1772372c575104a 0x3ec07b80e7004e)))))) (q (q (q (q (q (w 0x9cc03384e509ce 0x18cc14085f10aa6 0x8bc4d789190c62 0x6d2013c1dd12d6) (w 0x3ec0738005030e 0xaac48c82770c82 0x9c0e181fb03f2 0x22a44b885770882)) (q (w 0x19e4a181dd0a32 0x6ac2f8c1fb04e1 0x1dbc0ed854b12d2 0xfaa3b4c5970b22) (w 0x1654013896b1232 0x8bc4d7862f0af2 0x18fa013c51903ba 0x16540c382ab0bba))) (q (q (w 0x3ec073854b036a 0x24644b4c27704e2 0x9c0e181fb03f2 0x1da40ee806706ca) (w 0x14244b640679286 0x1dd416089508ed3 0x269c37280670e7e 0x9440a7815502a6)) (q (w 0x1b92033c769043a 0x5bc41581b500ba 0xdb4487817102e6 0x13441cb8769130e) (w 0x15d42c885190916 0xbdc2ea898892db 0x16942c5821d05ea 0x13842a949898aea)))) (q (q (q (w 0x1ff44b982470a62 0x6d2357c6290d5e 0x1aba4b9c17102de 0x2202357c6250cc6) (w 0x1d5427885530ade 0x26fc357831b063a 0x30405380e712e6 0x1b9402e81050206)) (q (w 0x145c28c896d1312 0x16444c0829b03b6 0x13042ba88250916 0x13441cb83b50ed2) (w 0x164428c83ba8d5f 0x26bc31b85790cee 0xe5c372c769045e 0x25b60ed85969103))) (q (q (w 0x19d41dd49898a36 0x27564b882ab0c82 0x261c26883970ed2 0x1464193884693af) (w 0x22040e189d693b3 0x22064ec84d11312 0x18dc4ebc6770775 0x262444081c1045e)) (q (w 0x22064ec84d1072e 0xa7c4ebc9d70c55 0x261c1cb876912e2 0x25f614f897c93b7) (w 0x1bea4edc9db09a1 0x19b41a085270a02 0x5d41dd866f0cb6 0x87c4ed81710006))))) (q (q (q (q (w 0x13441cb89891102 0x9b42a9488193b2 0x100427584e5036a 0x22a44b1857707c2) (w 0x8ac110810312e6 0x261c4ec888100ba 0x13441cb89890ed2 0xe5c4c486e49103)) (q (w 0x18f415546e589a2 0x1da412889d493b7 0x57c4a849d5872e 0x1cfc36187750566) (w 0x1b0e4ea86e70ed6 0xc6418e85010ec9 0x1b0e36184d08a03 0x14641be88750b21))) (q (q (w 0x7dc0e186c293ab 0x27544c4821d0dca 0x18da361c06709a2 0x13c4117832b0cae) (w 0x40b781750382 0x13444ea89890d86 0x1da44eb46c380ce 0x25f426889d5072e)) (q (w 0x230646083ba8dcb 0x5bc0ba84f10656 0x1b0c10f86e50002 0x13444ea83971312) (w 0x139c2a946c380ce 0x275e4c687868dcb 0x1d4a4eec98d0f65 0x273e1158743139e)))) (q (q (q (w 0x154c18d84411151 0xa6c14089dd09c2 0x277e3b485790b2a 0x12741b482ab12e1) (w 0x18ac2ed867f0c76 0x273c3b4825113be 0x884081897301c2 0x2754361805d0456)) (q (w 0x13441cb86af1102 0x874128848700ce 0x26ba033c3fd1312 0x9a44c2827f1286) (w 0x12ec3a946c3904a 0x273e0be89909103 0xeec1b18365004d 0x8bc4b186370cee))) (q (q (w 0x25a2013c9890ed2 0x7fc0fc89190a02 0x9c4c481c303f6 0x250c4ea815302aa) (w 0x5540a986c3134e 0x262403384cd0996 0x9e12883fd0ed2 0x2362033c03f0a05)) (q (w 0x271a1fec1ff03f2 0x18c412385bd01ce 0x112280c22f135e 0x1163de86d702be) (w 0x4124b4c9d10ea1 0x13ba4c4c05b0196 0xc9c3b949a789c2 0x27464c38403080e))))))) (q (q (q (q (q (q (w 0x25562b682c312a9 0x1bfc38287090dc2 0xe7c27e416d82da 0x263c4dc46ff8736) (w 0x1a944c7892c93bf 0x27860c385e50cb2 0x278427789a309e1 0x9dc13880e70a9e)) (q (w 0x268e0fd81f91232 0x17944df86a513bd 0x24640d88187020a 0x272602d89c893bf) (w 0x41408180a70bc9 0x19a4f0c1b1030e 0x8c2784067807a 0x24d43de49e3830e))) (q (q (w 0xb0418789d705da 0x764171877693af 0x18cc11781bd03ba 0x1d0a3bbc8390c92) (w 0x275c3a887531026 0x13a42774813829e 0x271c41c81b10a9e 0x263c27749d78206)) (q (w 0x279e1be832a93cb 0x1ef24f4c381131d 0x13a44ad49eb8976 0x138427641c18382) (w 0x26c60c389b093db 0x1a942eb89e11341 0xb0c49049a18d36 0x24863b8873f0ada)))) (q (q (q (w 0x27be1b2835f0775 0x13bc0de83871339 0xe1c27a472b8e56 0x314232499d8706) (w 0x18942ee868313e3 0x173c39f49f38cce 0x2b41f549f58ee2 0x131a4fbc3fb0876)) (q (w 0xfb449844c783ba 0x27ee167899093f3 0x39c4fec0e30b79 0x8bc081863113ff) (w 0x5bc0ec81b1030e 0x272447d89c69403 0x13bc27a854f0a1a 0x26644ce89a912b6))) (q (q (w 0x23c1c4806891f7 0x175c2fd85ef00f2 0x40c07380e30b7a 0x7640d881871402) (w 0x10e424888fb02de 0x13b2501c4c50986 0x9ac2a783ff11de 0x6c4080827704ea)) (q (w 0x76411786330356 0x61c117863113fe 0x194419548ef83b2 0xcaa502c5310d52) (w 0x281e23286830caa 0x26c41ff8a0506ca 0x281613a81af0202 0x281407d826f0369))))) (q (q (q (q (w 0x153c2a385b10b5a 0x131c4d384ef09ea 0x54c4a188ef133a 0xe6429848ef9096) (w 0x27242ee85ad0d56 0x13d44cc80e30a8e 0x28044eb89a709de 0x70642584e90382)) (q (w 0x13a649683ff09d9 0x196435889e9135a 0xdfc0d589e11342 0x23ec1378816925b) (w 0x39c071892d036a 0xedc081810512e6 0x70626781c100ba 0x27d44258a0311de))) (q (q (w 0x23ba496c02704a2 0x23be01384c504a2 0xc741ae84c709d9 0x13144c288ef062e) (w 0x1f8a477c02702a6 0x212c50149738a46 0x99c2b2859c93af 0x27a62b682c313c3)) (q (w 0x9c4eb89850381 0xb0c40a41c191de 0x1dc439f88ef89da 0x24b40e08317063a) (w 0x26a20e0c02708a2 0x1aa44de492d870e 0x14343fe862305ae 0x267427789a70a8e)))) (q (q (q (w 0x30413d889e930b 0x6c40d581051056 0x24b44ad898502fa 0xbd401384390922) (w 0x704112821f02aa 0x18b4352489f8ada 0x16b24ebc509131e 0x342500c50f0a16)) (q (w 0x151c2d64a0388a6 0x280c3fe839909d2 0x72431686070cb2 0xa6c17e82d713ae) (w 0x41406080a71322 0x5bc0d881870206 0x87c17a825102fa 0x554267837f044a))) (q (q (w 0xb5c40b4a059402 0x219a504c9d7125a 0x282427789a70a8e 0x275c2774a099402) (w 0x16cc2d682d70a8e 0x28261bf8a090732 0x282e0b881731055 0x227c2678a051412)) (q (w 0x89410f8155004e 0x1384274489f8382 0xb5c2be85af0a62 0x199c3fe86a90ca6) (w 0x15bc4fc4a0d8c46 0x30450684590f0a 0x24b44c281b1020a 0x55422884390922)))))) (q (q (q (q (q (w 0x1c143da8225043e 0xb5c2be85b0941f 0x133c5028a089423 0x227c3828a0f140b) (w 0x89410f8155004e 0x1ae4276489f8382 0xc5c18e835d06d2 0x87c112889f06c6)) (q (w 0x1a404741c18382 0x131c35283a10bee 0x10e41c3898f1352 0x1d343f687b886c7) (w 0x173c3a943698f6a 0x17cc03445f78b82 0x39c28085dd011e 0xda40818105014e))) (q (q (w 0x6c40c381d908a2 0x11441b488a90742 0x1ae626284390986 0x344300866b0939) (w 0x29c21c835b08b2 0x40c08286b9113f 0x9440c384c50362 0xffc2a784ec8d73)) (q (w 0x26844c789df04e2 0x41405381ab01ce 0x1ae40fd81b10206 0x61c0818105113e) (w 0x1ae626282510362 0x23a44fc4391151 0xd8e1b184c7003a 0xd8a454c3ff137d)))) (q (q (q (w 0xe8445484f503ba 0x40c08280a7113e 0x27f43184363933a 0xb8c13843a1845e) (w 0x6f407185dd0c92 0x13bc2a789c70742 0x16c02e81af098e 0x130c228836906c6)) (q (w 0x1ae44ce84c51332 0x153c4d089e486c7 0x7ec0fc82711232 0x1ae44cc899d06c6) (w 0x17dc0b64363898a 0x27d4490416d8e0a 0x5b6243816d06c6 0x10f4123826b0515))) (q (q (w 0x188c1588453087e 0x8bc31886330c7a 0x11441b48251135e 0x6ac0d881d902a6) (w 0x39c44289a284d7 0x9ac0fd88391232 0x61c0a9845106d2 0x18c44ff827484d7)) (q (w 0xd8e4d7822f048e 0x9ac1a2c3450745 0x19841fe81fd03fe 0x39c0fd89190bca) (w 0x7640d583631072 0x1324228836902a6 0xe1c4dc426b830e 0xd8c0fd826b0706))))) (q (q (q (q (w 0xda40ec81ab030e 0xcaa135c15308a2 0x194c08089b107fe 0xe8613a8777035e) (w 0x199c32c84530655 0x11121d1c5dd0bca 0x25643d988130b82 0x38c07383a3003e)) (q (w 0x11441b4821d0742 0x153c27a899d02a6 0x17243de401f89de 0x7a1d0c5f70ea2) (w 0x204c229892d134e 0x40200fc21d0742 0xd121d1c275035e 0x198403bc0770a5e))) (q (q (w 0x17742f285fd0d56 0x153c1d180e301ce 0x13bc4d3832907fe 0xe8e4ce84c709ea) (w 0xe8c0fc89411071 0x13241358813003e 0x9c0b6821d02a6 0x1d0a00fc1c10742)) (q (w 0xe1c276416d92de 0xdb422c89c284d7 0x179400286071406 0x40c08280e301ce) (w 0x131e2b689e08747 0x23c2297c88112d1 0x1ec42dd85f78a52 0x27a43de89eb05da)))) (q (q (q (w 0x6c408280c10a5e 0x18ce1d0845102fa 0x281a324c56f0f09 0x22a427846b987fe) (w 0x271c07f854f0492 0xac2409c99d1332 0x275c352828b0c8a 0x10fc21e81dd131e)) (q (w 0x26741d188fb1362 0x9b413781f9020a 0x26d221ec813036a 0x1a7c4c784f507fe) (w 0x38c4ce89990bba 0x119221fc1051026 0x26244d8898f0d42 0x41421e8365087e))) (q (q (w 0x2674228836904a2 0xb8c0de8500887b 0x13bc2a7827103f6 0x144d0864b131e) (w 0x10f402d805d035e 0x26644ce881301c6 0x11441b4801f0c66 0x1b8200fc0270382)) (q (w 0x10f638287090fda 0x1dc439f87ed0ee9 0x9c228843d003e 0xb3c133401f8382) (w 0x10fe2708066887b 0x263c311850d09d1 0x180c328867b1406 0x1caa301c3bb0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x267421c889f0a1a 0xcac4c784f48c67 0x31433886510cf6 0x18cc26786030776) (w 0x40c02d80ff133a 0x268433e89f08c07 0x1ae427a898f0d46 0x16c0d7860306ca)) (q (w 0x26744cc810301fe 0x18ce14d82fc8c07 0x1a862b885c11235 0xb5431387b50f72) (w 0x97c14d82fd05a6 0x38c07380c10bba 0x6c40c38103020a 0x97e112821f02fa))) (q (q (w 0x6bc4da83ff0209 0x143431582d504e2 0x263c27a84ef0a9e 0x87c2f285330d4a) (w 0x133a395c99d044a 0x11941b284391396 0x13d44c786a30cfa 0x38c39589891392)) (q (w 0x97c4cc899d0c06 0x704013825104f6 0x87c115815505ea 0x145c2cc401f803e) (w 0x97e2b685c10afe 0x180e382870912b6 0x1dc43ba825f09d9 0x180c00f8317063a)))) (q (q (q (w 0x7e01384510382 0xfac4fb80b30201 0x9fc2c984e70aa6 0x280431789af050a) (w 0x54c262822f04d2 0x15d44c0845508b6 0xedc4d541c183b2 0x1a4117808f0986)) (q (w 0x181c33685f50c6a 0x34401c843f0c02 0x40c08280a71386 0x7640d881870382) (w 0x15d44c0845d08b6 0xcac28d84f48383 0x97e317864f045e 0x124426783990b59))) (q (q (w 0x180e28489ba8beb 0x18d628d81db0b25 0x13144d782df04d1 0x1cae2ba898102a6) (w 0x40c0d0826f1379 0x1aa4117805d036a 0x17d42f186230c5e 0x9440e086030e56)) (q (w 0x18d44c0845508ba 0x39c4e1472b8aea 0x22160818105014e 0xbf244fc1b1030e) (w 0x1ff42c788a985ae 0x17d444f8603130a 0x116c128872b02aa 0x18d44c0845508ba))))) (q (q (q (q (w 0xfb4499472b8aea 0x23ee4b78754913f 0x15bc1f680dd0eb5 0x5bc0ba86eb09e2) (w 0x71c4ed895c9237 0xd8e11783630c62 0x1794330834506d9 0x20e41fe891901ce)) (q (w 0x7140fd81ff03fa 0x54c26484c506c6 0x115422e858b04a2 0x114422d88fb1236) (w 0x7f60c381ab03b2 0x164a1a2c58d0dc9 0x7f4442436390ea 0x116c47d891b04a2))) (q (q (w 0x7f60c381b108a2 0x1b9624e83bb099d 0xbf41b182850689 0x1b941b385db053e) (w 0x246c22a845d0656 0x19d4335845108b6 0x180430383eb0caa 0x40c08280a701a2)) (q (w 0x7f40aa822b043e 0x9440ec81b1030e 0x23ec48d872b08aa 0x270a068c45108b6) (w 0xc418f41fd814e 0x153c16a8270850b 0x414278862b035e 0x180c0fe89b50a66)))) (q (q (q (w 0xd160718225043e 0x13d4137858f05f9 0xd1402d89c9036a 0x9440aa89991026) (w 0x116c47d891b08ba 0x9c00f80d108a2 0x153c2f8825e868b 0x175c08284f1035e)) (q (w 0x97e07181fd136a 0xa2c31886090215 0x7742c789af045e 0x7e4136826f0a8e) (w 0x27240da84f109ea 0x38c301825f00b6 0x5b416089dc84bf 0x1741b3c1b50342))) (q (q (w 0x9444cc881304be 0x23ec22a845d043a 0x97e228845b1236 0x180628d88410c69) (w 0xd9e10e80fb06cd 0x19b40cf81a100ed 0x18bc13a86230bf2 0x8bc32f82470c62)) (q (w 0xd9c41c8777135e 0x54c26484c50c02 0x344301834504be 0x115447d891b0e56) (w 0x114400f845b08ba 0x25bc3be401f804e 0x9e228801f08b6 0x10341a480d70d21)))))) (q (q (q (q (q (w 0xfb4218842901be 0x3fc060893080ef 0xfec2a940d187da 0x6bc0d0810509c6) (w 0x91c17e82710506 0x89410f862b05aa 0x97e02b888a835f 0x244412f8533035d)) (q (w 0x15cc2fa41af9312 0x173c3f388070f56 0x243c1b681af0e92 0x1df422c8453059e) (w 0x1d8437b87a5126a 0x6be3d4856d08a2 0x173c2cf897311ed 0x54c3a486cd059e))) (q (q (w 0x1ea40d7814f02aa 0x1e9c37c8451004e 0x27043be4027803e 0xd1601081b4835f) (w 0x16c3d181050342 0x1bdc071853306cf 0x14ca264c25f0ec2 0x271c081824900b6)) (q (w 0x1bdc3d2862b0992 0x1ea2264c25f0ec2 0xb5417e829f126a 0x87c0aa877d0992) (w 0x2cc20144c9844a 0x63c4cc40b3818a 0x18ac31385330c2a 0x16bc1f0849c89c7)))) (q (q (q (w 0x68433485310aa6 0x91c17e82710506 0x138c34a86b105aa 0x13244c48911121e) (w 0x89426684d1072e 0x1e941288155043e 0x1792264c7610dee 0x97c3b086f706ce)) (q (w 0x16ac138436781c6 0xd0428185050a9e 0x15c43d587a30342 0x3841b38661035e) (w 0x6be1cb848704be 0x24008800d0d21 0x374480897a86cf 0x17e600f877d0ade))) (q (q (w 0xee42bc851d0b21 0x25b2271c22f09c6 0x25443d5460783ba 0x88442582b3120a) (w 0x1e9c37c821d03ee 0x88630384e283ef 0x140418781d70fc5 0x24541b683b9120a)) (q (w 0xb0c2e789270f56 0x9440fb82210f52 0x1d243d287a70df2 0x1a942688397090e) (w 0x24442de8631121e 0x133412f86f70ec2 0xdb2110c989043a 0x122c31c80f7121a))))) (q (q (q (q (w 0x1b0c11789650922 0x54c12886071212 0x8bc48587a8845f 0xb044a887ab03ee) (w 0x1d242fc8221029e 0x1bdc3b080270992 0x7e10e801f0f4a 0x6e2013c0dd1321)) (q (w 0x133a0fbc18700b6 0x133a110c43913de 0x11941ad837f093a 0x19ac33a867d0442) (w 0xabc31d86410c86 0x38c0d68274845f 0x193c29989750492 0x7dc47f85db0c56))) (q (q (w 0x180c0be802686b7 0xa9c47d835b0f02 0xbd4228845d0b1e 0x88435c40278536) (w 0x9bc32880ff0ce2 0x6cc27a899d12ea 0x8bc0fb818103ca 0xb6416d805d004e)) (q (w 0x9fc128825f11f2 0x1672013c30105fe 0x8862b6857f0b82 0x13d413783ff01fd) (w 0xabc0c081e50366 0x9ec46180050c82 0x9c22d891104be 0x23fc14d827f03ee)))) (q (q (q (w 0x94417a830105fe 0xf40fe4027803e 0x23fc0db8103020a 0x8be2b6864883fb) (w 0x9d40d089f90efd 0x3fc06089c30492 0x32137c25f04a2 0x1bc33386930726)) (q (w 0x1e04363811300d6 0x27e409881350f06 0xd6e480815b0582 0x1a4c1ec823d11ad) (w 0xd6c06e80d90d8e 0x38c2ee815b1202 0x14c47f825f04de 0x23ec0fe816d00ba))) (q (q (w 0x9be228825103ee 0xd6e480807b0d25 0xf6411e80a11292 0x15bc36381650993) (w 0x14c02e816d04de 0x117422a88fb03fa 0x9be0fb845104a2 0x173c11e898b0b3d)) (q (w 0x56c44f86c70f0a 0x1740b682c1045e 0x7dc12888fb03fa 0x1dc44fa88ee89c7) (w 0x138a280c317063a 0x9c228801f04de 0xe84408875284df 0x3044e744e38ea2))))))) (q (q (q (q (q (q (w 0x23aa2fcc1050372 0xe6428b85b309d2 0x15cc2a384cf0b42 0x199c32785f50922) (w 0x17742eb82cf09c6 0x1d4439f874d0ada 0x138e47f825f08a2 0x9340ea807d0d31)) (q (w 0x1f63db87070496 0x1f413380d312cd 0x202405080a300da 0x5941ec823d1292) (w 0x17402982c10daa 0xb4c4cb866680fb 0xb04022830f0bea 0x8cc35d81d489d3))) (q (q (w 0x160c2748609847a 0x201c28885230ae6 0x56c16085cf0b3e 0x177403e87e700ba) (w 0x23fc4c4891104be 0x24044b3407d8582 0xf6411e89490142 0x1f42b686d502ca)) (q (w 0x189a03ec05300ba 0x13b42a3850d0516 0x9b408582b10a3e 0x6dc1ff81810336) (w 0x23e408181050372 0x1834320869f00fa 0x138c28080050bba 0x97c4c4891111fe)))) (q (q (q (w 0x9bc22d845908a6 0x114400f8251004e 0x1f60aa816c804f 0x227c136c4c90d8d) (w 0x9bc2b7826c84df 0x1a4a137c05304db 0x2404363806100c6 0x15bc3bf42b1913e)) (q (w 0x9b613681a10562 0x6da158c0dd0821 0x1f4136c26f04da 0x9c0a9814f08a2) (w 0x1db44c8407d803e 0x8342a181ea8993 0x1841ec87ef0142 0x36434b807b01e6))) (q (q (w 0x24042b682cf0992 0x1b8c3a786c10ea2 0x7ae0a98155029e 0x54c36a823d0889) (w 0xc3c16985b0841b 0x160c30482c1008a 0x201c28885230ae6 0x53c16085cf0b3e)) (q (w 0x54c160820d0fce 0x7ac106856d008b 0x9c262807d08b6 0x227c363402788a2) (w 0xa160bb828480fb 0x7f402e815900f9 0x111612881f711f6 0x3fc070835b0299))))) (q (q (q (q (w 0x1f406080dd01b2 0x111424382d30992 0x133414d81fd00ba 0xc0417f81f711f6) (w 0x9c00f825102da 0x1d540fb81fc80fb 0x138e3a7893e888b 0x82410088d90efd)) (q (w 0xe5c1dd86710bc2 0xbfc26884cd13aa 0xa9c14f844500ba 0x1bac3c087430602) (w 0x94403e856f045e 0x9ba03ec027003e 0x7f402e86c702ca 0x8be3aa825103ee))) (q (q (w 0x9be03e801f113e 0x1f4137856f045d 0x1774339407d803e 0x1744e883bb018a) (w 0x25c2117c98700ae 0x8bc137c5f90536 0x261c4c489d90ed2 0xe044234445872e)) (q (w 0x18f415744e986fa 0x6fc3a686710602 0x17411783bb038e 0xc0416787508a03) (w 0x94428085f90536 0xe5c22284e91312 0x111647f84d1099a 0x100422184eb0b21)))) (q (q (q (w 0xf42ee87730cce 0x40c0dc81b70166 0x261c4c48769045e 0x1744c9422f872e) (w 0x13342748397130e 0x1e4046450189a2 0x19cc0cd80690776 0xf42ee85f30bfa)) (q (w 0x6e40db80b30302 0x14044c389890206 0x134426684e9072e 0x1b4173403d91fe) (w 0x7c01e40b3861e 0x1f603e803d804e 0x5540a9826d02d9 0x5b600f807d029e))) (q (q (w 0x40434b80e1129d 0x9b648080c101b2 0xaac280c27f04e5 0x16542ee81e50c7e) (w 0x15442a483e30b22 0x15c07e80fb0806 0x1b8439f85f384a2 0x13ac2cb45fd83ee)) (q (w 0x9b44c8829b10f2 0x6e40db817d0332 0x55436081eb0bfa 0x12442d841eb82a6) (w 0x7dc0aa85f284db 0x9fc47645f3930e 0x21e42a880f704e6 0x258c2758401080e)))))) (q (q (q (q (q (w 0x6dc3b489870336 0x17cc304c1b90302 0x18360aa82510be7 0x180c3d9849113a1) (w 0x154413a81ad0342 0x15c07e80fb0806 0xb04106856d0fce 0x18e611e86d68c2b)) (q (w 0x1b443b182df11d9 0x6dc0cd8639047a 0x242c3f380450c2a 0x1834160820d0ada) (w 0x55447f81f7130e 0x1f40b681eb02a6 0x1782022c027003e 0xbfc4be82a705b2))) (q (q (w 0x1f63b488ff0602 0x56406e829b1255 0x1b8c360856f12e2 0x7c03e87430e7e) (w 0xeec3388769076a 0x1344266839713aa 0xbfa03ec05d004e 0x1cfc137416d91f2)) (q (w 0x13341cb876902da 0x7c03e84d113aa 0xdf4460407d804e 0x80449b41eb93ce) (w 0x23fc0d9860309ea 0xb74492426f84fe 0x27bc1dd849d06c2 0x18ec320866b0cea)))) (q (q (q (w 0x23fc1378181055e 0x1740f5827f072e 0xc0417f829b0bf2 0x13341cb81f704a2) (w 0x3cc1ba426f89a2 0x37c1a3842501e2 0x11fc236843109c6 0x1d0c371875107da)) (q (w 0x7c266848704de 0x1f603e8027008a 0x20942ca85770939 0x16f413f891886c3) (w 0x13c428d831d0556 0x18f40fb88ff0ede 0x17e64fe8276893b 0x139c2fc831b0aa5))) (q (q (w 0xa042bc827f12c6 0x6040d682ab0386 0x7dc47f8251093a 0xd8431e805705ea) (w 0xeec338866f0cd6 0xe5c0fb805d03d6 0xd8626889d5099a 0x2704160856104cd)) (q (w 0x9440fe87550ade 0x414060810301c2 0xd8424ec1b902fa 0xd86266848703ee) (w 0x13843d9891f0f61 0x2ac139855305a6 0x110422180ff0742 0x16f431189fd0916))))) (q (q (q (q (w 0xe5c1dd8671090e 0x38c475868a8157 0x6b413a827101f2 0xe0427684f50a9e) (w 0x15c47f80ab06be 0x7dc1cb805d03d6 0x142428684ec8157 0x139c17a80aa89cf)) (q (w 0x7dc1cb805d03d6 0x19c433d851e8157 0x13b427883bb0302 0x7ac055831d06ba) (w 0x2ae1cb81f700ba 0x12720f5c57d0b5d 0xd8424380ab03ee 0x7c03e84d1099a))) (q (q (w 0x24f4271407d804e 0xb3429187f48157 0x1a4046435d8ada 0x6dc0c0819b00f2) (w 0x17ec2f7805d0372 0x19e42de85d70776 0x2624487825f1222 0xf601e807c80d3)) (q (w 0x10c423784810155 0x17f4304407d87da 0x14bc03e87430157 0x55437082510ea6) (w 0x79c11a81d480fb 0xa6c0e789911012 0x1d442718825078e 0x120c06e846f0902)))) (q (q (q (w 0xd863a786e30ade 0x2ae37082510155 0x8ec11a81cf03a9 0x1d442b6890b059e) (w 0x9ec1b087430156 0x114013801f00fa 0x1b043a786e3029e 0x1f601e815302aa)) (q (w 0x15840bc880d063d 0x37c207880904ce 0x15bc11e843107b2 0x2ae48080dd07da) (w 0x10c406f89790025 0x120448080ab0da6 0x54c0a783ed08de 0x1a4c03080a08157))) (q (q (w 0x17cc4a4890106b6 0x53c128823d07b2 0x17cc36341cf82aa 0x73c0a9815504a2) (w 0x242c3af41cf9286 0x7543f188f486b7 0x8f411986d30d76 0x73c106835b0472)) (q (w 0x1f416081530156 0x7c0138045007a 0x3440708076804f 0x3cc348403d8ade) (w 0x24044818949008b 0x14fc2df407782b2 0x8ec11a858711ca 0x5b402e86cd00ee)))))))) (q (q (q (q (q (q (q (w 0x134426683b5090e 0xb4c14d86f908b6 0x15c40aa830105fe 0x15c401e877d00ef) (w 0xc0414d82210f52 0x44190407d82aa 0x24f4211800d0157 0x10c4237848101be)) (q (w 0x1be403b877d07da 0x133424385710f4e 0x1de0aa807d08a2 0x121c03b89cd0f51) (w 0xb4c03e8451099a 0x1d2400f815505fe 0xb6c3d54077804e 0x1d240aa82ff00ee))) (q (q (w 0x1f1203bc027003e 0xc3a03ec37d0702 0xbb40ad88e50472 0x121c16080d18b92) (w 0x5b637c845b099a 0x1ea40b6803d0ef9 0x103a01ec5710fda 0x3042188423069a)) (q (w 0x121c26881af01fe 0x1df41f6856f099a 0x1ea20b6c57102da 0x1334243816d12aa) (w 0x1be42e4803d08a2 0x1a8c28e403d8f4e 0x1f40f2816d8c52 0x116c26888250b22)))) (q (q (q (w 0x5b20e7c575122a 0x164424581e50702 0x114426884cd104a 0x17d40e7877d12de) (w 0x1eac3b087a50aea 0x1ac429841cf807a 0xee448289a4841b 0x243c1b6845909a2)) (q (w 0x8cc4b7877d122a 0x15cc2c185f503aa 0x1be42cf859d0a46 0x1d8437b87a50f4e) (w 0xd6e2b682c30b9e 0x17436689051255 0x6bc07f81030182 0x6be1da86f907f2))) (q (q (w 0x1f8c036852303e9 0x241411e830f1012 0x243c1b683b90d9a 0xe5c24581af0efa) (w 0x114426884cd076a 0x15b416185cf06b6 0xf43d581cf0f52 0x1bdc3d287a70df2)) (q (w 0x197c333403d8ec2 0x25244a58690835f 0x1b34480823d07b2 0x1dc01e814f02a6) (w 0x20ea00fc01f004e 0x61c2784027854e 0x87c10482fe807b 0xd0432f86ab0a4e))))) (q (q (q (q (w 0x68447888df073a 0x1d142d2878d04be 0x73e14f88a880ef 0xd6e10f82250c55) (w 0xbfc15382dd0ff9 0x73c1ad830106c3 0x117422a85f50c52 0x87c502449d8aea)) (q (w 0x2834082452f844a 0x87c4d489850362 0x3744fd41b1844a 0x17be4ce817d0a7f) (w 0x14bc21c84910361 0x17bc0d8c829093a 0x1d64377849d0f26 0xbfa24ec7450f1e))) (q (q (w 0x1abc1b0452f85ba 0x1bbc412897d13aa 0x13441cb878f0eb2 0x7c3c584cd0916) (w 0x6ac2a7882a86c3 0x26dc1be84f509da 0xd84137822b133e 0x133426883970916)) (q (w 0xfe403b8795093a 0x7c3c587450eb2 0x1e4c167822084df 0x1dc3c5436188b6) (w 0x11640d84077803e 0x6c63c787590dde 0x13a411583971365 0x6c422284cd09a2)))) (q (q (q (w 0x1de403b8795122a 0x1d143c7875904de 0x1e3203bc01f0f16 0xd720d8c52911e2) (w 0x8744c6426f8b82 0x5940598134888b 0x7f402e86c9047a 0xb0406e844503ee)) (q (w 0x94422883610ef2 0x17243ac86f10f22 0xd86160898c8167 0x8f43644445843a) (w 0x9440fe836100ba 0xd863ac83f903ee 0x11141b0822f0ef1 0x1bbc26684d113aa))) (q (q (w 0x16ea059c78b0166 0x3435341b18362 0x8be3c880110012 0x6c21b0c449097a) (w 0x1bc42e4835d05ce 0x260c1c783610f22 0x1e4c2b682c30fda 0xa2a059c78b0166)) (q (w 0x1ff427a82df0b1e 0x15d442581c10c6a 0x2820d8c45508ba 0x17436481c1847a) (w 0x2140d881f703fa 0xd441aa86a7045e 0x10441928333065e 0x99c11f8567081a)))))) (q (q (q (q (q (w 0xac0838113021e 0x3740ad81350262 0x116c3bc856f0582 0x1d64377825108a2) (w 0x15d42fa82f50f1e 0x21605987950f16 0x190c48982df0555 0x146c083c62906da)) (q (w 0x164424586af13aa 0x21426684d1104a 0x1bbc12885750bea 0x1e5417a878f0eb2) (w 0x7c3c580770166 0x4144d883a2810b 0x20c0b280a08363 0x14c02e86c9077e))) (q (q (w 0x7542fa82330362 0x15cc2c18581045e 0x167428b85210a46 0x1e4412884510b3e) (w 0x1e3c3ac86ef0de2 0x173c161856d0f16 0x89c27489948107 0x1e3c3ac86ef133e)) (q (w 0x122c268839705ea 0x1e2c3c98083099a 0x1e320d8c0b30f2a 0xecc0cc833911be) (w 0x1f8c29c80870436 0x160c2c0822f03aa 0x167c2ce85210a46 0x120c2e786f10f22)))) (q (q (q (w 0x133424382c30ada 0x7f2113c4d1076a 0x89c11e86c900ba 0x7dc3ac825107f2) (w 0x1de4274806883fb 0x13441cb81b103fa 0x2143c98083099a 0x1bbc03b80b30f2a)) (q (w 0x1a600f878b0eb2 0x159c20683530821 0x37409a802b04ce 0x114422d87790ade) (w 0x1a3c0834077829e 0x146441284910916 0x20e2ba85910a36 0x9a416f82e112c1))) (q (q (w 0x20942c8851b0106 0x1bbc128857500ee 0x26343ca878f0eb2 0x54c364823d0582) (w 0x1de3c581550e8a 0x8bc2d783c712a5 0x166c24284710ae6 0xb4c3f185230b3e)) (q (w 0x1e4c2b685cf11ee 0x8f44c6879500ee 0x54c3a286c90582 0x1bc4034814f02aa) (w 0xbfa00fc01f0f22 0xb5417e406985b2 0x1a042324077853e 0x28443fe40838bc6))))) (q (q (q (q (w 0x2ce1f08400810b 0xe60f180390119 0x2392046c83504e5 0x13c2083c5c905ce) (w 0xe042c841b189c2 0x8f40af830e83c7 0x23c41ce850283fb 0x1332113c1a109c2)) (q (w 0x85c47342e7872e 0xd461ae891f106e 0x166a1a9c2db04d1 0xd760ea82bb0a46) (w 0xd86248848b0c51 0x199a034c21f00d1 0x9c21d1c4910916 0x444a34445848e))) (q (q (w 0x12ec3c3449d8f76 0x17be22d84cc8b37 0x7522f9c3b909a1 0x1eea2fcc2390466) (w 0x17ee28985150b6a 0x17f607083390859 0x2aa304c23d0da5 0x4b2055c3470692)) (q (w 0x37a306c2670056 0xb6c04640df87da 0x18563b38262811b 0x16b231ac8650849) (w 0x1bc09a46398aea 0x148423f87d88c7b 0x8d403f809e8c93 0x14dc17885b68ca3)))) (q (q (q (w 0x19ae15383008cab 0xbfa336c0dd04cd 0x16fa33ac2d907fa 0x1bfc267467b8976) (w 0xcb432b86a28d17 0xb9c26846578a3a 0xb640d2827085cf 0x1abe0d382748d1f)) (q (w 0x18ac31385331166 0x13f40d383408d73 0xe641ca84fc8d77 0x8a4180468b8d16) (w 0xcf40d385028d87 0x1b462588422867b 0x101a36ac0f10d21 0x164a372c3290196))) (q (q (w 0xef426e46ff854a 0x145c276472b895a 0x148c2cf475f89c2 0x1d9e2e7870e8ec7) (w 0x1db62eb864f0659 0x1dde13281ed0329 0x1a223e2c06d0145 0x120c3f347ef81a6)) (q (w 0x10bc40048098592 0x203623a859e9003 0xc023f7c0d90fdd 0x23f2408c2a70c0e) (w 0x9dc1398919034a 0x10cc1ea84dc9027 0x10e42208402906b 0x5c40b98270908f))))))) (q (q (w 0xc6c18c85d890cb 0xc6c066840490eb 0x12a441a4885862e 0x227e2e9888b82d2) (w 0xbe204802f0819 0x3fa454c1a104e9 0x14dc2dd48c182aa 0xf5421984d49187)) (w 0x36c199840a91af 0x23ae164859c91cf 0x20ba476c3db09b5 0x477c31b0632)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(8,1053962173398220947),(9,657604719426961424),(15,99512312578089),(19,170158797070213366351379405195609278300164),(21,1351821),(23,9003002018649834406021),(28,151043193563002863555249766407),(30,454917442997919749),(34,968356942811529316),(36,76473561115161943271424148),(51,56631425687559),(52,35737282355232),(59,68723839295520),(62,563000536661106765),(65,307041169708493863709275947074),(66,172881056573550245101896349177195809570850),(68,131401304367238),(70,69825297129494),(84,155035032051733),(85,70730204196258027511496836),(87,155037179535383),(89,50583642480708),(104,9408947485158948700322),(111,972895731307683973),(131,77078097852481246535712930),(132,10404378035472652779547),(138,1126021967399051411),(182,269902968788186869195566759980),(198,172881056695185275556332245608118544809988),(199,10773348927599370608644),(201,12081004709),(202,11544076420),(203,12080947332),(212,10847144907794660253702),(215,12064648055249806393410),(216,56631627382820),(224,7674714817361918148744),(228,14794766160564486242338),(231,572025876515348512),(233,2576140873485644109582156943425570),(241,563017029805285453),(245,69826370846779),(246,9002839869819446468756),(247,116561924366468),(251,55528558764037),(254,1153027620231151761),(257,3355828239),(259,990910679573176468),(262,1837529677708247086),(264,68009752131199995640807559),(268,5838733332),(272,1148557007965880501),(275,56631627472937),(279,981902380337037398),(303,2751725575),(308,69827377741886),(309,454917444675936324),(310,572024229395554366),(311,140204712566957),(322,108312969494662),(330,76774980764684476340158606),(344,9003002017000365523125),(345,8633945525140149616802),(347,9335106449725394895010),(349,9335106447525834768546),(350,1139539361270186146),(360,454917442998018089),(371,53332488609824),(373,69825297276990),(393,77379886400860857776226464),(394,80273342496835),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(405,1459212463857246212),(406,1459221259950268420),(411,1103494072113733764),(414,56631426146311),(416,1468220762757849094),(417,1468229558850871302),(418,184668476852469765),(424,5192928284428498115144628307402914),(425,69827377741889),(429,122105418783587037975224354),(430,5192923331761572821916468500611234),(432,122408425186410819356295234),(433,563009333827764284),(435,1053962173398220900),(436,8117382613242311696448),(438,15053020595190753755202),(440,923326993851793540),(442,932334193106534532),(443,986377388634980484),(444,119860593524899),(464,141295700901952),(465,119688342092277903713206338),(472,138554371571884),(501,14351972260597132320786),(506,968371786755506323),(510,56631627227183),(517,990910679573102740),(521,9261364524272049627284),(530,999917878962077846),(533,9002984002601855647877),(542,9335151479123860553876),(543,56631627014151),(546,4161232934),(550,628941247698974383220416757902),(590,1144034165945630846),(607,68725651243059),(611,77380587498732848476881044),(612,8117432186926898872468),(625,981897982156210240),(627,7181475908),(628,454914145604214861),(640,33539064479766),(654,1639370194458083372),(655,1639378441399271468),(659,1648386740299874350),(663,571992890025566240),(664,1648378493358686254),(665,14942159955973048942596),(671,1139527816599478436),(707,1148555905367113890),(717,1004420928631717972),(719,1153060608667254972),(721,46733271146546),(733,1153061708313116862),(734,14499438098204019703812),(747,14351864145614343290884),(748,5839142982),(749,14352044302795457003554),(750,14647012050793696116740),(751,414377898519330836),(752,14499618255385133416482),(753,14352044320389790793794),(754,15089733908562725355524),(755,130300517498972),(756,3252489),(757,3318025),(758,3350793),(759,563003286044188704),(760,27491079413798),(761,436899746557460497),(762,572024229395554336),(763,131398552559657),(764,1053948428160475298),(765,1153056760309465214),(766,9076798001593969074199),(767,3350799),(768,563005482047217700),(769,7181475876),(770,122060287959175),(771,68725651152941),(772,129205569724432),(774,73751411787513494276096148),(775,3318043),(776,3350811),(778,9002857885867424759941),(779,3285285),(780,3350821),(782,3285287),(784,3350823),(785,14499618272979467206722),(786,14794766178158820032578),(787,14610298719827390726178),(788,14942340130748496445506),(789,14905446625006743552034),(790,15089914065743839068194),(793,103908211408928),(794,8191327264457340993574),(796,69827377872990),(798,8117490733720645304465),(802,3350845),(804,1153061709319676109),(806,129202415255684),(808,936844940499099788),(809,3252549),(810,1153061709118619823),(811,4021840609817492029444),(813,3187015),(815,3252551),(817,14757800630218742456338),(818,15052948535398095282194),(819,14610298737421724516418),(820,1837524729771876418),(821,562985690770808864),(822,9002970478057132277924),(826,463926291318824992),(827,3318097),(829,9408965512754617835710),(830,3318109),(831,3318111),(834,80273342496875),(836,80273342496808),(837,463924644199129120),(839,56629211316271),(840,80273342496868),(841,954843394345042004),(843,864771401797632064),(844,1134987379439861884),(846,1143994578694602878),(848,140204712845502),(851,963850593599782998),(854,80273342496870),(855,56628204453895),(857,1008886589873487968),(858,810728206269186100),(859,486444288650321940),(860,17614360195764927892965315670666526724),(861,98531513046213137300832295),(865,292766964148076561),(866,486444289657053225),(872,77078097784923955066978502),(874,968356942006222948),(882,55531511914501),(884,454900949786730537),(895,563017030878896181),(897,2150098842092411620113824656441348),(905,17613609731752801004877586598912491526),(917,1153045214162182304),(928,9445746397716005191887),(939,9445881507354093748431),(941,9003002017000365129797),(943,130299040931908),(945,1153060607593250989),(947,141304223236136),(948,8389484636),(950,247610979993596671374374518788),(951,563009333827960868),(953,2150145892881844370974053398265860),(955,9002839869819446263940),(991,9335178535360133767356),(992,46732801212438),(993,51682885672982),(994,7674638263316085088392),(995,17614360195764927671581866039235985412),(996,9445881522749001416894),(997,5704745013),(998,9408812373322977894598),(999,56629546762262),(1000,1153061708313116883),(1001,8254898198),(1002,51682885394454),(1003,4161183766),(1004,9445881522748330311893),(1005,50583374045204),(1006,9408852906269715611798),(1007,846776246486589580),(1008,1134995625105686592),(1009,1053948428495978658),(1010,60480052568134),(1011,9408979022452780179644),(1012,12950091770787864870978),(1013,1153045214564942040),(1014,1148557007965921461),(1015,99515802632232),(1016,69826371108947),(1017,9335151498367663227085),(1018,9445881522748867313852),(1019,563003285440167968),(1020,69827176415297),(1021,3557064724),(1022,2150158270771006118241827568320546),(1023,968383332164452484),(1024,9003024538847128756372),(1025,1148541612990840974),(1026,8633945523490613641361),(1027,1153060609606779061),(1028,1148557009576698049),(1029,140754468577468),(1030,9445872506202488479932),(1031,118761551667347),(1032,563000535318634528),(1033,2150190453584733471358636001378308),(1034,1153060607593250925),(1035,69825498669118),(1036,9335052421375286984858),(1037,77380587521269540660576461),(1038,46733808001044),(1039,9445881507353825247392),(1040,4026966036),(1041,118761551667348),(1042,69827377725500),(1043,122604070322241),(1044,69823350833184),(1045,69823350849574),(1046,12818202662),(1047,572010484829143110),(1048,13540387581146570522690),(1049,274854729019115366590001463342),(1050,1153045214564901024),(1051,9445881522749001547998),(1052,3288719382),(1053,2150098843603384418178676142686212),(1054,4026966052),(1055,262473514794756239832709087236),(1056,67627213692964),(1057,16980336855),(1058,4161183782),(1059,52232909922324),(1060,76473634987712128990462130),(1061,8523227183),(1062,563000536660975669),(1063,53332622934081),(1064,562985691106377760),(1065,6308945990),(1066,69825498636358),(1067,9445786914167316676770),(1068,69827377856604),(1069,68725181521973),(1070,9445602263833211363488),(1071,53330676187144),(1072,999903583431557270),(1073,22542136033297),(1074,507939),(1075,2576168109073645555588336466624546),(1076,563017029805252677),(1077,50583239688245),(1078,5704687652),(1079,6644285478),(1080,563009333223923732),(1081,68726725247027),(1082,712771),(1083,1053946228801650850),(1084,563000536661000252),(1085,1126021967399051474),(1086,140202498285778),(1087,46732801359908),(1088,1004420927289540672),(1089,69825297104947),(1090,5704802357),(1091,5704687651),(1092,963849490866184201),(1093,140752589611201),(1094,9999482902),(1095,3557081110),(1096,47833453740054),(1097,29139205685253),(1098,990895282853150867),(1099,7674638263316085088398),(1100,563000534983155732),(1101,5839044646),(1102,1144031959606616104),(1103,15101255873),(1104,990912327162527892),(1105,8191075027140792705166),(1106,563017030140862524),(1107,292766963879641105),(1108,56628204609558),(1109,4612140928723359014953),(1110,8302025743849005645984),(1111,990910679572709445),(1112,59380406312996),(1113,1787965338231693316),(1114,495452589698629654),(1115,8191286718315256610970),(1116,7674638264415596716168),(1117,1013428126947508360),(1118,1053948428361777314),(1119,9445881521099733999806),(1120,53330676203540),(1121,1153061707239112879),(1122,9334975842585475760268),(1123,463918595072901142),(1124,9445746396616225038496),(1125,9445746394417134698656),(1126,9445746394416664912032),(1127,1126004373065261234),(1128,108308674134052),(1129,990895284665188500),(1130,9408852906269715513494),(1131,1153045214564942039),(1132,60480052568102),(1133,1157548812178260032),(1134,9408965512753543241791),(1135,56631627399206),(1136,8781650092566125265041),(1137,69827377872958),(1138,77380661402821425928437922),(1139,120960776315013),(1140,60480052543529),(1141,9445872513900345000129),(1142,9445746397716004733073),(1143,69825498636355),(1144,60480052568105),(1145,1126004373065261237),(1151,3221561379),(1152,14429888659),(1155,34088216174613),(1158,490942942623146004),(1162,572010485097603104),(1163,4160929811),(1164,507923),(1166,1153061709319692478),(1167,9445881522747390746814),(1169,5570543638),(1170,307041168527758110209454997538),(1172,140204712845505),(1175,105563921317904),(1180,56631426072617),(1181,9003002018649834406069),(1182,1148536666665402575),(1186,27490542338055),(1188,936845490254913669),(1189,936845490254913671),(1190,121501739794452),(1192,1148524020469465248),(1195,7637744768020833730696),(1197,884771),(1199,14314961665113761153068),(1205,311992928795602618697247981602),(1207,120960709206197),(1211,67076786634811),(1214,68725651284027),(1215,9408965508355497582782),(1216,69827176046639),(1217,9408979022453853921468),(1220,46731995906053),(1222,140200686092464),(1224,864794494696194196),(1229,414377899525939223),(1230,55531578957860),(1235,59380540940324),(1236,37480722203628425615786033),(1238,110621398422651286210592814),(1239,262462633281657466569179283472),(1240,486444287844851717),(1241,32039854998555396720312336),(1247,25390246427773483916345350),(1248,1108007568553975958),(1249,207993875794582045163639586820),(1250,1148557009711120606),(1254,1148557008100319422),(1256,2150185509683442860682403876225028),(1257,56629546868774),(1258,563005484933193805),(1259,307042075775525141743355133986),(1260,563005484933226573),(1265,454917441185816581),(1270,59380540940356),(1271,184724061036560),(1273,168797668150216573936684183447023231483908),(1274,141295566217280),(1276,1098999269787607188),(1280,8523702366),(1285,8523358243),(1288,69825297129531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753376,get4 s2753376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a47ac28312ed 0x23de18e831b0482 0x107247cc3c309ad 0x16ea47dc31b0632) (w 0xb4247ec5350956 0x167a481c31d062e 0xc6449c49058592 0x1c443b28909863a)) (q (w 0x242e25785ba8ecb 0x243e29a84bd0b75 0x1223dfc56b0f7d 0x15fc32a40498ad6) (w 0x244644287548cab 0x862489c2db05f5 0x3ac210491b819a 0x23be477875c8843))) (q (q (w 0x103a490c2db05f9 0xbfa1c6c40d071a 0x114426b49278456 0xc6c18c84209257) (w 0x24b60b484da8843 0x24c6211804f084d 0x24ce1e783c30019 0x3cc49ac34b0849)) (q (w 0x24fe0758272926f 0x1fca4a0c48f06a5 0xfb421887f38ad6 0x251e1a5842c9287) (w 0x16ec4c1853d061d 0x240e48187608a7b 0x253e25484330c09 0x20d21e4c3c909ad)))) (q (q (q (w 0xf5426d4953894e 0x256602e810492ab 0x15124aec3f10819 0x12b426b4961841e) (w 0x20262b5880892c7 0x259623d815d09ad 0x113a4b3c2db04e5 0x55448d496988d6)) (q (w 0x25b615282569237 0x28a4b8c45b1099 0x19521e9c3d300de 0xd4232ac5710b82) (w 0x81429343518b82 0x25d625385b492e7 0x9d24bcc2a505f9 0x44349497b8faa))) (q (q (w 0x260e3c1800d0012 0x21dc479c2ef11e5 0x8ec11a81d50b0e 0xb54053883a930b) (w 0x261e138868f04ea 0x262e1c3843906d9 0x263e16f82e10ff9 0x992470c3c111c1)) (q (w 0x58c4a8499381ba 0xb242e7859e932b 0x21e622d8878932f 0x9ca451c0b71145) (w 0x7524ccc0eb0faa 0x16742cc81f3051a 0x1c0e3818258933f 0x1b462b883f30da1))))) (q (q (q (q (w 0xaa412b81e10b2d 0x9d4020841c9343 0x3ac13a49a381de 0x5bc0b9896c934b) (w 0x26ae24787c292db 0x2724b6c96d0db9 0x37a04ec0a10246 0x145c4ad40df8862)) (q (w 0x256e243841a8247 0x1fd23f8c7f10835 0x5c413a47f58a42 0x140c37d49b582e6) (w 0x10cc25484250672 0x26d407080eb0dde 0x1f0a377c17502e2 0x5c44d249b781d6))) (q (q (w 0x7c36c49a582e6 0x1bbc37989b501d6 0x14a424385ba8ddf 0x26d62b1842c8de7) (w 0x123c2d649b98b7e 0x3ac4d549bb8aea 0x13bc28c832a937b 0x5d40b7800109e2)) (q (w 0x5d6377896c8003 0x107a4b6c1530999 0x221c36e49c781ee 0x116c20149c98dde) (w 0x205614d88149397 0xa6c4e7c4830b39 0x27762b1841093b7 0x1192457c0c1115d)))) (q (q (q (w 0x123c427446586fe 0xf5421a84de93bf 0x17444f2c16313c3 0x152441749e788ea) (w 0xc024f4c5f5072a 0xf6c26e49eb82aa 0x120c091859e93e3 0x95c443829b0dd6)) (q (w 0x1bbc36e816f02e6 0xb2440541238e0a 0x48e0ba81228dd7 0xc3c10e88ff0db1) (w 0x219412b82d30536 0x1bbc36e816f02e6 0x1b840ad81230dc2 0x172437041238246))) (q (q (w 0x193a0b7c70502ea 0x41ce83410cb6 0xc0b888d911be 0x1c1437b86fb134a) (w 0x609189c90b9e 0x60008a0b0dc1 0x438485c10245 0x4384812302de)) (q (w 0x59c1eb89488003 0x48e18e86688007 0x1d5a0b7c5cf0dd5 0x14244c541718b8e) (w 0x5d622f89d882e7 0x180218ec56d06b9 0xdfc274435d83b2 0x18061bf89d489d3)))))) (q (q (q (q (q (w 0xd4203ec45f00f9 0x6143fd43518ae2 0x114c22c836c8cb7 0xb4627082d088a7) (w 0x7c420880310329 0x201c263859f0ac6 0x15ac24180dd059e 0x29c033883a83e3)) (q (w 0x96c12b81fb04fe 0x90442282750366 0x95a263c0010342 0x90426381b303b6) (w 0x5c12d44c78342 0x6d43b28241098e 0x131e0c284e10342 0x149a334c8f10a16))) (q (q (w 0x62c12d46d98d56 0x68c02b81b48dbb 0x1bae000876c8dc3 0x1662377c5c711d9) (w 0x11c440346f7929a 0xf5c26f46fb8b02 0xf9c072841c8e0b 0x9fc14082708e13)) (q (w 0x1db643784fe8eaf 0x402403c1ff03f6 0x1e9c1b3483b81d6 0x148c166859e86cf) (w 0xf5421a84d4859b 0x40c05389be90cb 0x106a437c001020a 0x5a426f488781ca)))) (q (q (q (w 0x174c1ea843508ee 0x3b4124827491db 0x117c434840091ff 0x16540118026929b) (w 0x8e00084030802 0x63a013c1d9031d 0x3ac4bd418f8c26 0x15c4253842c9317)) (q (w 0xf3c23d84da934b 0xef425584da9393 0x276617688be93ab 0x16524fbc4410cc5) (w 0x54436149fb854e 0x22de17888b68d87 0xd0a4fec7d30b5d 0x12543fe49ff8cc2))) (q (q (w 0x168a501c0010926 0xdfc2664a058486 0x4433437f899e 0x74e00081d290cf) (w 0x1f1a389c0010e25 0x42eb47c78002 0x1600080048baf 0x1dca2dec0010b79)) (q (w 0x42f247738002 0x177600085dc8bcb 0x18aa299c0010a65 0x4316462b8002) (w 0x189e00086268c5b 0x17822edc0010bb5 0x40e445e18002 0x274600089d08393))))) (q (q (q (q (w 0x1ff2042c0010109 0x41ad47fd8002 0x26be00089ae86b7 0x27ca492c0011249) (w 0x44e149f38002 0x26fe00089be9387 0x25aa4ebc00113ad 0x4459496b8002)) (q (w 0x1ae600086b89167 0x261a409c0011025 0x44c749878002 0x60008702931f) (w 0x6a2381c0d50d11 0x1a0a30fc5330c3e 0x18aa232c4650c4a 0x177435546838a66))) (q (q (w 0x26cc11487fc940f 0x1e2c0c287168453 0x13bc1c2851e9413 0x147e0c284e105a2) (w 0x44004800d0d65 0x17941b64a0b8f3a 0x9d42a784fe941b 0x284e0c2825a941f)) (q (w 0x1a062f1868108c1 0x285624684890ccd 0x24fa50bc1ff0a61 0x197c1a1493f8482) (w 0x6841384a198cce 0x28760d081b69437 0x182250dc2411435 0x6844c5460980ba)))) (q (q (q (w 0x28743048720943f 0x9da304c721043a 0xa844104a218b56 0x5ae0b584de9447) (w 0x27fa512c01f0e71 0x18b410649ff8bca 0x1efe3df87b6841b 0x232304c6090f5d)) (q (w 0xbfa046c48f01d6 0x220c1384a2782aa 0x3ac49185d89107 0x234646884109247) (w 0x145414d82a50f7d 0x19ec3dd47bf8a22 0x105c13b467b85b6 0x19ea514c8df082f))) (q (q (w 0x19ee289851505a6 0x28ae0ef81e509dd 0x19ec16d85710f75 0x14542b889748cf7) (w 0xa8c31649758a26 0x17741d14a2d853a 0x6844e9882a945f 0xd042f286609463)) (q (w 0x87433d8a269467 0x231a33dc6090e9e 0xc02463c33f01de 0x1774313815503be) (w 0x289c16a82d9118e 0x141c33d879111fe 0x1d3c3d7821d0ed6 0x28740d980190c12))))))) (q (q (q (q (q (q (w 0x1c843d7821d0342 0x15dc22b85908cf7 0x28de169890a946b 0x274c1384a398a26) (w 0x28a450f49d38342 0x1e443d78a298342 0x1e9c3908a3912ea 0x19ee33d879d0a86)) (q (w 0x1eec3d783391461 0x1824390874f0cf6 0x15542b0826092eb 0x8fc2ac82609473) (w 0x1ce40be8a39085a 0x20ac50d81b30536 0xb6c10e89751226 0x18243a7867b0f76))) (q (q (w 0x10b63d787210342 0x10b44bac4871105 0xb6c3d787210342 0x18243a7867b0f76) (w 0x1c840d08276885b 0xb6c3d7842d01c2 0x18243a7867b0f76 0x220a216c60904f6)) (q (w 0x68416d8a31082e 0x1d3c3d78721082f 0x1e4433d87bb0c12 0x18b4358442d885a) (w 0x19ee2ba85928c13 0x2892441c18504ad 0x40c0c28a3981d6 0x1b4c02e8153036a)))) (q (q (q (w 0x10b42a283d90f4e 0x1c840d085110a26 0x1e7251dc7af0b92 0x17242a28a3b07aa) (w 0x28ee21685110a26 0x1ae251ec2d3127d 0x1e4251fc0c90186 0x384243848f084a)) (q (w 0x1740a98103099e 0xd5c1ec87210da6 0x144c2a283b5069e 0x1e741a7c42d0a22) (w 0xd5e3a78a3b0f76 0xd5a520c8b30c4d 0x1444289854507aa 0x11542654357885a))) (q (q (w 0x1dac28383a30cce 0x29162f286649487 0x291e052807b0c99 0x16b2524c24304ad) (w 0xcaa525c4910a56 0x293643f825b0192 0x7dc0a98981135d 0x9142ee805b1126)) (q (w 0x141c3298a4d0486 0x1d3c51d87bb0ed6 0x11544b649af830a 0x290c1d186670776) (w 0x146428d89af0ce6 0x61416889a70dc2 0x15d4525876b0a0e 0x25b63a78a3b0f76))))) (q (q (q (q (w 0x1ce400f848f143d 0x1e9c39087af12da 0x174c2e7879d0f6e 0x1d3c51d87bb06ae) (w 0x12a421784d686af 0x14b41ae86828e9f 0xb6c47182ff1232 0xd760e7876b0a0e)) (q (w 0x2ca3a7c4770e9d 0x176c34d496d88ae 0x60411281b8935f 0x1ce416989789477) (w 0x14542b8896f0b7e 0x17450e4a438a26 0xf42f24a4d8456 0x414053843f137e))) (q (q (w 0xf6270876b0206 0x15c0508a470bc9 0x10b43b5805300b6 0x291c01e87a6948f) (w 0x1b4c1ec81591292 0x1e44246836d149a 0x117424387831486 0x133c228845508b6)) (q (w 0x10b43b5850709a2 0x21bc168403d82aa 0x554081843f12e2 0x1e9c0aa81031472) (w 0x12241528a249473 0x15dc22a84cd0b2a 0x1a2c51c805d1366 0xf43d384e10c02)))) (q (q (q (w 0x1ebc0aa876b0a0e 0x162c17a84c10baa 0xd6c0db45d58e42 0x1dac28385330f8e) (w 0x28ec21f80a713c6 0x1f1e2708103020a 0x1f1c02d805706b9 0xd763d78721039e)) (q (w 0x193445589010e71 0x25243a7894f0f06 0x544369814f085a 0x61c19484f08c9b) (w 0x68c19f88de830f 0x193420b87908347 0x1ebc3ce872106ba 0xf542e387bb0f4e))) (q (q (w 0xd761ab85d50f3a 0x5443ce83db0da5 0xd3c3dd45d582aa 0xf543d7879d007a) (w 0x14442898545076a 0xd5c1ae8721085a 0x5644a48a46807b 0x17436983bb0cf2)) (q (w 0x2844267837f0f8e 0x1e9c270868b091e 0xd760aa842d0f5e 0x199c07f80b10bb9) (w 0x262448a80cd10fe 0x2482326c76b0a0e 0xe1432687830f7e 0x61416889a70dc2)))))) (q (q (q (q (q (w 0x1a2c1ae801f0e72 0x1c843d387af09c2 0xd5c0aa85c10f76 0xf43db85cd0f3a) (w 0x741c489f286bb 0x24c0db81050076 0x1244115805d0122 0x134426786d30872)) (q (w 0x141c1ae83b507b2 0x17043dd87210ed6 0x17343ce835702aa 0x151201dc03d0f6e) (w 0x1444289803b07aa 0xd3c2fd4091885a 0x114424385990aaa 0x2443ce84d1099e))) (q (q (w 0xec2a283b50baa 0x10b428885130a2a 0xee01e87b706ae 0x7aa01ec56b13f1) (w 0x10cc456409185ae 0xd3e1eb84d68127 0xd5e313819f0bb9 0xd7607280e90bc9)) (q (w 0xe262bc82a10b25 0x9ca1dac15512f1 0xd4448442d9166 0x432283c0eb006e) (w 0x178430d410d850e 0xb5c31542878352 0x11f4482451185ba 0xf6c2a245138ba2)))) (q (q (q (w 0x17562a384fe8a2b 0xdb22f9c45d0be5 0x69c46345fb8912 0x80410484fe8c9b) (w 0x21140d582568cf3 0x249a369c24105f6 0x3a4080472182ae 0x1040db473980ae)) (q (w 0x1e0e1a1876b806e 0x1f223c8c0250371 0xcfc20e479d8b86 0x2ca3d3c35d0bca) (w 0xdb419687af8872 0x9ac20047b78cb2 0x149c27f426b864e 0x9dc13a82db0a9e))) (q (q (w 0x3ac3d381a10d62 0x1efe1ce86388f77 0x137a24ac4950832 0x17b402f47c782c2) (w 0x1dac20e45ed86da 0x13223b5c35d0bca 0xbd40ae82cf08fa 0x146e28d85929123)) (q (w 0x23c447f850b1419 0x180c31148ab8342 0xd0c47f865d035a 0xca428388ab13fe) (w 0x101441d88470706 0x17641cd88750806 0x22ae07587c307be 0x177416c82db0db1))))) (q (q (q (q (w 0x1b660d18a2911e2 0x314065839b13fd 0x9dc17c81b6915b 0x22b412f819f00ae) (w 0x22ac06580c50db2 0xf7c2ec839b10ea 0x17b217cc0eb0f86 0xe0c19481510a0e)) (q (w 0x101410c883b108e 0x17641cd88750806 0x17b607587c307be 0x8c4fd82d91025) (w 0x154c44882470e46 0x285421c84430e32 0x1e9c13585dd06da 0xe6c43a84e1067e))) (q (q (w 0x3ac3e183df0bb2 0x17b406280cb0182 0xbe438e82f90e3e 0xf5c49980888047) (w 0x52426d85bb0226 0x58c25785cb1006 0x11ec27140898076 0x1740dc45ed88d6)) (q (w 0x107402081b48db3 0xb8a401c0e900ae 0x16ac12388138c8e 0x23c413a85bd0412) (w 0x1f0c0d081a31452 0x22ac06280cb01d6 0x1784501881290eb 0x6dc0c081fb04d6)))) (q (q (q (w 0x200c13b854f048e 0x22b40cf89a300ae 0xf7c2ec88ab10ea 0x1ed243ac0eb0f86) (w 0x8fc133856d0b22 0x154c0be83ff0582 0x143430184e70e9a 0x30443a85090a1e)) (q (w 0x8c1ef87651156 0x92408680b487ff 0xdb430885e51232 0x211c1c183290a0e) (w 0xe6c20184051076 0x3ac3e183df0bb2 0x161c46781d4816b 0x23640d2862b03ae))) (q (q (w 0xc3c2dd82130a52 0x8fc12382ed0b96 0x1c642a9872502d2 0x14cc24484430926) (w 0x1e9c19f826b06da 0x1b6c38f871109c2 0x121c1ef85d90736 0x43601d80eb0f86)) (q (w 0x5a42e8847d12a9 0xb04086871c82d3 0x1c3c05a80cb018a 0x8c1ff87110e3e) (w 0x43607286ea8047 0x84e2d085730b59 0x39411fc3170dd5 0x16c3d2883e84d7)))))))) (q (q (q (q (q (q (q (w 0x3ac20e81010736 0x101442383170706 0x26dc01183df0806 0x1794013880287ff) (w 0x27fa221c6190ed6 0xb6c20b8277033e 0x10e424c874909cf 0x1a544db841d0736)) (q (w 0x31407588fb0886 0x94401183ff0196 0xb6c2d745a187be 0x1d343dd89fe8bb3) (w 0x1314229825f038a 0x32c06284430b42 0x23ec128802307fe 0xf7c075841d0736))) (q (q (w 0xd7c3db45a1936e 0x1dae01187488c33 0x10741cd88fb09cd 0xdac30c44e787be) (w 0xe6c3b584e70932 0x110c34a89b7083a 0x32c06280eb11f6 0xf7c128802307fe)) (q (w 0x77c0ed81b886d7 0x1e0a273c5790556 0x185c19f8803004e 0x198431d86410bae) (w 0xdf419646178886 0xdac3b5815509a2 0x3ac47d84430cb2 0x8c1ff80cb018a)))) (q (q (q (w 0xf7c2d0840104a2 0x1e5c0b487a886d7 0x6fc155859282d3 0xdb4231850f038e) (w 0x117c0b441bf8d0e 0xbd42438617037e 0x10741cd843902e6 0xf7c12888fb0886)) (q (w 0x5a20b9c0cb018a 0xd7c1c2849910b2 0x10741cd8487065a 0x23ec22186950cb2) (w 0x5cc1ef840104a2 0x6da0b4c0cb018a 0xda2013c1b5004e 0x5ce228845308b6))) (q (q (w 0xbb42b685c50a79 0xb043d587a902b6 0x165c07e84e6836f 0xe140db84d10b22) (w 0x1074196861706fa 0x94447d84430cb2 0x123c0b9840105ea 0x110c1b582f502d2)) (q (w 0x3ac47d841d0736 0x121c1ff80cb018a 0x8c12883df136e 0x5a600d86ea81fb) (w 0x4041cd801b107d 0x1f0c4238173883a 0xf7c20184050706 0x9da0dfc0eb036f))))) (q (q (q (q (w 0x3f438d436989f6 0x163c12e40238046 0x143c37f874c81fb 0x724320436b8a12) (w 0x9ac0b941c9855a 0x5ce18b87390e6e 0x143c28682450aa5 0x5a608081b702d2)) (q (w 0x5a418b87390219 0xc5c423873902e6 0xf7c20184050706 0x4364db80231156) (w 0x34606882c511c9 0x1cdc39482f910e9 0x4340668733019a 0x16c41d410d8046))) (q (q (w 0x1342086c10d0196 0x62412e416982aa 0x1c4405a41738546 0x8c38680cd0e3e) (w 0x1c7c38881bf021a 0x8c086870d019a 0x2d6153851a8047 0x1e42044c2ed0111)) (q (w 0x5c1a2410d8036 0x5c01081b8836f 0x143c2868552837f 0x5fc151825c84d7) (w 0x9040bf818c85f3 0x9fc2d8418d830a 0x11f43cb43178afa 0xf7e1508a48868b)))) (q (q (q (w 0xffe06781830ff5 0xa2613882890aa5 0x110e2e685cf0e8d 0x1412231c5dd0d3d) (w 0x17343d044998342 0x173439844e78b82 0x3b607689168a37 0x16ea29ec1a10685)) (q (w 0x140c294854f105a 0x7522d0c1a10932 0xec3f141d58076 0x186601d88568c2f) (w 0x21da15ec03b0579 0xec15946598076 0x198601d88bc8567 0xada189c03b0625))) (q (q (w 0xec15d42b78076 0x2601d80088577 0x32343c03b1009 0xec008400d8076) (w 0xd4601d83508023 0x41a18ec03b0639 0xec2fc41078076 0x2ae01d80aa8bf3)) (q (w 0x261234ac03b133d 0x91c144403b8076 0x1a7e3b487b48513 0x25da375c16313e1) (w 0x2435a47398af2 0x1e0e16c862a8ed7 0x164a3c8c5db12bd 0x4434c47a78a96)))))) (q (q (q (q (q (w 0x4400686ac8f6f 0x56c49747bb8012 0x1f8e12089a28f87 0x1dae008800d0ed5) (w 0x201600480110d11 0xaec41fc2f11185 0x21d617881d490af 0x95a43bc2a50b2d)) (q (w 0x343db48918a96 0xa8c31547b78012 0x22442ca48ab853a 0x237a45ec4eb115b) (w 0x16ea3f2c7e512e6 0x215c11048c38a52 0x15408142218b82 0x231e08881d490af))) (q (q (w 0x138a47dc55b119d 0x111a48bc4b5097a 0x43c35a49278aee 0x20160068804925f) (w 0x1792499c2010351 0xc024aac0c50196 0x824298495f83b2 0x16bc50b82fa8a63)) (q (w 0x17341e184da92e7 0x236e2e988da92ef 0xc3a4bcc98105f5 0x7943c849858bf2) (w 0x10c07a499f8412 0x268e0a8810281eb 0x161e0ea858711e5 0x16ea382c5cd0e09)))) (q (q (q (w 0x11ec00848f3896a 0xb2439349e388d6 0x11a423c876a93e3 0x2896120896693f3) (w 0x1ff24bcc2dd12f1 0x25aa514c45f08ae 0x24fc13a896b8402 0x26be4d7851c9473)) (q (w 0x2892430c2ef10c1 0x44c0974a3b81d6 0x9040be887e9487 0xcfc19d8a0c948f) (w 0x29360d386829493 0x1e0a527c52303a9 0x164449478385aa 0x7260ef81c894a3))) (q (q (w 0x43c0994a5384fe 0x295e2b080be94ab 0x26dc3ed84c50431 0x60c0c64a59819a) (w 0x167c28b86c4831b 0x297614d86e894b7 0x25623f3c2c90fcd 0x54c431495982a6)) (q (w 0x297e0c2886c90c7 0x1ada530c0eb111d 0x75240ac25d102a 0x233c2fc4a63919e) (w 0x3bc20d4a65861e 0x29a6128827894cf 0x2612530c1a114c1 0xb3430b4a6b8c2e))))) (q (q (q (q (w 0x29b617781d4859b 0x113a11ac2351171 0x45e2ac8557022e 0x1bda45cc2db1435) (w 0xbbc43a46f78a42 0x29be1db84ce90eb 0x29c602e81510209 0x22fa539c5331155)) (q (w 0x15c0814a7585a6 0x29e612187fc94ef 0x22da53dc17f04ad 0x172c4ec48b7897a) (w 0x1d3e0ae874e93b3 0xd4218dc31b0ee5 0x7744eb43518976 0x275e18c89fe8ee7))) (q (q (w 0x28622c3c6590b0d 0xc6452449ff8632 0x201e0d288068633 0x219a068c2ed01a1) (w 0x172406848679402 0x2866177831c81a3 0x29262bf86f905e2 0x16742cf8583149d)) (q (w 0x52a53fc2bd14fb 0x60c12d4a8180fe 0x268e02e89a29507 0x136a542c2470c4d) (w 0xef44b14a8782ba 0x100c07b84cc877b 0x1c160b0870492c7 0x240ac1851029)))) (q (q (q (w 0x60b9825d0316 0x2a26236847f1009 0xc3a545c02d0815 0x2a361648a7f0466) (w 0x532547c21f0a5d 0x83c0ea4a918102 0x2a5600d84f09527 0x187a54bc223144d)) (q (w 0x35435a4a9987ce 0x225606a88949537 0x25ec20d82e11531 0x2a6607587651332) (w 0x257e151895f04b9 0xe9c10d88c70295 0x10420f43a98752 0x2a760aa82fc918f))) (q (q (w 0x29da54fc3dd0835 0x231c54c4a7781d2 0xd6a463c0eb12f6 0xb5e18082fd05ae) (w 0x187a54cc1150021 0x1daa30fc7e30402 0x106a23fc46d08fe 0x2a8624987e387ca)) (q (w 0x2112443c3e7110d 0x26a551c2e10336 0x3bc4a2409b80f6 0x614458888281df) (w 0x16662cc87970a2e 0x205437480c10eb5 0x22bc12e475b8ad6 0x29aa457c1850dd2))))))) (q (q (q (q (q (q (w 0x16742cf85830a46 0x251612088829163 0x91612e8245137d 0x22c2454c2411151) (w 0xb242b5848302b6 0x2342535c70b1163 0x218a468c3dd0a9a 0x7c439e4aa581d6)) (q (w 0xbbc4874aa79012 0x1a52177c31d09c6 0x23aa271c57f05e2 0x1662475c56b0906) (w 0x16662b5875b0ac6 0x10443adc3250d89 0x16742cf85630a2e 0x3042cc829b1553))) (q (q (w 0x10222ccc56b102a 0x121c50f4aab8ac6 0x12f441f4aad8b76 0x1240a7888c955f) (w 0x12623a843513c2 0x243a15bc2b714f9 0x68444d4a7d85da 0xf744ad87c89137)) (q (w 0xb4c06084110abe 0x3ac2b5893f1042 0x22d416988c28823 0x1d022afc0eb1246) (w 0xde419147c9886a 0x157c243841e9187 0xb7c315455f81d6 0x2ac60f8873092b7)))) (q (q (q (w 0x29b64878aaf14d9 0x220a559c2d30de5 0x15fc2b5871d13b6 0x8824edc2410f46) (w 0xd9c23684b5896a 0x29263998a49121e 0x30414d84831551 0x15ac392865b1106)) (q (w 0x8143fe4aa98482 0x1c642418598956b 0x2a9e5538752956f 0x2ae638786db1161) (w 0x13344df845114b5 0x273a52dc02306fe 0x1d4a4e7c56b0afe 0x220c14d89cf14d6))) (q (q (w 0x26fc52e49cf8482 0x106c40180a714b6 0x114440a80c111a2 0x15ac011837f099a) (w 0x20243934a5b830a 0x273e55c89cf154e 0x1fb437189170441 0x20fc17742218c92)) (q (w 0x15fc110846d122e 0x2a9c40486e30c92 0x106a110c9cf04a2 0x205406088d101ee) (w 0x296c24181850ad6 0x7c43934251891e 0x7c436f88b085df 0x9441778ab904a2))))) (q (q (q (q (w 0x22c2110c2211572 0x88611087490df2 0x2ac41108ab70f2d 0xc9420842218442) (w 0x167428b829b09da 0x276c27084830fb2 0x9462b58aa90afe 0x15fc4878aaf1431)) (q (w 0x201454484b485df 0x1c94386864905de 0x89c29342ef8db6 0x23ca208c6a911e2) (w 0x243c478876b0a52 0x1b7c32484e30e6a 0xbbc0f8856b0e7a 0x6ac46c41f18906))) (q (q (w 0x9440f841ab934e 0x261a0f8c221011a 0x20840d080ef036e 0xc04112824113b6) (w 0x15ac241859d0536 0x7c438d87610f4a 0x192452482210afe 0x8840f881550df2)) (q (w 0x3bc04687aa81df 0x2ac2077c22103e2 0x3bc3cb87190b32 0xb3c4f840ef8906) (w 0x15ac555859c83e3 0x9460d08a0e8443 0xbbe260876701dd 0x19dc2998a5113dd)))) (q (q (q (w 0x205c16e81551156 0x11b61f2841b01ca 0x6544d3801513ad 0x26440eb81df03ca) (w 0x11b4386892501ba 0xbd438f87110536 0x55426789e91422 0x20bc01f881705ba)) (q (w 0x1c6c1f2841b01ca 0x1c7443789ec802b 0x1c44011800101f2 0x275a236c1550e3e) (w 0x13d44d3886f0036 0xb3c06e899102fa 0xc043b9846d0e1a 0xb7450882f5002a))) (q (q (w 0x394417803f102e 0x27a423283e50836 0x1c7c0aa837f099e 0x1c4439282ef13be) (w 0x170444e858b0046 0x1c6c20a84c101de 0x25244a58688802b 0x267404142ef82b2)) (q (w 0xf94075841a88cb 0x133c4f4808308db 0x123c011837f099a 0x162c4fa83a10e9a) (w 0x12d626080ef0b9e 0x7c439380dd0991 0x19a43a544c98906 0x1d2425a814f0992)))))) (q (q (q (q (q (w 0x5426080ef0b9e 0x220c12286e8896b 0x16c1ae4245830a 0x40c02b89f28993) (w 0x224a271c35d01fe 0x54c4d944ed80b6 0x108404184cd0996 0x16664f484ce8107)) (q (w 0xdb22ceca010f71 0x218c1dd44e389c6 0x138c337835d09a2 0x20a271c5e306da) (w 0x17042ce80230b16 0x118a041c4c101de 0xb4428f886f0036 0x162c12282a30f66))) (q (q (w 0x8ac36c44638046 0xac09a81590dae 0x37417a899102fa 0x118e231873d059e) (w 0x118a041c46d0105 0xe5420f80e901ca 0x133426789e908a2 0x3bc2e08015096a)) (q (w 0x55404184210982 0x5541bf4083896a 0x26c2041c4b50106 0x16c0fb81051352) (w 0x14fc39e40e589c6 0x13d20fbc17d030a 0x1194268838106fa 0x1ee40aa80e503ee)))) (q (q (q (w 0x123c24684890eea 0x8c2c585c10106 0x12d417a84c101de 0x123c2cc4015802a) (w 0x1eac04684b48107 0x5426080ef0b82 0x39629885ac802b 0x7de1e683c11009)) (q (w 0x17921cac39510a5 0x2a521e0c0c90186 0x86a210c8930316 0x122231c539010e) (w 0x11d44328487153e 0x139a024c5cd01d6 0x1e640778719082e 0x540778443002a))) (q (q (w 0x58c38740158092 0x3be1f7887c8093 0xcfe074833f083d 0x107a1a7c167069d) (w 0x3ac49188b50b56 0x8b42ed862e882f 0x11960aa81028887 0x16c225ac2db0e49)) (q (w 0x108a271c57d05be 0x180a273c4a70866 0x229a28fc7a5030a 0x142c27f453182ae) (w 0x174c496450d8a1a 0x15662ac84228a7f 0x135a1abc19b06ad 0x9d22ccc4a308ce))))) (q (q (q (q (w 0x30c06483571166 0x155c47d459d8482 0x15742b088ce8cdf 0x1ba623487ea8cef) (w 0xbca3b9c555084d 0x5ec2b442f3842e 0xb1c3b1456982f2 0x1cb4011872e858f)) (q (w 0x1f6601186928ec7 0x2c37887eb802a 0x108a3f6c00f000e 0x12943a04815868e) (w 0x17562ea85ae8e83 0x205625284331029 0x214e11780231305 0x156224fc49f0dd1))) (q (q (w 0x15c427345598aaa 0x1ba62e8888a89cf 0x3fa077c46f01dd 0x19aa00bc103002e) (w 0x25f4313466b844a 0x8ec051488b9022 0x129c3ce423b87b2 0xcc4e8479d8ae2)) (q (w 0x229e37280ff020a 0xdb245ac2a914f5 0x6c18d48d188aa 0x41420384030066) (w 0xdc281401b81fe 0x236621f8103006a 0x2002479c2231365 0xbfa400c56f01ba)))) (q (q (q (w 0xd434148fb9072 0x9dc00b8103048e 0x243e48c88fb04e6 0x159e2b085670845) (w 0xb4c16d879d0d39 0x245e01187448f3b 0x24b601180150ef5 0x1d8a4c1c01f0e2d)) (q (w 0xde24c3c72f002a 0xa242f049a988d6 0xa261a0831b0cba 0x6044d381dd0365) (w 0x9d412385e08303 0xa2429380670d52 0x2c451942898046 0x287413b8271006e))) (q (q (w 0x2c60d088070cf2 0x1f4427349b18512 0x15ac2b449cf894e 0x11ec4d449d187da) (w 0x1a061c386809353 0x125a4e8c57f13a1 0xb6c4fe47e98fd2 0x27462b889d093af)) (q (w 0xde21e4c47b0791 0xf8c20149db9086 0x23224f4c0c707c7 0x5e44c948c988e6) (w 0x19b436f499382ee 0x33421e86de8cdb 0x10f60bb81790182 0x1c0437381af0681))))))))) (q (q (q (q (q (q (q (q (w 0xd0635d84fe835f 0x33421e856d0dbd 0x1aee4c986de887b 0x5e414d82a50cd9) (w 0x119c26c417782ee 0x19b623b880089b3 0x14cc1f2849314cd 0x32406680c308c2)) (q (w 0x119c1bc44618cfa 0x32c299467d88e6 0x15bc2044801818a 0x27d6036812c93e3) (w 0xac62b784510561 0x5ae2e983db02d5 0x16f24fec78305fd 0x24fc4e14a018186))) (q (q (w 0x26a076c76501da 0x12fc441409b80c2 0x28660d887b2897f 0x255a519c0311515) (w 0x3cc34e495782ca 0x11bc0044a4981e2 0x119c0044a518902 0x205252dca3308e6)) (q (w 0xb452d840f0aaa 0xfb42178a490062 0x218c4ab86d6902b 0x1d4c240846f093a) (w 0x114407088ad054a 0x255c24187bc92af 0x5f439e819303ce 0x20543d0802b0e4a)))) (q (q (q (w 0x105400f40298052 0xa42188a328327 0x20543d087250326 0x64e00f81968053) (w 0x105440a87a10052 0x10540c940298e4a 0x120424e41938e4a 0x10a42138449075a)) (q (w 0xfb4519840f0aaa 0x64c218802d0062 0x1dca018c7870052 0xb452d840f094a) (w 0x24d2016c42f07da 0x35c24e869d094a 0x27c4207847308ce 0xfb401681970ade))) (q (q (w 0x5f450c402d885e 0x1e8401683250f56 0xa63c380290062 0xc02016c4830811) (w 0x4b2018c1e503ba 0x13320c9c0b7017a 0xa841ab41978bf6 0x22d406180c903cf)) (q (w 0x90413a87fb107a 0x16c5038526875b 0x6cc0da8a0f1072 0x226c0d0833b11fe) (w 0xe6c4ff405b81d6 0x16a217c41b083a 0x1dd43d587b30346 0xa43ca872502fa))))) (q (q (q (q (w 0x13341cb83ba8053 0x10d426b405b89a2 0xeee237840c8347 0x13420d1c4770345) (w 0x2203ec45b00fa 0x2482055c0ab068e 0x57c188449d8536 0x1dce12383568bf7)) (q (w 0x1e4240ac4bb01a1 0x13c241cc2df05c2 0xce431a44f1835a 0xc4c11986608c6b) (w 0x24d630c815b1137 0x1cf42b886df1029 0x27c6011872f12af 0x4124ffc4bb0e79))) (q (q (w 0x3c435a4a0782a6 0x5a60b487269433 0x20e23e6c7d10f99 0x74082483985b6) (w 0x1aba00ec059011e 0x210c4c3406780ce 0x1abe421876a811f 0x1daa047c08f0ed5)) (q (w 0x127a519c4b30972 0x261c398851b0866 0xcc40388390893f 0xcc62b889c480e3) (w 0xf5421989f909a9 0x27164c387310a36 0x1cd427083391271 0x27124fcc70d0e66)))) (q (q (q (w 0x261c398836f0952 0x1d0423e873086df 0x146c24f836f0ed6 0xdbe4c387310866) (w 0x29fc2cf8117149d 0xaf4405876b08e2 0x273419882170dbe 0x12ec39e85c1130e)) (q (w 0x1c8208bc9870e7a 0x24bc099449f85b6 0x1afc03781590136 0x295224fc29b093e) (w 0x26c32886b5057a 0x14c435f806f02b2 0x1b7c2428071093e 0x1c341b785210796))) (q (q (w 0x181450c4071822e 0x26b4515409b884a 0x8a208bc2af0376 0x1aa408b83010446) (w 0x178c31189b30c76 0x23a08bc4cf1422 0x5bc393407180e2 0x1c64c386af00e2)) (q (w 0x1c3447881a11441 0x121c21280e10e6a 0x17744598856811f 0x13a406283a31366) (w 0x1b9424584d1114e 0x88e13c83128377 0x55439381f10b9e 0x7c61b786df029e)))))) (q (q (q (q (q (w 0x14a439a84e10681 0x127e1c9841511c2 0x246403c801d0bb9 0xd0446c85ab0a5a) (w 0x1afc39a865f09c2 0x17fc1d1865f093e 0x6ec261845308b2 0x23c218872d03e2)) (q (w 0x261c20a87370e52 0x1c41c989f90e66 0x14d4198408f86de 0x6ec047873c8377) (w 0x298a047c98700e2 0x148c2ab855b0c2e 0xaf42e78997056e 0x45c2bd87f883e3))) (q (q (w 0x1cdc39481f10e4e 0x1c41c987330dbe 0x162c266845106fe 0x1afc043815306de) (w 0xefc4fc88e10766 0x261c03881bb0e7a 0x23c4386408786de 0x1ccc04385290e6a)) (q (w 0x1c44c384b9011e 0x14d425b833080e3 0x23e07285b0810f 0x9fc2c8899f0c71) (w 0x3962ba8269104a 0x248208bc571020d 0x55407241bb82aa 0x8f42e98514856f)))) (q (q (q (w 0xcbc240840886df 0x10a421285551466 0x3cc1f684310692 0x127e06d8a9a8853) (w 0x1daa28ac4811465 0x3cc50c451b88e6 0x46608c83f48ca3 0x145628a82071465)) (q (w 0x2ac213844b14ad 0xccc35a809b0ca2 0x14541f686df0852 0x109c19986508137) (w 0xfb404d840d0aaa 0xd4c072409b8a2a 0x9dc1238ab48897 0x122c4c788e304e6))) (q (q (w 0x112c24886af8896 0x216407081e50a32 0x109c39d8733104a 0x102c2aa856b08a2) (w 0x1ca4398809b081e 0x26e28a83ed0e6e 0x26a207c6790b5d 0x2f41bb409b88ee)) (q (w 0xfb40558333089e 0x15642138931017b 0x103420585550aae 0x14541f686df0136) (w 0x102c19a86508137 0xe3428a8555084e 0x26c24083ed0136 0x26c214849e8137))))) (q (q (q (q (w 0xade15b84cc8137 0x2322199c0710e75 0x11bc43d43358ba6 0x145645986668897) (w 0xbfa328c46f1485 0x243c0dd86b583b6 0x26a35fc15505b6 0x15c440a409b8862)) (q (w 0x1d0604d89568e43 0x102c2ab832f0179 0x10a4211849f081a 0xfb436f84311382) (w 0x2f604d873d0ae2 0x27fa206c1db121d 0x170432444298136 0x1a5410b88368c93))) (q (q (w 0x15ac2e0857f0b72 0x114421480bc8d2b 0x10a6233851a817b 0x13841fe88d90d05) (w 0x146e0648a0087fb 0x7a614681e91525 0x224c06480190ff5 0x21261f98848906f)) (q (w 0x1c5443dc0230e2d 0xf8422b89269193 0x238c1cf85b09243 0x178e28e869b0bc6) (w 0x119e23384731009 0x165c0fd83810ff9 0x20444be830105fa 0x25cc1c388308d37)))) (q (q (q (w 0x10e42ba88250b26 0x9a41cf85750b2a 0x24f433e483191c6 0xf542e383ed09aa) (w 0x1b7a493c431094e 0xed40bb892f8ade 0x249c37a8957953a 0x207a493c9d10e0e)) (q (w 0x1b8c16982fd029e 0xa94497481f8b8e 0x10d440f817782ee 0x1c1c4ab86f507aa) (w 0xb4c49386f10fd6 0x1b8c0058007001e 0x14d41a387cc8fd7 0x129c21984d51352))) (q (q (w 0x1be240fc5c707aa 0x6c06280cb07fa 0x17bc3fb807d072e 0x1bd4513815508b6) (w 0xa9c01186a7103e 0x2c003800f053e 0x17be37e87010dce 0x207c373c0230de1)) (q (w 0x17bc17e81550dea 0x1fac37686e305a6 0xf7437b83788bdf 0x5ec0bc85691092) (w 0x1c00580230d4e 0x202c4ed417b801e 0x15b436f88210536 0x1a9c2b8808702f6))))))) (q (q (q (q (q (q (w 0x8c2bf843d0b82 0x1fac37685ef0e0e 0x5ee0058007001e 0x3b221ec1670ddd) (w 0x86413b80170082 0x9d2076c0eb1246 0x18222b4c2731266 0x9da2f7ca171096)) (q (w 0xa9c106820501d6 0x1ca439b8831053e 0x15d43fc839f05b6 0x1bbe4c3873b0e5e) (w 0xa9c17d81dd0b25 0x9a4104863885f7 0x1c06088814a8def 0x264a3f5c5c914f9))) (q (q (w 0x37424f47f78ade 0x4661278118893f 0x22c2225c3ef0895 0x12dc3e647f98b9e) (w 0x836285820c896f 0x23ea3e6c5cf1519 0x714479481f85b2 0xea61d583a8838b)) (q (w 0x222a0e2c1c50451 0x1da434d42298ed2 0x1a6e06a82068757 0x212623584a3150d) (w 0x20f2361c2a70d85 0x222e154867b03c2 0x15de2bb84390b29 0x1e2c458c0230ef9)))) (q (q (q (w 0x23ee073895491e7 0xe42493c1050206 0x1d0a039c0730a4a 0x17c40d94525922e) (w 0x140614085008be3 0x185c330806d0265 0x1734406491785d2 0x24be06a895c901b)) (q (w 0x1dfa217c0eb085d 0x255e3c68023002a 0x11f41e789770f75 0x11f426d89571086) (w 0x255c0ae84a90b9a 0x1eee1cd87be89b7 0x1efe1cc83970c71 0x2b413a89bf09e1))) (q (q (w 0x3ac21785510a9a 0x7a40a540ad80ae 0x10be451810f025a 0x13c639180150e29) (w 0x257610082090a09 0x1f3a26cc4a309b1 0xf2405547cf8342 0x25a608989688793)) (q (w 0x123c3f8c4fb0fe1 0x2a724b9c0eb082e 0x243a4bbca2703b6 0x71e0e381bd05aa) (w 0x8b211dc06d0475 0x20dc539490f80b2 0x1ac450b49938eca 0x24413681a90c42))))) (q (q (q (q (w 0x24649282830eae 0x238c14f826d0bdd 0x2440ed82db0aea 0x1afc073899303b6) (w 0x2464414884b0eca 0x2460aa81bb05b6 0x6ee07f84c90209 0x1ccc3f286750c11)) (q (w 0xe5c21187350672 0x20444be84cd090e 0x10c439e857102d2 0x1cdc05e83ed0136) (w 0x2f6396815505ea 0x396247845501c9 0x103a0b4c48f0ded 0x3421cbc4e103a6))) (q (q (w 0x26c39e85710dbe 0x2192264c73d0976 0x57446645ef8b8e 0x1886254872e8c13) (w 0x1c9a358c8010c55 0x147451a46bf82aa 0x19ea37bc6a506da 0x174c4f247e58062)) (q (w 0x264e011872d119b 0x1a0641286810cf5 0x1f724cbc5a513e1 0x171c45f85630866) (w 0x22fe0ae81a28fbb 0x11fa1d5c3ab09a1 0x141223fc695010e 0x257417f81f903fe)))) (q (q (q (w 0x11740f184ca83f3 0x7fe2e7898483c7 0x1a5611e83d91295 0x1b7c13c82c90625) (w 0x1aba189c15b0b9e 0x122c39486671166 0x5b43728737056e 0xadc248848b0e52)) (q (w 0x252e396845b0e6e 0x15442038839120d 0x1cdc03e894d070a 0x252c0f2857508b6) (w 0x15d42ca859103ca 0x1cec483c72d08b6 0x1cb44cb873d0626 0x7e42ed43138e62))) (q (q (w 0x8fc196803f0c9e 0x29c35f807d1022 0x1cb422d897d0e6e 0x27ec144403f8e4e) (w 0xe7427b854b129a 0x9dc3e7827505b2 0x10040db803f141e 0x116c39387370806)) (q (w 0x140a01fc1a10e5a 0xf742a682750bfa 0x6044d841f98aa2 0x23c411388df09c2) (w 0x100401f81b7064e 0x1cd40d081f90806 0x116c20a87290e6e 0x1cb438684bb0ae2)))))) (q (q (q (q (q (w 0x176a01fc7630e7a 0x241c01f423f85b2 0xfe39883130666 0x1cd447885291559) (w 0x17243a0872f05da 0x1cf4386803f0e66 0x23fc0d087348627 0x3ac07f80171386)) (q (w 0x55405e825f0e5e 0xfe439483130e4e 0x2f63868731007e 0x215450f87bb1065) (w 0xc4e4dd8169091e 0xc4a196c1a10301 0x123c0f187290e6e 0x3942ba809b0e5e))) (q (q (w 0x1cdc04d872f1282 0xfc39880bd0e1a 0x15c425d847e817b 0x1b7c4c3809b0e7a) (w 0x39405e873a81cb 0x25cc4bd403f807e 0x39622a8832817b 0x238c13b81a10ddd)) (q (w 0x1cbc4c380eb0e76 0x26e39382db0136 0xb6c0d086351461 0x10cc25487350627) (w 0x26c39680230e5e 0x26e3868727007e 0x121c25389990e5d 0x28dc01f4333807e)))) (q (q (q (w 0x1cbc19c89a487bb 0x153c07080eb1272 0xf743e8827104ee 0xf7601f81a1095e) (w 0x15c44d2856314e9 0xce42a7872f04e2 0x141427f80e101d6 0xfc1ee8529141e)) (q (w 0x1cf42e387350342 0x26e01f870d0136 0x10a21b4c3691245 0xf7601f809b0fd6) (w 0x26c2e984ab0f91 0x174c4324429807e 0x1cca23fc03f0136 0x186c18c8933015a))) (q (q (w 0x1dac2de83e506f6 0x221c4bd841f0836 0x11fc24384a10666 0x3fc08180170a0e) (w 0xfe401f87290e6e 0x1cbc07583dd0852 0x2b639e809b0992 0x174c056814f13c1)) (q (w 0x1cf404d83dd007e 0x2b44f8872c815b 0x264c01f40ad8136 0xfc31083338136) (w 0xccc46b872e87bb 0xfc04d85d307ba 0x165414d82228667 0x58c038873b0aea))))) (q (q (q (q (w 0xfc04d85d30dbe 0xfe1998451015a 0xf22038c4af117d 0x28844c5409b8866) (w 0x66c2f840ad81d6 0x8f44448a1c8447 0xacc01f4333843a 0x15ac4ee88ea8567)) (q (w 0xf2443f87788793 0x144c28b86c5064a 0x282450980c108fa 0xf2612087170f16) (w 0xc3c23e86f10599 0xccc3c642cd8586 0xb3638b82cd0667 0xfa1eec39b09f9))) (q (q (w 0xe0c43442c38586 0x10a637886608707 0x8be25084ab045d 0xa2a23fc0e30d71) (w 0x13262be824705be 0x22c227fc5cd1035 0x25043d54503802a 0xfbc14780be8a0b)) (q (w 0x1ec1b381d50d22 0x1be40a2808100fe 0x112c14881d4851f 0x20409f807f06ce) (w 0x4fe037806d0df2 0x1a1c10d81991315 0x1d2433082b50333 0x1eaa148c6f9011a)))) (q (q (q (w 0xebc4dd836701de 0x12f41b345138a52 0xa422fec0ef0be3 0x121c28187a90a26) (w 0x4fc0a585fd0f56 0x1b40358125051e 0xa46037811f02b2 0x144e25184ad06cd)) (q (w 0x1e2c310c0f30da9 0x52c28987970522 0x1b40ac828f027e 0x47c092806b00de) (w 0x12e42598366823f 0x4fe046878a824b 0xa3e2898797024a 0x2a743cb83d70345))) (q (q (w 0x1eac14787490536 0xb4c30b88750e92 0x1b40ac86f9023e 0x2541d9411f80de) (w 0x85410b8051012b 0x3cc006814d0696 0x225409886910226 0x1fc08f806b02b2)) (q (w 0x51a148c06f024a 0x49414881210c42 0x1fc035806f02b2 0x1e5c45b85048523) (w 0x11dc09087a906ce 0x282090c48308de 0xeca108c3c50422 0x1eac29d821b012e)))))))) (q (q (q (q (q (q (q (w 0x8443cb808d012f 0x4e4021804f009a 0x48444a8691001a 0x1ac08f815900fe) (w 0x252046c11300de 0xe940504047808e 0x85c107804700a2 0x34046814d042a)) (q (w 0x225409886910226 0x1ac03781590242 0xa443c5807f023e 0x1e5c09f87aa811b) (w 0x48623788a0812b 0x144c2fe82910129 0x52a046c08d00de 0x11204ac875097a))) (q (q (w 0x51c4a0878b0232 0x25043c540458222 0x2543d58045024a 0x120c23b87a90f2e) (w 0x2340ea81110262 0x204035806d0df2 0x56408f812106ce 0x183413c404580de)) (q (w 0x1a44127823d0612 0x23402181c0811b 0x564088866f028a 0x2340cc81d4811b) (w 0x4941d783a70f16 0xd9c040806b090e 0x1bc0ac811f0242 0x1b402287490c2e)))) (q (q (q (w 0xea4050408d8df2 0x2563488043009a 0x52c0a68687021e 0x1d2430b808d0e02) (w 0x4841b38081008a 0x1bc03681590df2 0xc3a022c11f00d6 0x10c08f809d0a82)) (q (w 0x17f43d58a250e92 0x51407080dd007e 0x354348807b0296 0x11408e815900d6) (w 0x28943a4823d00de 0x5142fe80e10f56 0x47403781590296 0x1a4403d80dd007e))) (q (q (w 0x236035804501aa 0xa3c0a380e10fad 0xfc08e806f02b2 0x354348807b01ba) (w 0x1d24169806b008a 0x23443a87ab0c2e 0x1e2a022c06d0df2 0x121c0378125136e)) (q (w 0xd9a046c0450efa 0x44c0878687012a 0x5640a58701029a 0x185c046806b00de) (w 0x233a04ac6f900da 0x19843488589049e 0x1fc03d836703aa 0x1be430b80950102))))) (q (q (q (q (w 0x256035806f00da 0x454127812b119d 0xd9c0ea86910b12 0x1be4040807f00f6) (w 0x234035806f00da 0x1e5c4d58096813b 0x13c026878b0422 0xd9c34880f30086)) (q (w 0x44c08781d501c2 0x2740a58701029a 0x1bc03681590df2 0x234022877d00d6) (w 0x3cc4de878a8087 0xe941e280510f2e 0x85410780470142 0x21d43d581d505e6))) (q (q (w 0x8c3c540478df2 0x74414a80f3009b 0x11e37c8875008e 0x3cc3c580451161) (w 0x11c1b38113028e 0x1143be806f02b2 0x1b40218095011a 0x51c078804c808f)) (q (w 0x5640238691021e 0x23403580450efa 0x2fc093844e808b 0x1a441fb82970526) (w 0x1ec09d836703aa 0x11409e808100fe 0x1bc035808d0086 0x1ea2021c6f900da)))) (q (q (q (w 0x25a4238879712e2 0x1d2414682970266 0x56437c861703aa 0x1160a1807f0086) (w 0x21b40be85e703e9 0x8dc17687ab0aea 0x1ea43cb89710e92 0x114423889e30252)) (q (w 0x1df4069803f0086 0x178c37f404781aa 0x213422f87610f4a 0x1eac3d485730e92) (w 0x21f440c8a99122e 0x10dc02281d7008e 0x43c0ac86f906ce 0x2ec0a1808105a6))) (q (q (w 0x34c01f80d50efa 0x7cc1aa8390808b 0x7a414680a303aa 0x278c1e8813309ae) (w 0xe3c52381f4808f 0xb9448b86610d0e 0x1be44b887490c2e 0x13e01f804302b2)) (q (w 0x13c3d482bd1189 0x1df402280470f2e 0x56437c80d501a6 0x1fc040810f0086) (w 0x25c43be40458286 0x1463cb8481008f 0x3bc023406b93c6 0x20943d5806b06ce)))))) (q (q (q (q (q (w 0xfc3a487a90f2e 0x198415e845113c6 0x4b4097829b0cb2 0x1be4040807f008a) (w 0x116087804302b2 0x27c1c583a706cd 0x4b409781e90892 0x49402640478df2)) (q (w 0x1363be8159028e 0x27c3d4820f009d 0x11ec1c584850f2e 0x1df40ac8043009a) (w 0x1e5c1e88512809b 0x26404f805310be 0x4cc48b81e90e92 0x30406a80d3009a))) (q (q (w 0x1be40228147008e 0x116087804302b2 0x1982023c3c513c5 0x11943a4404d85d2) (w 0x14c0238797009a 0x10bc0978099013e 0x4f40a080b70326 0x56437c804501c2)) (q (w 0x17c2022c10f0086 0x246c3be40478892 0xd9c32c80ef007e 0x11c0a5808100fe) (w 0x18ca023c1590df2 0x2a0432c404d82aa 0x246c427803f090e 0x1eac02384810efa)))) (q (q (q (w 0x56437c804d05b6 0x12b40a5404788a2 0x11c3cb89e30102 0x2dc078812f0f16) (w 0x114087804302b2 0x278c0288366808f 0xfc04081490892 0x1fc15e87a90cb2)) (q (w 0x1be40ac810f028a 0x12bc1a987aa809b 0x3543be89710f2e 0xfc3d4804d025e) (w 0x121c03f8659057a 0x1be40238149028a 0x114087804302b2 0x11241c58366808f))) (q (q (w 0x27c05b83a7025e 0x1fc118814b028a 0x1be402387490cc2 0x114087804302b2) (w 0x1363ed878a808f 0x21c40b687bf0995 0x12ec3d5840307c2 0x1e9444c82a9009a)) (q (w 0xd9c1bd84870ec2 0x278c24287a90f2e 0x35404083670efa 0x1144224803f0182) (w 0x1f7c0968149028a 0x11402381930266 0x10e0218159021e 0x1a1c11b86170e01))))) (q (q (q (q (w 0x11e1248772808b 0x1e12026c89b0c31 0x10aa027c7930046 0x155c532405181b6) (w 0x297c3d1406b8ab6 0x1fec07c81b480db 0xb7c07180e7031a 0x1ee0d088451152)) (q (w 0x263a046c4a312d1 0x15d4445826903c6 0x27042b083f4812b 0x25e07880d5021e) (w 0x26624789731315 0x14b40d288070415 0x22ca04ec2e10406 0x4543ff409f906e))) (q (q (w 0xeb205bc5850962 0x8040e440bb830a 0x36e13a82730a02 0x11442c7875b0815) (w 0x9427586568223 0x4563fd8871080e 0x1f5c13a82011499 0x11cc103411d8482)) (q (w 0x49617388a6823f 0x49e1b68a1514dd 0xeca094ca290805 0x177a095c347094a) (w 0x8c3c3412d819a 0x1b9c376412f8f2a 0x47e21a811e8263 0x4ce3c680230efd)))) (q (q (q (w 0x101c1c183e102d9 0x177c0f281850806 0x4e62ba88710b2a 0x97209dc31d007d) (w 0xaa433d813d83c2 0x17e433088d2827f 0x1e220a0c15b0466 0x140c3c54143925a)) (q (w 0x51e1c289be828b 0xb5a0a4c29d1409 0x1bfa0a6ca8f1156 0x304088418d8a96) (w 0x4460c2876f0d6e 0x9620c9c2a70c59 0x114425f418d831a 0x7c01f4199915e))) (q (q (w 0x11ec2358008803f 0x7061528198836b 0x1f1a0e8ca590f41 0x35c13341d788fa) (w 0x12243f140d7849a 0x9cc023827683d3 0xa9436940478eca 0x1d9415481e683e7)) (q (w 0xeea0f3c0c7019e 0xb6c0f941f587de 0x80e42086fe83e7 0x1fe03f82f10295) (w 0x1fc2c3865913e9 0xc8203fc0d3021e 0x230a069c1b513c6 0x260c3c4410f8012))))))) (q (q (q (q (q (q (w 0x6d61cf87e88297 0x246412f89890d05 0xb6c3b281cf151e 0x82e32c803e840f) (w 0xc7a087c00d021d 0x1024017844f0172 0x83e2ce86268173 0x9043b288b51042)) (q (w 0x3c407986968423 0x85e16a823e842b 0xfa10dc351007d 0x12c440242318582) (w 0xcd43958804846f 0x8fe17a804909b2 0x233a127c4511209 0xa36160824b05ca))) (q (q (w 0x201207ac0f50141 0x23242428471010e 0x8dc083428f9012 0x167c04385230a42) (w 0xb242e286db051e 0x8de40488c90ae2 0x16d42a285730bcd 0x15c436d80d0851f)) (q (w 0x1f2c01f42918976 0xfa149c29b0582 0xa4439242958562 0xa5e16082788523) (w 0x172402685f9131a 0x9f4026c15b0db6 0x187419d85688563 0xb8c323864b0c46)))) (q (q (q (w 0x8042a481e30562 0x25ec3ea841b0082 0x1c7c38881e9083e 0x1c8c148871705ea) (w 0x1f541398725046e 0x106148871701d6 0x13406882b50ced 0x1c9424382ed0db6)) (q (w 0x202c40240418082 0x34630a803e809b 0x2a4211bc5f91319 0xa5c1884291897a) (w 0x12ac2334297861e 0x1ac2158c4dd09be 0xac20d2c1a5034e 0x254c38b42b1886a))) (q (q (w 0xf5415887150046 0x10438c85cb0092 0x8fa020c2f50e4a 0x1c5c0118715086a) (w 0x249a024c89f0ba6 0x4640ea42b180aa 0xbbc44b85391146 0x1af411e808111c2)) (q (w 0x12438c86db02a6 0x20ca08cc347077e 0x78c38f87110132 0x5a44dd848f0aea) (w 0xad6020802309e2 0xad615a80eb03d1 0x5b43fe83970e39 0x134426683810916))))) (q (q (q (q (w 0x1c44150815b0232 0xad438b84b90e3e 0x21640f285750726 0x12438c8041104a) (w 0x1094078868885af 0x3c621880df0c0a 0x6c35788fb06d9 0x1c540ad811900fa)) (q (w 0xfc15b848b01e2 0x216441281e505ae 0xd1c020871f0e22 0xe4c15a87170972) (w 0x28ba15bc0490e32 0x229c46c84e9018a 0x56c08c84d1099a 0x1c6c38e86e509c2))) (q (q (w 0x1c7c38880f10e2a 0xad438b84b9068e 0x10402487190726 0x9e613c89348233) (w 0xadc39187670232 0x1a2208cc2f50db6 0x10c404b88e70c0a 0x1c8c3b38278812f)) (q (w 0x1b6c04b871508b6 0xad438b84b905ea 0x114402487190726 0x8cc23140978232) (w 0x1d9c0f8885d05d2 0x116c160872302b6 0x114404b80f10e2a 0x1c5c1a384b90232)))) (q (q (q (w 0x1c6417a86db056a 0x201204bc3930092 0x93c29081199086 0x1f4c4b182f50ece) (w 0x9a42d882eb0e46 0x1040248719012e 0x4660b7811883e3 0xf8449080a91395)) (q (w 0x79431587fd0c1e 0x216445281e3062e 0x16a408c872308b6 0x25c38f871103e2) (w 0x14b429580490e32 0xa040e940a98082 0x266a0f8c94d0aa6 0x12438c845b0706))) (q (q (w 0x5b4372831a8467 0x93c119807c849f 0x14ac38f81a704e6 0x7940f885510b56) (w 0x13e4452845b10b2 0x1c64054848b0b4e 0x1f638880410092 0x25c03e81190e45)) (q (w 0x21143ab879080fb 0x116c42c88a503ca 0x169c03e81190e46 0x1c7c29680a90b56) (w 0x12438c809705ea 0xaaa03ec71d0082 0x18942758641025a 0x2a60f2838302da)))))) (w 0x7c6020871f1071 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150185501824687082370019671310342),(1,123706870472837),(2,1805979735667294212),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(10,16980287575),(11,2147663877),(13,32039928803546090067722260),(14,360305563516649477),(15,53332085735465),(17,712789),(19,88255274414892394825711620),(20,139649050722388),(21,1351821),(22,9335151498367663227076),(23,9003002018649834406021),(24,59927746158624),(28,151043193563002863555249766407),(29,1148517422661386385),(30,1139531666433941652),(31,1474612),(32,12953042984),(33,9866190948),(34,67102504229050576308150414),(35,3910988990995329368068),(36,15101075496),(38,9445872496305608556584),(39,138552828133500),(40,1098997070630109317),(45,12396648917279309037584),(51,56631425908743),(52,35737282355232),(53,77380292229231579166425248),(54,56080797704233),(56,140202833780944),(57,990906280989720749),(59,68723839295520),(61,4685950432912005832745),(62,968380030206517288),(63,77077212170041940662968465),(65,572010484829118496),(66,21103644601263457654040081686669410348),(67,140204712845519),(68,1148541614803132566),(70,137454054760658),(71,13503588686185123004494),(72,4685950432364330491944),(73,1013430876867526816),(74,2576175536713696800435846708215861),(75,13893115944),(76,69825901371479),(77,68010268689594547740885152),(78,69825900986415),(79,1787965339506835479),(84,11419342035485515531155780075334614048573573537850),(85,981902929958592674),(86,69826438160422),(87,155037179535383),(88,2089330851418605121782333638516740),(89,50583642480708),(90,563017030409134125),(91,77077138554231571340345476),(92,340322912878049595222113151707322227269766),(93,37782843027600637939752982),(94,4685936918816468164630),(104,9002857885867223064628),(105,8302030241950000758918),(107,9002970478057132163219),(109,37480611406061045452939286),(111,118211795656837),(114,20771439044079435365527062735395242030),(118,47834393460768),(119,17114554581),(120,8191322759758202970152),(122,529901207450737291282978316430),(126,4612176961917619044372),(131,9408947485158948569250),(132,10404378035472652779547),(134,37936372719621),(135,981900731069595794),(136,534854476883351220476549963817),(138,37782326446714477592543252),(139,9408839394919600980130),(140,1139528917050728488),(142,2150190453584585937943940529537028),(143,123709353992340),(144,986405429000274068),(145,224307217989731),(146,32040260898990309553471508),(147,67798659881706363680014104443079622673),(148,20771337580031890126993015319470374932),(149,8781663607213365256334),(150,50583239565348),(151,139652339761278),(152,14363033763),(153,14363033702),(156,21104029996757092699800494826993295380),(157,77380587633839737316589620),(158,490925348289355796),(159,572025875709927444),(160,990898032773185684),(161,139103255052384),(162,16980295780),(163,4021768548371941965830),(164,46733606740021),(165,123159665090646),(166,122106193731489567057715232),(180,572025878663061551),(181,1013430876934512785),(182,269902968788186869195566759980),(183,16980222145),(184,1148541614803321039),(185,454899300049461268),(186,68726255427661),(187,959356339216719933),(189,140200619008163),(192,463926289976598566),(195,454917444138770437),(198,4612172442925298786324),(199,14315123789751604518916),(201,123617277219031559224901678),(202,11544076420),(203,8275485590898055752009130818682912),(204,65289853135170858488602665),(209,1013431976244936864),(210,262474421304599456974683562005),(212,10847144907794660253702),(213,4058770141607484596265),(215,49267047950581860596768774),(216,56631627382820),(218,274854728797776962301364633666),(219,22542538678277),(221,15089828501748629897236),(223,26391030702085),(224,65289853135170858824146985),(226,2150158271677774314969489882955825),(227,297273313494040598),(228,37480611406061045989883941),(231,572025876515348512),(232,9371954865036054929461),(233,314470321470415540720478142508),(234,102266259734690),(235,9445872500154570506385),(241,563017030140936269),(243,309517049491786097645614063637),(244,53332421566486),(245,69826370846779),(246,9002839869819446468756),(247,116561924366468),(248,7120726972767005933608),(249,572025876515299369),(250,1098998720098902164),(251,119860794368040),(252,9076798001586788524070),(254,1153027620231151761),(255,76471679389625042964070560),(257,4612172462716843630628),(259,314474552821442132317919584288),(261,103915527094324),(262,4095636594410358423596),(263,262463237744585288282276175893),(264,37782842842948655171092521),(265,626471413061253009550160543838),(266,968379483135443008),(267,1751958533525987372),(268,5838733332),(269,1148557007630123060),(272,77380587498748243787415740),(273,27490945146916),(275,56631627472937),(276,14610384306913283522592),(279,9408852910117939150934),(280,12953559092),(282,936844940499099784),(283,1148524020469547170),(285,95118494408840),(287,9445746394417000357928),(290,30528476340580330452099078),(296,60480052076566),(303,2751725575),(308,69827377741886),(309,7181320242),(310,572024229395554366),(311,140204712566957),(322,108312969494662),(323,262474118076930293647676858374),(324,11510563229636218303248627131739254389726381391876),(326,137451907014837),(327,5192928282312582728862953171296348),(328,9408771827179080302737),(329,12953559125),(330,959382182504931380),(331,1153027620231053472),(344,15089819494548771053575),(345,869298643609600052),(346,869248060235563048),(349,1139514621721690274),(350,139100905914530),(353,139101174472756),(355,1153060607593291949),(358,633901772974204035648227377238),(360,463926291520200745),(373,69825297276990),(375,936845489315389480),(380,292763115857453076),(381,563017027993190445),(393,67103352950395507508256809),(394,80273342496835),(395,69825297096763),(396,262474421489161483201370275844),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(405,1459212463857246212),(406,56631627194409),(408,1148557009174118615),(409,963876435008340009),(411,1103494072113733764),(414,56631426146311),(415,56631157776391),(416,12027772588649064611918),(417,1468229558850871302),(418,139103052791904),(423,1013431976714764433),(425,69827377741889),(427,262463237744544753136515039236),(429,14905446628855839596585),(430,1842020080779714564),(432,122408425186410819356295234),(433,563009333827764284),(436,499956189325934614),(437,105561505751093),(438,15053020595190753755202),(439,1071986468787331217),(440,923326993851793540),(442,932334193106534532),(443,986377388634980484),(444,119860593524899),(447,53332622811168),(449,68727664648261),(452,68726724976693),(454,9002984002601856114836),(458,51682885640271),(464,141295700901952),(465,119688342092277903713206338),(469,2535541388632694783153534759567392),(472,138554371571884),(474,563003284097843253),(478,1013430876934627488),(480,1842008535035191302),(484,77380587521265141069561909),(489,923334691372802184),(494,495452590437032015),(495,68723436593188),(497,50583239294995),(501,14351972260597132320786),(510,17614360282423148789742580150055354372),(511,46732801286149),(517,990910679573102740),(518,262463238002880245957528911894),(519,4686022494356817854511),(520,14462814863972964352041),(521,9261364524272049627284),(523,69825901289542),(528,454917441991213061),(530,999917878962077846),(532,963876435814367318),(534,1787965340110962692),(542,1148541614937571473),(543,56631627014151),(545,32038674262801896899411984),(546,4161232934),(549,137453853434069),(550,628941247698974383220416757902),(553,123314344747336099095494722),(560,8214690355266556165292224770646037),(563,1013431426489106472),(566,6308978775),(575,2150190453584585924434242635489284),(586,572025877991931983),(588,60480052314153),(590,103912372183072),(591,117107988676660),(602,139642339319848),(603,77380661366789332052598982),(607,4612140932571314167849),(611,477438192128532521),(612,69823015378970),(621,16980385894),(625,8523595835),(627,1148541614467727558),(630,29139809861637),(632,68175560081448),(639,9335065933273479381197),(643,5838544903),(646,7181492262),(648,14905541226988472623148),(650,32039854985043497655132164),(653,1769950940997263366),(654,1639370194458083372),(655,7181082665),(658,117661972824128),(659,1648386740299874350),(663,571992890025566240),(664,436884902009708561),(665,1823994134176776196),(670,12027628455864977121286),(671,1013431976714698945),(684,1103503968993730758),(687,1153061699252314182),(691,999917878962077875),(699,68725852823612),(707,1148517422460141730),(716,8302021240249244057760),(717,1004420928631717972),(718,982956430162043181591093911573),(720,9445881505696973373481),(721,46733271146546),(733,1153061708313116862),(734,1769950938648330244),(746,572017632728301606),(747,1751936540138848260),(748,69827176546369),(749,1751958533056086060),(750,1787965337157812228),(752,1769972931565568044),(754,1842008532686258180),(756,3252489),(757,3318025),(758,1013431426019229760),(759,1148541614937571541),(761,563003284902903825),(762,572024229395554336),(763,131398552559657),(765,9445602264933327044753),(767,3350799),(768,68726255394893),(769,7181475876),(770,122060287959175),(771,68725651152941),(772,1153045214162190541),(775,3318043),(776,3350811),(779,106115691282594),(783,16949421718935311118204895954779389956),(785,14499618272979467206722),(786,14794766178158820032578),(787,1783483730447679532),(788,14942340130748496445506),(789,1819512527466643500),(790,1842030525603495980),(796,69827377872990),(798,8117490733720645304465),(802,3350845),(804,140204712829133),(806,6912925703),(808,986405427121127564),(809,3252549),(810,140204712845487),(813,55528894308372),(815,3252551),(817,14757800630218742456338),(818,15052948535398095282194),(819,14610298737421724516418),(820,56631627259945),(821,562985690569449504),(822,123709488275637),(826,463926291318824992),(828,56631426015279),(830,1013431426489106595),(831,3318111),(832,2576175536713659888930002244747324),(834,80273342496875),(836,80273342496808),(837,463924644199129120),(839,56629211316271),(840,80273342496868),(841,954843394345042004),(842,106113610686599),(843,864771401797632064),(844,1134987379439861884),(845,990910679573176467),(846,1143994578694602878),(847,16912310364),(848,140204712845502),(851,963850593599782998),(854,80273342496870),(857,1008886589873487968),(858,292768064733552672),(860,2150190453584585924434242635448324),(861,1098995419416125492),(865,68723839180817),(872,1148538315999994054),(876,26391030824977),(878,454892702778163205),(880,56627600588807),(882,55531511914501),(884,139103322169537),(885,9445746397715736567953),(889,1153061705090981983),(891,8275532635339926829490472726577196),(893,140754468692149),(895,563017030878896181),(897,959348643239854120),(898,1139534415548579985),(900,5839044627),(905,2150098844208105591415721020260358),(912,140202162528418),(917,1153045214162182304),(924,68726054076475),(935,123709488275664),(939,4094124070),(943,130299040931908),(946,67),(948,8389484636),(950,60480052248614),(955,9002839869819446263940),(961,1819512527936544812),(968,32038895677780574549164076),(974,626465669888513292906875330623),(979,68726724984883),(983,52232909922372),(987,1135026966690889852),(989,69827377619015),(991,69827377635407),(992,46732801212438),(993,10805051408),(994,7674638263316085088392),(997,5704745013),(998,76473561092631299206955168),(999,56629546786838),(1000,1153061708313116883),(1003,4161183766),(1004,954843394345042007),(1006,9408947486809692553366),(1008,1134995625105686592),(1010,4686035980413802225696),(1011,1148557009576755393),(1012,262472306053458114634320543810),(1013,17114456257),(1014,16980295843),(1015,99515802632232),(1016,38387195225429858958237718),(1017,1139529467276443853),(1018,9445881522748867059900),(1019,117110337872035),(1020,139102516682914),(1021,3557064724),(1022,262470492037476332793191841836),(1023,968383332164452484),(1024,1824004582758588422),(1025,391858250309730311),(1026,119860593524776),(1027,6912614447),(1029,140754468577468),(1030,1139540463198052540),(1031,118761551667347),(1032,563000535318634528),(1033,14462814842529937571886),(1034,1148553159339679906),(1035,69825498669118),(1038,46733808001044),(1039,35737282281494),(1040,4026966036),(1041,118761551667348),(1042,69827377725500),(1043,122604070322241),(1044,69823350833184),(1045,69823350849574),(1046,12818202662),(1047,572010484829143110),(1048,314474552821518694062750154812),(1049,274854729019115366590001463342),(1050,1153045214564901024),(1051,3557031941),(1052,4685950410921437724716),(1053,5838635016),(1054,4026966052),(1055,140754602934447),(1057,16980336855),(1058,4161183782),(1059,52232909922324),(1060,140752589643984),(1061,8523227183),(1062,563000536660975669),(1064,562985691106377760),(1065,981902380739707084),(1066,69825498636358),(1067,17593662578695),(1068,69827377856604),(1069,68725181521973),(1072,1148539963320828054),(1073,53329065590801),(1075,38387896237737305700835372),(1077,50583239688245),(1078,5704687652),(1079,3099395315890183536646),(1080,563009333223923732),(1081,68726725247027),(1082,140200551743650),(1083,563009333223759925),(1084,563003285440069692),(1085,14361993256),(1087,46732801359908),(1088,1004420927289540672),(1089,454896551270432809),(1090,5704802357),(1091,6308945939),(1093,69827377405997),(1094,9999482902),(1095,3557081110),(1096,67623992074276),(1097,29139205685253),(1100,563000534983155732),(1102,1144031959606616104),(1103,15101255873),(1106,563017030140862524),(1108,56628405936150),(1110,563000534983155748),(1113,218257487486980),(1114,562979093835259945),(1116,572013781887393833),(1117,1013428126947508360),(1118,37782953708079374922121269),(1120,53330676203540),(1123,4685932413567103205380),(1125,9445746394417134698656),(1126,123709823819969),(1128,1010196854899879905402200621122),(1130,9408852906269715513494),(1131,1153045214564942039),(1132,463926293533294599),(1133,141302344679488),(1134,9408965512753543241791),(1135,56631627399206),(1136,1071978770998018193),(1137,69827377872958),(1138,77380661402821425928437922),(1139,120960776315013),(1140,60480052543529),(1142,15101239489),(1143,123153825849411),(1144,60480052568105),(1145,14363033700),(1146,53881573187643),(1147,8187830325),(1148,8302034753247350743200),(1150,1153061707440578750),(1151,5838782483),(1152,14429888659),(1153,4496728105),(1156,6912761897),(1157,1153061708313141438),(1158,490942942623146004),(1159,91880170278820815613009925),(1160,14227628085),(1161,69823350931504),(1162,572010485097603104),(1164,507923),(1166,1153061709319692478),(1167,9445881522747390746814),(1170,37480611392548597437677612),(1171,1842018981268160520),(1172,140204712845505),(1173,8302034751047790231645),(1175,1098999269854716051),(1176,9076798002144061571207),(1178,140750441873570),(1179,999917878962151559),(1180,56631426072617),(1181,9003002018649834406069),(1182,1148536666665402575),(1183,5838979125),(1185,139102651064525),(1186,55529364168745),(1187,74357129229057803783684231),(1188,936845490254913669),(1190,563017029335531597),(1191,15101255815),(1192,1148524020469465248),(1193,1153061707440644256),(1194,1842018981268070406),(1195,16980295782),(1196,53329065574417),(1197,14905541226988338266156),(1199,292763115857379348),(1200,9445804952206936891567),(1202,1013431976446263501),(1203,69823350849558),(1205,38085074315869460290175015),(1206,68725584339012),(1207,120960709206197),(1210,122604069830694),(1211,53330676531245),(1212,572024227247915055),(1214,68725651284027),(1215,9408965508355497582782),(1216,69827176046639),(1221,6308945958),(1222,140200686092464),(1223,314468809833471633322033012780),(1224,864794494696194196),(1226,1148541612991152304),(1230,55531578957860),(1232,563000534513369133),(1233,35736879546385),(1234,9408852905719624155286),(1235,59380540940324),(1236,123709890871459),(1239,32947139744644019507281964),(1241,32039854998555396720312336),(1242,9261373532570748764310),(1244,631423777755100336306609701014),(1245,572025879535558743),(1247,3099395315889445421062),(1248,1108007568553975958),(1249,25389877416323669033009156),(1251,423386198426525717),(1252,1153045214564819104),(1253,563003285440184340),(1254,1148557008100319422),(1255,9445881514501254865094),(1257,56629546958889),(1258,9445881507354093674656),(1259,69826370871318),(1260,1148555360443572417),(1263,572010485164728385),(1264,1153045214430666912),(1267,139103322153153),(1268,50583239565331),(1269,53330676514864),(1270,59380540940356),(1271,184724061036560),(1273,20605184100368234123130393486312914948),(1275,14757823148216879308818),(1278,14905446628855168466976),(1281,2576128491667288936085707345477676),(1283,53327656263688),(1285,1008926177124515936),(1286,262470492037476332790507159556),(1287,60480052051990),(1288,69825297129531),(1290,119687567288493311217205314),(1293,56629010014249),(1294,56628070391816),(1295,56631157776425),(1297,68723436593172),(1298,69823350874134),(1299,53330676531248),(1300,2535563671855448907461402672087084),(1302,15089914069593136472110),(1307,1153061708313141311),(1308,2555846079644937008643969332379670),(1309,69824827367477),(1310,12818505781),(1311,2150190453584585937947240675246101),(1312,32038969451239472898433028),(1314,222855202075917003446466691076),(1317,572024229798355023),(1320,121510330744965),(1321,37480611406062145702838309),(1328,56630687735849),(1332,1515573),(1334,1153061706232332450),(1336,35736879530001),(1339,47831507533831),(1340,2150158270771006118239079124811820),(1345,238718270792957957),(1346,1783483729977917484),(1348,1139532216055480360),(1355,436884902143975441),(1358,53330676531260),(1360,69825095983126),(1361,69822545518633),(1362,53332152754193),(1369,1153061699789250623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc0f880a910d5 0x238c248848b03ca 0x15d442c8639114a 0x1f408c872308b6) (w 0x25c17a871f0e22 0x21ec02080490e32 0x78c18b87fc80fb 0x1c4438b889d02d2)) (q (w 0x16540f285a50e3e 0x2a602085750b22 0x201208cc98f04d1 0x56c090856f071a) (w 0x74c150803f093e 0x181438e84e10682 0x188c32e8119090e 0x10438f871102da))) (q (q (w 0x10540f2829b012e 0x1f438a843107da 0x5b428c871a82db 0x1c642c885950152) (w 0x2a602085750092 0x1784338815313dd 0x133426583170412 0x1c7c24588170c72)) (q (w 0x1c642c8859503ca 0x5b602085750092 0x2a43df84910995 0x104024871902da) (w 0x1af411e82ee8153 0x12438c83cb02a6 0x15d4525871c82db 0x74e02487190082)))) (q (q (q (w 0x354497855b017d 0x19441628074817f 0x1d61b9815b0242 0x41407f80591165) (w 0x1af40a980750182 0x44c05f86890d2a 0x11540e9866707de 0x56c38f845d0e22)) (q (w 0x2a422880490e32 0x113203ac07d0e2a 0x14c1ac804b0692 0x1a240608617020a) (w 0x1a6c411807302da 0x1d440283cb065e 0x56c02085a50db6 0x1c5405484510092))) (q (q (w 0x2232025c09700fa 0x114434d882302da 0x1ce03e87150152 0xfc262813f0231) (w 0x115406080dd01fe 0x121c04a407588ba 0x155c2b7844b007e 0x1cc402807503ea)) (q (w 0x1c7c388804b01c2 0x1c640e984550082 0x1f438a80a90092 0xad438b404b812e) (w 0x10c4473804a80e7 0x2a422881d300e6 0x1f438a80490e32 0x12cc30280b88093))))) (q (q (q (q (w 0x250c01e88050b02 0x15ac38b83ed0862 0x1b6c39184f11512 0x25c03e80490e2a) (w 0x12e3f285108093 0xfa039c02309e1 0x37401f40758cda 0x14dc4b085b680fb)) (q (w 0x1af40fb82ee812b 0x25e38885dd00b2 0x2012054c2a51131 0x93401f40b98972) (w 0x257c53c8258817f 0x35617e830103f6 0x1e0206ec4550999 0xb1a089c7b5002a))) (q (q (w 0x287c03941198b9e 0x162c1ea853f090e 0x50c011847d0efe 0x8c3bf84150132) (w 0x275c27d80ac8133 0x105420b80990a4a 0x266011877f01d6 0xc0437f81d91121)) (q (w 0xfa018c2a30062 0x64401f413f8596 0x646130803e82db 0xfa0e9c265007d) (w 0xafc01f41f184c6 0x7de133803e83eb 0xfa119c337007d 0x15b401f40d981b2)))) (q (q (q (w 0x93e2b7803e849b 0xfa125c24b007d 0xb3c01f42618572 0x7b60f6803e84c7) (w 0xfa132c2bb007d 0x9bc01f42679202 0x9ce4c8803e84df 0xfa13cc96f007d)) (q (w 0x37c01f42818fde 0xee01d803e81bf 0xfa15ac6fb007d 0x1fdc01f42b78b0e) (w 0xaee3bb803e8573 0xfa06bc0d7007d 0x1fc01f42bf859a 0x52e0a5803e80ff))) (q (q (w 0xfa160c93b007d 0x3c401f428d851a 0xca440e86dc807f 0x29a4159899481e3) (w 0x1bb408382390396 0x41e13d84a70ae2 0xafa0e5c5d10791 0x72e0b181cb0ba2)) (q (w 0x15d42d781b504d1 0xace199830e836b 0x1c5c0b182310ba6 0x29a449a42bf85a6) (w 0x6d415f86f10ba6 0x1e3c260845708be 0x1de40e5804f0eb2 0x1a34065842c857f)))))) (q (q (q (q (q (w 0x253424b84070aa2 0x1ce2162c35f0706 0x18fc37b82ab09ca 0x11c07388b312aa) (w 0xf8442380b30196 0xbd426082c5036a 0x79438b87590f1e 0xe7c15f859510b2)) (q (w 0x15d43bc85af04d2 0x4e2059c1cb009e 0xe7c059884503ce 0x1d643c785af04d2) (w 0x15d415f85950e2e 0x2ce3bc81cb009e 0x174c09cca690619 0x1e3c05982d31072))) (q (q (w 0x21640f2829b02c6 0x13c2ba82bf0b2a 0x22cc08040b38396 0x1bc413e8236857f) (w 0x9f614d80b3025e 0x9f43c782f50f21 0xb1638b819b03ca 0x79c3fd81831165)) (q (w 0x72c0278759058a 0x1c5c0cd86270ef2 0x79e13e81e50f1e 0x66c0f387d70f21) (w 0x9f438b878f05ea 0x190c155419b83ca 0x154420180e71002 0x66c422827104ee)))) (q (q (q (w 0x1de43ac82f503ca 0x6843c6419b84fa 0x66c439827103cf 0x66e38b81cb009e) (w 0x1c5a044c0e10111 0x22413b427d83ce 0x4bc0cd845104fa 0x218411b40898166)) (q (w 0x4bc0b186f1095e 0x66e11880e10166 0x15e439c83fb0b29 0x67c2f283570246) (w 0x33c06388b5128a 0x9044228a1b1042 0x66c0f38276818f 0x1d643c78089018e))) (q (q (w 0x1c5c3bc81cb009e 0x1c5c0b182b28113 0xb4c059812f0b96 0x4e2063c2310112) (w 0x22416980c70526 0x58c059812f0b96 0x211c3f440898ef2 0x9d45518a408167)) (q (w 0x32454140c78482 0x211416f80c6819f 0x1ff2063c18302fe 0xa7c0c941238c02) (w 0x29441a385588273 0xfb421888e700a2 0x1284235843c80a3 0xfb4218893c82c7))))) (q (q (q (q (w 0x64e25785ee8307 0xaea0cdc3d50e9d 0x67e2e984dd060a 0x253c0ae80d30125) (w 0x1dfc189871481a7 0x174c2e387430f0e 0xf54254815d1196 0x5744e441cb8866)) (q (w 0x6840568a0e83cf 0x1de4075877f015b 0x166c08b42378e2a 0x1dea13ec7870dda) (w 0x1c540f9801f0396 0x199a0e5c237082a 0x32407b85dd06fe 0x21c448681148527))) (q (q (w 0x283c46e8276822b 0x235427380e10ac6 0xace2198571094e 0x236c2ca815d1255) (w 0x17b409b812a858b 0xf5416288d71196 0x34429485a90536 0x38410a8a0f04ee)) (q (w 0x12a421285670ab2 0x1cfc159875300f6 0x10cc13d81a10e9a 0xd1c1ea80d28257) (w 0x72069c6e30256 0x7611680790772 0x1ff203cc3870a39 0x15c0dc412b8bea)))) (q (q (q (w 0x814104884480af 0xe240c28078826f 0xc3a03cc1bd07be 0x1724176815b0852) (w 0x6c406181468373 0x138443f84ef0ff6 0x14dc0dc41478482 0x6e653485fa8363)) (q (w 0xa4a0a5c4c10295 0xedc3c980c308aa 0x1b24164895910c6 0x1c5c3ac878f0372) (w 0x13340a58a690616 0x17242dd8487099e 0xa5a0a5c71704be 0x1724176814b029e))) (q (q (w 0x1e242e4890a8297 0x1c5a0a5c2ed0296 0x6c40a581b98666 0x50a0a5c7450372) (w 0xfbc08741b188ea 0x1fc4463410f87e2 0x123c075898b10aa 0x2b20dec0c90373)) (q (w 0x281c00940ad81d6 0x133c2f98a148413 0x636152818c842b 0x6ee0dd8a770781) (w 0x3ac16d83690bb1 0x68a149c0730aea 0x12c17e41a387aa 0x8fe2e9823e8097))))))) (q (q (q (q (q (q (w 0x23e214bc5c711f9 0xace23b84ad02ba 0x20141e7882712c9 0x1c5c03985750566) (w 0x8fe11f870f0336 0x57411f84a30345 0x68c0c987248347 0x64e21a82b308ce)) (q (w 0x3920d1c46d1065 0x12438789df0526 0x26ec388871f0f76 0x1c6424781e302d2) (w 0x39603985750326 0x55414980831065 0x5a44dd87110e3e 0x1cc2ba848f03c6))) (q (q (w 0xa4e024870e847f 0x39441783e5047e 0x133a072c1930e32 0x1c3c0aa848d072a) (w 0x64c38c80e50082 0x40c01b85e4847f 0xdb4075841f002e 0x221c266837f08aa)) (q (w 0x55403987110e3e 0x1c6407280410e1e 0x7da01bc23f0326 0x17a09fc13f02da) (w 0x1e0c3fe85eb0be6 0x17a402f416d82aa 0x1b0c408845d142a 0x71c40f80ed02da)))) (q (q (q (w 0x1c7c00b81030a0e 0x55403983f90e22 0x8fc07280410e1e 0x64c38c80370912) (w 0xedc116403781d6 0x39616a870e80e7 0x5c05283fd0e35 0x24c438e80e10d12)) (q (w 0x1c4438f80511382 0xdc38b843107da 0xdfc03981c480a3 0x14424380dd099e) (w 0xc407285db0c5e 0x5541da830103f6 0x1042b8870f054a 0x1c64388871f0e4a))) (q (q (w 0x10601b87170326 0x11540ee81cf0255 0x5544bc830108ba 0x15d415288250dfe) (w 0x1ce24580dc80a3 0x1c6402080510525 0x10638f87110326 0x2e2028c1370b5d)) (q (w 0x120431e40a58966 0x1c5c24082788173 0x2ac01f40e5806e 0x1c5c36d80e5014a) (w 0x9e201fc041006e 0xdc38b803f08de 0x120c391403f8082 0x18143814041807e))))) (q (q (q (q (w 0x10401e802f014a 0x1c8c2b584310fe6 0xdc38b83ed007e 0xde25488d6805f) (w 0x152c14d85a304c5 0xda01fc5ad0426 0x33406a40378b9a 0x20f2020c29b04c6)) (q (w 0x3f409640a583b2 0x1ad417e40e5819a 0x151c32e834081db 0x3f60f585af0bc2) (w 0x6a095c52d11c5 0x21e200dc40706fa 0x116c1528877117a 0x202c04a82bc825b))) (q (q (w 0xd0204ac3cb0a42 0x5b632e86a90a4e 0x177410d82290e45 0x49446c80cd018a) (w 0x1c7427086750dca 0x1c6c38886db0e3e 0x1c54024870f02aa 0x7145134193805e)) (q (w 0x25f41b081c78a22 0x245426881751022 0x7ae0aa84cd0922 0x154081843f0e39) (w 0x1c7c1d189b30bba 0x55448a871b0e22 0xbc38a80490e1e 0x153427942138922)))) (q (q (q (w 0x84c19383810802 0x1c8c131827302fa 0x30406680c503d6 0x1b9409284cd09a2) (w 0x1c7c22881930e4a 0x1c3c0aa871b0e22 0x5f601787150092 0x56435e83b90425)) (q (w 0x98c139802b026a 0x1c8c06080cd018a 0x1b9409284cd09a2 0x1c6c388871f03d6) (w 0x5f4024870f02aa 0xaba062c02f0e2a 0x19144f581030072 0x27cc22981c500aa))) (q (q (w 0x4d40ac86bd076e 0x30406582730056 0x1c3c0aa87110e3e 0x116c391826308b2) (w 0x145201cc02f0e2a 0x1c5422c87110e3e 0x148401f4055805e 0x1c541c98399100a)) (q (w 0x16402a403f805e 0x3fc082803f1366 0x1c4438f824d0072 0x1c8c22c8155122a) (w 0x1c542618a1108b6 0x71a01cc70f005e 0x17ac288403f8c52 0xe641db85b300be)))))) (q (q (q (q (q (w 0x5cc0788033007e 0xe406687c1020a 0x1c4438f84c31422 0x1c3c0aa89150e36) (w 0xe6017871508b2 0x17c2888a971459 0x5cc07880d50066 0x245406687c1020a)) (q (w 0x246404b403f82aa 0x1c7c2888a27043a 0x15425a897680ab 0x169407f81050066) (w 0xe8c2f4803f04ce 0x133c248836108a6 0x116c39188430072 0x31422c815502fa))) (q (q (w 0x1c5438d80490e1e 0xce38f8711005e 0x4d40ac82b10d79 0x32c4f982730056) (w 0x17a401f80330182 0xd841d184530082 0x210c01c84cf0922 0x31422d84590e46)) (q (w 0x1c6c388871f122a 0x1c54024870f02aa 0x132015c17d005e 0x195404385c1057a) (w 0x64c22d87231086 0x1c5436d802b0e4a 0x11f401b402b805e 0xe601587190067)))) (q (q (q (w 0xa0414d827b03e1 0x15642b3884d104a 0x24c228846b0136 0x1c94254894f02ba) (w 0x1c3c01787150db6 0x1c641ea84330092 0xe601c87230056 0xfe0558535096d)) (q (w 0x135423d846b100a 0xf5401c84a70b8e 0x1b6c01587190866 0xe62c1828c8057) (w 0x1c5c01780230e29 0x12a427f402b8056 0x8c00a8786805f 0x2762020c89f0f2a))) (q (q (w 0x15fc23e87e70aaa 0x26404440498082 0x1264f386e90092 0xa3a026c2e100a1) (w 0x39c2eb405188a2 0x222c4ad405581c6 0xfcc046405985c2 0x192411785ee80bf)) (q (w 0x12743a2409788ea 0x27b44ab409b8092 0x20341108517064a 0x278421a814f0136) (w 0x1e542e684750f16 0x26042974097812e 0x18a41b6804b0272 0x15d40ab85f300e6))))) (q (q (q (q (w 0xec3e282b68097 0x25143cb409b846a 0x3560c28202818b 0x1b1a078c39f0419) (w 0x1b2a092c6c90046 0xe0c4f6413582aa 0x131c00f41398a32 0x1a1421986b302af)) (q (w 0x7a0b9c691082a 0x75c032417d8cd2 0x5cc2e683d51176 0x1ab420a817d0d66) (w 0x274a032c02b0d22 0x34c3ce80650672 0x1ab40be86b30092 0x1960158691082a))) (q (q (w 0x66c1ea802f03dd 0x1940b9817d0d66 0x1ab420a802b0d22 0x196168801e805f) (w 0x6bc316824700cd 0x237c0c3836d0162 0x5d42708181044e 0xc54342896d0d22)) (q (w 0x105435681a1064a 0xac0cd8693063e 0x34e1d7867c8163 0xc0c0cf89e10a8a) (w 0xaec0fb827b060e 0x40c41d814f0182 0x10d41ea80eb02f2 0x1bac069816a82e7)))) (q (q (q (w 0x1aea069c5d306de 0x17400980d304f6 0xec405d823302e6 0x4c419784350d22) (w 0xa1401583150d0a 0x3ac2c5831f039a 0x2c434c40d38d4e 0x34c34c40b1805e)) (q (w 0xde2069c0b10092 0x57421a8599077a 0x5dc1ea882508a2 0xcbc18f80d30dc6) (w 0x19f40bd82968263 0xde2069c0d3063e 0x34c2f781710942 0x34e21a832f063e))) (q (q (w 0x1a7409880150e0d 0xc7c05886a701a6 0x2c605886a70fb2 0xc9435680650055) (w 0x19605886b30d22 0x15dc06e40d38fb2 0x4c616886fc81bb 0x8cc03e823103ed)) (q (w 0x5e414283250262 0x34c1978691063e 0x17d403980848263 0x2382039c575091e) (w 0xde41a684bd0a6a 0x4c039870b01de 0xbf40ee81fb0a32 0x5dc4f583630a62)))))))) (q (q (q (q (q (q (q (w 0xc5434280150d32 0xcbc0328691064a 0x2c4359815501a6 0xac18f81310dc6) (w 0x1a6401787ec80cb 0x21600a869880e7 0x21435384310059 0xc8c34c80650ad6)) (q (w 0x614015402d80e6 0xb40178852810b 0x1cc1ba837106ee 0x8c089402d8d32) (w 0x1ce0078072805f 0x8ba058c24f01ad 0x12e449b40d3894e 0x44e0a8813481af))) (q (q (w 0x2752098c15f0d29 0x93c16041358b8e 0x26600a809882d7 0x20ca0b8c509135d) (w 0x56c02241738a16 0x1fe007807e808b 0x1aa0bbc57512f1 0x138446c406b82b6)) (q (w 0x446088819882f3 0xbf20bdc01f0055 0x1aa0bec2ff081a 0x14b4207406b8c2e) (w 0x154c1f486b88327 0x115441282a104a6 0x64e2ba81930c52 0x1a4435686750245)))) (q (q (q (w 0x1334268848d0912 0xc540aa897d1022 0xb419182950d0a 0x269a091c6b300ca) (w 0x1a44016818501ca 0x16a072c02b0d5a 0x21bc329805d0ce6 0x1ab416886e10656)) (q (w 0x4440c285190b1e 0x13b421886910332 0xac01680e50d26 0x153c2c784ee80b7) (w 0x2ea088c25b04ba 0x1a1418a865b01ee 0x67e348805b005a 0x4e42708a4b0325))) (q (q (w 0xa843158575050e 0x2084100896b006a 0xc5407d87d7111e 0x1fec0c4818b0d0a) (w 0x1a4402d819f005a 0x1a7402c88e2806b 0xa84313898d026e 0x208445985330536)) (q (w 0x1a1418a80e701c6 0x62c0a98013047a 0x40402d87fb0312 0xb434b8691006a) (w 0x165421d8662806b 0x69c2bc8739000a 0x62435684e1023a 0x10543428315107a))))) (q (q (q (q (w 0x223c06180c901ca 0x1a4402d803501ee 0x4743564005805a 0x3dc00282a90542) (w 0x16c01a80c90186 0x160168685062a 0xeac061845d1419 0x5e434584210002)) (q (w 0x7ec06e86ad09c2 0xa943488301153a 0x1a1418a800502aa 0x66c3594005805a) (w 0x160728693000a 0x5c4000833f10cd 0x1a740bb84951406 0x90c0ae89e10b8e))) (q (q (w 0x7842c683870aa2 0x2a40c6825904ba 0xa9423b840b0182 0x1a1418a88ed0d2e) (w 0x14353802d00ca 0x1451e86a6806b 0xd621a803480b3 0xac009805d0411)) (q (w 0x16444c829b03fa 0x1b64009405b805a 0xc3c0fe821d0056 0x1640ad829b04aa) (w 0x16601a86b300b6 0x24fc08e861f111d 0x78434884bf01d6 0x16542cb85490af2)))) (q (q (q (w 0x3240618059115a 0xb4342831500b6 0xd435980050d4e 0x16e042869080b3) (w 0x200a042c1110059 0x44612b82450aa2 0x13d410e8057137d 0x44414d858f131a)) (q (w 0x1a4404280c30056 0x172402c845d00b6 0x14353802d07f2 0x1fea02bc0350d66) (w 0x5a444586270b3a 0x1a1434b80570d3a 0x1a9c01683df062a 0x16601a86b3000a))) (q (q (w 0x1a7402c81bd0ff5 0xd4359869700ae 0x6e202cc0050d4e 0x15c34e86910316) (w 0xd435980050d4e 0x15c0c2869080af 0x8a202bc69700b2 0x14cc2ee835b00f2)) (q (w 0x13b435287130186 0x16615281bb14ee 0x8a4116845d024d 0x146c2ee85e50c62) (w 0x37400080c90186 0xed40fd8155054a 0x40bc86ac8003 0xc40fd80590d22)))))) (q (q (q (q (q (w 0x15c0aa8851076a 0x1acc0168685062a 0x600286a7006a 0x1a4a002c0230d4d) (w 0x1a5a000c00101ca 0x15c43ee4031913e 0x38401882db0d3a 0x254a01ac2d30206)) (q (w 0x18ac425869d0b8e 0x1d40ae86931002 0xbf4082829f054e 0x4342831505fe) (w 0xd413b80e7005a 0x684015402d8062 0x110a016c02d0d5a 0x26a41a740319302))) (q (q (w 0xac02e80130952 0x10cc1ac8321068e 0xb4029806507aa 0x1a74189802a8027) (w 0x10cc41a86ad0b8e 0x1a5c00984a9029e 0x400f4013913e 0xb600986b3082a)) (q (w 0x5e433a85dd0451 0xb6016802a806b 0x2acc13b4005800a 0x6844788a1f00a7) (w 0x1a9c01586ad01d6 0xae40914057805a 0x171c2e4869704f6 0xb4353800100ae)))) (q (q (q (w 0x68a000c0050d26 0x26ec42a81e3073a 0x15e2ba848f02d2 0x434e80ad0d59) (w 0x1a44015802d0d4e 0xb602186cc8003 0x324080801904b5 0x155c06c813e8087)) (q (w 0xf8c299405b8aca 0x116c43b40659002 0xc24269830a80eb 0x3660118236810b) (w 0x2da06eca5111cd 0x60c06e86d108de 0x153c416897e816f 0x68424c89390a52))) (q (q (w 0x15142fb802a81cb 0x40e4ba83128203 0x106a082c5e11025 0x111208ec41d0736) (w 0x48e112835b0f06 0x2052093c2dd0255 0x86a095c5710dea 0x4de3cf81430dea)) (q (w 0x247c1698a1b0f31 0x31209cc1430962 0x4e4505880b0536 0x1e7c0a18087026e) (w 0x210c04a8a0a818b 0x15c4043857f0dea 0x1ca04ac79f0286 0x1dfa039c0070016))))) (q (q (q (q (w 0x6843b6413784a2 0x3400880128273 0x4fe23c84690012 0x273a0bcc0490e85) (w 0x11ac3db80ab0a6a 0x1cc25388d708f6 0x3843e889a480e7 0x4e413b83390a52)) (q (w 0x64e25381a10b42 0x4400680090001 0x364af847e8013 0x463cf85c10129) (w 0x9da04ac4db0f61 0x220cfc0f7034a 0x161402f41a38102 0x14d4028813480bf))) (q (q (w 0x79c02f80090786 0x15c425385c702ba 0x1c005801280a3 0xa6c4ca4013801e) (w 0x4d6294897e80bf 0x4520d2c5630845 0x3fa08ac2411342 0x24a04fc765013e)) (q (w 0x21c09f409387aa 0x171c46b8073010f 0x5c40c64073894e 0x20442940ff9446) (w 0x58405180a100de 0x11ac01f800880df 0x235c219801308f6 0x12009c4a70b8e)))) (q (q (q (w 0x1bb400780070016 0x27e04f8626807f 0xbfa051c24b0321 0x18a449387830116) (w 0x5543b283b706da 0x26d42dc408b8772 0x168416980e10672 0x4fe2b88a1b1152)) (q (w 0x10942b1833901c9 0x1fea072c571084e 0x15e44524161835a 0xb4c09a418d8542) (w 0x4d60d0827704a2 0x4d419c856309cd 0x39407084a70f9e 0x9a072c433094e))) (q (q (w 0x6dc02a80f90c26 0x9d41238104804f 0x1a843da413584ee 0x55417c809e8323) (w 0xb6416a802b019a 0xac00f82d30322 0xe140b8409f882a 0x4b403a8879116a)) (q (w 0x63a03ac2a50482 0x61c144412d842e 0x89c27088df0302 0x7a0c7c1a111e2) (w 0xb6404f8075082a 0x11fa04fc02b05aa 0x1d9412088a902fe 0x6cc00c82d905aa))))))) (q (q (q (q (q (q (w 0x4b20c8ca1d0342 0xb6416a85e10822 0x4b40c0878a825b 0x6840d980190322) (w 0x8c3c6878f143a 0x6604f802b0b4a 0xe84390891d0ea1 0x8c0a5803f0b4a)) (q (w 0x45204fc01905a6 0x101a08ac45b019a 0x9d2086c10d037e 0x7a053c249014e) (w 0x27c0158415022a 0x27c011814a813f 0x23a43cc40198032 0x15cc2a385bf0a52))) (q (q (w 0x164c22f8170813f 0x89c3cc41158b2a 0xac00c8797025b 0xf8408484468323) (w 0x64424d8a290ffa 0xb6416a87650b4a 0x1e6c3c1867f0c1e 0x12ec04f879702ea)) (q (w 0x6400887890ae2 0x426011802b05a6 0x12ec04f80b50f2d 0xac01187890ae2) (w 0x4ac3a381090022 0xb4c00c80230f12 0x16140f380088023 0x171c2b884a70b72)))) (q (q (q (w 0x114446b4019852e 0x4cc478878a8213 0xb4c00c890b0a52 0x1e8a00cc02b0b8e) (w 0x8c0a5802b01ca 0x165411c805e8323 0xac47881090e96 0x14a42b9803f11ca)) (q (w 0x129c2b885b90b76 0x6442e380230296 0x44011801880bf 0x26e200cca270023) (w 0x9dc294833901c2 0x15c40d0813913a6 0x4264e687b101c3 0xd5a0c8c02b0976))) (q (q (w 0x1d94422818d13d2 0x69e2c5845b0d3e 0x1e6422d810d02f6 0x644015802301c2) (w 0x4ac3a340e18022 0x38625d80e08323 0x31606285c10f3d 0x28740d080fb04ed)) (q (w 0xac17f879901f7 0x1d2a00cc0190022 0xac50d87b11252 0x1d2a0d7c02302f6) (w 0x7e44e541b385da 0x6cc50e81a101f2 0xac00881af0ae2 0x3e4176888081f3))))) (q (q (q (q (w 0x116c34f810d008e 0x442d281af0b16 0x64400c802b01c2 0x289c3c440e18032) (w 0x8c00880e10296 0x8c0d7814a81c3 0x43612088b481f3 0x6be2ca81e50b21)) (q (w 0x4407c810d02f5 0xac011801901c2 0x8c00c814b0322 0xbfc0a789528033) (w 0x38600c80110b8e 0x38417f80fb0265 0x235a070c0110056 0x21e25385c7010e))) (q (q (w 0x52c253805f0211 0x64c0d9802b0046 0x3840a580110056 0x4600c85c70046) (w 0x66439894d02e1 0xac03684bb027d 0x1e940d587ac80bf 0x1ea2036c5090a16)) (q (w 0x17c2e087b1098e 0x7c015801100da 0x1e2a02fc0230056 0x17c3c6878f02ae) (w 0x17e011802b018a 0x69c0fd80750209 0x162c34f83ff031a 0x62036c45b0c0e)))) (q (q (q (w 0x662a58551048e 0x442d2806d003d 0x27a036c0230056 0xb5417b81150976) (w 0x1d1c112857105a6 0x91c514801880eb 0x4e44e98271073a 0x6843cd876500ea)) (q (w 0x663a38225100e 0x201c00c8175031d 0x1e6c3cc87890256 0x1694011805f00da) (w 0x189a00cc02b0022 0x1cc00c405f857e 0x4e009801880db 0x63c08083270ebd))) (q (q (w 0x49447983db0266 0x8ac10f806d0f1e 0x8c008821d0b4a 0x1b601580190b8e) (w 0xb4c0fa87e1061d 0x4410e8193027e 0x1d4408b85c70982 0x1b40a584a7010e)) (q (w 0xac00c803f0046 0x1b40a580870f62 0x142036c0190046 0x1460368011043a) (w 0x1fc03780610009 0x59c0b18003095e 0xf6c036821d10b6 0x441158013024a)))))) (q (q (q (q (q (w 0x52a002c02b0032 0x64002802300a2 0x14a41698138800b 0x842008c331139a) (w 0x7c16c82d5054a 0x4e01580050f02 0x1e1400983b5003d 0xac20a80050022)) (q (w 0x1dec00285a50b36 0x162008c0050efe 0x5544f5866b043e 0xac263877c8027) (w 0x2200cc0050f02 0x92c14c87f50236 0x4ec132887514da 0x20fc00c826f049a))) (q (q (w 0x1dfc01f857f0b82 0x6dc10c4019800a 0x48c4fe403f8342 0x14401f853280a3) (w 0x23fc3aa87810cd6 0x14015864d0342 0x1dfc00c878502aa 0x1400887790ef6)) (q (w 0x64243898a8033 0x1dfc00887790342 0x442008c0050056 0x3940084019830a) (w 0x14a451b403f8056 0x1de4075825104ee 0x171c00281a1007e 0x143bf802b0022)))) (q (q (q (w 0xce40d285b88023 0x129c0c985a105a6 0xfe2e3802b0ae2 0x1462d2859b027d) (w 0x1d0c2e48415003e 0x16601580050022 0x262c12882ed0de5 0x68402c877901d6)) (q (w 0x443a185c90efe 0x166002877b0056 0x7d416982390109 0x1440c9827d020e) (w 0x1d0c2e485a5007e 0xac002877f0022 0x262c0298136807f 0x68401f877901d6))) (q (q (w 0xac3a1877f0b92 0x16002801100b2 0x904347800d1181 0x3cc4a3400d82aa) (w 0x208414e800c8023 0x2006c155106e 0x1e00780070016 0x2dc3ff880f0155)) (q (w 0x1c0c1843101ba 0xfb42b884310846 0x2082005c4bb000a 0xc2007c7fb0392) (w 0x282018c1cf0096 0xfe0ac83d30346 0x1762025c3c70011 0xab2028c50f0a16))))) (q (q (q (q (w 0x14e12c825b02fe 0x16645a888302e1 0x1b612c8a5304b5 0x1f32037c19b0ef9) (w 0x1c08c815b0c2e 0x684063887e80e7 0x1ac03940758482 0x1ae00381190592)) (q (w 0x1ce240846f0011 0x21615082a90c4d 0x1c0ea40879166 0x2860038616813f) (w 0xdd2055c0070415 0x1c09d40b7800e 0xee003803a818b 0x7fa06ec0070ff1))) (q (q (w 0x1c49a40e1800e 0x3ce003814081cb 0x26a022c0070089 0x52435c4007800e) (w 0x2da04dc2411232 0x90451c40b781ae 0x155c20940d781d6 0x1c61ea807081f3)) (q (w 0x3ee07588a90055 0x18e2080c15310ad 0x61407f410582e6 0x1fac03980f281ff) (w 0x7a418c40f392a2 0x90407588550086 0x1e1a021c48f110e 0x123c05e410783a2)))) (q (q (q (w 0x4263958008817b 0x186c0e181a90ead 0x38c31d85bd055a 0x77c3b280db00aa) (w 0x42c459860a81c7 0xb7c145848b0fae 0x843b2857d09c6 0x90412c80c3107a)) (q (w 0x42085c2110043 0x255c3d840118972 0x1260248744821b 0x1e1202fca2300bd) (w 0x1243c9411182f2 0x4563d382588093 0x1e41c384610d45 0x2c3c640798712))) (q (q (w 0x2c3c941178f66 0x2543cc41198f7a 0x1aac1d1808e812b 0x142c4dd879a811f) (w 0x1d4c00587448237 0x1e2400587a08247 0x205c52288f4824b 0xa84010412b9232)) (q (w 0x4e61208a3e826f 0x4ee120868f08fd 0x4fe3c7800b0f71 0x5063ac800b0ee9) (w 0x3ac3fd80db1041 0x4f408a414b8482 0x143403d41158552 0x294489407b8342))))))))) (q (q (q (q (q (q (q (w 0x1243c440a58546 0xf6241803c8093 0x1e8209ec7950f0e 0x464024800b0082) (w 0x1eac005878a8083 0x1e8c37280e282af 0x36c03580e708a2 0x3743bf87cb10da)) (q (w 0x1ec43a585cf0482 0x1ac048809480d7 0x432035c7ad022e 0x1dfa035c06b082a) (w 0xf606080cd007a 0x1ac01e865b0f45 0x304066813c807b 0x12e1e6804a80d7))) (q (q (w 0xf6086803d0f61 0x3ac44781611075 0x3c036812a8183 0x3e3b282411042) (w 0x3c09c82550041 0x19c0a381890316 0x90404e876509c2 0x86421803e801f)) (q (w 0x19a4484807b02ad 0xfe01e802b002a 0x1f2c31d827f00a5 0x33c3c38055019a) (w 0x90450d88a900f6 0xac01f8911000a 0xa7409d403f807a 0xb6c51280a505fa)))) (q (q (q (w 0x32029c76500a2 0x1d94029813f00d6 0x2c20a8155106e 0x4e2029c03f007a) (w 0x1a3c3b282a3053a 0xb5409c40558482 0xc0417e883d03b2 0x1d940aa800d00aa)) (q (w 0x1e3a006c2410d1e 0x4ba017c00d005e 0x14c0174055800a 0x442017c03f007a) (w 0x50c0248023002a 0x67417085d4807f 0x1ec01540498a5a 0x10409140538eca))) (q (q (w 0xfe01f841500a6 0x3f42d9854707b9 0x10616d80510bb2 0xd0424b865f0d19) (w 0x151c2bd84fd0736 0x14b416e85af0b66 0xf8424b82ea80a7 0x94295867f080a)) (q (w 0x21b404d80410c56 0x14c02882db014a 0xfa012c149019a 0xf4017802b1172) (w 0x1e840cd87868083 0x192406940538016 0x1e542e183d509aa 0x50c00a81b1086a))))) (q (q (q (q (w 0x1c12029c05300aa 0x1e8423e86d70866 0xac002812f14e2 0x10402983f9019a) (w 0xbe01e802f007e 0xf43da800f0f51 0x32007c02f082a 0xbc01e800f0f6a)) (q (w 0xbc3da814a801f 0xbc0078793037a 0xf401787b5001a 0xfe4a48000801b) (w 0x3c3c98a610019 0x1d2006c03d005e 0x3401587710f6a 0x1d42006c02f007a))) (q (q (w 0x1e4c51d879f11da 0x343c2879f0336 0x227c027400f805e 0x943cf875107f2) (w 0x3400780230ee2 0xfa006c02f007a 0x3e0af823d0262 0x3408c80fb0079)) (q (w 0x271c041400d805e 0x1e1a012c48f0f76 0xf64007402f800a 0x1d2401686cd001f) (w 0x123c0f18042805b 0xf626085750236 0x40201fc45d11a1 0x10606483c106ba)))) (q (q (q (w 0x17cc020803f032d 0x1064768744807f 0x22021c89f0e85 0xef407c810f011a) (w 0x14e23b8435023e 0x14a021c19b0085 0x227c3c7405382ba 0x3a41a140558e9a)) (q (w 0x124c1f28aa10832 0x7043c5406786ca 0xac02084350336 0x3fa020c19b001a) (w 0x117c08a825d02ee 0x72c15280cd0152 0x1d0c44f877880d7 0x1674042406d80d6))) (q (q (w 0x17c0d680c680eb 0xffc026886d00aa 0x1b40668885022a 0xac020806b0aea) (w 0x21c4a24041801a 0x13612080cf0176 0x2564085813700e9 0x23dc026802d0f2e)) (q (w 0x147c4458aa30aea 0x10401581f300ab 0xb7c1074041801a 0x24fc0608aa31116) (w 0x1144466405f9206 0x17e02f836b0ed2 0x154455084950d01 0x1660a6805901ee)))))) (q (q (q (q (q (w 0x17e02f841501b1 0x1e41c3846100b1 0xa9441286ff02ee 0x17c02040598aea) (w 0x19a02fc00d0056 0x78c04781730cbe 0x26ec247803d004a 0x152012c57502d2)) (q (w 0x304066802500b2 0x10402f88ef0236 0x132012c02b001a 0x55c0c282410446) (w 0xac0068141027e 0xaa406b403d804a 0x7040cc86030083 0x8c0178435030a))) (q (q (w 0x13403887aa809b 0x62026c023005e 0x15606a84bf070e 0xac012804d0079) (w 0xa9402a404d801a 0x1e5c3b0801280ab 0xac0068055054a 0x4e1fc804d007a)) (q (w 0x61425f899d0031 0x94015800d0082 0x6600983f9007a 0x29dc2ee83b70429) (w 0x54c44980c3007e 0x1d84016805d12b2 0x3400980190f2e 0x4e026803d0056)))) (q (q (q (w 0x1ee42e48a6901c9 0x94006801306d6 0x340028106801b 0x36012803d009a) (w 0x4e09080b90011 0x6616d81a10205 0x4e00682310025 0xa44022807f01e9)) (q (w 0x4c02584bd0102 0xbb403e816501de 0xc45134013801a 0xb6c0aa82fb04da) (w 0x15a012c5750eca 0xc60758765017a 0x23fc384811d0a79 0x1d9432f85dd07ce))) (q (q (w 0x46c018403d81d6 0x4c36740318982 0x4e20a87b30e96 0x5ac13380b700e5) (w 0x249a01fc00d07da 0x114c2ee8637121e 0x138c2fa83a306c2 0x116c22c89250506)) (q (w 0x8b2020c00d03b6 0x6c04588010c6e 0x10426684d10922 0x246442581db01ce) (w 0x20a448a817d05fa 0x6e0aa82db00a2 0x1a01cc00d0071 0x28a003c00d02b2))))) (q (q (q (q (w 0x2020c00d04c2 0x74a022c06100c6 0x3403e404b801a 0x15600680be809b) (w 0x93202bc00d0555 0x341274059801a 0x17e006824a80bb 0x2aa030c00d0585)) (q (w 0x340f64063801a 0x1ae006826680cf 0x2492036c00d0189 0x341184073801a) (w 0x1e600689c280eb 0x34200fc00d003d 0x3406f407b801a 0xee006803a80fb))) (q (q (w 0x20e203fc00d0569 0x340584081801a 0x16e006805a8107 0x3c2006c00d004d) (w 0x9a4471829f054e 0x3409440279062 0x9c413b8551048e 0x15ec21c85b0801b)) (q (w 0x684093800c810b 0xe7c2ba82fb0a16 0x3616d88e306a6 0x154407b894d0165) (w 0x6d2043c82b04ee 0x412045c8e30a16 0x23622f84570fd2 0x23e0ae88490211)))) (q (q (q (w 0x132430880af12cd 0x1ff41b68247053e 0x27600287948137 0x82047c609011d) (w 0x861ec806b008a 0xfe03e8431007d 0x17fc2f2801d0c49 0xfac33289f70c5e)) (q (w 0x24200ec155003e 0x17d400e88f509c2 0x76c039857d09c6 0x2464425881701ce) (w 0x76513817d05fa 0x1df43c082db0396 0x55400f8765007e 0xb6c012801c80e7))) (q (q (w 0x554039878b0f1e 0x1d0a00ec765003e 0x7600e8745007e 0x1e24012c03f0ef5) (w 0x1ec0ca401d803a 0x6e00f801a807f 0x843cf40738eca 0x87411582070d96)) (q (w 0x8616d882901da 0xfe02f803f0081 0x2cc06580f7008d 0x2d44718175073e) (w 0x1643cf857506a6 0x8d404f8063007e 0x1ac02283d90476 0x9ec010814f0226))))))) (q (q (q (q (q (w 0xb6c3cb87650056 0x8600e805100e6 0x1d1c01fc01f0055 0x1d6400d40218042) (w 0x843a2801d0f12 0x7601f80248037 0x4b4514832d0119 0x115c04582df05c2)) (q (w 0x1d743cd879f02ea 0x1ce402b40218f2e 0x1ebc45984e50c7e 0x9a40da80470882) (w 0x1b942c881af0102 0x960ba8575104a 0x1e6c3cf82f50042 0x8600f87970eba))) (q (q (w 0x158c02d80110001 0xba4050806d0aba 0x56c035803901c2 0x173c0b7807f0012) (w 0xac00d802100c2 0xfc3c44009803a 0x19c0ca40098012 0x5405687b08023)) (q (w 0x2200dc0090056 0x13a00dc01b0062 0x6c00484150132 0x1ea200dc0090062) (w 0x5c01e401d828a 0x1e62010c0eb04be 0xac00d8009015a 0x13041a280368013)))) (q (q (q (w 0x6e3d4878b0012 0x6e00d84150039 0xaa00ec19b0011 0x1df400d8761001a) (w 0x1d22006c78b003a 0x1e2c006801d913e 0x21c17f400d8012 0x24260884b040a)) (q (w 0x17641a9839f05b6 0x25f410640318aea 0x342608031011a 0xb6c17d87a50ec2) (w 0x242ec8353073e 0x1e2c037801b0aea 0x1e2c004801d0012 0x6e0268052801b))) (q (q (w 0x3400480230efa 0x10cc00c8094801b 0x6600484c10056 0x9dc0c088b31509) (w 0x68402481871056 0x763b282db09c2 0x32c39c819f0069 0x2cc1f0808509c2)) (q (w 0xc40ba809b004e 0x9a41cf80090982 0xbec3b288e30a16 0xb6c00689190aea) (w 0x9c0cd81ca804f 0x232a00cc0190012 0x10cc00c88db02ba 0x22018c00907aa))))) (q (q (q (q (w 0x114404940358086 0x1d94260815d004a 0x9601a802b0012 0xc4012889f0e99) (w 0x6600680190012 0x1de4015801d0265 0x340048793012e 0x1de2006c0190f1e)) (q (w 0x1d1400480270036 0x3600c8745001a 0x2400688ed0111 0x6c004400d8032) (w 0x3420a8023046e 0x36008804a8013 0x19419e800902d9 0x1b944be862b0bc2))) (q (q (w 0x19e409a401189c2 0xac00481a104ee 0x11402a800c8033 0x564003c0071292) (w 0x3ca006c03b07b2 0x7603a804d02b6 0x207c010866b0c4d 0x7c075815500ee)) (q (w 0x20c00740218056 0x1b5c010875300ea 0x1ee400a87bd154a 0xa40158009003e) (w 0x6c3d0400f8012 0x1ec2007c009001e 0x29c13581a10042 0x5c03c824907ce)))) (q (q (q (w 0x3ac0aa88c114ee 0x1a00bc02b003e 0x1b043e1803b07b2 0x1e026805d04f6) (w 0x13dc01681810031 0x684286855f04a2 0x7c55280eb0026 0x1c2e480090056)) (q (w 0x543b28aa5002e 0x1e007802b003e 0x1b2a009c9a30055 0xbd413d8013001a) (w 0x2e005878901d6 0x134005801d0e8d 0x1e007800700ba 0xbc0038071001d))) (q (q (w 0x1a401540078012 0x2400f81248017 0xfe4003400d8056 0x1c011800c801f) (w 0x1b5c0a8800a8027 0xc0d081810022 0x1ef400087b308a2 0x1ac04785430126)) (q (w 0x1dd43dc815d0066 0xf544a784330f56 0x4c01580070012 0x240118753013a) (w 0x3c002800f000e 0x27444f800c8003 0x400480070046 0x1e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753376 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u79 Z335 79),(R u21 Z1452 21),(R u78 Z2373 78),Z3742⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2617 u52 52) u179 179),Z4007⟩,⟨Z896,(R u37 Z1908 37),(R u121 Z3137 121),Z4118⟩⟩,⟨⟨(R u1 Z43 1),Z1188,(R (R Z2196 u59 59) u171 171),Z3506⟩,⟨Z404,Z1507,Z2411,Z3814⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1698 65) 101),(R u120 Z2793 120),(R Z4029 u84 84)⟩,⟨(R u27 Z945 27),(R u37 Z1973 37),Z3209,Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3602⟩,⟨Z459,(R u78 Z1538 78),Z2435,Z3903⟩,⟨(R u79 Z769 79),(R Z1787 u36 36),(R u120 (R u116 Z2902 116) 120),Z4066⟩,⟨(R u21 Z1049 21),(R u100 Z2044 100),(R u120 Z3292 120),(R u21 Z1049 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1336,(R Z2351 u14 14),Z3651⟩,⟨Z512,(R u27 Z1571 27),(R u57 Z2490 57),Z3987⟩,⟨(R u79 Z812 79),(R u37 Z1876 37),(R u121 Z2938 121),(R Z4087 u114 114)⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3323,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1144 21),Z2164,Z3443⟩,⟨(R Z349 u69 69),(R u21 Z1462 21),Z2383,Z3750⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1653,(R u37 (R u21 Z2710 21) 37),Z4015⟩,⟨Z901,(R u37 Z1914 37),(R u121 Z3150 121),Z4124⟩⟩,⟨⟨(R u65 Z64 65),Z1196,Z2220,Z3522⟩,⟨(R u1 Z411 1),Z1518,(R u79 Z2415 79),Z3820⟩,⟨(R u78 Z716 78),Z1732,Z2806,Z4036⟩,⟨Z959,(R u101 Z1987 101),Z3226,(R Z4146 u114 114)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3609⟩,⟨(R u12 Z473 12),(R u78 Z1542 78),Z2450,Z3908⟩,⟨(R u79 Z773 79),(R u100 Z1800 100),(R u57 Z2924 57),(R Z4071 u114 114)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2048 100),(R u120 Z3299 120),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1340,Z2358,Z3666⟩,⟨(R u12 Z521 12),(R u79 Z1587 79),Z2551,Z3992⟩,⟨(R u78 Z819 78),(R u37 Z1882 37),(R u121 Z2945 121),Z4091⟩,⟨(R u85 Z1104 85),(R u57 Z2083 57),Z3353,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1158 85),Z2168,Z3449⟩,⟨(R Z378 u136 136),(R u85 Z1482 85),Z2390,Z3755⟩,⟨(R u79 (R u78 Z647 78) 79),Z1657,(R u101 (R u85 Z2736 85) 101),(R Z4020 u84 84)⟩,⟨Z926,Z1957,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4128⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u100 Z2251 100),Z3546⟩,⟨(R u1 Z420 1),(R Z1526 u14 14),Z2420,Z3825⟩,⟨(R u78 Z720 78),(R u100 Z1751 100),(R Z2829 u56 56),Z4041⟩,⟨Z1001,(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4152 u115 115)⟩⟩,⟨⟨Z139,Z1288,Z2329,Z3633⟩,⟨(R Z484 u14 14),(R u78 Z1546 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3912⟩,⟨(R u12 Z794 12),(R u100 Z1855 100),(R u57 Z2928 57),Z4077⟩,⟨(R u85 Z1066 85),Z2052,Z3306,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3690⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3998⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R u121 Z3037 121),Z4099⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3373,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3496⟩,⟨Z400,Z1496,(R Z2406 u15 15),Z3774⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),Z2770,(R Z4025 u84 84)⟩,⟨Z936,(R u37 Z1961 37),Z3205,(R Z4134 u115 115)⟩⟩,⟨⟨(R u1 Z99 1),(R u120 Z1223 120),(R u37 Z2278 37),Z3551⟩,⟨(R u65 Z437 65),(R u78 Z1532 78),(R u79 Z2426 79),Z3898⟩,⟨(R u79 Z762 79),Z1765,(R u120 Z2842 120),Z4045⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,Z3260,Z4160⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3641⟩,⟨(R u78 Z502 78),(R u27 Z1558 27),Z2484,(R Z3981 u84 84)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1866 100),(R u121 Z2933 121),Z4083⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2056 100) 120),Z3318,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),Z2369,Z3696⟩,⟨(R u12 Z567 12),Z1614,Z2607,(R Z4002 u114 114)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4114⟩,⟨(R u21 Z1130 21),Z2117,Z3382,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1141 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3413⟩,⟨Z336,(R u21 Z1456 21),(R u78 Z2374 78),Z3746⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1643,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4008⟩,⟨Z897,(R u37 Z1910 37),(R u121 Z3138 121),Z4119⟩⟩,⟨⟨(R u1 Z44 1),Z1190,Z2217,Z3517⟩,⟨Z405,Z1511,(R u79 Z2412 79),Z3816⟩,⟨(R u78 Z708 78),(R u101 (R u65 Z1703 65) 101),(R u120 Z2794 120),(R Z4032 u84 84)⟩,⟨Z946,(R Z1983 u167 167),Z3210,(R (R Z4141 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R u37 Z2290 37),Z3603⟩,⟨(R u12 Z462 12),Z1539,Z2437,Z3904⟩,⟨(R u79 Z770 79),(R Z1788 u36 36),(R u120 (R u116 Z2903 116) 120),Z4068⟩,⟨(R u21 Z1050 21),(R u120 Z2045 120),Z3293,(R u21 Z1050 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1337,(R Z2353 u14 14),Z3661⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1577 u15 15),Z2511,Z3988⟩,⟨(R u79 Z813 79),(R u37 Z1878 37),(R u121 Z2940 121),(R Z4088 u114 114)⟩,⟨(R u21 Z1084 21),(R u57 Z2074 57),Z3325,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),Z2165,Z3445⟩,⟨Z372,(R Z1470 u157 157),Z2385,Z3752⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1654,(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨Z903,(R u101 Z1933 101),Z3158,(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1199,Z2221,Z3524⟩,⟨(R u1 Z414 1),(R Z1521 u14 14),Z2416,Z3821⟩,⟨(R u78 Z717 78),(R Z1734 u36 36),Z2823,Z4037⟩,⟨Z990,(R u101 Z1988 101),Z3231,(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3610⟩,⟨(R u12 Z474 12),(R u78 Z1543 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u79 Z774 79),Z1809,(R u57 Z2925 57),(R Z4072 u115 115)⟩,⟨(R u85 Z1060 85),(R u120 (R u100 Z2049 100) 120),Z3300,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u27 Z1353 27),(R u78 Z2359 78),Z3668⟩,⟨(R u27 (R u12 Z522 12) 27),Z1588,Z2560,Z3995⟩,⟨Z823,(R u37 Z1885 37),(R u121 Z2978 121),Z4092⟩,⟨(R u85 Z1106 85),Z2086,Z3357,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1159 85),Z2169,Z3488⟩,⟨(R Z379 u136 136),(R u85 Z1484 85),Z2394,Z3756⟩,⟨(R u79 (R u78 Z648 78) 79),Z1658,(R u101 (R u85 Z2742 85) 101),(R Z4021 u84 84)⟩,⟨(R (R Z931 u84 84) u114 114),Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4131⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),(R u100 Z2254 100),Z3547⟩,⟨(R u1 Z421 1),Z1527,(R u79 Z2421 79),Z3854⟩,⟨(R u78 Z721 78),(R u100 Z1753 100),(R Z2830 u56 56),(R Z4042 u114 114)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2009,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4153 u115 115)⟩⟩,⟨⟨Z141,Z1293,Z2330,Z3635⟩,⟨(R u78 Z491 78),Z1553,Z2480,Z3913⟩,⟨(R u12 Z795 12),(R u116 (R u100 Z1858 100) 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4078⟩,⟨(R u85 Z1069 85),(R u120 Z2053 120),(R u120 Z3310 120),(R u85 Z1069 85)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2366,Z3691⟩,⟨(R u79 Z556 79),(R Z1601 u91 91),(R (R Z2566 u58 58) u178 178),Z3999⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z3105,Z4100⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3375,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨Z401,Z1500,(R Z2407 u15 15),Z3810⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1677 1) 37),Z2771,(R (R Z4026 u84 84) u114 114)⟩,⟨(R u27 Z941 27),(R u37 Z1969 37),Z3206,Z4135⟩⟩,⟨⟨(R u1 Z100 1),(R u120 Z1224 120),(R u37 Z2281 37),Z3598⟩,⟨(R u65 Z441 65),Z1533,(R u79 Z2427 79),Z3899⟩,⟨(R u79 Z764 79),Z1782,Z2852,Z4048⟩,⟨(R u21 Z1044 21),(R (R Z2034 u36 36) u56 56),Z3261,Z4161⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,Z3642⟩,⟨(R u78 Z503 78),(R u27 Z1560 27),Z2485,(R Z3982 u84 84)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1873 37),(R u121 Z2934 121),Z4084⟩,⟨(R u21 Z1078 21),(R u120 Z2057 120),Z3319,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R u78 Z2370 78),Z3697⟩,⟨(R u12 Z570 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2613,(R Z4003 u115 115)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,(R u57 Z3117 57),Z4115⟩,⟨(R u21 Z1131 21),Z2124,Z3384,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨(R u79 Z344 79),(R u21 Z1458 21),(R u78 Z2375 78),Z3747⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1644,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4013⟩,⟨Z898,(R u37 Z1911 37),(R u121 Z3143 121),Z4122⟩⟩,⟨⟨(R u1 Z45 1),Z1193,Z2218,Z3519⟩,⟨Z406,Z1513,Z2413,Z3817⟩,⟨(R u78 Z714 78),Z1712,(R u120 Z2795 120),(R Z4033 u84 84)⟩,⟨(R u27 Z954 27),(R u101 Z1985 101),Z3211,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R u37 Z2291 37),Z3604⟩,⟨(R u12 Z463 12),(R u78 Z1540 78),Z2439,Z3905⟩,⟨(R u79 Z771 79),(R Z1789 u36 36),(R u120 Z2909 120),Z4069⟩,⟨(R u21 Z1052 21),Z2046,Z3294,(R u21 Z1052 21)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1338,(R Z2354 u14 14),Z3663⟩,⟨(R u12 Z516 12),(R u79 Z1582 79),Z2547,Z3989⟩,⟨(R u78 Z817 78),(R u37 Z1879 37),(R u121 Z2941 121),(R Z4089 u115 115)⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z3327,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2166,Z3446⟩,⟨(R Z374 u136 136),(R u85 Z1475 85),Z2387,Z3753⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1655,(R u37 (R u21 Z2719 21) 37),(R Z4017 u84 84)⟩,⟨Z906,(R u101 Z1936 101),Z3166,(R Z4126 u115 115)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1205 u56 56),Z2222,Z3525⟩,⟨(R u1 Z415 1),(R Z1524 u14 14),(R u79 Z2417 79),Z3823⟩,⟨(R u78 Z718 78),(R Z1735 u36 36),Z2824,Z4039⟩,⟨Z992,(R u101 Z1995 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4148 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1271 121),(R u101 Z2317 101),Z3613⟩,⟨(R u12 Z475 12),Z1544,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3910 u114 114)⟩,⟨(R u79 Z775 79),(R u116 (R u100 Z1847 100) 116),(R u57 Z2926 57),Z4073⟩,⟨(R u85 Z1061 85),(R u100 Z2050 100),(R u120 Z3304 120),(R u85 Z1061 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u27 Z1355 27),Z2361,Z3670⟩,⟨(R u27 Z528 27),(R u79 Z1589 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3996⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),(R u121 Z2979 121),Z4093⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3359,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),Z2170,Z3491⟩,⟨Z392,(R u85 Z1487 85),Z2399,Z3757⟩,⟨(R u78 Z651 78),Z1659,(R u101 (R u85 Z2746 85) 101),(R Z4023 u84 84)⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1959 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4132⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),(R u100 Z2260 100),Z3548⟩,⟨(R Z429 u137 137),(R u78 Z1529 78),(R u79 Z2424 79),Z3866⟩,⟨(R u78 Z723 78),Z1756,(R u120 Z2840 120),(R Z4043 u115 115)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,Z3258,Z4158⟩⟩,⟨⟨(R u12 Z146 12),Z1305,Z2332,Z3637⟩,⟨(R u78 Z492 78),(R u27 Z1554 27),Z2482,Z3916⟩,⟨(R u12 Z796 12),(R u100 Z1859 100),(R u121 Z2930 121),Z4081⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 (R u100 Z2054 100) 120),(R Z3313 u124 124),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2367,Z3692⟩,⟨(R (R Z562 u76 76) u91 91),Z1606,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4000⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u57 Z3106 57),Z4101⟩,⟨Z1128,(R u121 Z2106 121),Z3376,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3503⟩,⟨Z402,Z1501,(R Z2408 u15 15),Z3811⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),(R (R Z4027 u84 84) u115 115)⟩,⟨Z943,(R u37 Z1970 37),Z3207,Z4136⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1228 120),(R u37 Z2284 37),Z3599⟩,⟨(R u65 Z443 65),(R u78 Z1536 78),(R u79 Z2428 79),(R Z3900 u84 84)⟩,⟨(R u79 Z767 79),Z1784,(R u120 Z2889 120),Z4049⟩,⟨(R u21 Z1046 21),(R u100 Z2042 100),Z3262,Z4167⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3644⟩,⟨(R u78 Z504 78),Z1562,Z2486,Z3983⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1874 37),(R u121 Z2935 121),Z4085⟩,⟨(R u21 Z1080 21),Z2064,Z3321,(R u21 Z1080 21)⟩⟩,⟨⟨Z332,Z1447,(R u78 Z2371 78),Z3703⟩,⟨(R u12 Z576 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4004 u115 115)⟩,⟨Z883,(R u37 Z1906 37),(R u57 Z3118 57),(R Z4116 u114 114)⟩,⟨(R u21 Z1132 21),Z2126,Z3385,(R u21 Z1132 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417⟩,⟨(R u79 Z346 79),(R u21 Z1461 21),Z2382,Z3749⟩,⟨Z618,Z1645,Z2700,Z4014⟩,⟨Z899,(R u37 Z1913 37),(R u121 Z3144 121),Z4123⟩⟩,⟨⟨(R Z61 u130 130),Z1194,Z2219,Z3521⟩,⟨(R u1 Z408 1),Z1515,Z2414,Z3818⟩,⟨(R u78 Z715 78),Z1729,(R Z2804 u114 114),Z4035⟩,⟨(R u27 Z956 27),(R u101 Z1986 101),Z3225,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),Z3608⟩,⟨Z469,Z1541,Z2444,Z3907⟩,⟨(R u79 Z772 79),(R u100 Z1796 100),(R u57 Z2923 57),Z4070⟩,⟨(R u21 Z1057 21),(R u120 Z2047 120),(R u120 Z3298 120),(R u21 Z1057 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1339,Z2356,Z3665⟩,⟨(R u27 (R u12 Z520 12) 27),Z1583,Z2548,Z3991⟩,⟨(R u78 Z818 78),(R u37 Z1880 37),(R u121 Z2944 121),(R Z4090 u115 115)⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),Z3328,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),Z2167,Z3447⟩,⟨(R Z375 u136 136),(R u85 Z1478 85),Z2388,Z3754⟩,⟨(R u79 (R u78 Z645 78) 79),Z1656,(R u37 (R u21 Z2720 21) 37),(R Z4019 u84 84)⟩,⟨Z908,(R u101 Z1939 101),Z3178,Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u56 56),Z2250,Z3545⟩,⟨(R u1 Z417 1),(R Z1525 u14 14),(R u79 Z2418 79),Z3824⟩,⟨(R u78 Z719 78),(R u100 Z1749 100),(R Z2828 u56 56),Z4040⟩,⟨Z995,(R u101 Z1998 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4149 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1280 121),Z2325,Z3632⟩,⟨Z479,(R u78 Z1545 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3911 u115 115)⟩,⟨Z777,(R u116 (R u100 Z1850 100) 116),(R u57 Z2927 57),Z4074⟩,⟨(R u85 Z1062 85),(R u120 Z2051 120),(R u120 Z3305 120),(R u85 Z1062 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u27 Z1358 27),(R u78 Z2362 78),Z3689⟩,⟨(R u27 Z532 27),(R u79 Z1595 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3997⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R u121 Z2982 121),Z4094⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3372,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),Z2188,Z3493⟩,⟨Z395,(R u85 Z1488 85),(R Z2404 u15 15),Z3773⟩,⟨(R u78 Z654 78),(R u37 (R u1 Z1666 1) 37),Z2753,(R Z4024 u84 84)⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1960 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4133 u114 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1222,Z2276,Z3550⟩,⟨(R u65 Z434 65),Z1530,Z2425,Z3868⟩,⟨(R u79 Z755 79),(R Z1763 u114 114),(R u120 Z2841 120),Z4044⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2020,Z3259,Z4159⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,Z3639⟩,⟨Z495,Z1557,Z2483,Z3917⟩,⟨Z797,(R u116 (R u100 Z1861 100) 116),(R u121 Z2931 121),Z4082⟩,⟨Z1076,(R u100 Z2055 100),Z3317,Z1076⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3694⟩,⟨(R u12 Z566 12),Z1608,Z2606,(R Z4001 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),(R u57 Z3111 57),Z4102⟩,⟨Z1129,(R u121 Z2109 121),Z3380,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1187,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨Z403,Z1504,Z2409,Z3813⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1692 65) 101),(R Z2777 u56 56),(R Z4028 u84 84)⟩,⟨(R u27 Z944 27),(R u37 Z1972 37),Z3208,Z4139⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R u37 Z2285 37),Z3601⟩,⟨Z455,Z1537,Z2429,Z3901⟩,⟨(R u79 Z768 79),Z1785,(R u120 Z2894 120),Z4065⟩,⟨(R u21 Z1048 21),(R u120 (R u100 Z2043 100) 120),Z3263,(R u21 Z1048 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1335,Z2346,Z3645⟩,⟨Z505,(R u27 Z1566 27),Z2487,Z3984⟩,⟨(R u79 Z811 79),(R u37 Z1875 37),(R u121 Z2937 121),Z4086⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3322,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1449 21),Z2372,Z3706⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4006⟩,⟨Z894,(R u37 Z1907 37),(R u121 Z3132 121),(R Z4117 u115 115)⟩,⟨(R u21 Z1133 21),Z2135,Z3390,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
