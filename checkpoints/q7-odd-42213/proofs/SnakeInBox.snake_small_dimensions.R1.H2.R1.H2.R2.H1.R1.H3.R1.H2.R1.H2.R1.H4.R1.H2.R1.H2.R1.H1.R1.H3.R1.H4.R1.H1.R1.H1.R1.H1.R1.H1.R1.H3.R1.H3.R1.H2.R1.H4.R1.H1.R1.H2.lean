import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 3959840795) (lf 68725718556749) (lf 3424585)) (node (lf 450591) (lf 12953575585) (lf 136904835916005) (lf 3391869)) (node (lf 810742502202318980) (lf 114912455614661) (lf 2056403) (lf 109962437656616)) (node (lf 16040468655) (lf 15101206729) (lf 3383707) (lf 117661166649416))) (node (node (lf 1105927) (lf 68723839311925) (lf 15101264080) (lf 3359063)) (node (lf 981886983818403986) (lf 55530236715013) (lf 1007723) (lf 98966515908636)) (node (lf 1035923583082487942) (lf 12175328519692063703106) (lf 2039929) (lf 125356405981236)) (node (lf 12953460911) (lf 1531274456545771588) (lf 3309861) (lf 125358687682646))) (node (node (lf 112710479126669) (lf 139101174472861) (lf 130307497435301) (lf 3506533)) (node (lf 855771900802187406) (lf 125908377182341) (lf 130307497500845) (lf 100066161770526)) (node (lf 876591) (lf 14027432133) (lf 8389615677) (lf 136351656640566)) (node (lf 12148170899) (lf 119311441764553) (lf 3260721) (lf 15772467302))) (node (node (lf 1225023082331250700) (lf 106115691307167) (lf 1071984270166999206) (lf 3285391)) (node (lf 811043) (lf 127008023060679) (lf 15906709713) (lf 12885426211)) (node (lf 12685025453) (lf 16040730831) (lf 8389599329) (lf 14227767363)) (node (lf 16711606453) (lf 8255152219) (lf 3178813) (lf 16711606453)))) (node (node (node (lf 1204359) (lf 16845873339) (lf 53332690034775) (lf 3162443)) (node (lf 712759) (lf 1597507) (lf 16712016101) (lf 98965710602256)) (node (lf 1368103) (lf 119310502109321) (lf 1728691) (lf 125355600674856)) (node (lf 12819226767) (lf 5839167571) (lf 3244303) (lf 15772221512))) (node (node (lf 11208351879) (lf 95509714830349899516968988) (lf 123709555343520) (lf 3277149)) (node (lf 6241361933) (lf 97926090784102505085681668) (lf 2056427) (lf 13087506460)) (node (lf 10920940892388331929636) (lf 1794255) (lf 136905574121688) (lf 138550545711156)) (node (lf 12953460909) (lf 1098997070630109380) (lf 3375401) (lf 136353804124246))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 9003056068993060733092) (lf 3457383)) (node (lf 106113677910173) (lf 1630279) (lf 1958119) (lf 109961766567966)) (node (lf 1532077) (lf 15906480269) (lf 14020088513050138345532) (lf 109964048269376)) (node (lf 1387141674136125476) (lf 136903762043081) (lf 3309875) (lf 16644923512))) (node (node (lf 14161240211) (lf 12819325111) (lf 1908841) (lf 3391859)) (node (lf 55528088969221) (lf 127007486173319) (lf 130857723101360) (lf 14362001443)) (node (lf 15906218149) (lf 1712209) (lf 3162371) (lf 15033172035)) (node (lf 12953493673) (lf 104576584825608357357961242) (lf 3350935) (lf 12953493673)))) (node (node (node (lf 106501) (lf 16845856923) (lf 53332689936415) (lf 3342667)) (node (lf 1270064576834289691) (lf 811075) (lf 128108474212521) (lf 116557896908816)) (node (lf 56628540153895) (lf 647245) (lf 16712114389) (lf 100067638165556)) (node (lf 35737416622121) (lf 14698586323) (lf 3522833) (lf 123159530176596))) (node (node (lf 110510650499205) (lf 103916399665309) (lf 1053968771944571074) (lf 3277151)) (node (lf 103364831715482) (lf 125907840344261) (lf 16980484325) (lf 123155772080156)) (node (lf 11879653543) (lf 5436448837) (lf 8255135803) (lf 109963377180726)) (node (lf 12953460881) (lf 6376054855) (lf 3506473) (lf 15033262176))) (node (node (lf 96217938927759) (lf 35738356211759) (lf 13208364209916567371846) (lf 3195245)) (node (lf 123708011454623) (lf 56629748359175) (lf 1958063) (lf 125354929586206)) (node (lf 1417261) (lf 6376005711) (lf 139105000063164) (lf 125357211287616)) (node (lf 1499191) (lf 136904298930377) (lf 3506485) (lf 1499191))) (node (node (lf 696349) (lf 12819292319) (lf 66527500755017) (lf 3408249)) (node (lf 95119098552453) (lf 8486466154191170060422) (lf 811091) (lf 1925155)) (node (lf 1433647) (lf 53331750363153) (lf 3252619) (lf 15435874371)) (node (lf 105565331554472) (lf 53332555817045) (lf 3473729) (lf 105565331554472)))) (node (node (node (lf 11074117765) (lf 68723839311931) (lf 1843297) (lf 3391829)) (node (lf 120407060603027) (lf 1859779) (lf 9150634525732254580904) (lf 138548129792016)) (node (lf 127004935774343) (lf 745551) (lf 16980549813) (lf 109963242962996)) (node (lf 35737416572945) (lf 14698569875) (lf 3277079) (lf 15772319828))) (node (node (lf 9887797121271134789636) (lf 106115557138589) (lf 13134568226422340206660) (lf 3514795)) (node (lf 6375596047) (lf 125907571875973) (lf 16980484269) (lf 138548935098396)) (node (lf 385069) (lf 7315497029) (lf 2056411) (lf 125356540198966)) (node (lf 3959873587) (lf 118761685926086) (lf 3326251) (lf 126459138850916))) (node (node (lf 783713206245908614) (lf 12953575611) (lf 13208364209916567142438) (lf 3162479)) (node (lf 864779649745649808) (lf 98531217821735768159698950) (lf 16040960209) (lf 138549069316126)) (node (lf 7315267629) (lf 5302181903) (lf 16779165886) (lf 136352327729216)) (node (lf 12819292327) (lf 1117015867454570696) (lf 3473719) (lf 12819292327))) (node (node (lf 5704687645) (lf 4362592305) (lf 66527500738601) (lf 3506553)) (node (lf 99517413499013) (lf 1477224663142154308) (lf 2007267) (lf 100066832859176)) (node (lf 4228243495) (lf 14027448465) (lf 3326211) (lf 16644595832)) (node (lf 136352328220840) (lf 68725987057749) (lf 3342661) (lf 136352328220840))))) (node (node (node (node (lf 1106053) (lf 94905178124558541550665754) (lf 68725718556701) (lf 3457353)) (node (lf 712735) (lf 12953559217) (lf 16712016103) (lf 3416479)) (node (lf 1026915284316102788) (lf 119311039013061) (lf 2056371) (lf 116559507521576)) (node (lf 12819226791) (lf 123709085524113) (lf 3178765) (lf 123158724870216))) (node (node (lf 319495) (lf 68723839311901) (lf 15101264032) (lf 3490135)) (node (lf 981886983952621714) (lf 55531042086981) (lf 1941739) (lf 100066027552796)) (node (lf 1035927981531652230) (lf 1695949) (lf 25233924200) (lf 126455917625396)) (node (lf 11879702673) (lf 1098997070630109380) (lf 3162407) (lf 126458199326806))) (node (node (lf 95118293049477) (lf 103915996946589) (lf 9003074085041039229124) (lf 3539301)) (node (lf 104464343359630) (lf 7822338331541218279556) (lf 9298226494919463764140) (lf 105563719991326)) (node (lf 876603) (lf 15906513101) (lf 8389501021) (lf 138550679928886)) (node (lf 12550856883) (lf 136903762043093) (lf 3326257) (lf 136354877866086))) (node (node (lf 7674638256168252850316) (lf 12953575599) (lf 1044962122311188646) (lf 3342703)) (node (lf 1351717) (lf 118210990497927) (lf 130857723298000) (lf 1597475)) (node (lf 15906250925) (lf 16040714439) (lf 8389599297) (lf 14228676692)) (node (lf 12953510057) (lf 6241869851) (lf 3244349) (lf 12953510057)))) (node (node (node (lf 1597575) (lf 12819325107) (lf 53332690034719) (lf 3195211)) (node (lf 5838921759) (lf 565315) (lf 15638241481) (lf 100065222246416)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 1126034062429536434) (lf 126455112319016)) (node (lf 16040583343) (lf 6107603027) (lf 3260687) (lf 136352864600136))) (node (node (lf 13355835527) (lf 106115557187765) (lf 1859683) (lf 3162463)) (node (lf 10478164998020038606860) (lf 97926681079912863791333380) (lf 1941613) (lf 109961632350236)) (node (lf 1333122667058085924) (lf 1925327) (lf 2056315) (lf 105565330604086)) (node (lf 11879686289) (lf 134154714497220) (lf 3408169) (lf 138552827412566))) (node (node (lf 1171471) (lf 7084401006900703232156) (lf 9003074083391570215076) (lf 3506535)) (node (lf 123705863954589) (lf 47834058006599) (lf 16040911055) (lf 116558836432926)) (node (lf 1925293) (lf 1062963875027648652) (lf 139105000128748) (lf 116561118134336)) (node (lf 12685058213) (lf 123709622493385) (lf 3375413) (lf 16912449643))) (node (node (lf 115460667555987) (lf 12819325087) (lf 66527500755045) (lf 3473779)) (node (lf 55528894341157) (lf 127008023044231) (lf 130857454665904) (lf 15033172003)) (node (lf 15906349229) (lf 53331750412361) (lf 3187075) (lf 15033983072)) (node (lf 16711688373) (lf 14698569883) (lf 3375425) (lf 16711688373)))) (node (node (node (lf 565253) (lf 9224227824150620029082) (lf 52232641437727) (lf 3211601)) (node (lf 87421711769747) (lf 1614019) (lf 16712016073) (lf 117657408552976)) (node (lf 56627600613383) (lf 630851) (lf 16712114357) (lf 105565196386356)) (node (lf 26941189333009) (lf 14295916691) (lf 3277077) (lf 125358553464916))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 1876069) (lf 3318163)) (node (lf 103364630364300) (lf 112713432342661) (lf 15906676941) (lf 125354795368476)) (node (lf 11879653541) (lf 6241787981) (lf 2072827) (lf 116560447045686)) (node (lf 1466419) (lf 1540282755446358086) (lf 3522857) (lf 15772418144))) (node (node (lf 113810124972175) (lf 11732412989545260630046) (lf 13208364209916567371814) (lf 3244397)) (node (lf 106113677893777) (lf 56630687948871) (lf 16040714415) (lf 126454441230366)) (node (lf 3288703013) (lf 7449747535) (lf 1139548161054703804) (lf 126456722931776)) (node (lf 3691405351) (lf 1008925627905638600) (lf 3522869) (lf 3691405351))) (node (node (lf 434181) (lf 12819226783) (lf 66527500754985) (lf 3424633)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 811059) (lf 16643981347)) (node (lf 3288719399) (lf 12396644407632502292496) (lf 3260675) (lf 15436636262)) (node (lf 136352328237236) (lf 53332555816989) (lf 3522881) (lf 136352328237236)))) (node (node (node (lf 13221601413) (lf 68723570860085) (lf 6510338129) (lf 3473749)) (node (lf 120409073885339) (lf 1613893) (lf 893035) (lf 86871887822876)) (node (lf 127005875364007) (lf 876623) (lf 16443547861) (lf 116560312827956)) (node (lf 11215908654132681342992) (lf 8043744303020015894674) (lf 3244315) (lf 136353669906516))) (node (node (lf 86321394720901) (lf 139101174472885) (lf 13134568226422340206628) (lf 3375461)) (node (lf 855771900802187406) (lf 125908377247941) (lf 15906480301) (lf 10603487262)) (node (lf 483373) (lf 5167947789) (lf 2056379) (lf 126456051843126)) (node (lf 11289668611578937106466) (lf 14497276102) (lf 3178801) (lf 15772450916))) (node (node (lf 927837190414786694) (lf 106115691372719) (lf 128108608413863) (lf 3211631)) (node (lf 303139) (lf 118211393167559) (lf 16040927441) (lf 11274616867)) (node (lf 4094009381) (lf 7449862223) (lf 2048190) (lf 138551351017536)) (node (lf 104465887019174) (lf 1117015867454554312) (lf 3522871) (lf 104465887019174))) (node (node (lf 5704687621) (lf 1441187619047702576) (lf 57731139051561) (lf 3539321)) (node (lf 125906229502117) (lf 1477237857281687620) (lf 2007251) (lf 105564391079976)) (node (lf 7449468967) (lf 14027432137) (lf 3350935) (lf 16912449603)) (node (lf 1531963) (lf 53332555767837) (lf 3342663) (lf 1531963))))) (node (node (node (node (lf 1204357) (lf 12819341499) (lf 105181121531399715726917660) (lf 3490121)) (node (lf 450567) (lf 12953559201) (lf 15638257865) (lf 3383707)) (node (lf 1026919682362613892) (lf 114912455598217) (lf 1859795) (lf 117659019165736)) (node (lf 11745419407) (lf 15101206673) (lf 3244301) (lf 125357748158536))) (node (node (lf 581639) (lf 95507501207548606221221916) (lf 15101198496) (lf 3359067)) (node (lf 1286173) (lf 55530505150469) (lf 1958123) (lf 105563585773596)) (node (lf 1384489) (lf 1679555) (lf 16712114409) (lf 12080472116)) (node (lf 11879686313) (lf 118761551708356) (lf 3211559) (lf 14362173526))) (node (node (lf 112710479093893) (lf 139100905971885) (lf 9003074085041039229092) (lf 3359079)) (node (lf 104464276209806) (lf 8412634141899923931268) (lf 1957999) (lf 10603749406)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 8389500989) (lf 12885450816)) (node (lf 837769598330101906) (lf 123709622509769) (lf 3162419) (lf 138553901154406))) (node (node (lf 7674638256168252833928) (lf 12953575583) (lf 1071984270166769830) (lf 3482023)) (node (lf 55528357437477) (lf 127008023109831) (lf 130857723297968) (lf 13422362659)) (node (lf 12684992677) (lf 13893165199) (lf 8389402689) (lf 14362001475)) (node (lf 16711688375) (lf 8255168603) (lf 3326269) (lf 16711688375)))) (node (node (node (lf 1597587) (lf 12819325083) (lf 53332690001999) (lf 3244363)) (node (lf 1252047979033116678) (lf 581699) (lf 15638241449) (lf 105562780467216)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 16980582645) (lf 136350717116456)) (node (lf 16040452239) (lf 6107619411) (lf 3326223) (lf 138551887888456))) (node (node (lf 13356032135) (lf 106115557187741) (lf 6913040483) (lf 3211615)) (node (lf 103914654638235) (lf 97926681115943859833552900) (lf 68726792429645) (lf 116558702215196)) (node (lf 1333122667527872550) (lf 1053962173398220994) (lf 8389615707) (lf 12214362166)) (node (lf 12953460905) (lf 134154915848388) (lf 3424553) (lf 125359358771296))) (node (node (lf 9961593105864873598982) (lf 1564735) (lf 9003074085041038983332) (lf 3539303)) (node (lf 106113677910161) (lf 56630151028807) (lf 16040911023) (lf 117658348077086)) (node (lf 1532079) (lf 1695823) (lf 1139548161054703804) (lf 117660629778496)) (node (lf 16443154597) (lf 136904298930389) (lf 3391797) (lf 16913358972))) (node (node (lf 237573) (lf 105015642808479) (lf 57731273498697) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 129757943038128) (lf 15301640227)) (node (lf 15906218125) (lf 44535523123217) (lf 3195139) (lf 15301640259)) (node (lf 16711590057) (lf 16846119067) (lf 3408193) (lf 16711590057)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 12913153249393756454942) (lf 3342673)) (node (lf 102815008792731) (lf 1630403) (lf 16712016041) (lf 123154966773776)) (node (lf 88859811120685952352403462) (lf 745549) (lf 16980549861) (lf 12080144436)) (node (lf 35737416605737) (lf 14698602707) (lf 3211543) (lf 126458065109076))) (node (node (lf 1155085) (lf 139100906021021) (lf 55531981545509) (lf 3342687)) (node (lf 103364831715468) (lf 125908377215173) (lf 15906676909) (lf 126454307012636)) (node (lf 15637749925) (lf 7315529805) (lf 16980599003) (lf 117659958689846)) (node (lf 3691421747) (lf 118761685926086) (lf 3244331) (lf 136354475212896))) (node (node (lf 96217938911367) (lf 106115691405495) (lf 108202919607636519910162470) (lf 3260781)) (node (lf 123705863938193) (lf 56630687883271) (lf 16040911055) (lf 15771877406)) (node (lf 4094042157) (lf 6375989319) (lf 139104597409980) (lf 12885778496)) (node (lf 4228309031) (lf 1117015867454570708) (lf 3359031) (lf 4228309031))) (node (node (lf 696325) (lf 7084410014100092207262) (lf 57731273269289) (lf 3449251)) (node (lf 125906229469349) (lf 1646665) (lf 1666398938913718322) (lf 16912449571)) (node (lf 4228259887) (lf 14027448521) (lf 3285391) (lf 1925187)) (node (lf 136351657132200) (lf 68725718605909) (lf 3547567) (lf 136351657132200)))) (node (node (node (lf 13221798021) (lf 35738221977645) (lf 1585320401457348688) (lf 3490133)) (node (lf 837756402579759250) (lf 55530505183301) (lf 909419) (lf 10469269532)) (node (lf 127005875298439) (lf 745539) (lf 16443547829) (lf 117659824472116)) (node (lf 11879702697) (lf 1744981) (lf 3522845) (lf 138552693194836))) (node (node (lf 112709673787525) (lf 106115557073053) (lf 13134550210374361710628) (lf 3391845)) (node (lf 87971601793166) (lf 117111747289221) (lf 139104127590605) (lf 92369580261406)) (node (lf 876589) (lf 7315628109) (lf 16846119099) (lf 12214689846)) (node (lf 12282405043) (lf 14430126278) (lf 3211569) (lf 136354743648356))) (node (node (lf 1225023080250851340) (lf 106115691372703) (lf 131407143297191) (lf 3244399)) (node (lf 319523) (lf 127007486189767) (lf 16040927409) (lf 12080021539)) (node (lf 7315234853) (lf 6375989263) (lf 1949886) (lf 13422362691)) (node (lf 12953510069) (lf 1794139) (lf 3440955) (lf 12953510069))) (node (node (lf 1243039680132513796) (lf 12953575613) (lf 66527500509225) (lf 3187075)) (node (lf 125905692565637) (lf 1477237857751474246) (lf 2007219) (lf 11274838056)) (node (lf 11879702695) (lf 114912724066449) (lf 3416479) (lf 16913031292)) (node (lf 4094124083) (lf 53332555702301) (lf 3375433) (lf 4094124083))))) (node (node (node (node (lf 1597573) (lf 12685107355) (lf 105181121517887267174711324) (lf 3539273)) (node (lf 712711) (lf 869299194305052832) (lf 15638257833) (lf 86871082516496)) (node (lf 1026919682631049348) (lf 128107668906181) (lf 1859763) (lf 123156577386536)) (node (lf 16040452263) (lf 1728595) (lf 3211535) (lf 126457259802696))) (node (node (lf 13355786375) (lf 95509714816837451367415836) (lf 123709555343520) (lf 3178845)) (node (lf 4093878285) (lf 55531042021381) (lf 1925347) (lf 10469531676)) (node (lf 26940786663461) (lf 1925325) (lf 16712016089) (lf 136351522422836)) (node (lf 106114751766673) (lf 134154915848402) (lf 3260711) (lf 15772336214))) (node (node (lf 112711552966797) (lf 139100905971869) (lf 8707908163813707907236) (lf 3408231)) (node (lf 88521357631633) (lf 8412670170696942895236) (lf 1648378493627121710) (lf 13087522846)) (node (lf 1433773) (lf 13758931085) (lf 8389369917) (lf 13087801408)) (node (lf 1482805) (lf 136904298930391) (lf 3277107) (lf 16643981419))) (node (node (lf 12013756563) (lf 105015911309471) (lf 1071983720075411622) (lf 3359091)) (node (lf 55528894308389) (lf 118211393151111) (lf 1071986469257216176) (lf 14227767331)) (node (lf 11611185293) (lf 1071971074416623758) (lf 8120967233) (lf 14362894422)) (node (lf 16711606441) (lf 6376087579) (lf 3211583) (lf 16711606441)))) (node (node (node (lf 106662426886276) (lf 12550824091) (lf 53332690001951) (lf 3293515)) (node (lf 1270064574955225115) (lf 680003) (lf 136904835899593) (lf 9664225296)) (node (lf 30239321546759) (lf 8560262142083443753096) (lf 16712114405) (lf 138549740404776)) (node (lf 1450033) (lf 14430150867) (lf 3490065) (lf 117661971955796))) (node (node (lf 110512261111943) (lf 139101174472891) (lf 15504023779) (lf 3244383)) (node (lf 846764701413228684) (lf 117111747322053) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 1333122667527872548) (lf 1679437) (lf 8389615675) (lf 13087719478)) (node (lf 11879653521) (lf 1761367) (lf 3457321) (lf 126458870415456))) (node (node (lf 87420906365063) (lf 35738356244535) (lf 1892455) (lf 3178861)) (node (lf 123705863954577) (lf 56630687899719) (lf 1958095) (lf 123155906297886)) (node (lf 128655344124076) (lf 5436465223) (lf 139105000128700) (lf 123158187999296)) (node (lf 1098981675319574692) (lf 136903762026697) (lf 3473717) (lf 138555109113976))) (node (node (lf 434205) (lf 12819292335) (lf 57731273498665) (lf 3375481)) (node (lf 88255274414894044026257412) (lf 8486430125394151096454) (lf 1007667) (lf 15435874339)) (node (lf 8707709976289488437388) (lf 44535388905489) (lf 3227907) (lf 15302418532)) (node (lf 16711688361) (lf 137453652033690) (lf 3440961) (lf 16711688361)))) (node (node (node (lf 13221568645) (lf 35738222026805) (lf 12913148743045081579550) (lf 3375445)) (node (lf 120407194837147) (lf 1728707) (lf 15638012073) (lf 136349106503696)) (node (lf 127005338443943) (lf 647235) (lf 16980549845) (lf 13087703092)) (node (lf 26941055115281) (lf 14430134419) (lf 3227927) (lf 14227955796))) (node (node (lf 42333143965709) (lf 106115557138605) (lf 59930162274341) (lf 3490145)) (node (lf 1302559) (lf 117111478853765) (lf 16980484301) (lf 136349911810076)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 16980598971) (lf 123157516910646)) (node (lf 3959857203) (lf 14497276114) (lf 3309867) (lf 138553498501216))) (node (node (lf 113811198828687) (lf 106115691405471) (lf 13208337187768711561254) (lf 3342701)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 16040911023) (lf 136350046027806)) (node (lf 3288702989) (lf 7449731143) (lf 2048238) (lf 15772155968)) (node (lf 1396149973036711974) (lf 1117012018962530504) (lf 3408183) (lf 1396149973036711974))) (node (node (lf 696373) (lf 1581121) (lf 66527500738633) (lf 3473785)) (node (lf 125905424130181) (lf 12101532530700077023300) (lf 2056437) (lf 98967321215016)) (node (lf 7449485359) (lf 15101206735) (lf 3293443) (lf 16643981379)) (node (lf 136352328237224) (lf 53332555767885) (lf 3178821) (lf 136352328237224)))) (node (node (node (lf 882795696314450053) (lf 35738221977629) (lf 123709622460577) (lf 3539285)) (node (lf 981886983952629915) (lf 55531042054213) (lf 876643) (lf 92369446043676)) (node (lf 819750800968704134) (lf 876635) (lf 16443416757) (lf 123157382692916)) (node (lf 106114751783057) (lf 6241820741) (lf 3195173) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 13134568226422339960868) (lf 3457381)) (node (lf 104464343359642) (lf 125907840311429) (lf 139104127590573) (lf 98966650126366)) (node (lf 483375) (lf 7315496973) (lf 2072701) (lf 15772074038)) (node (lf 12550840499) (lf 123709622509781) (lf 3244337) (lf 138553766936676))) (node (node (lf 1225023082331250702) (lf 12953575607) (lf 1071984270166999238) (lf 3260783)) (node (lf 417827) (lf 113812943986823) (lf 16040730801) (lf 12214255651)) (node (lf 11879686309) (lf 14027448519) (lf 16779165886) (lf 13423370312)) (node (lf 12282405033) (lf 6376104027) (lf 3522875) (lf 12282405033))) (node (node (lf 253959) (lf 12953575601) (lf 15638257893) (lf 3219847)) (node (lf 125906229436549) (lf 1477237857751474244) (lf 2056419) (lf 13087604776)) (node (lf 12819243183) (lf 15101206733) (lf 3547567) (lf 116561655005256)) (node (lf 4228341811) (lf 68725987057693) (lf 3408201) (lf 4228341811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53a3e8c2cf0765 0x18f212cc25904c6 0x13dc2a847d38d06 0x1a1431045518aaa) (w 0x188634285d48aab 0x1132340c6830d01 0x155a223c44709f2 0x145c1d3444d8a02)) (q (w 0xe923ebc3910fab 0xe9a1d2c3ad09f6 0x145c2a583ad8a02 0x145c299854a8fb3) (w 0x1f7616d83ba8fb7 0x1f7e0c181d90245 0x1c822d3c6610b4d 0x1f3a3f0c7290962))) (q (q (w 0x53a3f1c5130a32 0x114212bc25704c2 0xf3c38d4261885a 0x1d2a3f2c7270e32) (w 0x1f9e3ac8749079e 0x182a3f4c5330a9d 0x198432a460b8cfe 0xe0421046298c52)) (q (w 0x1fae28c87e88cab 0x199c27a47ed8476 0x143429446678b02 0x1fc628885288fdf) (w 0x1fce29982450a9d 0x172a3fac2650ab5 0x13242ac47f78c42 0x1fee34186188ff3)))) (q (q (q (w 0x153231bc6390c6d 0xb8c1dd47fd8a66 0x15d62ba858a8fff 0x9622c5c46b0f59) (w 0x12dc3ed48018f32 0xabe15783a49007 0x10a22eac5d503ad 0x143439448058702)) (q (w 0x12c42a848078a26 0x143428b879a9013 0x146428b871a9017 0x16dc319860e901b) (w 0x3a307c1450642 0x1344272480f85c6 0x204e28b854e9023 0x205628c823b0a9d))) (q (q (w 0x16e60a2857b0b71 0x205e2e686830ce1 0x10f240cc2650185 0x14642a7481b89e6) (w 0x12e40a7481d848e 0x53a40fc26904de 0x19b42cb48218a6e 0x208e0af814e8b2f)) (q (w 0x3a2e6c6830b99 0x12dc2a847798ef2 0x209e299881c904b 0x1872134c269029d) (w 0xa54407461d8c72 0x20a62558550901f 0x1912339c6750ce5 0x20b631d882b8d0a))))) (q (q (q (q (w 0x512417c53507dd 0x145c3f445b78b6e 0x2f604b80bc9063 0xfba27ec4fd0a95) (w 0x1142419c3990132 0x13b241ac5810c8a 0x206241bc4b9034a 0x1b1c007481981a2)) (q (w 0x16b433a85ee8d8f 0x20e615a84488b5b 0x14a229ec53d0a15 0x182c32d483b879e) (w 0x19d4300465b8642 0x19d629985568c03 0x16d4336c66d0add 0x9140a7483d8002))) (q (q (w 0x19b430642458466 0x722336c3210002 0x1a0c2ff483f836a 0x25c1f748418c32) (w 0x21160da81d69087 0x211e11a8249029d 0x15e2424c0e70879 0x70403545798af6)) (q (w 0xe8427884388af7 0x15f62be86190c7a 0x188a30cc1c30a15 0x39c09446238c72) (w 0x18f629a850a8253 0x10f2425c36909d5 0x1d22426c0e708f6 0x1caa427c751053e)))) (q (q (q (w 0x12cc22148518aca 0xd7c25d832c90a7 0x215614a84eb09ca 0x60c08f814f0262) (w 0x157425485390a76 0x117422d802d0aae 0x215e0ec855c88b7 0x2166275816309c5)) (q (w 0x116e22e885708b5 0x215e28883c30a51 0x216e27188590985 0x13aa42ec53b029d) (w 0x18e4302485f831e 0xe82430c5b10c0b 0x1c43504863853e 0x15c42b7800090cb))) (q (q (w 0x15c62c085d48adf 0xbea2c0c50f0885 0xd0c26145d59082 0xbea433c4e509d6) (w 0xe5429e486988f6 0x1c6414f87208a7b 0x16ce2bf85b290d7 0x53a2edc57f0bb5)) (q (w 0x15fc2e94117822e 0x174e41e81448aff 0x75a0a2c5b50289 0x183419045b589e6) (w 0x8ae115814e8c1b 0x20f61218231029d 0x1862436c7570d4a 0x4c40a7811f0a6e)))))) (q (q (q (q (q (w 0x4c6275885902fa 0x21be40e8503039d 0x155a438c5391085 0x12c422248738a72) (w 0x21de3e985fe90eb 0x16aa43cc0710d55 0x1994301487b8fa6 0x219603b88648c07)) (q (w 0x73a033c0670389 0x12fc22241c58366 0x21fe1fb83a090fb 0x15a62b585690001) (w 0x16ba2b5c0770e51 0x12a442e45af8cca 0x2206299855890bb 0x220e3a681e50e69))) (q (q (w 0x1b02442c0790d49 0x1dc38848878106 0x222e03786aa9113 0x1122446c06f0d5d) (w 0x11ec095488f8582 0x20c364489181ce 0x225634285fc9127 0xeda44bc6850b51)) (q (w 0x83c2854899871e 0x182c316489b8422 0x16a305c4170642 0x8dc115405b830a) (w 0x227603b87908457 0xa7c096886105f5 0x227e14d83a490c3 0x1392450c4f30875)))) (q (q (q (w 0x1a8a451c4eb0686 0x210417f48a580e2 0x229e1ca83b49083 0x156a454c3970771) (w 0x1f3411548ab84be 0x20c36548ad8476 0x22c6432871a915f 0x8b6116823d029d)) (q (w 0x1182459c87705f5 0x122439c48b5885e 0x19263328648916f 0x191245cc377084d) (w 0x124c3bf4897912e 0x18fe332863e9177 0x2262332c0950425 0x11cc3c348bd877e))) (q (q (w 0x12c42a648bf88fa 0x208e0bf88229183 0x230e23384ff0ab1 0x13aa462c4c90aad) (w 0x2463c48b0702 0xb3c22c45798af2 0x9a613782689193 0x142a465c42d08a5)) (q (w 0x17d42f942098412 0x233621684568be7 0x5a42a848cf859e 0x234e42e855891a3) (w 0x1916322889505f5 0x225625982b10885 0x235611f822f029d 0x1a8a46bc42f08bd))))) (q (q (q (q (w 0x217246cc7430446 0x236e2ae855b09a2 0x237636c808b0e85 0x156a46fc4ff0895) (w 0x238642e814f04d6 0x238e00c81670205 0xbca02dc02900b5 0xa5417742f3852a)) (q (w 0x10c614c843085df 0xe6a176c29505d9 0xa4c161439b852e 0xb1614982c48587) (w 0x1f72163c293058d 0xa5417847dd878a 0x130e25184c285e3 0x12ba033c20f00cd))) (q (q (w 0x37408a420f8936 0x6ee06f81ba822b 0xaaa156c28b0559 0xa3416c42ab8516) (w 0xb5e14682d685b3 0x131a076c0db01d9 0xa2c15444af893a 0x3be06d80ee8553)) (q (w 0x1ffa263c5190fe5 0x146c41c47f3878a 0x20e628a887c8fff 0x233a43ec51b111d) (w 0x52c42a488f88da 0x215623d88608297 0x22bbc5770001 0x15cc000456d8ada)))) (q (q (q (w 0x15ce2e381ba8003 0x6ea2e3c5c90375 0x177410141bb8b8a 0x80e2ef82028b8b) (w 0xc822e4c6090641 0x18941f443218c22 0x177633484f487d3 0xfa227ac66b09e9)) (q (w 0x1a0c2ee43e98d0a 0x163e31c858e8bbb 0x16422cec5f50b39 0x17d410145918bea) (w 0x168e33e85a28407 0x19622efc67d0c55 0x19f40dd45f58cfa 0x172633e85c88377))) (q (q (w 0x19422cfc67f0b3d 0x19fc2b646098cfe 0x1846330865e8adb 0x22e0c6610b81) (w 0x18cc2bb40018cc2 0x16362f4858c8aef 0x170a2f2c5e90bc9 0xa5c00745c38bd2)) (q (w 0xa4e149800e852f 0x3a2f4c6e3001d 0xa5400742898512 0xa6614c800e852b) (w 0x3a192c325001d 0x1dbc00746258dfe 0x18ce3af800e8c57 0x3a31cc763001d))))))) (q (q (q (q (q (q (w 0x1df400746518e8e 0x197e3b3800e8cb3 0x3a330c72f001d 0x1dac00746698ee6) (w 0x19f638b800e8cd7 0xcb2007c6a9001d 0x1c196400d801a 0x2e005832c800f)) (q (w 0x133c0058007052d 0x10fa196c393089a 0x206c0e4467f81ce 0x12dc196468381ce) (w 0xe9c3ec83910946 0x11e43c2432d8a2e 0xad4187468588fa 0x1a0a354c3810916))) (q (q (w 0x1de2341c5cd0fa6 0x1f24003800b001a 0x1bfe3e9843a8dc7 0x1c5e259837f09c5) (w 0x183a397c16b0a9d 0x10f424d81590672 0xb3c391460f8876 0x62c13a47478e32)) (q (w 0x1d7e29986750ab6 0x1d8e3c984770efd 0x1c823b3c3770841 0xeaa3b5c71908ee) (w 0xe2c336476f8536 0x153c0b188208ee7 0x44c2e941638aa2 0x14cc2ad45d3821a)))) (q (q (q (w 0x69c0cf814e8efb 0x69e08888ca833f 0x4b2332c1bf0cc9 0xe54421481b83aa) (w 0x1aa421c5351043 0x1ae04981c1072e 0x67e345873f033d 0x166239fc5b31035)) (q (w 0x15e240dc08d0002 0x1d02430c075010a 0xfc41d048cf83ba 0x97c13286c091cb) (w 0x23a607181ce91cf 0x1df2475c5370a9d 0x42c948ed84ca 0x10ec07482a891df))) (q (q (w 0x31c35248f18872 0x44422b48f38d1a 0x23de28c83a691eb 0x194247cc2db0769) (w 0x23ee003800b001a 0x19247ec29f05fd 0xa1a01dc03b0062 0xf403248ff84ca)) (q (w 0xa5c018800706fa 0xef41ed8397072a 0x614090845d0776 0x30c2af804f00a6) (w 0x1bb2018c27103b6 0x36c070803d8876 0x196042856e809f 0xdf606980c90d0d))))) (q (q (q (q (w 0x452112c5e10449 0xa2c1d0445d885a 0x5040cd45e1851e 0x1fc336413d827a) (w 0x240612c877c8283 0x24163fe89038972 0x241e0e781bd03ed 0x24262d980230255)) (q (w 0x1df2485c4b904b1 0x32447f490d84e2 0x1724327820e921f 0x4aa2e4c1590936) (w 0x5bc0b9891181c6 0x63c0a8803f0336 0x2456009843e9227 0x10fc279812703ad))) (q (q (w 0x1f4c33d85db0872 0x56410749178ce2 0xaa42bc85f89233 0x1ff248dc28b0026) (w 0x247611d85190956 0x247e1c783c1076d 0x1cec490c4c90ce9 0x245607489149247)) (q (w 0x21a2492c0850ada 0x4f2493c28d0516 0x105c30586310b82 0x71607181c4827b) (w 0x10c2494c49f0875 0x19d40de850b0992 0x1d5c395838f0a66 0x912495c5190e96)))) (q (q (q (w 0x1d4a496c4a5030e 0x19d426284c9034e 0x236c11b88fe925f 0x20436c8265019a) (w 0x247c3c683710d32 0x24c60c781dd0e86 0x1b020a0c1410c15 0x182e11c81dd11fe)) (q (w 0x24ce06e80db0255 0x24d625682a30af9 0x1f2066c0cd11fd 0x117421e48ef91de) (w 0x248c3a1445d8256 0x14cc0de80309247 0x1d5c361868d11e6 0xc649181dd0eb6))) (q (q (w 0x206c49bc02508ad 0x20ac03a843b024e 0x10b4338866f0fa6 0x63c09280310a46) (w 0x18742f08071073a 0xc62de86091232 0x7743ad890d0d85 0xc5420b461d9246)) (q (w 0x16ec2ef80310622 0x232a018c5230cf2 0x66c49cc17702e6 0x148c337882b0062) (w 0x2142b640318c3a 0x1f1249dc19b0b7a 0x1df449ec55d0992 0x73a4a0c265127f)))))) (q (q (q (q (q (w 0x250436c85190476 0x24be497875a9287 0x75c0d989111285 0x5d40bb8173034e) (w 0x178449780751276 0x176c2d987fb1056 0x148c33d86710cde 0x18fc33b40318062)) (q (w 0x10b4291843b0c7f 0x1b6436a89009223 0x19bc415892f1282 0x54c488861d0a46) (w 0x1aea36ac15102b2 0xc437a86e111da 0x15b42de40318daa 0x244c13446d58336))) (q (q (w 0x1c4352886d0efa 0x7743ad87570d1a 0x16f4151857d0956 0x248c2bc856d0642) (w 0x5c40bb81731196 0x19bc41585b30daa 0x19c43fd85e100ea 0x1cf20b8c67b00fe)) (q (w 0x1b563aa817783ba 0x5c636a81710a45 0x17841d082a30cd9 0x19c43fd807500fe) (w 0x24060ee874491db 0x1f4c14784f10c1d 0x54c291867111da 0x1b540b8813b0272)))) (q (q (q (w 0x8ec48241718102 0x1bd4370860f8a32 0x49c48848ed8de2 0x12bc18a88cb1232) (w 0x19bc4158939082e 0xd6c22849058a46 0x250648283551227 0x16ec30485df0bea)) (q (w 0x20ac49c819b0b7a 0x177e21685230cde 0x15bc07482a50879 0x4f620b862f027a) (w 0xc4c2fac919122d 0x214279813d0516 0x66c0ba817303ae 0x18b431886090b82))) (q (q (w 0x1f4c33d85db082e 0x2464492413d8ce2 0xc740cd85bd0c12 0xbf44784313862a) (w 0x17ec32b82d91232 0x4ac07485790bf2 0x5cc0eb808509e6 0x19ec2d985db02ea)) (q (w 0x19e430286710fa6 0xc7418a83130a46 0x19c43e985df027a 0xbf448d413d8a46) (w 0x2142b680e9087e 0x66c2de86091232 0x246c32b85f48627 0x181407482fd0af2))))) (q (q (q (q (w 0x5cc042812b0cf2 0xc5c1aa831302ea 0x1f4c302813d0622 0x19ec33886790b66) (w 0x23b42ef861d0a46 0x2ae05588ee827b 0x2aa0bac01307ce 0x15bc2cd81750122)) (q (w 0x10ec21f82910026 0x19c42ce89090fa6 0x54c0aa85230cf6 0x4f409d815902ae) (w 0xc647681c70062 0x5cc09580e90af1 0x24619085c30336 0x248a055c92b0eb5))) (q (q (w 0x55649c813d83ba 0x3a42b785bf0336 0x8ec11c86b882af 0x168c152845c82eb) (w 0x66c2de85bb0ada 0x1fc048815702aa 0x19bc2d987d31056 0x23b4291867b0ce2)) (q (w 0x77439640918daa 0x54c488813c82ab 0x2ac0aa809102b2 0x102c20881710102) (w 0x23b420d84190062 0x24da018c5670ac2 0x18bc4a040238046 0x16642cb86090c22)))) (q (q (q (w 0x20ac011808d0b2a 0x187421685230cde 0x24601c805c811b 0x2ae20b804d062a) (w 0x2ac188835d0121 0x15bc31a85850b12 0x1d42f0807110c2 0x13402e4091810a)) (q (w 0x18c42b685750022 0x93449f40ab8c5a 0x17405385c5027b 0x51402689050372) (w 0x23bc2c486530cba 0xc7c33981970ade 0x2ac20b83e507ce 0x64c291867b0b22))) (q (q (w 0x1342c68656814f 0x4421f805d041e 0xc5405380e90026 0x64c0cb80ab082e) (w 0x19c43e9867b0b22 0x247421c40a78a46 0x2ae14582910ef6 0x194c48c813d122d)) (q (w 0x17448d80110ade 0xd6c1ae82fd034e 0x2ac053831106aa 0x181449780850122) (w 0x16443fd87d31056 0x19ec338866f0cf2 0x23b40e3808d0a46 0x148a046c193032e)))))))) (q (q (q (q (q (q (q (w 0xcfc2be80918ce2 0x29e151859100ba 0x504053867b0a45 0x1d12053c0750172) (w 0xdc0a040ab82aa 0x2e402e801111de 0x148c33d859100fe 0x71c36a80ab014e)) (q (w 0x1044040808d11da 0x106c018808d0816 0x1caa008c5610ace 0x10f2018c6c3121a) (w 0x8c40d80e90026 0x19c433787d31056 0x1874055842d0a46 0xcd448c403791da))) (q (q (w 0x1584498879c811b 0x1b6448786b8814f 0x4f6251890a8157 0x2ac28c877d0ffa) (w 0x2ae0c7892f02ea 0x12140a0c4c909d5 0x2ae03880aa82ab 0x29a0abc42d0871)) (q (w 0x15842b3892f0fda 0x2ac291866f1056 0x19e44158637083a 0x159c01b85230cde) (w 0x9140e740378ac2 0x7743ad87570a32 0x9bc44040a7837a 0x29c0ee875b09a2)))) (q (q (q (w 0x1d0c3f6872a814f 0x1d5c40f87fc8157 0x7740e581cd0eb6 0x148a0b8c1bd03b6) (w 0x4ac0bac5af0cee 0x5c60b881090337 0x73605580a701c6 0x732152c1dd0dc1)) (q (w 0x158400880370102 0xcf421f40118ace 0x4c3364037866e 0x13c21d843f093e) (w 0x13e48480370b92 0x153a054c0a90071 0x8ec0e6c1cf0a06 0x16e432b43138a32))) (q (q (w 0x1f219bc49b1232 0x1d5203ec3f107e6 0x2a219fc7cb0fda 0x24ec2b7805d0b0a) (w 0x246a054c591010a 0x29c05543e7873e 0xcf619e8438814f 0xc841fb83fd11dd)) (q (w 0x15e4000859300fa 0x14640e6407d810a 0xfce264855c839b 0x24f42ae84c5034d) (w 0x24bc18986d904ca 0x148c337882b0102 0x1e721fec0e3014e 0x5c405344118a3e))))) (q (q (q (q (w 0x8a2053c3fd0156 0xcdc32b85c50bca 0xf8c1f081591232 0x1f4027891500da) (w 0x7540b980370ce6 0x1f4c2d9812b03a6 0x13e291867b0ce2 0x1fb43e682591279)) (q (w 0xbf41ac80a902a2 0x246421f83e706d6 0xdc484856f0ca6 0x16cc095811102e6) (w 0x2464314840680fb 0x1f403a891500da 0xcfc0e3804f0632 0x24bc01b86790c0a))) (q (q (w 0x20ac33d86710fa6 0xff405385230cde 0x1fb43a240118022 0x4647680110ef6) (w 0x132424282e108bd 0x13e2168022806f 0x42036c38f0755 0x126c49440118ace)) (q (w 0x29e1b582fc80fb 0xbfa054c01d0525 0x1584008415986e2 0x34005862a8023) (w 0x183c3df4171800e 0x1d440e9c7bb0ac2 0x4ba008c0110ace 0x146420841d581d2)))) (q (q (q (w 0xcde30286788453 0x1d6a19fc4c908c9 0x5d409743e3904e 0xff606480a282eb) (w 0xef2203c1a1029d 0x1d6a208c1db005a 0x23ea20bc5610fd2 0x134433a441b8eae)) (q (w 0x15843ad843f848a 0x105e2b38757082e 0x105c22ec5610451 0x1b6428187f4882f) (w 0x20407181cd039e 0x9dc0ee80ab02ea 0x128e268855c82eb 0x8dc45687cd04b2))) (q (q (w 0x105c2b081750476 0x15f20bac45d0022 0x1a9219ac331066a 0x15841f1841780e2) (w 0x1d6a0bac1750ace 0x24f21f1c5670ac2 0x44418986d904ca 0x16cc097812d01c6)) (q (w 0x2ac04085230cf6 0x1b62055c27703ba 0x1584055445d8fea 0x1a2a008c1750022) (w 0x127c21c40ab8362 0x133c33a41758936 0x15d632486768937 0x14e029837900c5)))))) (q (q (q (q (q (w 0x1d42031c00d0529 0x6a414343798ace 0x161613280c911b6 0x74c008847906f1) (w 0x912008c01108f2 0x10fc3f541d389a2 0x6440ca85b686f3 0x133408d8460887f)) (q (w 0x442b3874c8b13 0x1c005865e8b1b 0x1eaa2c9c7a7001a 0x442c685610fda) (w 0xef4282845e8023 0x163624282e10992 0x165600885650eb1 0x14cc26382690ab5))) (q (q (w 0x16661c783bc8b2f 0xe1c16485d50741 0xf6c14f83b70776 0x1fa22cec78b0f36) (w 0x131c134888103a6 0x74e3f187cf0f92 0x7da2d1c38b0741 0x44092859503a6)) (q (w 0x13b41a0806c83a7 0x14e424c86e30976 0x156c46d84cf0992 0x20436b82650aba) (w 0x4940ee87410a3e 0xfe42ce4595831e 0x11ec20c85950f36 0x236a2cac78b0f7a)))) (q (q (q (w 0x225c096459d84b2 0x1f0c08881a70b73 0x1b5a2ddc4c50992 0x157413285bd8102) (w 0x1ef423d85950b76 0x1ea40ee87410f16 0x1f3a2cac01103a6 0x1f242ce8595098e)) (q (w 0x234a2cac01103a6 0x16ee0d481a104b2 0x4aa2dfc2a105f5 0x10b4088843d10f6) (w 0x170e25c85508b83 0x4aa2e2c1110255 0x69c32685b311d2 0x69c1ab84568b93))) (q (q (w 0x1756088842d08de 0x131427b85030b91 0x1b5c132855d0ab6 0x8dc23781110102) (w 0x1f242c6859d0f86 0x121426488a28b1b 0x1d022e4c4c90b76 0x1ea43de81dd0b1a)) (q (w 0x462ca81d30022 0x118c22f8187029d 0x153c25c84ff0a6e 0x14dc2a641d38aa2) (w 0x19d40c588e08b1b 0x1e322cac4c70efa 0x15943ce45df8aca 0xe3c1e183a68bcb))))) (q (q (q (q (w 0x1caa304c5130beb 0x2c054460f83c2 0x184600382c48153 0x1a8c2b288270e85) (w 0x1cac304873300e2 0x118230ec01103c2 0x120c264855709fe 0x155c27f845e8c53)) (q (w 0x120c31484c908b6 0x75c2ed864c8c53 0x142c26281b31196 0x9cc46d462b8aae) (w 0x18d6121883d0c5f 0x1b2c3cc85950bc9 0x197600886090102 0x4432e86090e95))) (q (q (w 0x16542ef46098c3a 0x19763c480810d92 0x23f2339c38b11c9 0x170430382d906d6) (w 0x9e407288550e7e 0x218403285fb028a 0xa7c23d808500ea 0x1cfa1b5c251049e)) (q (w 0x9e60ba864304f2 0x36c2e086290ddd 0x1dc426284548cef 0x17f4314855d1056) (w 0xdac1468291124e 0x11ec12682790cee 0x16543694279853e 0x23f21b5c7c50f82)))) (q (q (q (w 0x1f4c3018439011a 0x6e40eb85d70bb2 0x3a40328653028a 0xa7c23d842d0b82) (w 0xdae314836a811b 0x4b40dc85710b51 0x194072808d028a 0xa7c23d85c101d2)) (q (w 0x11562d6827a811b 0x4fc0c88227025a 0x39403285e3011a 0xa7c23d85c101d2) (w 0x1c40e3856506d6 0x732046c2790102 0xfe43bd8279848e 0x1fec09585e101c6))) (q (q (w 0x1a9c30385ff0b66 0xdae038847b124e 0xbec2fd88cb05b1 0x1904415860510c2) (w 0xc6c24e81750c76 0x21414f847b011a 0x21ec21e408d86d6 0x5d606d80e11266)) (q (w 0x18a43e287c106f1 0x5d404681110aca 0x23632e847b053e 0x1efc2ca80810da1) (w 0x4404687bb0aca 0x140c12181ce811b 0x1c4352855b11b6 0x140c284862a8637))))))) (q (q (q (q (q (q (w 0x2043618635039e 0x1704071831b049a 0x144c31487530862 0x1c435287510eae) (w 0x1d4a18dc75108f6 0x213c18d81110c52 0x44304808d0e92 0x91c412408d8c3a)) (q (w 0x4442dc84568637 0x101a1b5c46f085a 0x12a42ab44078352 0x131c12c44a5894a) (w 0x440f5808c8a13 0x15c626b855c811b 0x1d0a2d6c2c90779 0xb8c03145b987f2))) (q (q (w 0x61c08f406385b6 0xea171c46308be 0x129c218403b831e 0x175e40e86a2894f) (w 0x124c29445d987f6 0xf2430ec5130c13 0x236008808d0c57 0x1562320c4cf10b5)) (q (w 0x15943d5465d89a2 0x1d343d38379011a 0x9cc2ac4379811a 0x1c4357467789a2) (w 0x1cfe04086cc8dab 0x1e2600881eb06f1 0x12b614e84ad0871 0x11423d3c3450589)))) (q (q (q (w 0xd3c22847c1895e 0x116c230435386a6 0x14441d4445b88be 0x1f2e258854a8f93) (w 0x13842a547cd8a2a 0x16ee26485ba9037 0xb3c40fc29f05f5 0x218625984ec90ab)) (q (w 0x21ee38084710e15 0x17de2b485f70555 0x228e25a80fb0889 0x1fa2456c42f0889) (w 0x10bc22d48d38482 0x21c2bc44818902 0xad41d148e58642 0x13b2476c3cb11d3))) (q (q (w 0xf1440248ef8702 0x37406f81d6900b 0xa341b482f891e3 0x14441d348fb8516) (w 0x242603786a6920b 0x1d82485c0770ec1 0x123c294491580e2 0x245e03886a6891f)) (q (w 0x1b1248ec3eb076d 0x1a9c04b89238102 0x24741e1876100e2 0x15943bd49258e5a) (w 0x24ae1fc85e09253 0x7ac497c0770e29 0x90448487149263 0x2243b249378476))))) (q (q (q (q (w 0x24f61e683a69277 0x24ba49fc3d10ca9 0x23d437e4941903a 0x11a424184950ee2) (w 0x19263248291051a 0x19243b0861b1255 0x1cb4492893a9287 0x100e20185e0924b)) (q (w 0x53c2f0c2630945 0x35c14480b50086 0x1a9c04c809b0472 0x1bf2021c77500e2) (w 0xefc49d409983d2 0x147c4a3c3a7128b 0x10e1f580430ec2 0x25261f583bf076d))) (q (q (w 0x24ea4a5c66f0a45 0x1c54485872d1292 0x1082021c72d0086 0xe924a4c381078a) (w 0x240c2a8494d856e 0x15842f0877b11aa 0x1ddc3ba80430ed2 0x13442ab4043924a)) (q (w 0x152c103816b029e 0x1dec1f687750a9e 0x240e1c284248bc3 0x1d824a7c3810eb9) (w 0x178428b8519125e 0x10c3a285630ef6 0x117a021c9250eee 0x1d1216ec4d505ba)))) (q (q (q (w 0x159c3b445e18ace 0x25462b1877a924b 0x15724a9c32d0ef5 0x1c1444955899e) (w 0x23024abc377001a 0x8e405048c18a2a 0x18fc21e4959840e 0x256e37e84790a46)) (q (w 0x148a4aec5610ef5 0x11f417d495f866e 0xb8a4b0c28b051a 0x1dc43b682e1085e) (w 0x11f423984790eba 0x242171c6fd08d2 0x5a408040918fa6 0x2596120855092c7))) (q (q (w 0x259e148828d11e9 0x255a4b4c2410a9d 0x1fb43bd495786fe 0x11041d5496b8ac2) (w 0x70440e80a08883 0x10c0e78503037e 0x256a4b6c23b0a32 0xa44145876d03d2)) (q (w 0x25b440480e312b7 0x9642b8496d8476 0x1dc4217889b029e 0x148c337882b12ce) (w 0x1bf4396877505c6 0xe042dd814085c7 0x1a4171893a8ae3 0x3fc07d80f50512)))))) (q (q (q (q (q (w 0x38c4ad872d0a3a 0x20ac4b3809885c7 0x1db423585230cde 0x1814493809892b7) (w 0x1db423b85230cf2 0x1da424285708133 0x1d744ad87710ac2 0x2663bd87750132)) (q (w 0x73c13e84a30455 0x256448745718eea 0x70405080a3080e 0x26428e8571037e) (w 0x10c3ba896d05c6 0x251421140998e5a 0x7062b0876901ae 0x1dec171c51711a5))) (q (q (w 0x1c5439689090382 0x26438a890b0132 0x70611f854c8133 0x1bc2b8c8d30d4d) (w 0x2426103854e91a7 0x1d1247dc8fb129d 0x1f524a7c09912a2 0xe3c49d4959877e)) (q (w 0x152a4a3c517128e 0x2074353495b896e 0x14cc03b80710e2a 0x253c39689470ec2) (w 0x26604c8745124a 0x14cc28689090141 0x251e324861a9213 0x253e148828b1091)))) (q (q (q (w 0x1ddc4b6c50d0fd1 0x14cc33b496f8132 0x81c42380a312e3 0x1ddc3ba890912de) (w 0x24ba484c0430132 0x1bc38a496f848e 0x25d61d3876092e7 0x25de38a89710489)) (q (w 0x245a4bcc069076d 0x25e41e1876112de 0x1dd40378976922f 0x27e10386a7013e) (w 0x27c049808b0d89 0x24f204fc9170eca 0x27c4b649178a1a 0x1ddc021872d1212))) (q (q (w 0x192427a40438132 0x1da40218928813f 0x17fc3e9894e89eb 0x1e2423d88690e2a) (w 0xa3404481ef0dfa 0xadc3ae876d0516 0x13d43a283a50582 0x1cb404c87770512)) (q (w 0xf0c49d42898ed2 0x2643bb828909eb 0x13d41d342898e5a 0x1cb4288828900d2) (w 0x259a144c0990eee 0x8342ad44f588ea 0x24c43a246498422 0x7b449749098aca))))) (q (q (q (q (w 0x1da2498c6fd1253 0x1ddc3b0877b1212 0x10e02182890132 0x255a144c4c508a1) (w 0x181443449098eea 0x120c294493d8c96 0x25be1e3893a92af 0x242a4bbc0d70849)) (q (w 0x17d24bcc5290a22 0x1dc3b085f58a22 0x25f624a86fc92f7 0x1c54044897b0ec9) (w 0x25ee04c87770e5a 0x181424988690eb9 0x120c3b889670c96 0xa2c14681ed0dfa))) (q (q (w 0x25bc294497f88d2 0x14a24bfc51312fe 0x1d941e389818912 0x144c4bf876d0112) (w 0x2643bb804312f6 0x33c21340438e5a 0x1a3c04083850d8a 0x1db4146836b0332)) (q (w 0x1a3e24187708133 0x2661e384890132 0xe542ad82650145 0xedc4bdc6490a02) (w 0x2439680990e8a 0x24aa04cc3c70086 0xf0c4a14947928e 0x20ac4b3868e9287)))) (q (q (q (w 0x1d82347c2fb0bfa 0x1da44a189471132 0x25f43bd872d0132 0x142c295809e8133) (w 0x23dc38a8067036a 0x1cb4148828f0862 0x2641e1850d071e 0x27e24184890eea)) (q (w 0xebc1e3808d0ed1 0x81c2a6408d925e 0x91c2a944318a1a 0x14041ca84310142) (w 0x10e41db87150956 0xa2c3b6808d129e 0x143423480090522 0x191c3e984890dfa))) (q (q (w 0x125423486fd12ce 0x27c3b084830ee2 0x266021872d0132 0x1d7423a864509e9) (w 0x24a437e85290792 0x1d84145828d0a1a 0x13d4498409f8bea 0x1d7449586171056)) (q (w 0x10c61e383c90ed2 0xedc2a9c4fb0a51 0x27c3bd84310c8b 0x26439685f50ec2) (w 0x10c641282c2813f 0x117a323c3c90775 0x1db444cc42f0992 0x1bf4323875d08f6))))))))) (q (q (q (q (q (q (q (q (w 0x14a247bc2eb0232 0x23dc19f4943878e 0x13e4294433f85d6 0x1d84046893091ef) (w 0x23de21788f70786 0xf1c1dc84fb1285 0x154c1dc493185d6 0x38c43a877a8773)) (q (w 0x16cc3fd812b1256 0x143c17d86070bfe 0xee41e18761011a 0x118c084828b051a) (w 0x1bf43ae89310ed2 0x23dc23181190c8e 0x27c3b882eb067e 0x108a046c0430132))) (q (q (w 0x132422d40998196 0x4662648480813f 0x24ea19fc1cb0889 0x1fba046c72d011a) (w 0x146c47443b98926 0xb9e17383bc88b7 0x1dea2a9c47d0a45 0x25ac38a856111a6)) (q (w 0x191c28b895c8c8f 0x1dec03885708c8f 0x234e3b085718ac2 0x1dec4698519125d) (w 0x178432387610ac2 0x1cb22f0c08d0eee 0x145c48546478112 0x1df2469c54f0e2a)))) (q (q (q (w 0x2405088e9841a 0x165438a48f7923a 0x23dc1df876100ee 0x243ba88e9013a) (w 0x23de299894091d3 0x1d9447483bf0ec2 0x17843b480430c8e 0x247628083b69217)) (q (w 0x108c40e80ad11a5 0x1d94474890b123a 0x10c2f087690c8e 0x234e046877712a2) (w 0x11f4291833712c1 0x248c0688422866f 0x17843b488d30e8a 0x11c441a48e98e5a))) (q (q (w 0x132447d87710bfa 0xfb42ab8425098a 0xa4414686490146 0x20d606b87770eba) (w 0x20d4485c3810849 0x5242ce483581ae 0x20d63ba8835013a 0x20644bd802b0779)) (q (w 0x2441a894507ae 0x23a441a80d11216 0x17843b488d30e8a 0x1cb40218009011a) (w 0x35c11c80b08087 0x17860658922811b 0x20662b188f70ef5 0x20d639689450ec2))))) (q (q (q (q (w 0x20d435389451229 0x23435348358e5a 0x1d8403b80710e2a 0x234e0d68140811b) (w 0x1cb402189450119 0xa5a41ac8350e8a 0x541858393004e 0x1aa415a88ed0ffe)) (q (w 0xcde19b875d0702 0x1dec354c5330f95 0x1a9c06b87450ac6 0xcde19b876100e2) (w 0x1dec2b181e90e89 0x1bf407a84450962 0xcde28e8835066e 0xe923e5c00b1211))) (q (q (w 0xcdc21148e9856a 0x20643534337906a 0x10c046874500e2 0x14144ba808d873a) (w 0xcde28e8835066e 0x192c30289610eb9 0x1dc43ae86fd09ea 0xcdc23f848b091a)) (q (w 0x11e429143378e5a 0x23b641a86549033 0xbea046c08d0ec1 0x11dc29186790c0a) (w 0xcdc3b688ed0eba 0x163219bc28b051a 0x1dd43e5458d8962 0x5fc274477586ee)))) (q (q (q (w 0x1d142b189528f97 0x23441a842301ae 0x20d629c83ee811b 0x234353833712e5) (w 0xcde1b0855c811b 0x100c35385e10845 0xbe42ff87fb0e5a 0xa34145842106d2)) (q (w 0x1d841c8883485f3 0xeda021c04305f2 0x10c3ae42f9872a 0x10843ba84210702) (w 0x1dd429a881a8087 0x1dec28684210a52 0xdfc04687770086 0x25bc39640438842))) (q (q (w 0x10e04687770086 0x25e2046c2210391 0x18ac38a83c90926 0x100c32387648807) (w 0x178612388088807 0x20ac27a81190ee1 0x17843bd892b0c2e 0x1c435386470f12)) (q (w 0x1d7402187690e5a 0x215c3b0892f0806 0x1a3a08cc6470eca 0xa2c146811908d2) (w 0x466201875d0e5a 0x125432388570ec9 0x1d82201c1190dfa 0x46437e84031252)))))) (q (q (q (q (q (w 0x1c5428c85708233 0x1da42b0877b00ee 0x100e08c87770086 0x4643bb80431249) (w 0x13d4201874489eb 0x13d61ba84ea8807 0x100e20188310ec1 0x15c6276836109c9)) (q (w 0x1d143bd89370805 0x1ddc02187690ac2 0x10c3b485670232 0x1392021c1190eee) (w 0x49424c411989a6 0x185e26784ea8807 0xa44145846b0871 0x11244b184428c57))) (q (q (w 0x111a323c4fb0a0a 0x1454354468f896a 0x5ee0bd84ae8d53 0x23ba1d1c5170745) (w 0x220237ec4b5034a 0x59c0804715898a 0x1dd613881da8e5b 0x190619183770c81)) (q (w 0x2c003800d0c71 0x9ac33247998f32 0x53c42e883d0ccb 0xbca0d1c1ab0346) (w 0xc2c1878363004e 0xbce16782fa804f 0x402187c3cd0fe1 0x16040b287f1803a)))) (q (q (q (w 0x20242a584ff088a 0x91c35241658962 0x23b606888fe9037 0x2202477c395105d) (w 0x8140a748f784d2 0x24262a7854b02d6 0x1ba248ac4c10895 0x1b7c30e83c90112)) (q (w 0x37c046461d83c2 0x1594375408d81b6 0x24962b186e09247 0xf2c494c5610dd5) (w 0x24c614f843c925f 0x1bd249bc5630de5 0x46c45a4925924a 0x24ee255843a916b))) (q (q (w 0x158c37a84d111ed 0x77437081470de2 0x231a4a0c1e10de6 0x251637585bb0992) (w 0x1bc411582451249 0x24964a081e10de6 0x1bcc2b187eb0de9 0xa96152892503c2)) (q (w 0x3d4492c4b11159 0x11dc23886ed0dde 0x1df24a0c4690a32 0x252a4a3c8f1049a) (w 0x342f4494b8c42 0x10a22f4c0070016 0x1c434e494f870a 0x19524a8c533103a))))) (q (q (q (q (w 0x254437389538796 0x250423e86da92a3 0x19bc29189510dca 0xa9436f89470c42) (w 0x25760f486da9283 0x148c33d85b31266 0x11ec40486ec92c3 0x1bcc0f686db0dca)) (q (w 0x2504379861d1282 0x1bbc49286ec92c7 0x2544372847508f6 0x7b436d89630396) (w 0x2504379851908d2 0x12ac25f803c924b 0x25c412288e10ffa 0x38437880810d76))) (q (q (w 0x4ac2d587d30a32 0x1b7c06d80dd124a 0x7b436d403d854a 0xf64a086f3007a) (w 0x23c4229824d0e29 0x4ac2d486211056 0x1bbc30e86e508ea 0x1b6c07080db01ba)) (q (w 0x12fe15286df03da 0x210c2c080070585 0x1a74258831b0996 0x120421786f100e2) (w 0x3ec41c44818dce 0x20424086ba8c3b 0x1ba43c488570792 0xf437581ed0db6)))) (q (q (q (w 0x12fc29482a50dbe 0xa9436f80890a32 0x12fe04486de8903 0x12241bc4621854a) (w 0x1b6c240862103d6 0xde601e86eb03da 0x7a446087890db5 0x1bac2b386e10476)) (q (w 0x14cc1bc86f3007a 0xf615286df0112 0x250a152c4c91101 0xeea1bcc5130906) (w 0x20ac22b84818592 0x4aa35dc0e101ba 0x14a423486bb0b52 0x3741e383790dde))) (q (q (w 0x7b436d851301b6 0x1aee262855c86f3 0x7ac37083791245 0x24ca1bcc03d0dea) (w 0x1884374471588d2 0x16aa1bcc3790c43 0xde449b46ff8dfe 0x257201ec03d0dea)) (q (w 0x1b841bc86f308fa 0x7a437048f1807a 0x23c44b04925807a 0xde4379803d0dc2) (w 0xf401b86e4807b 0xc2c14d817491e3 0x11e437583c50702 0x23c421786ed0022))))))) (q (q (q (q (q (q (w 0xb8449286db090a 0x1bcc1d7803d0dca 0x1bb2008c62106f2 0x11cc291403d928a) (w 0x1bbc49286db0c43 0x23c61bc86f30022 0x23c433d85b31265 0x1bbc49286db08e6)) (q (w 0x461bc86f30022 0x1b721bcc65b095d 0x116a046c011011a 0xeaa22dc6ed125e) (w 0x1b9232dc51b056a 0x66c23e847908b6 0x17741c381e50de6 0x37437380df01c2))) (q (q (w 0x1b840f186db01b6 0x20ea046c5cd011a 0x35c21440dd8a22 0x12fa070c3810796) (w 0x133c27a408d811a 0x37c2a081c88337 0x23400886dd01b6 0xf4377408d8b9a)) (q (w 0x11cc23c85610dca 0x1b6c379852308fa 0xf637881e303ca 0xc3a1c3c3cf0c11) (w 0x1b6c2b286eb0e2a 0x1b842b186f303ce 0x19c42d586e7007a 0x1b7201ec4bf011a)))) (q (q (q (w 0xf2046c01100ee 0xf600886dd00ee 0x235222dc5010755 0x9a43be44bf89a2) (w 0x1bc43f487db02d6 0xf2c21444f58a2e 0x1a722e6c3810a83 0x13d436f45dd80de)) (q (w 0x1bd404686e70112 0x149404f403d807a 0x120c04f44f589f2 0x1ba41e383b6813f) (w 0x1bd449184fb007a 0xf0c1c783a70a1a 0xf4374808d0dce 0x14940f786e08a4b))) (q (q (w 0x5d414d87c88a4b 0x215c23484890dda 0x234373838f0786 0xf437485250db6) (w 0x5d637885e8811b 0x1b9a292c01d0585 0x72403b82151026 0x4436e80db01be)) (q (w 0x9a442385c281b7 0x37e378877d04de 0x14cc4a387f701b5 0x1b742ee80df0dbe) (w 0xe3c4ac40db8022 0x1776120882481bf 0x24da06dc0db0de9 0x5d22f4c0db011a))))) (q (q (q (q (w 0x109c45c837f05f2 0x1b9a0bac03d0dd2 0x1ba40ba83bf00ee 0x24a400886dd007a) (w 0xf604686f301b6 0x1bc34e80d71251 0x4436e808d0de6 0x17a437080db007a)) (q (w 0xf628687fc8023 0x232a046c46b1199 0x11ac02740db88d6 0x3360d880cc809f) (w 0x24420bac5150b19 0xcac320458d88d6 0x17a623d88fc8657 0x17020b2c50f02c9))) (q (q (w 0x11bc0d345c188de 0xc9e19385c8834f 0xcd22e4c4011269 0x12240b243338666) (w 0x11cc23c87b882cb 0xfc41fb8320866b 0x1a7621688488c83 0x15440e685010881)) (q (w 0x2a2220c2470a9e 0x13ac26980a9801a 0xb1409a81330606 0x53c00e83450206) (w 0x14d40b483a70756 0x154425485010a6e 0x145c123881d039a 0x4d645f887a8267)))) (q (q (q (w 0x24623580910d39 0x12a6088846f0255 0x4aa36dc8410741 0x442fb46dd8226) (w 0x1406580a28bef 0x238c08180b3016a 0x1b7e29a881c8147 0xf24370c0890e99)) (q (w 0x732372c1e10e56 0x1d4442785c101c6 0xd7c17481308dcf 0x1b9c3a981d308c2) (w 0x14343ab85290dca 0x7b437d84d31012 0x1d4a098c1e10e56 0x4c424184930dce))) (q (q (w 0x7b40f086fb0e56 0x12e40a7874b1012 0x13fc28085370266 0x1d5c40e88090aa2) (w 0xc6c36f841b048e 0x186c30182f28263 0x1d2a0e9c38910c6 0x186e35282e980e2)) (q (w 0xd142a846e58262 0x1e2448b874e8dcf 0xbf2374c74d071e 0x22430746eb86d2) (w 0x1bec24486e50dd2 0x215c370460f892a 0x183e30781e10e56 0xba2370c4c51095)))))) (q (q (q (q (q (w 0x4c609886a50c1e 0x108c212838107ad 0x16d62da845285d3 0x10b4307c2cf08a1) (w 0x5c63dd81708dcb 0x441d982d30cd9 0xc841fa83a08dd3 0x1bb600885790bee)) (q (w 0xeaa0a9c15301dd 0xdfc21246ef858a 0x1bce1df83a28de3 0x13e627c85050755) (w 0x15a22e9c0110ba5 0x4400045698022 0x15b6008856c8003 0x15e237ac0110ee5))) (q (q (w 0x442b745798022 0x15de00885768adf 0x5122dbc0110b6d 0x4421f41458022) (w 0xf9e00883e6887f 0x246a336c0110cd9 0x4403247158022 0x4600888e480cb)) (q (w 0x1d5e3d080e70e09 0x34003800b0cd5 0xdec27147738f66 0x34c14347b3896e) (w 0x12fe25f888081a7 0x1ab227ec50309f9 0x1fde03b87bb80de 0x92a3fec8b30871)))) (q (q (q (w 0x1832409c147029a 0x157a206c40d0812 0x11fc230483b84d2 0x2126073812e9083) (w 0x212e230802d08bd 0x157243dc1111089 0x44409648b384fe 0x1bce1c786f29173)) (q (w 0x156a466c1b70ba5 0x11d40e948e384e2 0x4a444b88ca83a7 0x239607381c88253) (w 0xbf2478c02b05dd 0x6dc0e448fd92be 0x24462fc82ac836f 0x168a076c5a101d9))) (q (q (w 0x4ba48bc29f07ea 0x10f20cac0e5032a 0x232153c0e9054e 0x15ba16ac11305aa) (w 0x15e2087c145021e 0x39c095491b810e 0x41e08381369247 0x168a03dc07b0add)) (q (w 0x17e419082ab07be 0xa40c281208557 0x32c3ba82710186 0x1ad441387c48053) (w 0x80610083e88b47 0x14c421c866707ce 0x195c21686e9041e 0xe242aa80751236))))) (q (q (q (q (w 0xa8c19e83a087cf 0x4b41f385d2867b 0x1a6a1f3c075032a 0x199a1f4c6a30eea) (w 0x50e25081430ae6 0x232c0468357095d 0x198c48c858d024e 0x1542093c9390cae)) (q (w 0x1a9c3bd84ab048e 0x246c09343578c56 0x1c4337882b06ae 0x1f4c216833d00ea) (w 0xe2429186710ff6 0x1ba41698912824f 0x42b781430c1a 0x128641585550712))) (q (q (w 0x9ea257c5630e1d 0x199c2e381ff03fa 0x16cc2f983e707ca 0x128418f85770cf6) (w 0xb54038856306ae 0x1f4c19e80751056 0x71c21686710ff6 0x7fe1c485230cde)) (q (w 0x21540ff8563024d 0x49e29186790c0a 0x4fc0bc822704f5 0x16940ca812d022a) (w 0x1c42b7856d0bc6 0x17cc043856300ea 0x4fe291867b0b66 0x4b436281090ee9)))) (q (q (q (w 0x16cc02181bd0106 0x71c09f85230cf6 0x1ad413c87c4827f 0x7fe138855c82f3) (w 0x1d0c36c82278992 0x1a6c13882a4863f 0x5e418f82790d46 0x16cc041812b01c6)) (q (w 0x5e603885230cf6 0x5e20a1c49f0285 0x1d42b685a5022a 0x158c09f80870322) (w 0x1d7447d815482f3 0x5e449387690ee2 0x19e4302813f031e 0x49e2b381270a46))) (q (q (w 0x17ec190891705ad 0x209c257413f8af2 0x22409380710d3e 0x1d0c0ee875a824f) (w 0x1a8c0ee86a482ab 0x64611d881a82f3 0xf8421e81c50ccd 0x19c43e9866f073e)) (q (w 0x13bc10085c6838b 0x14ac40e81788403 0x6440e282010cce 0x19bc1c481c70a32) (w 0x80433341c58a46 0x7140aa83f50a5a 0xcf42bb84a100e2 0x71c1c4842d054e)))))))) (q (q (q (q (q (q (q (w 0x1f4c3fd866f024e 0x71604385230ce2 0x4ac09781730229 0x77428185d68403) (w 0x14640c881cf120e 0x38c03881270a42 0x1d42b685a50402 0x19ec2d98087038a)) (q (w 0x10420d42798a46 0x241c27d80b510e2 0x23cc3ba811b107a 0x1b0c3a9868d037a) (w 0x10625281790e56 0x77436080cd0d15 0x5e40208239019b 0xd341a7835900ba))) (q (q (w 0x5542e4813f0072 0x80407180e504f2 0x42d285830286 0x1c403a856d0ad2) (w 0xecc0438083038a 0x49c0e383890a42 0x1fec33d85910b66 0x148c33785550ce2)) (q (w 0x4fe41386a28083 0x1b0a0e2c03103ba 0x1cac3a786a50052 0x10dc0c7812e84f3) (w 0x8e406b8549050e 0x77435187430e6e 0x7f40e2827911ce 0xe8433381b30b8e)))) (q (q (q (w 0x102404183df07ca 0xcf403884a10aee 0x113c21682d5054e 0x16cc09381c70712) (w 0x1a043e987fb0cf6 0x148c337882b0ce2 0x20c0e241b38082 0x15b42d28200838b)) (q (w 0x19ec2d9808704f3 0x64448342d780ea 0x6ec112433d8a32 0x10d42a4866703fa) (w 0xf7c1f283a1086e 0x19c434087fb0cde 0x1d5403a80108377 0x3940dd86710b92))) (q (q (w 0x71c291807105ae 0xec32841fd8712 0x16c049812d0706 0x30c05f8109023a) (w 0x1d24065827103b6 0xd4420982fd0d86 0x1d3c0fe834d06aa 0x19e4302867b0b66)) (q (w 0x6f403886a50a46 0x1d6c1f1872b0ea6 0x38c0388521067a 0x1040d9812705ae) (w 0x21bc351403b8a46 0x24e28c81dd0322 0x67a0fec1dd0e85 0xe404a828700ba))))) (q (q (q (q (w 0x8e42c180d7017e 0x5e42b487370d82 0x104c473808703ba 0x5dc008835106ba) (w 0x172403a867b0b22 0x24c0fe81bb0ce2 0x1c416b80e501c6 0x15841c481c70a46)) (q (w 0x38c01d809303fa 0x1040d9807105ae 0x10a01cc523024e 0x22401c403b9202) (w 0x1be201cc1270076 0x49c37d803b83ba 0x35c17440398072 0xe604480388083))) (q (q (w 0x24e39c85e10d45 0x1b6405fc1bd0ee9 0x64440441278e86 0xa43a741778ea2) (w 0x10041d08331083a 0x113c16782d30dda 0x19e431b86710ff6 0x15541c483b3051a)) (q (w 0x4e408a419f8cde 0x8040a980ef025a 0x6f40cf875a822b 0x1cac36186a502ee) (w 0x168408a80010286 0xa342b685a50aee 0x19bc2aa83890766 0x71c291867b0b66)))) (q (q (q (w 0x56c129827a82ef 0x54c077813b0272 0x6f441383e88273 0x158c09340938126) (w 0x4e409581090126 0x15dc2f385a102ee 0x71c03880750ada 0x19ec2d985f30072)) (q (w 0xa3404180870112 0x19bc2aa83890766 0x12c439c40938a46 0x182c0bc412783ba) (w 0x1a8c09389648277 0x184066412783ba 0xa1a066c1c702a6 0x63c026805d06fa))) (q (q (w 0x334095812f02e6 0xcec0bc88e70472 0x1bb420083a10662 0xb3c169812702aa) (w 0x16942d08143022a 0x15b42bb80010b0e 0x24c13b807100ea 0x2240438083051a)) (q (w 0xe40e383890766 0x1fec33d85910b66 0x148c33785550ce2 0xbf41a88320809b) (w 0x246c00085f70286 0x1761d880890516 0x24e39580bf0d85 0x24a05fc2770275)))))) (q (q (q (q (q (w 0xd6c22c81090ac6 0x1fec20682ab080a 0x20c038882b0ce2 0x15a4313856f0af2) (w 0xe2433780010286 0x16942bb85a1022a 0x22404380750ada 0xf7c0e3867b0b66)) (q (w 0x19e4302839f05f6 0x1052049c3b10a46 0xf7c049831107ee 0x15b43168083009a) (w 0x24e01c808700ea 0x1d3c35281bd0051 0xdca066c72b0d86 0x33409c812f0332))) (q (q (w 0x10342fb831905fa 0x15bc1d8808300ba 0x40a186130bce 0x15dc2d08115089e) (w 0x224043856d0b4a 0x20c20a40cd838e 0x4ae043856d0c5a 0x4ac2b3803107c5)) (q (w 0xe840668311062a 0x19bc01c83890126 0x1fec33d85b30be6 0x148c33c86050ce2) (w 0x22403a8071009a 0x35c36740318106 0x77405540938192 0x2d40c7803500c2)))) (q (q (q (w 0x5e411c8093017e 0x9dc1ef832106a2 0x5740ad8548806b 0x2fc0c7812f01de) (w 0x7140bc81550126 0xd41d0805d07ca 0x2240e38389081a 0xd613b8083010e)) (q (w 0x17618a83110829 0x1742b0812702a9 0x50c0188277006a 0x15e42b7862d0b42) (w 0xe242b685770002 0x16cc3378039038e 0x1a043fd867b0b22 0x148c33c86050ce2))) (q (q (w 0x22403a8071009a 0x452000c083010e 0x18c4227859f0b4e 0x1da420a80290c5a) (w 0x1b1418e8317038e 0x1dea014c043037a 0x1a9c014892b0bc2 0x21c04180010eda)) (q (w 0x19ec2d980390112 0x13429186710ff6 0x165a000c07500e2 0x22401d4029894a) (w 0x1be448684ae8063 0x20c01886fb0d7a 0x1c3a000c0010112 0x243439440318ac2))))) (q (q (q (q (w 0x83a01ac7110d7e 0x20c01a40398cae 0xee2b1808900ee 0x1362c2823d11b5) (w 0x148401d80410e25 0x1c7c43283af073a 0x1c4201dc00100ee 0x137447f40418112)) (q (w 0xc2c39482411102 0xa6c43583690ac2 0x3241f88673083a 0xa94394405d84ba) (w 0x1c8c1a7841d07f2 0x97448d86e90642 0x1d439285670e26 0xe241d9828d010e))) (q (q (w 0x19bc2aa86790c6e 0x1afc04487110a46 0xa8c43f40618106 0x1fec219805d00c2) (w 0xebc20c83d50ce2 0x1c44164839d0a42 0x219404186bf0112 0xe241d985670e26)) (q (w 0x19bc2aa86790c6e 0xcc42fb405d8a46 0xb4c32083a1083a 0x168402e8115059e) (w 0x246c2b685770b4a 0x19ec2d9872500ea 0x19e431b86710ff6 0xecc14680870112)))) (q (q (q (w 0x148c33785550712 0x24340fa405d80ee 0x1842b0872880c3 0x148402e840f0d7e) (w 0xee03b803b0002 0x401d80770ded 0xee2b387128003 0x240a02ec11d08c5)) (q (w 0x64c0a2406181aa 0x2fe23f88988157 0x9a2066c4a511ed 0xfd430640ef894a) (w 0x65c05541158802 0x49e10d81b68157 0x112c095c0190e59 0x4ee12f877c8273))) (q (q (w 0x50e21784c91081 0x1c4a0a2c11108b1 0x110a0a9c7110276 0x135c33a415589fe) (w 0x10bc23f844282b7 0x5de252825882e7 0x95a0a7c4a5029d 0x12944334179894a)) (q (w 0x65e25288468327 0x8aa0cfc4a51079 0x129411641b3894a 0x6ee252885a836f) (w 0x23520e2c4a51045 0x12941224201894a 0x89625288e08437 0x58a003c4a5000d))))))) (q (q (q (q (q (q (w 0x12940054163894a 0x36252800c8017 0x1672115c4a50b29 0x129431a422d894a) (w 0x94e2528610848b 0x142212bc4a5080d 0x12942dd4259894a 0x18e252806284d3)) (q (w 0x68a151c4a51211 0x129405441a3894a 0xaae252883a8153 0x12fa08bc4a5022d) (w 0x9941f942d3894a 0xc2e003867c85af 0x1ca2128c2510b6d 0x34330415382a6))) (q (q (w 0x3bc2ad4311800e 0xc760068658862f 0x19a219dc4d50ce9 0xcf6003800d0016) (w 0x1caa1a6c4ff0aad 0x7a4000435583be 0x1dc389435586aa 0x1ac4068869a86af)) (q (w 0x2c18540938126 0x3cc347430b801a 0x2243954359891a 0xd7607788da86b7) (w 0xdf6003800d0c49 0x128a1c1c6770449 0xe7e10d838984e6 0x19d21d8c1bf0ebd)))) (q (q (q (w 0xf7e212855109b2 0x21f0c0770d7d 0x2c18e43e583be 0x2243a1431d800e) (w 0x85c10e85b687cf 0x9cc135814e842f 0xfc603b871e84d7 0x2321fbc4d10435)) (q (w 0x111a046c26102f6 0x1c820bdc48d0962 0x65c2a8440180ee 0x3bc0cb85c2880b) (w 0xf7a203c26f0d62 0x158c3a74409832e 0x104e2b186a4881f 0x1c4a20ac0810d7d))) (q (q (w 0x20c35f44358ac6 0xfc60e383f0886f 0x127e0ce81a5029d 0x1b0a250c497026e) (w 0x1b02252c0cb01ae 0x78c38944af81a2 0x41aa8711097f 0x7f60fe87288003)) (q (w 0xd5626c84d10809 0x153427681810435 0x146425b837b0f66 0x1016299895a8303) (w 0x1c006800b001d 0x6044800089af 0x146426ec21b0a9d 0x1d0c038813e89df))))) (q (q (q (q (w 0x20c2b18034827f 0xf942b1813e806b 0x60448001006a 0xd61c0849709d5) (w 0x4fe10e80eb0391 0x1022000c0770001 0x2c1be415b82b6 0x87600583108393)) (q (w 0x1cda12ac255029d 0x96c12a4311895e 0xdf603a857884ab 0x5521f2c3770849) (w 0x1f3424684b10a2a 0x102612b828682ab 0x1ac2257c0710d6d 0x3cc41c450980e2))) (q (q (w 0x14b626684608a57 0x14c60a7885d0cc9 0x21722a4c0d5129d 0xd0c212454d90b2) (w 0x15b626984e88687 0x15ce258848d0889 0x160e35082410e25 0x1df433a818b0545)) (q (w 0x89631782248b0b 0x231a01ec4b90079 0x111a2c3c4d1033a 0x12ba2cac4b30562) (w 0x10e22cbc533103a 0x13440c944398a86 0x1022cec1b7047a 0x45c296404183ce)))) (q (q (q (w 0x15943e74117829e 0x9b613681da8b3f 0x119a2d0c37b09d9 0x12e40a745a585da) (w 0x93e12782508b4f 0x14543e684ff0ae5 0x65c24f811884a3 0x127c2b845b7846a)) (q (w 0x123425885b702ea 0x14b6296814e8ae3 0xa8a2dbc1970a9d 0x19dc2db45bb84e6) (w 0x16cc25445b78a66 0x10b4073843b0c86 0x9f613e82d28877 0x4c438942d38fd2))) (q (q (w 0x12a60f286f88263 0x171e120823b10c9 0x79438845d792da 0x1c434f45e383d6) (w 0x92426880cc8bcf 0x12f42a545f7832e 0x175c03b8130897b 0x175e06886bc8263)) (q (w 0x1fa2305c4cb09d5 0x8fc37346118402 0x111400e87f10586 0x1454258847f0886) (w 0x5f42324613885e 0xa9409e84e488cb 0x112209ec2690992 0x10c215cc2b901fe)))))) (q (q (q (q (q (w 0xdd4276462581fe 0x14d412b82b10152 0x1eb2054c4450886 0x802313c70708f2) (w 0x145443a462b899a 0x5d427f80a88c5b 0x2a625885151182 0x2042317c4690279)) (q (w 0x2304117820104ae 0x14cc23483350962 0x1c8423c86f68c63 0x18c6318870a8c6b) (w 0x1114221823b0c49 0x145421784b10c26 0x184e23481350e12 0x12c407b84310885))) (q (q (w 0x10c628a842f0ae6 0x15ce38080a90e11 0x1c9a312c4850279 0x1996098864180ee) (w 0x1992054c48b0151 0x18bc31846678fda 0x19a60008473024a 0x34003800b0c65)) (q (w 0x22404183108c67 0x18bc23586308623 0x1c8a2b9c4690ae6 0x11a42358077027a) (w 0x2304200462f8002 0x15cc0f4862f0a66 0x171c33386690002 0x10c431584e48803)))) (q (q (q (w 0x1dac39187e1035a 0x184c03b84690a7e 0x423e847708e2 0x100417a839d0cca) (w 0x2243a0443183d2 0x4c432081dd0ae7 0x11dc21886128b8f 0xbd42e3800108fa)) (q (w 0xd5c200c39d0802 0x10c61ba860a86af 0x106c1bd84b709d9 0x14d429b849f0862) (w 0x1bec3a48753118a 0x11a423c847708d6 0x4c420087590002 0x13341ba84e28863))) (q (q (w 0x5d429a814f0836 0x11920bac4b11182 0x133427184e50602 0x110c15881750436) (w 0x1d243a9842f0c3a 0x1464234847d08e6 0xc1425041758962 0x1d2427284ed125a)) (q (w 0x86c1198471033a 0x13fc21788c10ea6 0x1bec07a817b088a 0x10c43a884b102ea) (w 0x10043ac800108d2 0x4c61ab85190262 0x13ec27b809b07dd 0x7c42fb88648137))))) (q (q (q (w 0x5d6098827712da 0x5d4098827703f1 0x5ee1e9852882eb 0x1492182c589029d) (w 0x13fc2c084450dce 0x1224258850d1182 0x100623f88ac86af 0xe6a136c11b04d9)) (q (w 0x1864109806907d6 0x6342d240698386 0x165202ac05700aa 0x11bc34e40578916) (w 0x84e28e8440831b 0xae2218c0cf1205 0x121416e42b98a3a 0x119628a84bc8883))) (w 0x22e2147c28f0de9 0x67c29844a188e6 0x97b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,32039855025576994484535300),(17,1612345848116297735),(19,591805464962424588981524570308),(20,16980041909),(24,1134999473195065384),(26,1071980419862626473),(27,127008761372873),(28,1837536825003573292),(29,864790092622602292),(30,139104932561069),(32,1121495274603864116),(33,1491011),(38,106115624067229),(39,1612355193965158407),(41,7637744768021773295756),(42,571996610354761193243337285775),(43,125907840344228),(45,113260906021007),(46,8560329705973257527431),(48,15100780689),(49,8043748802220925706372),(50,218257487749124),(51,100067639189659),(52,5071206583964293841118646878298295),(53,968373436358566035),(54,134154848739524),(61,1787975785739886598),(62,1603340298196131876),(70,906280312082334367367880622150),(72,4464575992129231691817),(73,869283245211238428),(76,123709554942109),(77,134704872775837),(79,16711999714),(81,4624946528543653260316782678548637),(83,12101532540046328537158),(84,1139536613296578748),(85,14610298719827592028177),(94,986376289995956366),(95,15504023750),(102,139104194322604),(105,7121298999746992775313),(109,13208413752811003355174),(110,136904768659657),(111,139103322169557),(112,1013427027637182621),(118,14905203422929881440260),(119,12819292332),(131,4706083583113257583045430704406660),(135,2150098843603716468584701271269380),(138,119688268305299409180672066),(139,8560329705972452130985),(140,1062977069301235887),(147,1387177408666705956),(148,272378244514577812723161440294),(149,98967322140813),(152,139094060081216),(153,1139536064345972893),(154,1035937876733272169),(156,604186074244249544311061151885),(157,16980123831),(158,139103792062657),(159,11363649248705133297709),(160,127558852673712),(161,15504023718),(162,108202919607636518030991401),(165,8781695134059420057773),(167,12483674284),(169,810716106943021108),(170,139103590449321),(171,13134568226422474448964),(172,12101532540045925842961),(173,1139537714418548893),(177,1139544858761240750),(178,1139547610291798184),(184,1026940575633997924),(185,1099008066954502340),(186,1139509673046237269),(187,12953575596),(188,106115691282591),(189,75264635327076909601947848),(192,9335178528760983527605),(198,13134545706772720951337),(200,1139514621720789020),(201,9298230997419579277484),(202,10920940921527000735785),(203,139100905914525),(205,127557242003632),(207,103915996954781),(209,815248850004713617),(211,13208364209366676987945),(217,106115557138606),(219,106115557081245),(221,9298230997419579539660),(224,9335178535360133603501),(226,105015844151461),(228,981897982156013608),(230,139100838863012),(233,255046176864326375480163336233),(234,10920940921525859852293),(254,1135013217291386932),(255,15973408927),(256,139101174472878),(257,130870721258093759498174490),(260,9003029036947452944562),(263,1639378441399271468),(265,1139536614101786781),(267,14905446628856040955950),(269,139100905971886),(270,981897982156128310),(274,1409183),(275,15503646879),(276,134702322122836),(277,16980025503),(278,1581228),(290,103915996831901),(295,14905446628856175190060),(296,139103590228132),(297,8412697195593711812805),(298,106115691372716),(299,12953534641),(300,139101174489269),(304,13208364209916567396422),(308,15503728817),(309,12819202207),(310,1040432131183337631),(316,6003850765039109418193261296664580),(318,16980123837),(324,13208945174268498165830),(327,32039670540121858879045636),(329,108311694327940),(330,109411205955716),(331,116008275722372),(332,124804368744580),(337,1139548161054335150),(338,16980435134),(339,107598235323386772274356229),(340,11953868503918762827780),(341,137454926880940),(342,11953940565911115702276),(343,118761551667401),(348,8560320698774204096645),(353,954875284611965060),(354,1026932878649892996),(355,1026937276696404100),(361,16980541633),(362,108203325431501441642864647),(363,15503728799),(364,12027736550504854511622),(366,1044962122311262409),(369,139102516682909),(371,118211594543239),(372,1117016417009041568),(374,963883583378350214),(375,1035941177416278150),(376,1035945575462789254),(377,12101532543345400291396),(380,14698610903),(386,8560329705972452221100),(389,981897982156111924),(391,136904768757973),(392,869294794445946967),(393,139101174407332),(395,16778715308),(397,139101979713693),(398,1135026966690889852),(399,1135034108012314654),(400,15053020595190753755202),(402,112709740839044),(403,127007351972033),(405,1135034664748851407),(406,16980312277),(409,15385052987366054699085),(410,1035953266741813289),(411,14027448510),(413,16980435151),(414,1035947774888738918),(415,73753182904656193364926645),(417,130307229065376),(422,1949923),(425,13208337187768711651407),(426,139104261644445),(427,9335174023512558469308),(428,125907236135081),(429,105565330792512),(430,1499308),(437,3800484181233130405929),(444,33551602609416438540681262),(446,224855832674310),(449,16778625183),(451,136905573966025),(452,1433759),(461,981902380739747986),(463,139100905971871),(465,1139529467276443844),(466,14497259716),(470,138005085618389),(472,9334917292493194551454),(476,139104932790473),(495,139103321948320),(496,98966650396702),(497,138551350992993),(498,15101190304),(499,138550679928919),(500,6567788573544274968604),(504,123151745458229),(505,1892542),(507,139104261480629),(510,65893578449967793822720146),(512,1099008066954502308),(513,9150634525732254580777),(514,16980541645),(515,9335061412629206269980),(516,869299194305134752),(518,119687567288493311217205314),(519,1008911878036856928),(520,7933045812082742018183),(521,864776898751701020),(522,98966650150964),(523,105563585945664),(525,981897982156210240),(536,15100797073),(538,864790092891234356),(539,98966650413108),(540,107599010100150317097918532),(541,32644834516288609951588393),(543,14905446628855839596585),(544,127008761307337),(547,1062977070777794724),(550,1949907),(554,1337604827618181168),(557,138005085593796),(558,1135044558003863582),(562,139105000005837),(576,14497275975),(583,1121530463003541705),(589,2072783),(591,12483698857),(592,10921017483819506597929),(593,1556655),(594,1013398437381013534),(595,15436906723),(596,1121502421362065448),(598,107599010100150317097787465),(599,136349911810133),(606,815247201609703581),(607,824257699197222964),(609,1135037413527748780),(611,16980025517),(619,981897982155915292),(622,1139548161054253230),(631,139104999612590),(634,16712114407),(636,15235457220),(638,16980476083),(644,123155772080213),(661,9335097462319832473769),(662,8560329705972452130982),(670,9003029041897000100018),(672,1013427028107010208),(676,123709554925713),(678,1130534363924660398),(680,16980476092),(681,206716306792489),(682,3383639),(692,213859440836612),(693,138550545711189),(694,1062963875161702575),(695,218257487347716),(696,1139536613699035293),(697,136351656640599),(698,3088743),(699,222655533858820),(700,224854557114372),(701,115460868882579),(702,126034501659974905484714052),(703,3547445),(705,9334903780586948034588),(706,16980590836),(707,1031448023216283817),(708,1044962122311065775),(709,8412724170455587283040),(710,544994935452770340),(711,3514641),(712,3547409),(713,981902380337037398),(715,1139547057314267221),(716,14430150854),(718,76170886951898669836009629),(719,1135043453593067585),(720,1062977069167222960),(721,1035927428419862556),(723,139104127238318),(726,14430126151),(727,3481897),(729,3547433),(730,886458763938104537795170590758),(731,139104596779165),(732,9297978721614351212598),(733,1139548161054335135),(734,136350046027831),(735,12101532542244949114885),(736,3800484180133618720804),(737,16980082861),(738,10920940922625841242148),(740,15385147564608570695757),(742,123709353959584),(745,262474420603587145679918915588),(746,13208332683068297371689),(747,8301904120267162320926),(748,626473224457558381117762609206),(749,3547447),(750,139101979811997),(751,1135017063770292289),(752,139103590326429),(753,136902150111284),(754,1135023660840157249),(755,92369446412328),(756,12101519022650443767849),(761,3547457),(762,16711868629),(763,139100905988253),(768,3449161),(769,3481929),(770,3514697),(772,136905573990601),(774,14610298737421724516418),(775,108202919607636519910301769),(776,139104597057710),(779,127557309161648),(781,116561118724160),(784,206716307038249),(785,3514711),(786,139103724708033),(787,8412724196295184293984),(788,2040039),(790,1139538264443338916),(793,981897982156275784),(794,8412526037911579992116),(795,3514721),(796,954843394345042004),(798,9335151503865624019122),(799,3088741),(800,136351522422869),(802,136904768684247),(803,70126147096801536703266948),(804,1532059),(808,864771401797632064),(810,15101264073),(812,1134987379439861884),(813,125908377288905),(814,16778772655),(815,963850593599782998),(816,819735405523927094),(821,1008886589873487968),(822,32039854985043497654992900),(826,2072814),(827,16778649759),(831,107598382910851808959569961),(833,126034354072493372836585513),(834,1026930674324283433),(852,2072805),(861,1556591),(867,711649014467035166),(874,117658213859413),(877,31435465893740974772396100),(878,10920940922624901677063),(879,139102919237789),(880,127555160891473),(881,1117012568181407864),(882,108202919607636520111628361),(885,1477295583722545222),(887,73752887671172174255292548),(888,15101173920),(889,1139534415213011140),(894,8560320698224448217257),(895,10957852425724613115940),(906,378344154973380614),(907,1071984270032773325),(919,1139548161054711981),(927,117658348077111),(931,8486403092793753395252),(939,8412679160296561352741),(943,1139516271324741790),(945,8412670170691841892436),(947,15101264079),(951,134154714497093),(953,1008926177124515936),(954,100617260679327),(956,1116972980930379896),(958,2072766),(964,1026920227353051177),(972,981901280825409620),(979,1067478469435760772),(989,116558702215221),(992,906280311455140562511805857838),(996,1121515068766961860),(997,1071986467646464175),(998,16980590821),(1000,12618036868861838114889),(1001,3416421),(1002,139102718173394),(1003,139102919524565),(1004,139104060375253),(1005,16980476117),(1006,123709488226505),(1007,126456656355462),(1009,134702322122872),(1010,8006697641899207491636),(1011,8006751685094735937600),(1012,16980541628),(1013,16980082869),(1014,16980123829),(1015,139104932921560),(1017,123709488177287),(1018,16778797215),(1019,14228357173),(1020,16779108542),(1021,3416405),(1022,32644834507279762637504580),(1023,8560320698775009566884),(1024,954869236693827668),(1025,16980287693),(1026,123709488177312),(1027,136905640345652),(1028,16980418748),(1029,139104663568468),(1030,139104663273524),(1031,968384434159108228),(1033,864795044384989340),(1034,139104999710901),(1035,3088693),(1036,206716307021865),(1038,139104999612573),(1039,12101532542245754445894),(1040,1126020317795573917),(1042,16980222140),(1043,16980025501),(1044,16980082797),(1045,3383655),(1046,2941285),(1047,139102919475354),(1048,16980287676),(1049,137453651599507),(1050,14698561690),(1051,1139538263033618601),(1055,1387141674270367780),(1057,1139531116677685405),(1058,1396149973036736550),(1060,10920940921526195453993),(1061,1071984270166999175),(1062,107598124629397786098835497),(1063,8412616123095850721344),(1064,864791192402665526),(1065,9003056068993060806852),(1067,136904768676053),(1068,130857454665901),(1070,16845750444),(1071,130857454665777),(1072,1044961021591658672),(1073,12544240884268099321929),(1074,12080873557),(1076,12101519016052702871593),(1078,7084401004151520624668),(1080,120410617405597),(1081,1949915),(1083,2924873),(1084,109961632456776),(1085,11437445230550093045801),(1086,8560320698775009263749),(1088,16980492478),(1089,1121513960731312182),(1090,864776896066879541),(1091,100066162040886),(1092,100067638419510),(1093,109961632350261),(1094,117658213859381),(1095,13208332683068834390054),(1096,10920927395334150496294),(1097,109961766690888),(1098,9003056068993060806857),(1099,2941225),(1100,127558852845766),(1101,1099002567986733211),(1102,123159530176565),(1103,14497259589),(1104,13134568226422339821604),(1105,9003056068993060610221),(1106,100066027806774),(1107,120411020517574),(1108,118761685827731),(1109,16778797239),(1111,116558836457556),(1112,116560313417780),(1113,15973490865),(1114,8781695141208258961583),(1115,1121524412534521910),(1117,1121524414547656776),(1118,15101255893),(1119,1035937873579024425),(1120,139105000005820),(1121,1071983718196297894),(1122,2048231),(1124,108202919607636519171989542),(1126,2150190453584401461496005454520324),(1127,1116998822607650870),(1128,139100838797477),(1129,1044962121103188137),(1131,1071984270167023814),(1132,9297978754048064987190),(1133,1556652),(1134,1135007172259709015),(1135,9261364533069014925476),(1137,16778715295),(1138,11363649245956354228265),(1139,106115690315806),(1140,125908578640073),(1141,139104597016763),(1142,1013416031648350367),(1143,139102919516314),(1144,1035941177416278159),(1146,108202698242201285109932073),(1148,972895731106570441),(1150,544992734885781574),(1151,869298093987987615),(1154,136903694917842),(1157,15101141152),(1158,16980041887),(1159,869298093987979421),(1160,15052993570294320373764),(1162,73752924623204367514050724),(1163,12544348975607361216585),(1164,1639378441399271473),(1165,224855966892036),(1166,16846094551),(1167,14430150857),(1168,2072807),(1169,10920940921526195396646),(1176,107598235323386772274618404),(1180,13208337187768912715823),(1181,13135149190774271000612),(1182,13245217148622695071785),(1183,16711950537),(1188,15101255881),(1189,20871848040),(1190,118761551634565),(1191,123709554950289),(1193,15101239497),(1194,1695934),(1195,136905574113496),(1202,139104060186781),(1204,1139548161054351517),(1208,16979976351),(1211,123709018349725),(1216,136905574097112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1521d8c1bd0761 0x11bc0944055830a 0x136132804c8253 0x4ca21dc46f0875) (w 0x11b437241338426 0x74e14f81d28427 0x19d228ac2410b39 0xf443044525898a)) (q (w 0x154429b85a68a63 0x76a2c0c1970a9e 0xfdc06645958a06 0x1cea1fbc5190fd2) (w 0x22dc39885d903a6 0xf4c29481e112ae 0x1464299839d075e 0x1b7c24d821c8b3b))) (q (q (w 0x124c0f088a50302 0x5d404485330b3a 0x78404486f88303 0x6060c081750b3b) (w 0x9dc2d2c02903ed 0x6060c081750262 0x1dca2e3c1830285 0x142436f831b0936)) (q (w 0x28a0c0c1750302 0x15440e6853702d2 0x28e40e82470dbe 0x22920b4c0cb0849) (w 0x14cc40e81e10112 0x81413a41cd82ea 0x5d40518180848f 0x1c9a0bac1cd095e)))) (q (q (q (w 0x73425780770bc2 0x14342db417582ea 0x20c1f0418190ca 0xf4c3f741818302) (w 0x9d603886b4839b 0x5d60ba81ed0301 0x5d42cb41818c82 0x1a1438041758302)) (q (w 0x1c24235870a8303 0x3bc15286a9066a 0x7e40fb8001098e 0x5d4290813104ee) (w 0x60423b87088263 0xd0416141818d0a 0x52c08b43d38602 0x11ac3914509893e))) (q (q (w 0x162c3d745978e42 0x248403b85968b17 0x16de35481750002 0x53a2ecc46b0d65) (w 0x178628c821b11d6 0x182e23b846b0f0d 0x182c3c284710f71 0x209c2ec85a28c17)) (q (w 0x449080710a7e 0x9420bac5b702ea 0x4c42db817501ea 0x5d60f287328263) (w 0x145c299872f0fb5 0x16040d0828684a3 0x46c2ca45a38482 0xa1c2a781630b6f))))) (q (q (q (q (w 0x30c2e6805482c7 0x58c100826d0a0e 0xebc04186bf04ba 0x5fc0a740558a2e) (w 0x58e25286a48187 0xa4a0bfc199025d 0xb0415d800b001a 0x3414b83aa84db)) (q (w 0x94e005800704a6 0x221a160c5f71049 0x228447244a58112 0x152c3d684ab01ce) (w 0x1dbc34145d98f9a 0x227c34146138a2e 0x18760da88e48c33 0x17dc315c06f0d6d))) (q (q (w 0x145c04487410fd2 0x18c6151877c8c5f 0x1b0a320c51705a5 0x243432086658106) (w 0x159c04486410e56 0x904315462f8c5e 0x19a60e381f48ccf 0xeca339c3ad0a9d)) (q (w 0xe2410043b389e2 0x1d0233ec5170fd2 0x145c31846818116 0x1a361c485330d07) (w 0x1b0a347c30309d5 0xfdc395469d8116 0x190438984c70d3a 0x19f41fbc5670c5e)))) (q (q (q (w 0x19f411587128cfb 0xfde317856707ee 0x1c9c36b80290d01 0xf6424b868e8cfb) (w 0x1134340c3ab074e 0x18bc33e468f875e 0x8ac393467d87ee 0xfde33e862f07ee)) (q (w 0xf613e803d02ed 0x7c42fb88130c61 0x1df2317c5170a66 0x1e9a123c813048e) (w 0x8d43af4631800a 0x18bc0f38235848e 0xfdc29985170a9e 0x16ea123c68d0c82))) (q (q (w 0x1bc35945bb8a66 0x19f62bf88e48c5f 0x1a7644788971121 0x9b2350c51712d1) (w 0x5563e681550a6a 0x14cc0f08383110d 0xfdc1238089098e 0x184c28085d8848f)) (q (w 0x1f4c33d857f0a2e 0xa6c33f43838ce2 0x154428084ab0756 0xe0c1fbc2150a9e) (w 0x148c28b86710fa6 0x1c1c3d68627048e 0xe0e123871f0f6a 0x35c2c0825b0b45)))))) (q (q (q (q (q (w 0x145c0fa806f0d3e 0x13cc49d854a84b7 0x145c30988e50a02 0x145c1fb80e70fa6) (w 0x90431743f78fa6 0xa1c06b862e8b47 0x12e429b825504ae 0xfdc2d185510a9e)) (q (w 0x148c33d86710afe 0xfde1e585170d0a 0x95c14380d70c55 0x153c25c853704aa) (w 0x145c1fb86670aa2 0x96e1c1825b03ea 0x96c33982850845 0xbf212dc3830a2e))) (q (q (w 0x1c8c3a382130dc2 0x1c9c31a87210932 0xa0c02a83f78e32 0xfda02ac1f5050a) (w 0x9540a782570b6e 0x15442a784b90a6e 0x1560fa851700aa 0x1542e680d1086d)) (q (w 0x19bc33c882b0c0a 0x96c39386350a46 0x1bc35840558706 0x1c7c258896504ab) (w 0x80412b856c84b7 0xeac1368377045e 0x15442a585010a6a 0x145c02a84b104b6)))) (q (q (q (w 0x3bc3be4055848e 0x16ec04586ce845f 0x1cdc21d87af054a 0x9443ed84ab045e) (w 0x211212dc71f0a2e 0x1540fc42859296 0x7e61ec83a680ab 0x1521c1c7ed00a9)) (q (w 0x10f202ac3830b4a 0x11ec150c0e90542 0x61c15b81068707 0x1a041ec8309060e) (w 0x41e0a383a70756 0x41c28086a104a9 0x145c30881ad075e 0x2552083c1e90e3e))) (q (q (w 0x41c02a418784ca 0x8bc0f94107848e 0x134434742b784a2 0x94415b85e1033a) (w 0x41e02a81070a2e 0x14ac24f8119029d 0x123425884ff0a6e 0xcdc102849e8233)) (q (w 0x230426784e309ca 0x12c424681550232 0x41e02a81070233 0xade26982630ab9) (w 0x94a183c51704a5 0x1f5c28b87d9096e 0xcde1bf84208613 0x221a196c3cb0659))))) (q (q (q (q (w 0x53c12583890bee 0x1fa41c88835040e 0x200c18382510a2e 0x1bba103c089065a) (w 0xe4441a809d000a 0x145c401822b04a6 0x131c2f0814d0266 0x4cc26880348267)) (q (w 0x81c26385e1033a 0x190402a81070936 0x1aea01ac0550232 0xff40594055849a) (w 0x96c119875e820f 0x145c299854f0d1a 0x91c38381d10f5a 0x7b411a854e8233))) (q (q (w 0x74428b85330d1a 0x4663208119006a 0x79c38381e104b5 0xd43d681190e6e) (w 0x13fc19f4119848e 0x12c43e6880902ca 0xd408c85170912 0x1bc0f6871e8267)) (q (w 0x4cc0aa85710d62 0x46608c8247006a 0x4641e687670611 0x12241874133806a) (w 0xd408c813302ab 0xd601a8517070e 0x163440082a50f29 0x84a08cc4ab0972)))) (q (q (q (w 0x202c16941338a4a 0x81e462879482cb 0x153c2a5816b06b9 0x12e427442358a66) (w 0x20ac0998206848f 0x4c429985230cde 0x1dfc3cd8477006a 0x4ce09880350f26)) (q (w 0x1782103c1c703e1 0x946266824b898e 0x1612129c1e10e35 0xc1e286825b8a66) (w 0x248a099c6a90266 0x1572184c5b30222 0x1314184871b04b2 0x19ec337882b034e))) (q (q (w 0x1c0c3c984791032 0x4c409986250f2a 0x4642a84259806a 0x77413e871b01ce) (w 0x1e4c38182590e66 0x4c40b28131006a 0x1ab4037871a8233 0xd405482410476)) (q (w 0x2a608c81330262 0x4c401a85f70f75 0x78438d854f0233 0xd429980890e66) (w 0x22439941658262 0x1e6c405816484b3 0x2a43a587910ace 0x962054c0350262))))))) (q (q (q (q (q (q (w 0x4c401a80a903c6 0x25c404586ca82cb 0x1ccc03786ad032e 0x1e6c0f6871b03ce) (w 0x2a40b2874b0ace 0x153c01a81310f22 0x1d2c2b3880b0a66 0xd4098879102ca)) (q (w 0x2a609d87328117 0x20a20b2c67d0cf5 0x2034073858d0232 0x1c0c0448733046a) (w 0x46609880350f26 0x132411ac85901dd 0x4643ca8485054a 0x1ccc04581330702))) (q (q (w 0x46601a81310112 0x46440585310f35 0xd4098808b0266 0x8bc39941198d52) (w 0x20dc01a81310112 0x4cc24b808b0702 0x12ac2c640358232 0x6442c1408b8aa2)) (q (w 0x4ce26282128233 0xc320c8c0730af1 0x183a117c491056a 0x12443ff432d898a) (w 0x1d4c2358750867f 0x1c8c238871887ef 0x10de2eb86fa87fb 0x178221dc39110e1)))) (q (q (q (w 0x92a21ec21b11a2 0x52c0a74491829a 0x14e429d858908be 0x1324134855909fe) (w 0x14441c3414b84be 0xe3c1df83b48a4b 0x15b60f287548a57 0x1f2265c4cb11ad)) (q (w 0x11bc0738261105a 0x42c087407d893a 0xd4c1a883b28217 0x117c016811e821f) (w 0x11ec21c411f88c2 0x1e6a1a8c29f10c6 0xbe43d443b38fae 0x1fba1d9c3b30262))) (q (q (w 0x14d4286854b09c2 0x23f21d9c4210766 0x1e3c3b183bb0592 0x14d43eb877f0f9a) (w 0x10841d9803506d2 0x1b521d9c4210702 0xecc065803505f2 0x1dc38e43b38846)) (q (w 0x36440e82f90262 0xe1429a83b30846 0x35c43240d98842 0x14d406c88150767) (w 0xd43c740d98846 0xbe406c87d70873 0x18142d682fc81b3 0x1dfc291849d8cf2))))) (q (q (q (q (w 0xda420f838105d2 0x15e220fc52101b2 0xdbc039832100fe 0xf5c3bf849d06da) (w 0x1cca190c7610f2e 0xf143c78089062e 0x12e429085230642 0x107c21280ad0aa2)) (q (w 0x207438d80d907ba 0xc5e1f586910a6a 0x18418b88ef0871 0x210c17443178d96) (w 0xba629083170196 0x1e3c1e287cd0ec5 0x14d406c82e9006a 0x19e430282fe85d3))) (q (q (w 0x56c3d184710a46 0x10941d583690536 0x1e042a783ef015a 0x145c1e58391077e) (w 0x36429a82e9006a 0xeac3e687a6815b 0xba63e687a082b7 0xc5e357806f0e39)) (q (w 0x153a190c035015a 0x56a1b6c535073e 0xfbc1b6809d000a 0xd43c783cb0722) (w 0x8a42a7854b0466 0x36429a853f0642 0x1bc406409d815a 0x1df433a818b0546)))) (q (q (q (w 0x2b404e83bf0d5a 0x76a04ec0d90a6a 0x8fc2e140ad805a 0x1c6c098871c82b7) (w 0x8ce14f81568453 0xc2a11fc5050769 0xb9422f432186fe 0xb40a1436d89aa)) (q (w 0xa5c1da436f817e 0x1154097439f852a 0xa8446643eb8332 0x172c31d819511ca) (w 0xa86236842d0b52 0x1d2a20fc1e70e05 0x1a74381443983ca 0x784084871b03ce))) (q (q (w 0x1b2c138855b0b2a 0x27a22ac7930106 0x13aa2a7c7f909fe 0x120c26483850356) (w 0x1d2c11083eb0d22 0x11ec126825f01de 0xd43ce854f01ce 0x1e540f3870304a6)) (q (w 0x5ea077c79308aa 0xebc17a848309ea 0x4cc2ac417b8f2a 0x88415085951056) (w 0x7943a580350f3a 0x1a74365810904e2 0x78438d841f0106 0x1e5c3b080ef02f6)))))) (q (q (q (q (q (w 0x143c24740ef8f26 0x5ee2b186508267 0x6ae1a982cd05ed 0xef2009c0131199) (w 0x1404267825385de 0xaa2150c55b0aba 0x1d42bb42a98bf2 0x107e1e187c885ef)) (q (w 0x14e429d850908bd 0x2314264848709fe 0x123e01a87ce88ab 0x214a265c2e50995) (w 0xe3c20f44f58912 0x14261b183ba883f 0xab22a7c47d025d 0xf241dc42ad8662))) (q (q (w 0xee61df83a68663 0xc2a2b8c3c71239 0x155c28482f9066e 0x1682284c3c70ae2) (w 0xb6c00345718976 0x122442b406380c6 0x160e1c7890485b7 0xa8a2c2c18b029d)) (q (w 0x16263948533100e 0x5344b8826f0ebd 0x1ca401e87290b12 0x115a01ec7290efa) (w 0x5362168475127a 0x2602137c3770641 0x16261e383218a1e 0x13b4275816b0b09)))) (q (q (q (w 0xefc2114585840a 0x168e16882fa8b43 0xa1a2d2c2630cb9 0x1bfc0ea45bb836e) (w 0x2242f145cb81d2 0xf2430445cd8e3a 0x178c02684148baf 0x17d439344158e4e)) (q (w 0x1c9c2e684151162 0x8f42668192882b 0x6dc0584193836e 0x158420a40b1812a) (w 0x1c7c1d986f08b9b 0x14e4267830b0b9a 0x97c45581530aba 0x4940fa827703a2))) (q (q (w 0x21820a9c4150a42 0x12cc0b943b386f6 0xcfe07b833e8bb3 0xed22f0c5630e51) (w 0x9c438845e3889a 0x183e04180890d7e 0xd861b0835f0bc5 0x184615980450695)) (q (w 0x169a309c15b0459 0xc2c2c085510136 0x34a2c0c197104a 0x11fc26540d38362) (w 0x154413e803a8997 0xea2d3c4b70077 0x20bc324814f0972 0x13443be82a309f6))))) (q (q (q (q (w 0xf439385330cea 0x169c185403b8a7e 0x14fc01e87270076 0x1d414783a08077) (w 0xbc16f822e8547 0x8be28b825a805f 0x1eea16fc20d0185 0x203425b8551032e)) (q (w 0x62c04e825b0f32 0x1e443be849b0cea 0xc2e2b185670f3a 0xd1e00d83470585) (w 0x30a087c34f021d 0x2ea061c20502c2 0x70c04a81db00b6 0x146c09c834a812b))) (q (q (w 0x217c09640bb8966 0x1324176810906be 0x11fc05f836f0286 0xe8603f856e8273) (w 0xd8c006889505d9 0x2428e842f08c6 0x32231c399072e 0x11141a282c30882)) (q (w 0x10bc03481cb0892 0xe4c28080050a3a 0x1182002c399072e 0x10bc00281d908c6) (w 0x1444d857a800b 0x53a002c51d085e 0x1474217811b1146 0x5ac0e74069800a)))) (q (q (q (w 0x46e28e80fb088a 0x10bc00280690a5a 0xe6c1044005837a 0x12d419481cf029e) (w 0x3fc15c844505da 0x1e7a034c51d0006 0x1a414a416b8aca 0x118422f88b5023a)) (q (w 0x132400281bd085e 0x6f4217811a80d3 0x76628e88a28237 0x3fc224887d0525) (w 0x118422f811d052a 0x1a4002851d085e 0xbac02e40698992 0x1c29e830480bb))) (q (q (w 0xa5407f8449057e 0x1428e81bd0236 0x2264172842f00ba 0xe5431e400580d2) (w 0x1623f800480bb 0x1a628e80fb1229 0x46e28d826d0885 0x8263cd81310f51)) (q (w 0x1ed2095c12b0695 0x14ec08b42b98aca 0xdf42fd411789fe 0xca629c88aa860b) (w 0xeca1ccc50f09e9 0x11dc40f439b8916 0xbce23a82f28767 0x1712220c0c30b09)))))))) (q (q (q (q (q (q (q (w 0x11bc184444588ea 0x118e1db82f08613 0x13d63c684710f89 0x13ee3e2846b0f7d) (w 0x67a287c3810281 0x15a296c6b90b0e 0xf82095c4b30256 0x17621f0c8650196)) (q (w 0xa5405f453d8562 0x15ee006800b000e 0x10bc000846905ba 0x11840be811e85bb) (w 0x147409544e789ce 0xe0416e82b10a7a 0x14e446242dd88aa 0x219216ec2dd0a7b))) (q (q (w 0x11cc038869f03d2 0xe044bb82750002 0x53a2d3c2dd0b0b 0x73c28381bf03b2) (w 0x147407a886d0b8b 0x105c05280770e26 0x1d4c23986fb0b0e 0x423485630b4e)) (q (w 0x3d42e240a585ba 0x1c42b5852d0a3a 0x1f14239870f0b0e 0x42348131014a) (w 0x158c1fb40a585ba 0x4c400084fb0b0a 0x11e438742dd814a 0x11e43a844178f7e)))) (q (q (q (w 0x158c0a082690df6 0x234a134c469082e 0xb741c0800108d2 0x2cc20986b8882f) (w 0x1564220820d00e2 0x216424f8349022e 0x13240a081bb09c6 0x11a40988269082e)) (q (w 0xb7405283810002 0x45e03886b8814b 0x13fc42e817d08c1 0x15ec23b817082fb) (w 0x21641bb837f0c66 0x5c623484c90a7a 0x14e409b87df0ab5 0xb0c0018007002e))) (q (q (w 0x3cc276837706fe 0x182c0d284b506b2 0xe2348171026a 0x15740c085c710b9) (w 0x5e2648455118a 0xddc1bf88730015 0x2c1eb876682e3 0x13ac25982df106a)) (q (w 0x14841d7817109c6 0x113400b860b08d2 0x405280030aba 0x11c43194171873a) (w 0x6bc02c41bb867a 0xddc1b384eb0312 0x16443981ba80b3 0x9ac0b882f10e2e))))) (q (q (q (q (w 0x4d423483af0aba 0xe7400180170c16 0x1ad202cc001014a 0x1e40b8c6ab08e2) (w 0xd1c05941898002 0x26c41a85050892 0x73a0d7c205041a 0x6bc0c483fd0a3a)) (q (w 0x133c0dd860b08d2 0x53c1058205002e 0xe74001805909a2 0x2ca0d7c001014a) (w 0xff40c480610092 0x8140d780f501ee 0x53c3058135041a 0xc00b805909a2))) (q (q (w 0x5e00080a5073a 0xebc29083d70841 0xc00b88da8093 0x60528001073a) (w 0xe74000837f0091 0x6343d74001814a 0x2141be40178f5a 0x11c25d834a8093)) (q (w 0x296004825280b3 0x1d643a580010e99 0x2661e680988313 0x3fc07a83d309cd) (w 0x5cc200842f08be 0xbea07fc51d08fe 0x160a0b9c2fd055a 0x1dc3ce418d878e)))) (q (q (q (w 0xd8417c831c835f 0x10841bf83c70842 0x136c21041bb878e 0x1254187879c8417) (w 0x1c3c0f6856b0e1e 0x9a623d884884a7 0x6ee0dd80890f55 0xf2135c30505b1)) (q (w 0x6ec161c74303c2 0xf343ce82d980ee 0x213443b82f285bb 0x17d41d287ab0536) (w 0x7843e28729085a 0x6ec3a1825312ae 0x14443df82dd0f1a 0xb7419082d90f3a))) (q (q (w 0x7842b5879c84a7 0x94c0dd87430a4a 0x6ec00087ce8377 0x1dc04481fc84a7) (w 0x1f3c12987b707c6 0x7f40f083e683fb 0x22416141fd8ad6 0xb0e29c855a84a7)) (q (w 0xa3a16cc1c70ad5 0x19430642a7854e 0x245c2f48869069e 0x19e43fd85c90c0a) (w 0x77439a88190ce2 0x28c3d581eb0f52 0x1e943b287890f3e 0xa7c23d8433024a)))))) (q (q (q (q (q (w 0x1abc03b871d00ea 0x4b216ec74d00e2 0xb7e21f810b8216 0xfd41c583730db5) (w 0x2040478319062a 0x1854038829f0332 0x1d42b7859b06fa 0x6e4101827b08f6)) (q (w 0x1e9412782df0a5e 0x10cc03b871d0f12 0x11ec2d981950be6 0x23e3b282f700ea) (w 0x1cd40f085630f51 0x1dc38e808f0373 0x86416f81b8811f 0x1e943b282f7011e))) (q (q (w 0x16cc0ca80770e3a 0x1cd2047c07508f6 0x158c3d481e1010a 0x21603b871d011e) (w 0x1eac03880a30d5d 0x1e243cf8125010a 0x21621980770e3a 0x1abc3c480a30f3d)) (q (w 0x49403b80710e3a 0xa9a047c7ab0866 0x28e23d84f1095a 0x28c2b7811510c5) (w 0x17a4434834f004a 0x214303861f0c86 0x1e943b2807505ba 0x7f2042c08f053e)))) (q (q (q (w 0x1c7438d82290aca 0x5b41a484c2811f 0x1ca440682d28147 0x23a0dcc39d0b9a) (w 0xf443f2871f073a 0x105438987190792 0x8d42ac408f8a42 0x132429e84ff04de)) (q (w 0xb2c053409f813e 0x27e241809e814f 0xf8435f804b0179 0x1644041805f10ca) (w 0xbf434486070332 0x1d1c1b4838504de 0x12e391847505ea 0x219402581690d7d))) (q (q (w 0x1bdc29084150e26 0x1c6c025c0830082 0x12a05ec09f061e 0x82c2ae404b813e) (w 0x1c6c1e6860f013f 0x10540f880bd0096 0x1952020c0410a42 0x1060208719011e)) (q (w 0x1c72025c4f70aad 0xf2020c0410a12 0x1c4c020871f0aca 0x1ffa01ec521082a) (w 0x1062828647002a 0x157a047c47d05f9 0x11fc0a540bd8b2a 0x160411788b082d3))))) (q (q (q (q (w 0x19d424d84d103e3 0xf439385630e52 0x131408480bc8407 0x12fa114c45108ae) (w 0x20c38e42358406 0x1bdc0a9871b117a 0x1c4c06886bf046a 0xca413784250406)) (q (w 0x1c6a11ac2030e26 0x78c37b81b902a6 0x80c38982350e3e 0x1ca424d803a8373) (w 0x1c7c01e87270ac2 0xf421a87268077 0x13440f887288407 0x17820f8c203099e))) (q (q (w 0x1c9c38981f10cea 0xe5424e41f1807a 0xec1b4826f0407 0x93e45e803a846b) (w 0x6e438880890e39 0x1bf42cb41b9849e 0x7c411684690006 0xec01e872708aa)) (q (w 0x8d44bb88648007 0xc29189490e32 0x40a9871d0dee 0xec0f881b90e36) (w 0x23c2001c03d0e4e 0x99439f403b86ca 0x54e03c86ae807b 0xa0dcc6a90f41)))) (q (q (q (w 0x8d60f481f180ee 0x93e299846b05d1 0xdfc40183d70851 0xd540a9426f8b26) (w 0x152c28c86750006 0x27421282330956 0x14cc29083e504de 0x19c43e9890b0f02)) (q (w 0x54e12787a10a46 0x12dc2a880c309d1 0x132419d859306fe 0x54c3d182a50a7a) (w 0x136c28a41538d52 0xf4357855d050e 0x7a40d6800300de 0x158c3a683290e6a))) (q (q (w 0x164c21281530f56 0xde2127c6f107ca 0x12b40d385d51272 0x16cc3e9882b025a) (w 0x44433d86710cde 0x1e0412787050c42 0x1cd41c0842d08d6 0x14f419484250f46)) (q (w 0x1bc41f2859307ba 0x158c3a687650f4a 0x93e3d081530f56 0xa1c0fa82390da9) (w 0x1e8c250818f007a 0x148c33d85b30272 0x1e0411a870508fa 0xf60e885211216))))))) (q (q (q (q (q (q (w 0x1324217847f023d 0x4e60ee81f0823f 0x2ea01ec03d0e6a 0x9b42c984f906fe) (w 0x2ee0ee832907ca 0x12820fac5210cd1 0x6cc0014235831e 0x16cc11a81f5050e)) (q (w 0x2ec31087350cf6 0x1e8c01e878f0e0a 0x6dc18b403d87e6 0xf40f481ad050e) (w 0x1cd201ec55d09a2 0x97c13280bb8e7e 0x158c3a6824f007a 0x170a01ec1530f56))) (q (q (w 0x54e13181770402 0x6ce11d88c10f11 0x148c33d83090371 0x11cc29981b30006) (w 0x4ba0d9c2a50f46 0x1d5c0c7867b0b66 0xc46082870a46 0x6cc39a81dd04fa)) (q (w 0x1e8c299870508e6 0xc5a0d9c153054a 0x7a40d682870482 0x1d343d581530366) (w 0xf43cf85670ac2 0x54e0378002807b 0xf40d9c0d10e7d 0x9a0dcc13b0e6a)))) (q (q (q (w 0x1e0414d849707aa 0xc24382823302ae 0x1e8a013c78f089e 0x156426c8027054a) (w 0x154425584b902ee 0x19ec33887d304fa 0xc29985210a46 0x9e3f686a90f42)) (q (w 0x1d5c13e808b0f45 0xc12f81e3054a 0x22e35487a10fda 0x11a4235813d0f45) (w 0x19040458735004e 0x9e0dc86a90f42 0x1eac2b081b30f3d 0xa045c03d004e))) (q (q (w 0x77418b413d83d2 0x22c39a803d01ae 0x9c3d585610f3e 0x148c31f82328117) (w 0xc115873e8367 0x22c3a685630f56 0x33426884dc8373 0x146426381b90e6a)) (q (w 0x158c3d585330006 0x1dc0dcc08b0e9a 0x7a4341878e83d3 0x1d342b187ab0a66) (w 0x32c39f41f58116 0x7a43c788311026 0x51c26880cd0e6a 0x1e7c0dc81c703ea))))) (q (q (q (q (w 0x1d342b185670f56 0xa01ec03d0116 0x20436c40cd8476 0x1e720f4c2650373) (w 0x38c0b741f587f6 0x1eac0fe879c846b 0x8ee0f580028473 0x79403b82590f1d)) (q (w 0x37611d849301ba 0x1912127c0770e65 0x1e5212cc3c90926 0x96406e426380ee) (w 0x64e141819281bb 0x222c040804d0d91 0x8ec06e81e50e62 0x48e0c1812284b3))) (q (q (w 0x9be29c8833101d 0x22ba141c1dd0005 0x6a42b842a58002 0x2d42428192854f) (w 0x1e4c073858d0f2a 0x64e06b80770e06 0x114308812b0956 0xacc1c081e30fee)) (q (w 0x11614181c70276 0x11602283cb1299 0x97c1948955000d 0x43cc4045808a) (w 0x97c19489550b26 0x135c0ee81528257 0x38412f832912aa 0xf141cf40e18256)))) (q (q (q (w 0x22a417c80628257 0x1f740054153878a 0x4aa159c3c505f2 0x11407082b302a6) (w 0xe5c1e283b681c3 0xaba095c7f3064a 0x43ca41538796 0x28c0c942b38f46)) (q (w 0x6dc26884e90956 0xc3fb80d7050e 0x4ec1c0825f03ba 0x42409440a38736) (w 0x15c0ed87050f42 0x40426281c3054a 0x63c0d488b304ae 0xc12f82b30146))) (q (q (w 0x15e19381e303ba 0x6c412b80950fed 0x3440ee80030146 0xc8c0f1805704ba) (w 0x114070812b02a6 0x1b240418780808b 0x28e068842480af 0x15e022837f00ae)) (q (w 0x38619489550c65 0x15e022805704be 0x15a094c4630a55 0x1bc40704057917a) (w 0x21e402280d704be 0x11602280570efe 0x8441d58631020d 0x2cc27b850107da)))))) (q (q (q (q (q (w 0x684058825680af 0xffc35640b18192 0x18c1de40b387f2 0x9e01a802680c7) (w 0x19b2070c0350f3d 0xf1c06c410780e6 0x64e0dd87b68257 0x1dfa0d0c0770e95)) (q (w 0xb942f140ef81de 0x1e2400141bb89aa 0x76e0f080028387 0x7c2077c0ef0f1d) (w 0x1dc31c41dd83d6 0x7860f081f083d7 0xa108c5650fcd 0x13542ae41ed83da))) (q (q (w 0x14413980c084bb 0x2bc01f84bc80a3 0x22439f40af80a2 0x9ce00382968183) (w 0x88e3a682230d5d 0x2312152c44d074d 0x159438742cb89fe 0x9ce005827285a7)) (q (w 0xb760e38035062d 0x1b2a16fc2590e91 0xf1c21142e980ee 0x7742fa870285e3) (w 0xbee044870483bb 0x108a0eec1dd0952 0xc2182c277086e 0xc260ee870d0c82)))) (q (q (q (w 0xc560ee85610e19 0x1fb400180790e05 0xc2618483150e1e 0x9042a884b90459) (w 0x774386869f0062 0x52c09a40318612 0x95c487430988d2 0x13dc28083a8862b)) (q (w 0x109416786ea862f 0x10dc13283f30e16 0x19e430280830d7a 0xefc38282770a46) (w 0xc40ee870d0e0e 0x47c0c183f28633 0x4d40c083090286 0x4d627b845a823f))) (q (q (w 0x774386811f0631 0x20c382411f8e02 0xc4383811f060a 0x47e0188707117a) (w 0x1c0c04081390df1 0x1bc40e4411f823e 0x10dc13281870586 0x1c1c13b811f0d7a)) (q (w 0x2014382411f8062 0xe042a087030002 0x60406b85e68303 0x1c1c0ee870d023e) (w 0x254c38141818062 0xc4383811f0302 0x47e242850e8063 0x606294851303e1))))) (q (q (q (q (w 0xc1603b859d0005 0x1c1c1db820b0899 0x1c140ee86fb0aca 0x6063818181060a) (w 0x7c20c6c18d0e05 0x722105c5e70636 0x4ac1e3820b0ece 0x604387412b831a)) (q (w 0x6341ce812b0303 0xd40c0412b878e 0x9c404f41818e0a 0x27c04186bc813f) (w 0x60418780890df2 0x78437c409f8e0a 0x27c1e6870305f6 0xcdc0e4409f8256))) (q (q (w 0x158c38780d90936 0x1bea095c09f0e1a 0x4ae09580318062 0x14cc38184ef03e1) (w 0xefc33a877d0316 0x158c018412b8256 0xd409587048303 0x27c38681810e1e)) (q (w 0x1c1c2b38030813f 0x1f2c2ac4031813e 0xc1c386412b89a2 0x77437d82d30062) (w 0x27c38380310e1a 0x27e27b88de8063 0xa0c0c2710585 0x3e4001418b8486)))) (q (q (q (w 0x63611b800281f3 0xa0e4c1cf0005 0x146400141cf8a26 0x78628f800283bb) (w 0xa0f8c51d0005 0x6f400141df83be 0x6fe0df8002837b 0xa105c2310005)) (q (w 0x3ec00140f581ea 0x7ce0e381f281f7 0x412080c1c70201 0x72c0014105838e) (w 0x8c63f180028397 0xa11bc86d0005 0x71c033419f833e 0x86e10d800280cf))) (q (q (w 0xa121c8cf0005 0xa4001406b80d6 0xb4e26380028053 0xa115c22b0005) (w 0x91400142fb8fd6 0xc161898002848b 0x191a184c8150005 0x68c0014313838e)) (q (w 0xc661d880028347 0xa18dc1c710c9 0x10f40014323897a 0xcee2488002864b) (w 0xa125c24b0005 0x1a40014005800a 0x7660ec800280d3 0x10207fc0ff0005))))))))) (q (q (q (q (q (q (q (q (w 0x71c4444041838e 0x2be0578002838f 0x1ea2001c2510005 0x18a43ca4251807a) (w 0xd0422343498f36 0x1aba1a0c4b309da 0x30411d806f009a 0x142a1aac2771106)) (q (w 0x7221acc53b037e 0x67a0dfc1bf0416 0x23e2028c0af00a2 0x167a057c38f0782) (w 0x32c378419f806a 0x75c27988f48417 0x19ec33785db1056 0xd8640b861c83af))) (q (q (w 0x20221b2c04d0d95 0x4c40fe4373819a 0x466038811883fb 0x75a1bcc4b70aa2) (w 0x1aec0a241d78222 0x19bc0eb882b049a 0x12cc2458442828b 0xd543a641d78562)) (q (w 0xd561aa87a88563 0x30e44080c309c9 0xd563a6803d06a9 0x7a1c2c08b0f51) (w 0x7e07e844b02da 0xc4c14b8375005d 0x122c15a839304e6 0x5b62b08742805f)))) (q (q (q (w 0xf205dc4a50175 0xe44139438b806a 0xdd432d839f8726 0x22cc3a7437586f6) (w 0x66e26785630336 0x75c19f802f01e9 0x196c28283910ffe 0x1cda19fc48b0a36)) (q (w 0xc341b180890556 0x1040eb8273003e 0x14141c983910626 0x122c15a851b0a02) (w 0xcfc1e0879f06ea 0x7e32d88e90796 0x3843db8283081d 0x7c47483cb0782))) (q (q (w 0x1060448736803f 0xf2c1e0879f003e 0x3ec223401f91d2 0x22401e4273896a) (w 0xe4e47483c1067f 0x196c017c391005d 0x23a41e0838a8723 0xd40b6438b87c6)) (q (w 0x7c47483c10e6a 0xd8c155416d8726 0xbc25a8015061a 0x110c0eb8501073e) (w 0x146c27c865b0ffe 0x5b41ba848b056a 0x54141838a802b 0x84200ac01f02da))))) (q (q (q (q (w 0x543da839d05ea 0x7e47483cb079e 0xf2c1e780150571 0xa0c3ac402f91d2) (w 0x122c139822c82db 0x540178759056a 0x1ea424788e9079e 0x23a41e083cf002a)) (q (w 0x75e01a87a8805f 0x543d4801f091d 0x5647483c1079e 0x3dc017839b0721) (w 0x196a00fc015035a 0xbc15a848b0626 0x3f4116401f803e 0x1ffa00ac015003e))) (q (q (w 0xad4245801509f2 0x7e0438190802b 0xbe0c580f90391 0x3fa07bc0fb0391) (w 0xf1c17c4005800a 0x3fe07d835c81f3 0x13c03a82f701d9 0xbfc1a783b280eb)) (q (w 0x6460ee825a81db 0x36415b81530dc5 0x82441883cb0402 0x4c404540dd81ba) (w 0x252401380dc8117 0xe9c1c782dc81bb 0x4c628b842301ae 0x75c09883bf004d)))) (q (q (q (w 0x9e09883cd077e 0xc2098c0770f35 0x9041ef415383de 0x9e01387f701ae) (w 0xc20f7c3430aa1 0x1dfc23e8201827a 0x5e2155c5230423 0x1e541438003048e)) (q (w 0x8440978445031e 0x19ec2d9813d0062 0xddc06e877f0556 0x33406881ef0f32) (w 0x1e6c04086cb013a 0x1262097c0270476 0x12e427684e90006 0xe09e817904fe))) (q (q (w 0x10240c781fb0215 0x3a40728003050e 0xddc1b98793025e 0x8443cb81d10086) (w 0x4f4018809d0f32 0x7bc155867b0b66 0x20436580d1019a 0x374013823b0f36)) (q (w 0xf3401a83848007 0xc2428080df0faa 0x4f2001c003004e 0x40c182409d804e) (w 0x20240ad84b7000e 0x3342a883090a6a 0xef2068c09d004e 0x13ac24c80e585ca)))))) (q (q (q (q (q (w 0x12c41bb825709a6 0x8ec06e8305064a 0x14dc28080cd0aa2 0x34404e80270612) (w 0x22c11d8208813b 0x9c001839d013a 0x1f6427084208007 0xaa2013c3cd0fde)) (q (w 0x77c018408b8af2 0x3462368232813b 0x1ae206ec5b90e65 0x1cd2059c0b303ea) (w 0x40e39b87330002 0xc2085c1cb06ad 0xc1c128412f83da 0x56e0d68030827b))) (q (q (w 0xc207ac0f50061 0x12d42744179892a 0x72e22683bc835b 0x1b3a0efc4c905ca) (w 0x7be39b81ed8102 0x7d61f9825f04ca 0x8fa0fdc23d04a9 0x5ba01bc03705c2)) (q (w 0x12e40e042098352 0x84631487a28383 0x1cd2042c0850f01 0x1bc1ac42338106) (w 0x3c0bb865d029e 0xa6429982e30382 0x3e32c8517052e 0x19620e0c5670ef1)))) (q (q (q (w 0xf0c1d1423f806a 0x1bcc33582970382 0x1964149800f0ca2 0xc2007c23f0cbe) (w 0x3c0f541c1892e 0x2961cb80a4801f 0x25211fc28d04d5 0x11ac046409584ce)) (q (w 0x1460638050811b 0x2d2076c47701d9 0x694018405780ae 0x3c60788030816b) (w 0xc20d2c48d0061 0x79c0184247890e 0x78e0f1803083cf 0xc20cec19d0061))) (q (q (w 0xcc01840f381e6 0xc609b80308067 0x402090c1250241 0x4940824101824a) (w 0x4de09281f6820b 0x81a0fbc1250cd1 0x3c0c84125824a 0xa0c328400f8cb2)) (q (w 0x81e2b0800e8323 0x95614b82950779 0x197a099c3c90265 0xa4c20f426784aa) (w 0x1de2135c0770c72 0x2312103c26b040e 0x18e41df8293062e 0x9ae103866b00ee))))) (q (q (q (q (w 0xefc4a9838f0251 0x18e4103866b04d6 0xa4c1d2412980ee 0x4a4041865e840f) (w 0x9ac3fa86c684d7 0x3c0bd8293026a 0x81c1e68779026b 0x2240f2866082f7)) (q (w 0x197c32881350ef2 0x19ac00785650252 0x1982094c1eb02f6 0x1de4094808903b6) (w 0xfcc150413584ce 0x158c0c8417b84ca 0x198409a8129001e 0x23448d8662801f))) (q (q (w 0x3a046c2cf1056 0x3e12a865f0112 0x1efc291857501b5 0x6460c581c8826b) (w 0xbe28184f7005d 0x67605a819d029d 0x7ae1c782bd0755 0x13b2103c3c70ecd)) (q (w 0xdfc259815b034a 0x6160c2846684ab 0xd2c0b380190201 0xdfc25980198896) (w 0x153c0ea808a82cf 0x9bc453408b88f2 0x7d43a741d5929a 0x137c43942678ac6)))) (q (q (q (w 0x11c400a878284d7 0x1542137c7af0b16 0x1eda13fc4b70186 0xed2143c2671242) (w 0x111c27683010606 0xe5411680f3096a 0x1d3c0ad839b0ee6 0x1aa43db85630336)) (q (w 0x1e0c239858b08d2 0x3ce14387af08e2 0x9bc3c883f10401 0x66e01a87b704ce) (w 0xf2133c0770401 0x66e3a7819b01e6 0x158c3db80f301c1 0xa1c3d740f38336))) (q (q (w 0x1b3a079c0f308e6 0x1bc3588081009a 0x51428085ac8337 0x1b3c132826f8ab6) (w 0x66c29182010102 0x4820cdc1f50f5e 0x22aa0fac1f50946 0xa3612f82878b2a)) (q (w 0x7d612f81e303ea 0x1e44146802d0b31 0x1cdc0fa828307e2 0x25418a402d8336) (w 0x20c3678093030e 0x97c03786b101a6 0x8b40fd80410506 0x22439b82830f3e))))))) (q (q (q (q (q (q (w 0xb6079802d0f3e 0x1b3c04080290e6d 0x1012020c7b70456 0x4c06d409383ba) (w 0x1da43d6801711ca 0x1f4c33d857f0f62 0x1884337882b0ce2 0x544354821f0f5e)) (q (w 0x21ec39b835d080e 0x1ebc310867b0bb6 0x1df446284c5049a 0x1e42009c53310e6) (w 0x4c3b9880300f2 0xd8429140178936 0x119410a87370f5a 0x5c35888250582))) (q (q (w 0x1d3c02080130ee6 0x4e3db849b0a66 0x96a00bc4070ef9 0x106421875f0136) (w 0xdec10780d10f05 0x65c095807b0ca6 0x200c25b88250f22 0x4fc0208773065e)) (q (w 0x5c39b81b50046 0x126c29987690d62 0x19c43e9867b0afe 0x1d3c291866f1056) (w 0x38449087af085a 0x1e443d680790f6e 0x65a00bc7b7045e 0x69406186b109a2)))) (q (q (q (w 0x5c258880900f2 0x1edc11787910026 0x81440484a68027 0xa418c875f0a16) (w 0x24c3b983950efa 0x2484009822b03ba 0x1edc07085330936 0x3cc016874f0ac6)) (q (w 0x5e26888728027 0x126c049821b0836 0x9fc20d402384fa 0x126c264824710e6) (w 0x200c0d08092805b 0x20cc117861a812b 0x126c29980950836 0x154204ac613001e))) (q (q (w 0x3c4018409b84fa 0x56c019822d0063 0x11a419a860b07ee 0x8b40ad80308187) (w 0x14840f980330382 0x16641ed83ba8063 0x444131403385de 0xcc48f8031050a)) (q (w 0x1df412681230186 0x254354849b0a42 0x4c2b38035007a 0xc4309872a8063) (w 0x1d2a018c0130ace 0x14cc4558077045e 0xc600985670062 0x1c02e822d0631))))) (q (q (q (q (w 0x8ac0ee82d30126 0x1aa424d84a70062 0x159c01a803d012a 0xb0444240318026) (w 0xce401874b0126 0xb410a81651031 0xcc39581b5104a 0x12dc04d80930ea2)) (q (w 0x13244398007005b 0x1aa424d80950062 0x2a018c0130ace 0x126c2648873005a) (w 0x1cac2fb831a805b 0x83c42781568067 0x2c095832f06f6 0x1a943298041032e))) (q (q (w 0x20fc03c80eb00f6 0x19ec338857f0fa6 0x85401981d10a46 0x1d1401085330aa2) (w 0x1d44016875307ee 0x8341f7402d8936 0xe543be835d0ebe 0x12e425b82250016)) (q (w 0x1aa424d8533005a 0xb401182fa805b 0xc4309822f0e96 0x15842b38035007a) (w 0x158416c40238026 0xc60408742805b 0x1b6401680338506 0x8c2b083e3009a)))) (q (q (q (w 0x8c2b081170026 0xac062402d8026 0xb0c29d85990142 0x1b6422e8265009a) (w 0xf4040802b8012 0xf8c0f187430112 0x1062b0879d0ac2 0x1e626482cb1095)) (q (w 0xd541f9825f11b9 0x474018407b816e 0x230c12f8030812b 0x132403d82eb012a) (w 0x13dc28081f88063 0x1b6401582650ab2 0x132403c84850062 0x15a2018c79d0a42))) (q (q (w 0x22c48c864f00e6 0xcbc33d85b300f3 0x24400586210b1a 0x1d0c141818101ce) (w 0x1ee010877b0112 0xbcc00f80731221 0x19e419786050117 0xa0c0c085530016)) (q (w 0x5142914095830e 0x1e3416780950e86 0xd5403d87bf002a 0x159c36c802b030e) (w 0x15843ce877b07c6 0xd52015c04108e6 0xb242cc407b8106 0x18142bc85f902e6)))))) (q (q (q (q (q (w 0x1dec2a9867900e6 0x11cc019879d0042 0x1efc00a807b0f1a 0xce01887c50f3a) (w 0x16342d9833900f1 0x24431080e70cf6 0x843bd83af0386 0xac019807b0866)) (q (w 0xb402080310f8a 0x8c1f185610ace 0x13dc1d640218026 0xb626485590057) (w 0xb412f826511b9 0xb629082f507b2 0x18141c180a70119 0x19c433786790fa6))) (q (q (w 0x1dec3df8523085a 0x22c141403188fa 0x10cc2a986790c0a 0xb0c18e832f0062) (w 0x1d0c36c88e7030e 0xb43e280890106 0x159c1aa879d0ef6 0x4c2b0802307c6)) (q (w 0x2441978714805b 0x61c0c08283063a 0x22416a86d90e86 0x148c337882b0106) (w 0x1e3400a87bf08f2 0x52c1f340318f3a 0x1e3401887c5090a 0xf8c2b38355005a)))) (q (q (q (w 0xb600985610046 0x132419388730639 0x16cc36e87148063 0x2442c6867b0672) (w 0xebc0e180e70c42 0xc43e287bf08f2 0x1e743c68015015e 0xc60bd86d8802b)) (q (w 0xa82019c2f50102 0xbd4019874304be 0x10612f83f28067 0x1d0c04082d70db1) (w 0xb400a80330082 0x4c01183e30ac2 0x122c15340158042 0x894161850100c6))) (q (q (w 0x20436c845d0062 0x1f142398111026a 0x8e42ae84c50992 0x1d0a016c1e9073a) (w 0x158400a802d0272 0x84009802307c6 0xf448f8030802b 0xf8c2b080890102)) (q (w 0x99c3ce81e30e86 0x8c1f18021002a 0x15a009c0130ac2 0x4442da40158036) (w 0x19bc415867b0bb6 0x92c03b830a8037 0x1282010c67509a2 0xc05440238332))))) (q (q (q (q (w 0x464404402d8e96 0xc60108013005a 0x13f4197805d0835 0x195c255815d041e) (w 0x1f4c02480d11262 0x14fc39585230ce2 0xce21684710e8a 0x6f402e83790835)) (q (w 0xb401a803d0066 0xce0ee80130042 0x138c27484030339 0x10425581b28083) (w 0x1d44019837709a6 0x92c19d8031094e 0x1d243a9847100ee 0x4c010802d0a42))) (q (q (w 0xddc4bb88a48063 0x33429a8825043a 0xc09d81c70612 0x4c010802d0062) (w 0x7600e81008063 0x8400980770059 0x1625880048067 0x3b41d98025047d)) (q (w 0x11dc29186790c0a 0x13340028751109e 0xb43a480330496 0xc422780130042) (w 0x6141b34005806a 0x209410e837705ca 0x33427f8535099a 0x4ec0e383090496)))) (q (q (q (w 0x8401680050006 0xd401e80310026 0x20940198118800b 0x364010802d0836) (w 0xd401e83c50fba 0x2292012c013000a 0x94001813b01ae 0xf14010802d0852)) (q (w 0x141c08035007a 0xd401e80df0026 0x158c16c80038026 0x12d405a84ec800b) (w 0x6e43a14021834a 0x158c010835d044a 0x80c18e40258006 0x642016c36906fe))) (q (q (w 0x1d0c071835d037a 0x18434c802302fe 0x7c401280710d72 0x148c33d85b30ac6) (w 0x1d2011c0130006 0x20ac00185630ef6 0x24c4068815d0cde 0x148c33887d3085a)) (q (w 0xdf41998038804b 0x13c0ae80250bd2 0x1efc21680d11262 0x158c3c6877b0046) (w 0x20ac33887d30006 0x148c33c86050cde 0x8c1bb802c8047 0x1e3427a80050a46)))))))) (q (q (q (q (q (q (q (w 0x4c2b1830b0f8a 0x3fc0c840058006 0x204395835d037a 0x7c403886a502c6) (w 0xa8a011c013084a 0x13c0ab81ab0a86 0x1f4c2e4882b0c0a 0x19c433786790ff6)) (q (w 0x213c3a8842d0a46 0xc3ad87550046 0x8e3a4807708e2 0xd1c0b78071046d) (w 0x963a580fb04e6 0x150c16882cd0545 0x1724415815704c2 0x17fc2fe87fb0fa6))) (q (q (w 0x94427875105fe 0x136c26c8649029e 0x9ac41a84c509a2 0xdfc20d839510e6) (w 0x1dc011836906ee 0x1d243ad875308e2 0x4c002874b0eaa 0x1600989490006)) (q (w 0x1411c85630311 0x1600180130a42 0x14011c8bd0025 0x1cc2fc82ac804b) (w 0x8404782f3003e 0xd743758433059e 0x2243028743003f 0x141ce85230cf2)))) (q (q (q (w 0x9401e82cf0ef6 0x8600185630f8a 0x9b2016c025067d 0x9c4471809f12aa) (w 0x20c36c40318302 0xd7407d84b50062 0x158c012803d000a 0x1b62010c0210006)) (q (w 0x84c04184c503fe 0x1efc291866f1056 0x1f14012803d0042 0x158c001802d0e86) (w 0xc2b1878d09ea 0x181400f872a8043 0xe7429186790112 0xf41678745000a))) (q (q (w 0x1d243a98471004a 0xc4332401f8042 0x12d4002801f01f6 0x9401e835b06ba) (w 0x43c046401f8042 0x20ac30285bf05fa 0xb3c33786790aaa 0x1d44291802d88e2)) (q (w 0x1d4c2388745003e 0x9401e80210e92 0x7c4a98004803f 0x1c5c18e40058026) (w 0x1b6200fc47f0996 0x1c435c80810416 0x8600980030ac6 0x714012c1610391))))) (q (q (q (q (w 0x1d0c1ae84bb09d2 0x140c025855d0042 0x132446281af0a76 0xdfc2b180050f3a) (w 0xc72010c0030026 0x8e4226802101ca 0xc00284c90a7a 0x60c2a640218ac6)) (q (w 0x50c00f82ed06be 0x14f423f836f017e 0x7e264855d118a 0xf40448083063d) (w 0xc741bf8421077e 0x142b180210a7a 0x6ea019c0030026 0x89c09b4039877e))) (q (q (w 0xe401e80830db2 0x84019832b048e 0x14840028563003e 0x155a001c0030026) (w 0x121408f885902fa 0x132400980030702 0x2040b14003800a 0x57c012401f80e2)) (q (w 0x1cac1ae84bb09d2 0x1d2c21281a1003e 0xc46285030096 0x4c00284c906fe) (w 0x14001853d0836 0x4c0c4844d01ca 0xc00285210992 0x1cac11386c2803f)))) (q (q (q (w 0x8601e80890106 0x106c1bf8421077e 0x4c002801f0a7a 0x21640be40258006) (w 0x82019c4c90282 0x1400980250072 0x27a001c01f0006 0x1626080fd057e)) (q (w 0x1c006800b0251 0x8603b86ac803f 0x84012c0d70de1 0x156c29c801f00de) (w 0x8600989550006 0x93c01cc08105d1 0x86001802104ca 0xa020c24d04dd))) (q (q (w 0x1882010c0210402 0x14e419e821d04de 0x1272024c9550ab6 0x12e4bb839506d2) (w 0x133c27581ad0805 0x12c452404f86ee 0x1cc439d8621043a 0x5dc0d4804f0e66)) (q (w 0x8400188bf0092 0x72a025c5210026 0x51400d82c9098a 0x6c04086d28037) (w 0x12c12682650a46 0x8445f80030092 0x12e45287328093 0x4c0018049004a)))))) (q (q (q (q (q (w 0x15e13a8794809f 0x18e45f852304de 0x18c126801b00ad 0x124012804f0a46) (w 0xc0098021117e 0xf404481028043 0x4c20c8021004b 0xfa2011c0230043)) (q (w 0x2ec041843b00de 0x19c26288c90212 0x7c1cf88350aba 0x1cec016873904aa) (w 0x20ac4aa80430e62 0x8401e85230cde 0x7e01180130006 0x7a010c0d70b75))) (q (q (w 0x7e011803d0112 0x128c010806f02e1 0x4c001815b003e 0x22411988e6803f) (w 0x7c0018023007a 0x129200fc0030402 0x181404783690146 0x1cec31082cf0cf2)) (q (w 0xc00f80130e62 0xf40448023007a 0x1c007401f8046 0xddc003c00d0016) (w 0xdfc25d84e88017 0x7a010c007001b 0x77c1eb402387e6 0x841bb8281084e)))) (q (q (q (w 0x148401181770352 0x1324009853d0006 0xd141d54021803e 0x1c12b837f09d2) (w 0x97427b85010a76 0x8e264853d0ff2 0x34003828107c9 0x8401181770352)) (q (w 0x4c00f853d0992 0xc0f1800d8006 0x142088128803f 0xd7425d84ed0806) (w 0x22ac05285010a06 0x97c4aa800706fe 0x42414340058652 0x12cc27484c508b2))) (q (q (w 0x19bc016882b0f26 0x42a982cf0ec2 0x22fc002803d0566 0xdfc0228521003e) (w 0xca412f8955000e 0x60098003001a 0x4002c1a906b9 0x59a000c003001a)) (q (w 0x8627f84f70576 0x8425d840309d9 0xdfc14188ab045a 0xca412f8955000e) (w 0x14841418001003e 0x140098003001a 0x97c1f98003001a 0x42000c003001a))))) (q (q (q (q (w 0x163e8838d00e6 0x4c1c089770005 0x4c4a987f70002 0x3600182010002) (w 0x11cc31080410035 0x201406b804b00ae 0xbd402283c5006e 0xc00680130002)) (q (w 0x4c20c8045004a 0xe001800105ea 0x400189530025 0x35406586868003) (w 0x255416180068007 0x1c1bb8616801b 0x460d280f50682 0x1cda009c5391041))) (q (q (w 0xdfc003401b8aca 0x231427f803306da 0x21cc003401f8a7a 0x3da010c49b0126) (w 0x142011c1f10316 0x134410d4025812e 0x12010c8090042 0x240504005814e)) (q (w 0xec1778009818a 0x7e123801e805b 0x23e40ea82af0dc5 0x1f3a01bc38f0782) (w 0xee0988565045e 0xf62fa83070f39 0x13fc316801d0885 0xf401d401d8f9a)))) (q (q (q (w 0x12c400e40418aca 0x10200ec50d0912 0xcdc003404180ee 0x1161e3820701f2) (w 0x1dc02085f50f22 0x12e2fa87f68093 0x1243da88bd0f35 0x1a020c0770082)) (q (w 0x12606583e50416 0x1d2c3a783f90eb5 0x14fc03b803c809f 0x13e2fa804e807b) (w 0x6e2028c08106c9 0x374026805107f2 0x41a028c0b303ca 0x14202bc2cd05a2))) (q (q (w 0x10401e804f0bea 0xf42fa889c807b 0x13e0f18740807b 0x14601e822f0261) (w 0x78c031c0810e81 0xffc35b804d0dae 0x1d643da80510f9e 0xa82033c03d0082)) (q (w 0x5a42cc8503015a 0xdc0fb825f1156 0x7ac082820880eb 0x133c37180470976) (w 0x22ac2ae84f70a72 0x1d4040874104be 0x13436b822d047a 0x1adc03380410eb2))))))) (q (q (w 0x1f3c1fc879b07fe 0xf601e87b500a2 0x18ac06b85a10261 0x11e01e80410eb2) (w 0xdfc21480d70095 0xf1c10380f9000e 0x68201ec047007a 0x11c01e804b8bea)) (q (w 0x134315403d8082 0x11e02785bd0083 0x11c3da803b0eb1 0x1a8400a82c4808f) (w 0x904404896500da 0x1d6431585dd0a2e 0x2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,1013398437380734992),(2,3813873897028517398260554874101086558288887861),(3,14631420108),(4,65893467769502251986567303),(5,123709689569484),(6,1671358),(7,9798992004),(8,8449622215533712015400),(9,120410952949917),(10,626472621212277854482742116405),(11,1794223),(12,4949492320208892321053154258362409),(13,1008906380478259254),(14,9335174023509872910377),(15,127008694263848),(16,16980418612),(17,1031422182813835316),(18,986375740105826356),(19,139104932864213),(20,16980041780),(21,16846094549),(22,4665494012964071927411402066878620),(23,1130498624762978356),(24,8707894644215846830239),(25,138004280434896),(26,2072663),(27,9150553451591300784248),(28,116558836195381),(29,1116958684795641909),(30,118205553811509),(32,1116998821131255861),(33,1491011),(34,16711950551),(35,1117015860943691816),(36,123709689159837),(37,1121514517600665653),(38,12953313437),(41,7637744768021773295756),(42,909375),(43,262474421489111941956202151989),(44,936861435589664925),(45,113260906021007),(46,9335151503865624060082),(48,15100780689),(49,136351656640543),(50,218257487749124),(52,8449626711987856973876),(53,968361341596360756),(62,3948067158065498464297),(66,7896107239004271452201),(73,16980222004),(76,1121520016568869021),(78,12281348136),(83,12101532540046865457225),(85,14610298719827592028177),(88,106114751651997),(93,14362787998),(94,130854635888806),(96,14362591287),(105,869299194304897169),(119,75264044950195159594098772),(122,125905154768936),(125,125905692565556),(133,76473745600614878980382772),(138,119688268305299409180672066),(141,71335183677961896652873934),(144,1035923583015108649),(146,105565330513961),(147,1387177408666705956),(151,16710533160),(152,136353669906485),(153,136904567349449),(155,136352328237097),(158,16980295766),(166,31133566426180850846867494),(167,12483674284),(169,16711688232),(170,136904567431381),(172,12101532540045925842961),(181,1008923972664475713),(182,1116993320955412532),(186,1121512868400496694),(188,16712015912),(192,14698340511),(195,13893116063),(197,103915459944500),(198,106115557072948),(201,138555176222816),(202,10920940921527000735785),(206,12483698728),(207,1116958684795822145),(208,116561117970485),(209,797224555756265524),(210,15638241320),(211,13208364209366676987945),(219,106115557081245),(222,12282388532),(223,1098981124422737972),(225,1026874047126208553),(230,76473745614132275872170184),(231,16712114228),(233,31133566511758590756855849),(235,139104865665144),(236,1044961022799355956),(237,16711606324),(238,16980549684),(240,16443416628),(243,16711606312),(246,123155906297911),(247,123157517418592),(248,16443547700),(251,136351656091689),(254,8322211925),(256,12952436776),(261,123708816744605),(264,136903559790678),(265,13208364209366677250121),(267,14905446628856040955950),(273,7896071240446439505981),(274,1409183),(275,15503646879),(276,108205871442473234092277830),(277,16979845172),(278,1581228),(280,134698496884788),(282,8707709976289488240677),(284,138552828133500),(285,16711688244),(289,1116998818513469492),(290,103914520420404),(291,15638257704),(295,116560446799925),(296,16644751446),(297,1135044003617234996),(300,16711688264),(301,2072820),(308,10920927395334150553641),(310,1031444175731146949),(313,1044961020786090036),(316,6003850765039109418193261296664580),(321,12953509940),(324,13208945174268498165830),(327,32039670540121858879045636),(337,841831266642862133021472489478),(338,134156392267989),(344,136903559659584),(348,1117015861279785025),(353,1794238),(355,1026937276696404100),(365,136904567349461),(367,136902620020800),(371,118211594543239),(376,136904298913952),(377,12101528030948740333609),(387,2072825),(391,136904768757973),(392,869294794445946967),(395,138003206545604),(396,1139516270854783028),(400,16711983320),(401,783720903834050612),(405,1135034664748851407),(406,108207678867607536974618697),(408,139104932782281),(419,116561655931021),(420,116556286443604),(422,1949923),(424,7221379655909367276171702131302441),(425,13208337187768711651407),(426,14362001472),(429,105565330792512),(430,1499308),(437,3800484181233130405929),(451,136905573966025),(452,1433759),(460,1121522216464916676),(464,218257487552516),(470,138005085618389),(476,1099002018566676690),(499,138550679928919),(501,31434469665966105781633041),(513,9150634525732254580777),(518,119687567288493311217205314),(536,15100797073),(540,1121512867729408064),(541,120410818732189),(550,1949907),(576,14497275975),(583,136347764326487),(589,2072783),(595,15436906723),(599,136349911810133),(636,15235457220),(650,8560316177031829520541),(658,16711852233),(664,136905574064329),(670,1892571),(676,123709554925713),(680,16980476092),(694,136901479456832),(695,218257487347716),(697,136351656640599),(699,222655533858820),(700,224854557114372),(702,126034501659974905484714052),(703,3547445),(708,136904567431383),(711,3514641),(714,138001461469350),(719,1135043453593067585),(721,12101532543344460726279),(722,16778797231),(727,3481897),(729,3547433),(731,1130530512815186095),(734,136350046027831),(736,3800484180133618720804),(740,15385147564608570695757),(741,32644834507279760959545349),(745,262474420603587145679918915588),(747,136905573982409),(751,1135017063770292289),(754,1135023660840157249),(756,12101519022650443767849),(761,3547457),(762,16711868629),(763,139100905988253),(768,3449161),(769,3481929),(770,3514697),(772,136905573990601),(780,1032507282617047744532183425065),(785,3514711),(788,2040039),(789,136349911810101),(790,1139538264443338916),(791,125354795368501),(795,3514721),(818,105563720179776),(826,2072814),(827,16778649759),(846,31133566489232893890863142),(852,2072805),(874,117658213859413),(954,100617260679327),(989,116558702215221),(992,906280311455140562511805857838),(998,16980590821),(1001,3416421),(1012,16980541628),(1018,16778797215),(1021,3416405),(1022,32644834507279762637504580),(1025,16980287693),(1029,139104663568468),(1045,3383655),(1062,107598124629397786098835497),(1064,864791192402665526),(1067,136904768676053),(1094,117658213859381),(1097,109961766690888),(1102,123159530176565),(1106,100066027806774),(1109,16778797239),(1111,116558836457556),(1117,1121524414547656776),(1118,15101255893),(1122,2048231),(1126,2150190453584401461496005454520324),(1132,9297978754048064987190),(1137,16778715295),(1138,11363649245956354228265),(1139,106115690315806),(1142,1013416031648350367),(1151,869298093987987615),(1183,16711950537),(1188,15101255881),(1191,123709554950289),(1193,15101239497),(1194,1695934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x46c00384db0031 0x13fc29c84cf04da 0x7dc12f88ab0aba 0x146c023822d096a) (w 0x17c05c841c8033 0x9a42d8858f0c6e 0x102c02b404f86e2 0x56417e841d053a)) (q (w 0x16bc301863704f2 0x2ac09385cf0ba2 0x11ec0738371009e 0x1cc1d0807f0102) (w 0x16942db8402809f 0x6c406981b70a2a 0x1d0412f804f0d2e 0x1b5c00c87bd0102))) (q (q (w 0xf400a87cf009a 0x18ac02387770f8e 0x4c43ac87b50f16 0x4c200ac7b50076) (w 0x22f400a862b006e 0x20436540158262 0xde2fa80148033 0xef201dc07702e9)) (q (w 0x5242808539005a 0x8940c387f504ca 0xec01c8629009a 0x540258015006e) (w 0xde2b287c4805b 0xc1c01cc0770bc9 0xb600a802d0bea 0x17d401680451139)))) (q (q (q (w 0x9640d0402d802a 0xb4249885705ea 0x215c1988039002a 0x227400a802d0926) (w 0xb44a4849310ae 0x123c3d44015802a 0xe60208758805b 0xe401dc0830dad)) (q (w 0x1ea201cc0150f52 0xf636b80150106 0xe43da85650059 0x17dc3f4402d802a) (w 0x10621d80488073 0xb601680770f36 0x11e138820b0019 0xb601e802d0c55))) (q (q (w 0xe201ec0b111fd 0x16aa01cc39d1016 0x1cea024c2690c32 0x1eaa025c6290112) (w 0x79439d404f860e 0x1d32028c6290ea6 0x15e016801502a6 0x5e402b830f02d5)) (q (w 0xb400a878f009e 0xb400a82b080af 0x9b427c839880bf 0x6041388955000e) (w 0x13c2b2805e80cf 0x1a4a036c015005a 0x88402481990a92 0x1e8c23a83cd009e))))) (q (q (q (q (w 0x223400a802d0c52 0x17c18784890f42 0xb43c7806d0f3e 0x1e0202bc057002a) (w 0xb43c780570a4a 0x1d0a02bc077002a 0xb202fc02d060e 0xc1c016406d82a6)) (q (w 0x1e6044805680eb 0xb40f3806d0e56 0x1d24292874a80db 0x13fc316407b84b2) (w 0x7343ce407f8f9a 0x159403c805e8117 0x17e03680790e6e 0x1ccc0168179061d))) (q (q (w 0xb40f3805f00f2 0xf34211405f80ee 0x1e612c812480db 0xb2046c2770249) (w 0x15ba025c0570096 0x1cf4021840d00e6 0x19dc293802a811f 0xf405881b70a2a)) (q (w 0x1b0403786a30192 0xb402b80890106 0x181431180048057 0x1562002c4750c96) (w 0xf627f842b065a 0xac003826d0731 0x21c0478005007a 0xcbc39e84750086)))) (q (q (q (w 0x61c47382c3000e 0x17c04480830d82 0x1cac127802d00ae 0xae02b804b0112) (w 0x93c39b831100d9 0xb401580890e56 0x15941f3402b80ae 0x17c046802a807b)) (q (w 0xae02f802d00f2 0xb401581d100a1 0x1544124801c8097 0xb200ec4b1005a) (w 0x1db2028c02b03ca 0x17fc24487d3109a 0xa443b482f3061e 0xb402f80570516))) (q (q (w 0x1b0c033875080f3 0x131405e408783ca 0xcbc20680050426 0x6041388955000e) (w 0x44c2b781e50d86 0x1cc043869d0212 0x20c016802b0872 0x15b402b805f0096)) (q (w 0x1d12002c02b005a 0x12e016802b03ca 0x144401583ad11c5 0x1994043c02d079a) (w 0x12c00280510e9e 0xb401580570872 0x1603b802d00f6 0x1bc35a8039006d)))))) (q (q (q (q (q (w 0xac01686290f2a 0x1aa435c4037800a 0x7403386d88097 0xb402f802b0096) (w 0x1efc01c86b2803b 0x20c037802b003a 0x7602b80050aca 0x7407784890115)) (q (w 0xac01680150aca 0x7620c82f5000a 0x15fc0ca88cd11c9 0x29c3e0404b8b66) (w 0x85c02586070c9a 0x1cc2bc85770cc6 0x1a7403e810d0226 0x11d4002801d085a))) (q (q (w 0x15c01b82cf00be 0x17f44158228803b 0xa4436282f304e2 0xb3c041801d0516) (w 0x17c02b803708ea 0x20c369401d8056 0x1ebc03786b5008e 0xb401580570c52)) (q (w 0x19c3674037803a 0x11c317405182aa 0xac02887ad0da2 0x15c041802d003a) (w 0xac02387ba80a3 0x22bc00e80510f22 0x1562028c05700a2 0x12c2ca864d0512)))) (q (q (q (w 0x1f4216847500e6 0x88434e8109059e 0x255400388030326 0x10cc07782710302) (w 0x14417a802b002a 0x17c002801d006e 0x253a025c02d00ae 0x1240cc86870006)) (q (w 0xf3401c81930442 0x1401586cf0d36 0x12c041802d00be 0x144219806f01de) (w 0xbd4015802d002a 0xdc02f8475003a 0x1e43b0400380ae 0x1dc00e80370006))) (q (q (w 0x1aac01c85de8007 0xac001852500de 0x8e200ec02d000a 0x5400e80750aca) (w 0x21c4494005800a 0xc02b85250f06 0x22ba00ac005005a 0xf4429484f711c6)) (q (w 0x5445d877f0f22 0xb40158057000a 0xe00080770006 0x2a002c13d0f55) (w 0xcc462400b86fe 0x760018200802b 0x1f3a015c003025d 0xc010800105b6))))) (q (q (q (q (w 0x43e781d7005b 0xcc129804e8067 0xca016c003005a 0x1594016c02d060e) (w 0x7600e87588067 0x1a201bc04d0b79 0xb0c003826d09fe 0x9940c387f5044a)) (q (w 0x15943ac85bd0006 0x1ed201cc001005a 0x1ea41c780390772 0x224001800103e2) (w 0x1ea445e82b88073 0x1d040b6802d0002 0x12600180390002 0x12d404180310dad))) (q (q (w 0x1d04024835d01f6 0xc600180010072 0xc201cc0030505 0xc84018404985b6) (w 0xf34019879e8097 0xce02480310096 0xce019804906a9 0x126001823b0e9d)) (q (w 0x6a019c0890065 0xc4019802d02aa 0xcc11d872a805b 0xb60018031005a) (w 0xc01681db0061 0xc600181da805b 0xc0ec85070045 0x159401087ce8067)))) (q (q (q (w 0x1ea2025c0030002 0xdc3ac404d8112 0x12bc00087410096 0x12e000802d0f36) (w 0x14601686a90f39 0x1440fe8133009d 0x42c03f40518096 0xb4244879d00af)) (q (w 0xcc35c405f8006 0x20436c822500e2 0xc02f84890042 0x8402b87428043) (w 0x12c244802d00a2 0x133c2ab40218006 0x15e001823a80a3 0x89403880330d49))) (q (q (w 0x15943a580810d86 0x12c24480570042 0x8402b8851005a 0x7f402740218096) (w 0x13e000879a8097 0x63202fc0030315 0xc0e740678006 0x1be00181dc80d3)) (q (w 0x7c2039c00303c1 0xc0de40758006 0x1e600180fa80ef 0x90a03dc0030461) (w 0xc035407d8006 0x1fe001822a80d7 0x70a043c0030489 0xc0d1408b8006))))))) (q (q (q (q (q (q (w 0x23e0018318811b 0xa2048c0030645 0xc0ec40298006 0x25e00181be812b) (w 0x3d204dc00304e5 0xc04e409f8006 0x24e0018092813b 0xba008c0030021)) (q (w 0xc011402f8006 0xe00180248047 0x252012c0010f69 0x4b2050c225069a) (w 0x17c2d9816f031e 0x1c422986b10c9a 0x25426283470856 0x28403c84b50136))) (q (q (w 0x1e0c23a81ed044a 0x1d401581110bae 0x1ebc244802d0f22 0x8400087b50c52) (w 0x1e6044879e80bf 0x4202fc02100be 0x25c0ce814f002e 0x69404f80750066)) (q (w 0xb4000879b095e 0x162409b805f0b12 0x1e3a008c27700be 0xe2404840178112) (w 0x1b54019c03300eb 0x1224060802d0f1e 0x44000804d0112 0x76000801c8023)))) (q (q (q (w 0x6a403388ed0b79 0x16240008759045a 0xd5202fc01100be 0x4602f80110112) (w 0x162405d80331149 0x1cdc00087410912 0x8401680110e66 0x860c987ce8023)) (q (w 0xce3a580570f35 0x1e6a02fc2110f51 0xb4033c0010062 0x8c257402d8022) (w 0xb41ae801100ee 0x42011c0010022 0x1d62008c0230062 0xb9c00740238072))) (q (q (w 0x44045400f805e 0x246240836a805b 0x25635b80710f35 0x33c34881990121) (w 0x1e6c1a483c705e2 0x1fec2e482a28123 0x26e2a187fc812f 0x24c003808f00b9)) (q (w 0x9dc02ec06f0936 0x1ea43e7844f094e 0x43e7807f0022 0x17603f805c80df) (w 0x43e7803500dd 0x22f4012406f8aca 0x23e00087a900de 0x3a031c00100c5))))) (q (q (q (q (w 0x1c2678051089a 0x1ac009820b00ea 0x1bc01280630dae 0x23c04a80010f52) (w 0x42b9400f8002 0x167a007c09d001e 0x7c26480250cea 0x43d4800f0f86)) (q (w 0x52009c001033e 0x1ed4123853d0016 0x3c00087c30026 0x3e015801d0056) (w 0x560448013805a 0x4292801d8e82 0xae1c387b4803f 0x7e0398001003e))) (q (q (w 0x159429280290f9d 0x8a016c01f0002 0xb401540238a4a 0x1cc00f80010046) (w 0x3c01a808a803f 0xb7c2ef80238022 0x7c000878b0f06 0x1e02015c953003f)) (q (w 0x1cc400f88bd0112 0x43c5401f8056 0x7e015801f0062 0x1e4402783070bc9) (w 0x964304874b07a2 0x7c027877f00d2 0x3c0cf808a803f 0xf4045402b8022)))) (q (q (q (w 0x7bc016c00f0022 0xd401181ee806b 0x1ed42fa80788047 0x8c03f802d0e6e) (w 0xc43da40238002 0xb4018802a805b 0x1d02011c0230002 0x15c1ad402b809a)) (q (w 0x4e0008013003a 0x400980490f69 0xc43ac40138046 0x4c00ec0010072) (w 0xebc04540138046 0x5439980ef0047 0xbd4009804f0f22 0x4e0078011003e))) (q (q (w 0x17c40d3805504f5 0x4b42d485af1056 0x88c06786930332 0x204366809900da) (w 0x1e84002846d0222 0x9dc3d4873500be 0x16008800f117a 0x1cc10984c50549)) (q (w 0xa6c18b855a802b 0x181413d82f3049a 0x54326864b0be6 0x33c345800f0332) (w 0x2ec020806d11b2 0x18a401383cd0e76 0x1404487390e82 0x160088001117a)))))) (q (q (q (q (q (w 0x1ccc00b80910031 0x7c00280010f26 0x16008800f0026 0x1dd402d80090241) (w 0x52402382710302 0xd7436b8431028e 0xbd4201832b0106 0x3c018802900ee)) (q (w 0x89c01d40098022 0x445e87a90012 0x14009801f0062 0xaa002c00500ce) (w 0xd54000835b00ae 0x40194009917a 0x7400280130012 0x22c0124005800a))) (q (q (w 0x12004c00f0022 0x67c0044013873a 0x2600087b50eb2 0x1ec12d40159292) (w 0x16200bc0010f9e 0x156c1bf802f058e 0x360088013001a 0x4b200cc137001d)) (q (w 0x15f42e585ab0ba6 0xa7c2a382190a8a 0x14007842d08f6 0x168c1a9828e803b) (w 0x172430083510bd2 0x3a441587fb0fa6 0xfac2f585ed0bde 0x1a5c0cc801d04f6)))) (q (q (q (w 0x1f1c3e18061085a 0x54423d829f0eee 0x5c00087bd012a 0x44009800f000a) (w 0xb9402c8006802f 0x113401782c7077a 0x14f426488c50016 0x254006824d002e)) (q (w 0x243ac801906ba 0x4c00080150f16 0x11c01d400b8022 0x2425782510002) (w 0x1400080190016 0x3c04587828013 0x8d42e0400b8022 0xfc02980070976))) (q (q (w 0xc00780c7011a 0x25a001c225010e 0x4b403285ab022a 0xb4400186950332) (w 0x7b435880e9059a 0x44403885c1029a 0x1cdc010829f08f6 0x22c3d687b10f5e)) (q (w 0x2c02185210c52 0x141d780690bae 0x1740188011001e 0x440048629094e) (w 0xc011874e8007 0x24022800f0022 0x12c2b280788007 0x6c00280090006))))) (q (q (q (w 0x24001804b0062 0xc41ad4007800a 0x1c001874d0012 0x1e842988084800f) (w 0x1c004800300d2 0x2e0088005001e 0x24fc004400d8112 0xc439c4007800e)) (q (w 0x46008800d0012 0x74c167829f0135 0x11bc00480030096 0x3c0058011085a) (w 0xc43984003800a 0x2400680070006 0xc018873a8007 0xe0048629001a))) (q (w 0x401b400580ae 0x4c00080950006 0x403e4007800a 0x280070006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h11 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h120 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have u75 := (R u11 Z512 11)
  have u76 := (R u12 Z565 12)
  have u16 := (R u12 (R u11 (R u10 Z566 10) 11) 12)
  have u4 := (R u12 (R u11 (R u10 Z567 10) 11) 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u21 Z1464 21),Z2346,Z3654⟩,⟨(R u12 (R u11 Z518 11) 12),(R u92 Z1638 92),Z2675,Z3874⟩,⟨(R Z930 u81 81),Z1845,(R u121 Z2940 121),Z4022⟩,⟨(R u85 Z1159 85),(R u120 Z2054 120),Z3341,Z4104⟩⟩,⟨⟨Z88,Z1513,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3716⟩,⟨(R Z669 u69 69),Z1728,(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨(R Z985 u81 81),(R u37 (R Z1888 u5 5) 37),Z3052,Z4042⟩,⟨(R u120 Z1217 120),(R (R Z2138 u44 44) u58 58),Z3495,Z4125⟩⟩,⟨⟨Z288,Z1542,Z2586,Z3782⟩,⟨(R Z774 u111 111),Z1758,Z2798,Z3965⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),(R u64 Z3162 64),Z4062⟩,⟨(R u121 Z1271 121),Z2251,Z3548,Z4149⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z1587,(R Z2642 u123 123),Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,(R u120 Z2897 120),Z3987⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),(R u64 Z3276 64),Z4081⟩,⟨(R u92 Z1424 92),(R u37 Z2284 37),Z3598,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1482 85),Z2383,Z3661⟩,⟨(R u12 (R u11 Z522 11) 12),Z1659,(R u120 Z2684 120),Z3901⟩,⟨Z936,Z1859,(R u121 Z2944 121),Z4026⟩,⟨(R u85 Z1169 85),(R u57 Z2067 57),Z3385,Z4109⟩⟩,⟨⟨(R u65 Z126 65),Z1526,(R (R Z2487 u110 110) u128 128),Z3746⟩,⟨(R u10 Z689 10),Z1734,(R u101 (R u85 Z2746 85) 101),Z3948⟩,⟨(R Z1011 u28 28),(R u101 Z1895 101),(R (R Z3099 u123 123) u128 128),Z4048⟩,⟨(R u120 Z1223 120),(R Z2167 u74 74),Z3508,Z4130⟩⟩,⟨⟨(R Z296 u69 69),Z1546,Z2591,Z3789⟩,⟨Z806,Z1765,(R u127 (R u120 Z2837 120) 127),Z3969⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R Z3183 u58 58),Z4067⟩,⟨(R (R Z1310 u28 28) u58 58),Z2257,Z3560,Z4157⟩⟩,⟨⟨(R u65 Z450 65),(R u127 Z1592 127),Z2647,Z3835⟩,⟨Z899,Z1810,(R (R u120 Z2909 120) u128 128),Z3997⟩,⟨(R u85 Z1109 85),Z2011,Z3317,Z4085⟩,⟨(R u92 Z1431 92),Z2299,Z3613,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u85 Z1493 85),Z2391,Z3670⟩,⟨(R (R Z644 u5 5) u9 9),(R u37 (R u1 Z1678 1) 37),Z2689,Z3907⟩,⟨Z945,(R u37 Z1873 37),(R u121 Z2975 121),Z4034⟩,⟨Z1187,(R u121 Z2096 121),Z3399,Z4115⟩⟩,⟨⟨Z180,Z1532,(R Z2537 u81 81),Z3754⟩,⟨(R (R Z720 u74 74) u110 110),Z1750,(R u120 Z2790 120),Z3952⟩,⟨(R u92 Z1020 92),(R u37 Z1906 37),(R u57 Z3124 57),Z4053⟩,⟨(R u120 Z1228 120),(R u11 Z2188 11),Z3514,Z4135⟩⟩,⟨⟨Z334,Z1558,(R Z2615 u59 59),Z3811⟩,⟨Z813,Z1775,(R u127 (R u120 Z2841 120) 127),Z3973⟩,⟨Z1076,(R u37 Z1960 37),(R (R Z3208 u110 110) u128 128),Z4071⟩,⟨Z1341,Z2266,Z3569,Z1341⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R u127 Z1598 127),Z2655,Z3859⟩,⟨Z921,Z1815,(R u57 Z2926 57),Z4006⟩,⟨Z1129,Z2029,Z3322,Z4089⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2330,Z3617,(R u92 (R Z1441 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1504,Z2435,Z3708⟩,⟨Z651,(R u101 (R u65 Z1704 65) 101),Z2697,Z3916⟩,⟨Z972,(R u37 Z1879 37),(R u121 Z2979 121),Z4038⟩,⟨Z1199,(R u121 Z2109 121),Z3427,Z4119⟩⟩,⟨⟨(R Z272 u5 5),Z1538,(R Z2562 u58 58),Z3763⟩,⟨(R u11 Z742 11),Z1754,(R u120 Z2794 120),Z3959⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R u127 (R u121 Z3143 121) 127),Z4057⟩,⟨(R u57 Z1248 57),(R (R Z2220 u75 75) u123 123),Z3525,Z4141⟩⟩,⟨⟨(R Z347 u69 69),(R u127 Z1583 127),(R Z2619 u59 59),Z3818⟩,⟨(R Z824 u76 76),Z1791,(R u120 Z2888 120),Z3979⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z4076⟩,⟨(R u92 Z1372 92),(R Z2274 u76 76),Z3577,(R u92 Z1372 92)⟩⟩,⟨⟨(R u10 Z478 10),(R u64 Z1615 64),Z2662,Z3863⟩,⟨Z926,(R (R Z1840 u4 4) u44 44),(R u121 Z2932 121),Z4018⟩,⟨(R u21 Z1140 21),(R u120 Z2047 120),Z3327,Z4098⟩,⟨(R u92 (R Z1446 u76 76) 92),Z2341,Z3641,(R u92 (R Z1446 u76 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1470,Z2348,Z3656⟩,⟨(R u12 (R u11 Z519 11) 12),(R u92 Z1643 92),(R u120 Z2678 120),Z3875⟩,⟨(R Z932 u81 81),Z1855,(R u121 Z2941 121),Z4023⟩,⟨(R u85 Z1166 85),Z2055,Z3372,Z4105⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1516,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3722⟩,⟨(R Z670 u69 69),Z1729,(R u101 (R u85 Z2736 85) 101),Z3945⟩,⟨(R Z988 u81 81),(R u101 Z1889 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4043⟩,⟨(R u120 Z1218 120),(R Z2164 u110 110),Z3498,Z4126⟩⟩,⟨⟨Z290,Z1543,Z2588,Z3783⟩,⟨(R (R Z775 u75 75) u111 111),Z1760,Z2804,Z3966⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),(R u64 Z3172 64),Z4063⟩,⟨(R u121 Z1274 121),Z2252,Z3551,Z4151⟩⟩,⟨⟨Z403,(R u127 Z1588 127),(R Z2644 u123 123),Z3825⟩,⟨Z883,Z1800,(R (R u120 Z2906 120) u128 128),Z3990⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),(R u64 Z3277 64),Z4082⟩,⟨(R u92 Z1425 92),(R u37 Z2285 37),Z3601,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1484 85),Z2386,Z3663⟩,⟨(R u11 Z531 11),(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120),Z3902⟩,⟨Z941,Z1865,(R (R u121 Z2945 121) u123 123),Z4027⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),Z3386,Z4111⟩⟩,⟨⟨(R u65 Z127 65),Z1527,Z2488,Z3750⟩,⟨(R Z695 u16 16),Z1735,Z2753,Z3949⟩,⟨(R (R Z1013 u4 4) u28 28),(R u101 Z1896 101),Z3105,Z4050⟩,⟨(R u120 Z1224 120),(R (R Z2168 u74 74) u110 110),Z3509,Z4131⟩⟩,⟨⟨Z300,Z1547,Z2592,Z3791⟩,⟨Z807,Z1770,(R u120 Z2838 120),Z3970⟩,⟨(R u85 Z1064 85),(R Z1957 u110 110),(R (R Z3205 u110 110) u128 128),Z4068⟩,⟨(R u92 Z1325 92),Z2260,Z3563,Z4158⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R u127 Z1595 127),Z2649,Z3839⟩,⟨Z901,Z1811,(R (R u120 Z2910 120) u128 128),Z3999⟩,⟨(R u85 Z1111 85),Z2016,Z3318,Z4086⟩,⟨(R u92 Z1433 92),(R u101 Z2320 101),Z3614,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1496,Z2400,Z3690⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R u120 Z2690 120),Z3908⟩,⟨Z946,(R u37 Z1874 37),(R u121 Z2976 121),Z4035⟩,⟨Z1188,(R u121 Z2100 121),Z3417,Z4116⟩⟩,⟨⟨Z183,Z1533,Z2541,Z3756⟩,⟨(R (R Z722 u74 74) u110 110),Z1751,(R u120 Z2791 120),Z3953⟩,⟨(R u92 Z1026 92),(R u37 Z1907 37),(R u127 (R u121 Z3132 121) 127),Z4054⟩,⟨Z1235,(R (R Z2191 u44 44) u59 59),Z3515,Z4136⟩⟩,⟨⟨Z335,(R Z1579 u63 63),(R Z2616 u59 59),Z3813⟩,⟨Z817,Z1782,(R u120 Z2842 120),Z3974⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),(R Z3209 u110 110),Z4072⟩,⟨(R u11 Z1355 11),(R Z2271 u76 76),Z3570,(R u11 Z1355 11)⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R u127 Z1599 127),Z2656,Z3860⟩,⟨Z922,Z1817,(R u57 Z2927 57),Z4011⟩,⟨(R u21 Z1130 21),(R Z2035 u56 56),Z3323,Z4090⟩,⟨(R u92 (R Z1443 u76 76) 92),Z2333,Z3619,(R u92 (R Z1443 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1507,(R u64 Z2443 64),Z3712⟩,⟨Z654,Z1712,(R u37 (R u21 Z2710 21) 37),Z3940⟩,⟨Z980,(R u37 Z1880 37),(R u121 Z2980 121),Z4039⟩,⟨(R Z1206 u56 56),Z2112,Z3445,Z4121⟩⟩,⟨⟨Z284,Z1539,(R Z2563 u58 58),Z3775⟩,⟨(R Z771 u75 75),Z1755,(R u120 Z2795 120),Z3961⟩,⟨(R u21 Z1046 21),(R u37 Z1912 37),(R u127 (R u121 Z3144 121) 127),Z4058⟩,⟨(R Z1256 u9 9),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3545,Z4143⟩⟩,⟨⟨(R Z349 u69 69),Z1584,Z2630,Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,(R u120 Z2891 120),Z3981⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z4077⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z2275 u76 76),Z3579,(R (R Z1393 u75 75) u123 123)⟩⟩,⟨⟨(R u10 Z479 10),(R (R Z1627 u16 16) u28 28),Z2663,Z3864⟩,⟨Z927,(R (R Z1842 u4 4) u44 44),(R u121 Z2933 121),Z4019⟩,⟨(R u21 Z1142 21),(R u120 Z2049 120),Z3328,Z4099⟩,⟨Z1447,Z2342,Z3651,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1475 85),Z2353,Z3658⟩,⟨(R u12 (R u11 Z520 11) 12),(R u92 Z1644 92),(R u120 Z2679 120),Z3881⟩,⟨(R Z933 u81 81),Z1857,(R u121 Z2942 121),Z4024⟩,⟨(R u85 Z1167 85),(R u120 Z2057 120),Z3375,Z4106⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1521,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3733⟩,⟨Z671,Z1731,(R u101 (R u85 Z2742 85) 101),Z3946⟩,⟨Z989,(R u101 Z1890 101),(R u92 Z3093 92),Z4044⟩,⟨(R u120 Z1221 120),(R (R Z2165 u74 74) u110 110),Z3500,Z4127⟩⟩,⟨⟨Z291,Z1544,Z2589,Z3784⟩,⟨(R (R Z776 u75 75) u111 111),Z1761,Z2806,Z3967⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u64 Z3173 64),Z4065⟩,⟨(R Z1282 u81 81),Z2254,Z3553,Z4152⟩⟩,⟨⟨Z405,(R u127 Z1589 127),(R Z2645 u123 123),Z3830⟩,⟨Z896,Z1808,(R (R u120 Z2907 120) u128 128),Z3993⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),(R u64 Z3280 64),Z4083⟩,⟨(R u92 Z1427 92),(R u37 Z2290 37),Z3604,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1487 85),Z2387,Z3665⟩,⟨(R u11 (R Z538 u9 9) 11),(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),Z3903⟩,⟨Z943,Z1867,(R u121 Z2973 121),Z4031⟩,⟨(R u85 Z1171 85),(R u57 Z2076 57),Z3390,Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1529,(R u57 Z2490 57),Z3752⟩,⟨Z700,Z1737,Z2770,Z3950⟩,⟨(R (R Z1014 u4 4) u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4051⟩,⟨(R u120 Z1226 120),(R (R Z2169 u74 74) u110 110),Z3510,Z4133⟩⟩,⟨⟨(R Z326 u5 5),Z1553,Z2593,Z3792⟩,⟨Z811,Z1771,(R u120 Z2839 120),Z3971⟩,⟨(R u85 Z1066 85),Z1958,(R Z3206 u128 128),Z4069⟩,⟨(R u92 Z1329 92),Z2261,Z3564,Z4159⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z1596,Z2650,Z3854⟩,⟨Z904,Z1813,(R (R u120 Z2911 120) u128 128),Z4001⟩,⟨(R u85 Z1112 85),Z2018,Z3319,Z4087⟩,⟨(R u92 Z1435 92),(R u101 Z2322 101),Z3615,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,(R Z2406 u63 63),Z3696⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3909⟩,⟨Z962,(R u37 Z1875 37),(R u121 Z2977 121),Z4036⟩,⟨Z1193,(R u121 Z2102 121),Z3424,Z4117⟩⟩,⟨⟨Z247,Z1536,Z2551,Z3757⟩,⟨(R (R Z723 u74 74) u110 110),Z1752,(R u120 Z2792 120),Z3954⟩,⟨(R u92 Z1030 92),(R u37 Z1908 37),(R u121 Z3137 121),Z4055⟩,⟨(R u57 Z1239 57),(R (R Z2217 u111 111) u123 123),Z3521,Z4138⟩⟩,⟨⟨Z343,Z1580,Z2617,Z3814⟩,⟨Z818,Z1785,(R u127 Z2849 127),Z3976⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),(R (R Z3210 u110 110) u128 128),Z4073⟩,⟨(R u11 Z1358 11),(R Z2272 u76 76),Z3572,(R u11 Z1358 11)⟩⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z1600,Z2657,Z3861⟩,⟨Z924,Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4013⟩,⟨(R u21 Z1131 21),(R u120 Z2043 120),Z3324,Z4092⟩,⟨(R u92 (R Z1444 u76 76) 92),Z2335,Z3620,(R u92 (R Z1444 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1511,(R (R Z2457 u16 16) u44 44),Z3713⟩,⟨(R Z665 u69 69),Z1724,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨Z982,(R u37 Z1882 37),(R u121 Z2981 121),Z4040⟩,⟨(R u120 Z1215 120),Z2117,Z3458,Z4122⟩⟩,⟨⟨Z286,Z1540,(R Z2565 u58 58),Z3776⟩,⟨(R (R Z772 u75 75) u111 111),Z1756,Z2796,Z3963⟩,⟨(R u21 Z1048 21),(R u37 Z1913 37),(R u121 Z3150 121),Z4059⟩,⟨(R u121 Z1265 121),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3546,Z4145⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z1585,Z2639,Z3821⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,(R u120 Z2892 120),Z3983⟩,⟨(R u21 Z1083 21),(R u37 Z1973 37),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z4079⟩,⟨(R u92 Z1421 92),Z2276,Z3593,(R u92 Z1421 92)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),(R u92 Z1633 92),Z2667,Z3866⟩,⟨Z928,(R (R Z1843 u4 4) u44 44),(R u121 Z2934 121),Z4020⟩,⟨(R u85 Z1156 85),Z2050,Z3331,Z4100⟩,⟨(R u21 Z1452 21),Z2344,Z3652,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1481 85),Z2354,Z3660⟩,⟨(R u12 (R u11 Z521 11) 12),(R Z1656 u128 128),(R u120 Z2680 120),Z3897⟩,⟨(R Z934 u81 81),Z1858,(R u121 Z2943 121),Z4025⟩,⟨(R u85 Z1168 85),Z2064,Z3384,Z4107⟩⟩,⟨⟨(R u65 Z118 65),Z1525,(R (R Z2486 u111 111) u128 128),Z3742⟩,⟨(R u10 Z688 10),Z1732,(R u101 (R u85 Z2745 85) 101),Z3947⟩,⟨Z990,(R u101 Z1892 101),(R u92 Z3098 92),Z4047⟩,⟨Z1222,(R (R Z2166 u74 74) u110 110),Z3503,Z4128⟩⟩,⟨⟨Z293,Z1545,Z2590,Z3786⟩,⟨Z805,Z1762,(R (R Z2830 u56 56) u63 63),Z3968⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R u64 Z3174 64),Z4066⟩,⟨Z1288,Z2255,Z3559,Z4156⟩⟩,⟨⟨(R u65 Z449 65),Z1591,(R Z2646 u123 123),Z3833⟩,⟨Z898,Z1809,(R u120 Z2908 120),Z3995⟩,⟨(R u85 Z1108 85),(R Z2009 u111 111),(R u64 Z3283 64),Z4084⟩,⟨(R u92 Z1429 92),(R u37 Z2291 37),Z3608,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1490 85),Z2389,Z3668⟩,⟨(R (R Z640 u5 5) u9 9),(R u37 (R u1 Z1677 1) 37),Z2687,Z3904⟩,⟨Z944,Z1870,(R u121 Z2974 121),Z4032⟩,⟨Z1182,(R u121 Z2093 121),Z3397,Z4114⟩⟩,⟨⟨Z177,Z1530,(R u121 Z2516 121),Z3753⟩,⟨(R Z718 u74 74),Z1749,(R Z2777 u56 56),Z3951⟩,⟨(R (R Z1015 u4 4) u28 28),Z1905,(R u57 Z3112 57),Z4052⟩,⟨(R u120 Z1227 120),Z2170,Z3512,Z4134⟩⟩,⟨⟨Z331,Z1554,Z2594,Z3810⟩,⟨Z812,Z1773,(R u127 (R u120 Z2840 120) 127),Z3972⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1959 37),(R (R Z3207 u110 110) u128 128),Z4070⟩,⟨(R Z1339 u74 74),Z2263,Z3568,Z4165⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),(R u127 Z1597 127),Z2651,Z3858⟩,⟨Z908,Z1814,(R u57 Z2925 57),Z4003⟩,⟨Z1128,Z2024,Z3321,Z4088⟩,⟨(R u92 Z1438 92),(R (R Z2325 u110 110) u111 111),Z3616,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1501,(R Z2408 u63 63),Z3707⟩,⟨Z648,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),Z3915⟩,⟨Z969,(R u37 Z1878 37),(R u121 Z2978 121),Z4037⟩,⟨Z1194,(R u121 Z2106 121),Z3425,Z4118⟩⟩,⟨⟨Z262,Z1537,Z2560,Z3762⟩,⟨Z724,Z1753,(R u120 Z2793 120),Z3958⟩,⟨Z1038,(R u37 Z1910 37),(R u121 Z3138 121),Z4056⟩,⟨(R u57 Z1242 57),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3524,Z4139⟩⟩,⟨⟨Z346,Z1582,(R Z2618 u59 59),Z3817⟩,⟨Z819,Z1788,(R u127 Z2850 127),Z3978⟩,⟨(R u21 Z1079 21),(R u37 Z1970 37),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z4074⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2273 u76 76),Z3574,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z1606,Z2661,Z3862⟩,⟨Z925,(R Z1839 u44 44),(R u121 Z2931 121),Z4017⟩,⟨(R u21 Z1133 21),(R u120 Z2045 120),Z3325,Z4097⟩,⟨(R u92 (R Z1445 u76 76) 92),Z2340,Z3632,(R u92 (R Z1445 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1512,Z2479,Z3715⟩,⟨(R Z668 u69 69),Z1726,(R u37 (R u21 Z2719 21) 37),Z3943⟩,⟨(R Z983 u81 81),(R u37 Z1885 37),(R u121 Z2982 121),Z4041⟩,⟨Z1216,(R u10 Z2135 10),Z3489,Z4124⟩⟩,⟨⟨Z287,Z1541,(R Z2567 u58 58),Z3780⟩,⟨(R (R Z773 u75 75) u111 111),Z1757,Z2797,Z3964⟩,⟨(R u21 Z1050 21),(R u37 Z1915 37),Z3158,Z4060⟩,⟨(R u121 Z1268 121),Z2250,Z3547,Z4146⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R u127 Z1586 127),(R Z2641 u123 123),Z3822⟩,⟨(R u21 (R u1 Z847 1) 21),Z1798,(R u120 Z2895 120),Z3985⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4080⟩,⟨(R u92 Z1422 92),(R u37 Z2278 37),Z3596,(R u92 Z1422 92)⟩⟩,⟨⟨(R u12 (R u11 Z517 11) 12),(R u92 Z1637 92),(R u120 Z2674 120),Z3868⟩,⟨Z929,(R (R Z1844 u4 4) u44 44),(R u121 Z2939 121),Z4021⟩,⟨(R u85 Z1157 85),(R u120 Z2051 120),Z3339,Z4103⟩,⟨(R u21 Z1458 21),Z2345,Z3653,(R u21 Z1458 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
