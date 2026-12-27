import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 116559507521576) (lf 286727) (lf 286727)) (lf 4094009381) (lf 745539) (lf 8255135803)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125476) (lf 14430134419) (lf 3211559)) (node (lf 153933775552520) (lf 106115557138605) (lf 1695903) (lf 3490133)) (node (lf 55528894341157) (lf 55531042021381) (lf 13429720636300764741676) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 1712333) (lf 16779165886)) (node (node (lf 7674566190327676371080) (lf 136353669906516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953510069) (lf 188022327492630) (lf 3309873)) (node (lf 1286173) (lf 34638307647519) (lf 1053968771944571074) (lf 3391845)) (node (lf 30239321546759) (lf 47834058006599) (lf 1958095) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 15772074038) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 16040714439) (lf 3416479)) (node (node (lf 117110136283283) (lf 15301697636) (lf 117110136283283) (lf 117110136283283)) (lf 4094124083) (lf 136904298930389) (lf 3162431)) (node (lf 4362346527) (lf 12819292319) (lf 57731273252903) (lf 3482023)) (node (lf 1384489) (lf 127008023109831) (lf 1007667) (lf 105563719991326))) (node (node (node (lf 4899086345) (lf 13423370312) (lf 4899086345) (lf 4899086345)) (lf 7084346957107568115856) (lf 114912724066449) (lf 3473689)) (node (lf 5838659591) (lf 33539064504349) (lf 16980287645) (lf 3408201)) (node (lf 123708011454623) (lf 1597507) (lf 57731273269289) (lf 3416479)) (node (lf 11879653513) (lf 12101532530700077006856) (lf 16712114405) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 1925325) (lf 2056379)) (node (node (lf 87420906365063) (lf 125357748158536) (lf 87420906365063) (lf 87420906365063)) (lf 12685058213) (lf 186922681647172) (lf 3424553)) (node (lf 18790744072) (lf 139101174472877) (lf 193520556703776) (lf 3473751)) (node (lf 125905692598437) (lf 117111747322053) (lf 15906676909) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 1941709) (lf 8120967233)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688375) (lf 119311441748167) (lf 3424565)) (node (lf 6936696433977169445004) (lf 12953575611) (lf 13134568226422340206628) (lf 3539301)) (node (lf 56628540137479) (lf 47833655336967) (lf 16040911023) (lf 116558702215196))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 16040714383) (lf 3547567)) (node (node (lf 117110136283269) (lf 15435915366) (lf 117110136283269) (lf 117110136283269)) (lf 8254873627) (lf 1117015867454570708) (lf 3375425)) (node (lf 2214830097) (lf 35738356260897) (lf 127008828350631) (lf 3539315)) (node (lf 57727112224777) (lf 8486466157489704943750) (lf 1666398938913718322) (lf 116558836432926))) (node (node (node (lf 92918464454791) (lf 14362894422) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 123709085524113) (lf 3277083)) (node (lf 47832446984199) (lf 68723839311925) (lf 138553499222172) (lf 3195211)) (node (lf 1008911880453079196) (lf 811075) (lf 66527500509225) (lf 3178881)) (node (lf 483375) (lf 119311039013063) (lf 16980549845) (lf 15033172003)))) (node (node (node (node (lf 106662426886276) (lf 100067638165556) (lf 106662426886276) (lf 106662426886276)) (lf 12684992653) (lf 1679437) (lf 1711436586065690684)) (node (node (lf 96217938911367) (lf 136352864600136) (lf 96217938911367) (lf 96217938911367)) (lf 11437260579116744491030) (lf 22817710148) (lf 3162411)) (node (lf 50031738740763) (lf 139100905971869) (lf 15101272273) (lf 3318163)) (node (lf 125906229502117) (lf 117111478853765) (lf 139104127590605) (lf 15771762704))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 5436465223) (lf 3187075)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 16711590057) (lf 972895731106496662) (lf 3359031)) (node (lf 10671579287) (lf 106115691307167) (lf 130307497435301) (lf 3506535)) (node (lf 127005875314855) (lf 56630687883271) (lf 15973843152) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 53331750395977) (lf 3178765)) (node (node (lf 1237015) (lf 16643981419) (lf 1237015) (lf 1237015)) (lf 12819325107) (lf 15101239501) (lf 3547567)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 127008761233574) (lf 3449251)) (node (lf 10920940892388331929608) (lf 44535120453641) (lf 2007219) (lf 126454441230366))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 5839167571) (lf 3522845)) (node (lf 118209782145171) (lf 68723570745373) (lf 1843415) (lf 3178833)) (node (lf 417827) (lf 1859779) (lf 1007723) (lf 3342721)) (node (lf 1925293) (lf 119311039013001) (lf 16443416757) (lf 16643981347)))) (node (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 7315497029) (lf 16980549821)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 14295802005) (lf 3309867)) (node (lf 86871888846994) (lf 35738356244535) (lf 123709622460577) (lf 3490145)) (node (lf 1026919682362613892) (lf 125908377182341) (lf 1648378493627121710) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 1712335) (lf 3260675)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 136352328237224) (lf 123709622509769) (lf 3522871)) (node (lf 2214846493) (lf 12819325111) (lf 1099004218327990436) (lf 3342701)) (node (lf 819750800968704134) (lf 113812943986823) (lf 15973613744) (lf 10603487262))) (node (node (node (lf 4899020807) (lf 15772155968) (lf 4899020807) (lf 4899020807)) (lf 106114751733905) (lf 14027448521) (lf 3277079)) (node (node (lf 2080563207) (lf 138555109113976) (lf 2080563207) (lf 2080563207)) (lf 16845856923) (lf 15101173917) (lf 3342661)) (node (lf 88521357631633) (lf 12953559217) (lf 57731273498697) (lf 3162491)) (node (lf 11342766217) (lf 12101532530700077023300) (lf 1859795) (lf 11274616867))) (node (node (node (lf 9887797121270329483268) (lf 1597547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 5839151123) (lf 3522847)) (node (lf 819742003734659206) (lf 139101174472891) (lf 1843359) (lf 3375445)) (node (lf 55528357437477) (lf 55531042054213) (lf 2056427) (lf 92368640737296)) (node (lf 128655344124076) (lf 972891882211819656) (lf 16712106200) (lf 105564391079976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 12175328519692063703106) (lf 13946297033705294348346)) (node (node (lf 918828892453707908) (lf 116561655005256) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328817643570) (lf 963886882651390098) (lf 3309863)) (node (lf 18790744086) (lf 106115557138589) (lf 123159665295518) (lf 3539285)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 13429788191944845393964) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 15906513101) (lf 8389599329)) (node (node (lf 7674638247921714299016) (lf 138552693194836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405033) (lf 1540278906820018198) (lf 3326257)) (node (lf 1279055281669775386) (lf 11732417495893935505438) (lf 1876069) (lf 3424613)) (node (lf 56628540153895) (lf 56630151028807) (lf 1958063) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 11215908654132681342992) (lf 13893165199) (lf 3482023)) (node (node (lf 99516339626117) (lf 15772450916) (lf 99516339626117) (lf 99516339626117)) (lf 8254890043) (lf 136903762026697) (lf 3211583)) (node (lf 6509830175) (lf 12819226783) (lf 13208364209916567371846) (lf 3359091)) (node (lf 22542605918217) (lf 127008023044231) (lf 811091) (lf 10603749406))) (node (node (node (lf 40134926016521) (lf 14227767363) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 15101206733) (lf 3490073)) (node (lf 5838921751) (lf 68723570860085) (lf 16980222109) (lf 3457353)) (node (lf 106113677893777) (lf 565315) (lf 66527500738633) (lf 3441021)) (node (lf 792726454291169416) (lf 114912455614661) (lf 16712114389) (lf 13422362659)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1695939) (lf 2072701)) (node (node (lf 96217938927759) (lf 126457259802696) (lf 96217938927759) (lf 96217938927759)) (lf 12148056213) (lf 22817710162) (lf 3457321)) (node (lf 1269787) (lf 139101174472861) (lf 1843417) (lf 3490135)) (node (lf 125906229469349) (lf 125907840344261) (lf 16980484301) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 1679501) (lf 211114555015232)) (node (node (lf 1812127763) (lf 14362173526) (lf 1812127763) (lf 1812127763)) (lf 16711606441) (lf 14564384967) (lf 3473717)) (node (lf 1302559) (lf 106115691372719) (lf 13134550210374361710628) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 56629748359175) (lf 16040960209) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 109964048269376) (lf 11208351879) (lf 11208351879)) (lf 12953460911) (lf 1712209) (lf 3383707)) (node (node (lf 810733704834072708) (lf 15772467302) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819341499) (lf 1117015867454554312) (lf 3408193)) (node (lf 4362346525) (lf 4362592305) (lf 131407143297191) (lf 3252619)) (node (lf 10920688686960707141640) (lf 1646665) (lf 2056437) (lf 117658348077086))) (node (node (node (lf 110510650499207) (lf 15033172035) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 14027399313) (lf 3391773)) (node (lf 84023517546408279781031942) (lf 33538661785629) (lf 138553499156636) (lf 3244363)) (node (lf 1008911880453062800) (lf 1614019) (lf 893035) (lf 3211649)) (node (lf 10994736881380318609442) (lf 114912455614601) (lf 16980549813) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 5436448837) (lf 16980599021)) (node (node (lf 113811198828687) (lf 138551887888456) (lf 113811198828687) (lf 113811198828687)) (lf 1396149973036711974) (lf 14564368595) (lf 3195179)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 15101272225) (lf 3375457)) (node (lf 125906229436549) (lf 125907571875973) (lf 139104127590573) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 109963377180726) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 7449747535) (lf 3195139)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 16711688361) (lf 123709622509781) (lf 3408183)) (node (lf 10671579279) (lf 12953575599) (lf 1099008066820260036) (lf 3539303)) (node (lf 127004935774343) (lf 98530627489893313900199942) (lf 15973843120) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 53331750363153) (lf 3195149)) (node (node (lf 2080563219) (lf 16644923512) (lf 2080563219) (lf 2080563219)) (lf 12819325083) (lf 16980386005) (lf 3178821)) (node (lf 4362346513) (lf 12953575613) (lf 130857387475110) (lf 3473785)) (node (lf 10920940892388331913224) (lf 57729259986953) (lf 2056419) (lf 10604077086))) (node (node (node (lf 756683911430455428) (lf 15435874371) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550840499) (lf 6107603027) (lf 3359007)) (node (lf 100615985488007) (lf 95509714830349899919622172) (lf 15101255839) (lf 3211601)) (node (lf 811043) (lf 1613893) (lf 1941739) (lf 85771570872336)) (node (lf 1532079) (lf 972891882211819716) (lf 2039929) (lf 16912449571)))) (node (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 5167947789) (lf 16980484285)) (node (node (lf 26939175837705) (lf 126458065109076) (lf 26939175837705) (lf 26939175837705)) (lf 12819292327) (lf 9002984002601856041108) (lf 3326251)) (node (lf 102265185861787) (lf 35738356211759) (lf 1859683) (lf 3514795)) (node (lf 1368103) (lf 7822338331541218279556) (lf 1958119) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 16040730831) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136352328220840) (lf 136904298930391) (lf 3178813)) (node (lf 35736342749213) (lf 12819325087) (lf 9003074083391570215076) (lf 3211631)) (node (lf 1035923583082487942) (lf 127008023060679) (lf 15839396016) (lf 92369580261406))) (node (node (node (lf 2751537157) (lf 136352327729216) (lf 2751537157) (lf 2751537157)) (lf 12953460905) (lf 15101206735) (lf 3375385)) (node (lf 3691241495) (lf 9224227824150620029082) (lf 16980385949) (lf 3211591)) (node (lf 106113677910173) (lf 12953559201) (lf 57731273498665) (lf 3187075)) (node (lf 11879653541) (lf 12101424440460528091144) (lf 1859763) (lf 12080021539))) (node (node (node (lf 9887797121271134814221) (lf 16643981379) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 837769598330101906) (lf 6107586579) (lf 3178789)) (node (lf 963857191810515078) (lf 103916399665309) (lf 1761487) (lf 3391829)) (node (lf 29139809902597) (lf 46734143692805) (lf 1941613) (lf 98965710602256)) (node (lf 3288703013) (lf 972891882211803272) (lf 2056315) (lf 11274838056))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 1695949) (lf 2072827)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (lf 169328347856932) (lf 1744981) (lf 3375401)) (node (lf 18790662152) (lf 139101174472885) (lf 1843297) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 16980484325) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1679557) (lf 8389599297)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711606453) (lf 188022327394326) (lf 3375413)) (node (lf 1279055281468424204) (lf 106115691405495) (lf 57731139018789) (lf 3457381)) (node (lf 56627600613383) (lf 43435608825863) (lf 16040714415) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 1958095) (lf 3514795)) (node (node (lf 117108525670533) (lf 136354743648356) (lf 117108525670533) (lf 117108525670533)) (lf 4228341787) (lf 136904298930377) (lf 3277119)) (node (lf 53328528793617) (lf 7084410014100092207262) (lf 13208364209916567371814) (lf 3391859)) (node (lf 57727112241189) (lf 7896134315035445444742) (lf 811059) (lf 13087522846))) (node (node (node (lf 4899282953) (lf 14228676692) (lf 4899282953) (lf 4899282953)) (lf 3691421747) (lf 14027432081) (lf 3522841)) (node (lf 47832446984211) (lf 35738221977645) (lf 138553499222220) (lf 3490121)) (node (lf 123708011454621) (lf 581699) (lf 66527500738601) (lf 3539325)) (node (lf 368675) (lf 119310502125765) (lf 16712114357) (lf 14227767331)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 1925327) (lf 8389615725)) (node (node (lf 113810124972175) (lf 13422649416) (lf 113810124972175) (lf 113810124972175)) (lf 9002857884217955877012) (lf 186922681647172) (lf 3506473)) (node (lf 50029859676187) (lf 103915996946589) (lf 1843409) (lf 3539287)) (node (lf 125905424130181) (lf 112713432342661) (lf 16980484269) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 15906480269) (lf 211114554818624)) (node (node (lf 3422740499) (lf 15772336214) (lf 3422740499) (lf 3422740499)) (lf 12953493673) (lf 14564384919) (lf 3506485)) (node (lf 10551816850933027127318) (lf 106115691372703) (lf 13134568224772871192612) (lf 3408231)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 16040960177) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (lf 11879702673) (lf 53331750412361) (lf 3490055)) (node (node (lf 954862087519248530) (lf 136354877866086) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685107355) (lf 8255135771) (lf 3440961)) (node (lf 6509830173) (lf 4362575921) (lf 130857387704518) (lf 3375481)) (node (lf 10920940892388331929636) (lf 44535120453701) (lf 2007267) (lf 123155906297886))) (node (node (node (lf 110512261111943) (lf 15033983072) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 15101206673) (lf 3440925)) (node (lf 100615985488019) (lf 68723570810925) (lf 138552693850268) (lf 3293515)) (node (lf 303139) (lf 1630403) (lf 909419) (lf 3244417)) (node (lf 1433773) (lf 119311039013061) (lf 16443547861) (lf 15435874339)))) (node (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 15906218125) (lf 7315529805) (lf 16980598973)) (node (node (lf 927837190414786694) (lf 117661971955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036711958) (lf 14564368581) (lf 3244331)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 15101272273) (lf 3408225)) (node (lf 810742502202318980) (lf 125908377247941) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 116560447045686) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 7449731143) (lf 3227907)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 105565331554472) (lf 119311441764553) (lf 3473719)) (node (lf 7010483411371519295630) (lf 12953575583) (lf 1099008066820260004) (lf 3178861)) (node (lf 127005875364007) (lf 118211393167559) (lf 130857723101360) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 12953460909) (lf 12396576851988690042896) (lf 3244301)) (node (node (lf 3691175955) (lf 16912449643) (lf 3691175955) (lf 3691175955)) (lf 16845889723) (lf 15101239453) (lf 3227973)) (node (lf 6509830161) (lf 12953575601) (lf 1071983720075411622) (lf 3506553)) (node (lf 97318121824421) (lf 44535120437257) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 900812293645844612) (lf 15436636262) (lf 900812293645844612) (lf 900812293645844612)) (lf 12148170899) (lf 5704933395) (lf 3408159)) (node (lf 118209782210711) (lf 106115557187765) (lf 1843407) (lf 3293521)) (node (lf 1351717) (lf 46734412161093) (lf 1958123) (lf 86871082516496)) (node (lf 1925295) (lf 936859236700815496) (lf 25233924200) (lf 98967321215016)))) (node (node (node (node (lf 9592613182895642705925) (lf 117659824472116) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 4228259887) (lf 7315496973) (lf 1139548161054703804)) (node (node (lf 44531361882121) (lf 14227955796) (lf 44531361882121) (lf 44531361882121)) (lf 12282290327) (lf 1761367) (lf 3178801)) (node (lf 102265051635858) (lf 35738356211743) (lf 6913040483) (lf 3539297)) (node (lf 30239724216359) (lf 8412670172895966150788) (lf 16040911055) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 14027448463) (lf 3326211)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 1531963) (lf 136903762043081) (lf 3277117)) (node (lf 53328528793629) (lf 105015642808479) (lf 1099008066820014244) (lf 3285391)) (node (lf 1035927981128999046) (lf 118210990497927) (lf 1007715) (lf 98966650126366))) (node (node (node (lf 4899020805) (lf 138551351017536) (lf 4899020805) (lf 4899020805)) (lf 11879653521) (lf 14027448465) (lf 3408153)) (node (lf 5838725143) (lf 1548349) (lf 16980287693) (lf 3342663)) (node (lf 106113677910161) (lf 12953460897) (lf 66527500755017) (lf 3219847)) (node (lf 97318121808009) (lf 12101532526851584983048) (lf 1126034062429536434) (lf 12214255651))) (node (node (node (lf 86321394720901) (lf 16644595832) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 14430150867) (lf 3227941)) (node (lf 2214780937) (lf 139100906021045) (lf 14430101663) (lf 3424597)) (node (lf 55528894308389) (lf 55530236715013) (lf 68726792429645) (lf 100065222246416)) (node (lf 4094042157) (lf 745549) (lf 8389615707) (lf 13087604776))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 1679555) (lf 16980598971)) (node (node (lf 43432789794823) (lf 123158724870216) (lf 43432789794823) (lf 43432789794823)) (lf 169328817643556) (lf 186922681647172) (lf 3408169)) (node (lf 153933775552520) (lf 106115557073053) (lf 6510223393) (lf 3408215)) (node (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 15906676941) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 15906480325) (lf 8389402689)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953510057) (lf 1540278906820018198) (lf 3391797)) (node (lf 1279055281669775372) (lf 106115691405471) (lf 13134568226422340206660) (lf 3506533)) (node (lf 56628540203047) (lf 56630687899719) (lf 16040911055) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 11879702697) (lf 1695887) (lf 3522821)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 8254906427) (lf 1008925627905638600) (lf 3350935)) (node (lf 53330676293663) (lf 1581121) (lf 13208337187768711561254) (lf 3506547)) (node (lf 57727112241161) (lf 8486430125394151096454) (lf 679987) (lf 109961766567966))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 15101206729) (lf 3244315)) (node (lf 47832447049751) (lf 35738221977629) (lf 123159531061404) (lf 3162443)) (node (lf 123708011454609) (lf 680003) (lf 57731139051561) (lf 3383707)) (node (lf 385059) (lf 110514274869385) (lf 16980549861) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 128656686547138) (lf 8389615677)) (node (node (lf 113811198713999) (lf 15772221512) (lf 113811198713999) (lf 113811198713999)) (lf 1499191) (lf 186922681647172) (lf 3522857)) (node (lf 50029859659795) (lf 139100905971885) (lf 1843361) (lf 3490139)) (node (lf 99517413499013) (lf 125908377215173) (lf 15906480301) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 1695823) (lf 3162371)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 16711688373) (lf 14430036119) (lf 3522869)) (node (lf 10551816850933027094542) (lf 12953575607) (lf 130307497681061) (lf 3457383)) (node (lf 127005338443943) (lf 56630151012359) (lf 16040730801) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 106114751766697) (lf 53331750412305) (lf 3178761)) (node (node (lf 954862087519248516) (lf 138553901154406) (lf 954862087519248516) (lf 954862087519248516)) (lf 16845873339) (lf 1558312547387064346) (lf 3506497)) (node (lf 53328528777233) (lf 4362575905) (lf 130857387704486) (lf 3408249)) (node (lf 10920940888539839889416) (lf 40136939708425) (lf 2007251) (lf 125354929586206))) (node (node (node (lf 110510650499205) (lf 15301640259) (lf 110510650499205) (lf 110510650499205)) (lf 3959840787) (lf 8265082710607389065360) (lf 3490077)) (node (lf 118208171532435) (lf 68723570810909) (lf 15101255887) (lf 3342667)) (node (lf 319523) (lf 1728707) (lf 876643) (lf 3309953)) (node (lf 1532077) (lf 114912455598217) (lf 16443547829) (lf 1925155)))) (node (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 5436448781) (lf 16980549869)) (node (node (lf 927837191354310790) (lf 123159530176596) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396146124410372118) (lf 14564368533) (lf 3260715)) (node (lf 102815008792731) (lf 1564735) (lf 15101272225) (lf 3440993)) (node (lf 1026915284316102788) (lf 125907840311429) (lf 1957999) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 14027448519) (lf 3252619)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 136351657132200) (lf 136903762043093) (lf 3506487)) (node (lf 1318945) (lf 105015911309471) (lf 1062975421309026468) (lf 3309933)) (node (lf 127005875298439) (lf 127007486189767) (lf 130857723101360) (lf 138548935098396))) (node (node (node (lf 2751537159) (lf 12885778496) (lf 2751537159) (lf 2751537159)) (lf 11879686289) (lf 12396644407632502292496) (lf 3326221)) (node (node (lf 5838659603) (lf 16913358972) (lf 5838659603) (lf 5838659603)) (lf 12550824091) (lf 16980385997) (lf 3293509)) (node (lf 6510092321) (lf 12953575585) (lf 66527500755045) (lf 3539321)) (node (lf 11879653543) (lf 57729259970569) (lf 2056371) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 1925187) (lf 24740957921293) (lf 24740957921293)) (lf 12550856883) (lf 6107619411) (lf 3490079)) (node (lf 118209782145159) (lf 106115557187741) (lf 15101190303) (lf 3342673)) (node (lf 29140078370853) (lf 55530505183301) (lf 1925347) (lf 9663963152)) (node (lf 1925307) (lf 972888033719779464) (lf 16712114393) (lf 100066832859176)))) (node (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 14027432133) (lf 1958079)) (node (node (lf 6493974569610265067656) (lf 15772319828) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 855784546461073558) (lf 188022327492678) (lf 3211569)) (node (lf 102265185853586) (lf 34638576148511) (lf 15504023779) (lf 3375461)) (node (lf 56628003282983) (lf 1630279) (lf 16040911023) (lf 100066027552796))) (node (node (node (lf 79187223900077411688054791) (lf 12214689846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941055115281) (lf 1695943) (lf 3350935)) (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 4228358203) (lf 123709622493385) (lf 3326269)) (node (lf 2214846481) (lf 12819292335) (lf 1892455) (lf 3342703)) (node (lf 1035927981531652230) (lf 127007083520135) (lf 1007699) (lf 100066161770526))) (node (node (node (lf 2751602697) (lf 13422362691) (lf 2751602697) (lf 2751602697)) (lf 12953460881) (lf 14027432137) (lf 3424537)) (node (lf 3691175943) (lf 35738222026805) (lf 14295867549) (lf 3375433)) (node (lf 123705863954577) (lf 869299194305052832) (lf 66527500754985) (lf 3391869)) (node (lf 11342749833) (lf 12101532530700077023240) (lf 16980582645) (lf 12885426211))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 14295916691) (lf 3309861)) (node (lf 153933775552520) (lf 139100906021021) (lf 1761439) (lf 3473749)) (node (lf 55528088969221) (lf 55531042086981) (lf 68726792429613) (lf 105562780467216)) (node (lf 7315267629) (lf 745551) (lf 8389615675) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a301c5710c05 0xeb424f48db874e 0x237e27087b491bb 0x7e2470c4710941) (w 0x1c82471c3290666 0x1c1425248e58ec2 0x23a632d88e78c96 0x99414148eb820e)) (q (w 0x23be3b3870491db 0x1adc2a385c5052d 0x1c2c32186450e5e 0x68c321c4a50e12) (w 0x1ac2478c3a70ac2 0x23d632d88f38ece 0x23de1328103052a 0x14f23afc7610ebd))) (q (q (w 0x40a29bc5370b9a 0x23bc32d453d81c6 0x128247dc4a111f3 0x99414a48fd8b8e) (w 0x122a480c0e711ff 0x2f4094490388e2 0x39c2514905822a 0x3241c8849a920f)) (q (w 0x242e17382829213 0x374252490d8b8e 0x8bc14d81be921f 0x20ac2c288209223) (w 0x228c2c288989227 0x17942f588d8922b 0xc9c19881f8922f 0xcc628e8542864f)))) (q (q (q (w 0x20a440c84c31035 0x212c261884c9233 0x1d84335491b90b6 0x1c143b386f88cd7) (w 0x127c244c489123b 0x1f540b0885a923f 0x11c448f49219176 0x1aa43a8866c923f)) (q (w 0x8e213fc27f024e 0x1d0c2e449238b46 0x177c2fc47438c96 0x249e2f185f8924b) (w 0x1aa2494c5f91175 0x1d0438446a98ea2 0x23cc352492b8e5e 0x1882497c293125b))) (q (q (w 0x181419789318b36 0x24d62e1852a9267 0x14ca49bc7610df5 0x1c6c38c49398b0a) (w 0x44a367c6cf0e33 0xa12164c4cd0592 0x12c2266c6410d4e 0x1d4437e493b8776)) (q (w 0x123c336c66d0dfb 0x181430e493d824e 0x25062ab88b2927f 0x1b224a1c46707f1) (w 0x93c0fc494591e6 0x251e44f88e2849f 0xa124a4c6b10525 0x177c415494b84ca))))) (q (q (q (q (w 0x175c30e494d8bca 0x1914337494f8ba2 0x177c2f488a08cdf 0x17ac2f4881a92a3) (w 0x1a6438886ec92a7 0x7e24aac1eb0806 0xbe418485750b46 0x16ca4abc61d0b66)) (q (w 0x256e2c289598b46 0x1a6e0f5863f0d35 0x1d3a497c92f1295 0x24ba4aec6a70ec2) (w 0x16340fc492f84ca 0xfdc20f83f892bf 0x258e3b086a692c3 0x1ab243ec87d0021))) (q (q (w 0x259e38089658e36 0x25ae2468969850a 0x123439287410dfd 0xce40fc496d8a56) (w 0x25be2e3848e8673 0x1d3a4b8c71b0e01 0x1d9c3954973926e 0x7aa4bbc71f12eb)) (q (w 0x109420746998d32 0x9442dd4979887e 0x1f14008497b8b1a 0x1aa635487628f8b) (w 0xfea4bec7510ec5 0x1b324bfc44b00aa 0x14e2344c6890ea2 0x117c1fd46cd871e)))) (q (q (q (w 0x260e2e382829303 0x16e24c2c4c30bf1 0x8a42dc498783ae 0x18d24c5c1b91313) (w 0xc34a898d8e96 0xbf418781f8931f 0xc4c686ea9323 0x1d84370498d8806)) (q (w 0x164429a49938df6 0x265e1328292932b 0x266617f831303f1 0x18f24cdc17d0a55) (w 0x9d405d463d8c7e 0x19443ad86e68c7f 0x170c293499d8806 0x190437d8721090e))) (q (q (w 0x267e13b85dc8e43 0x1adc385c71b0e15 0x7324d1c49f1343 0x112c2dc49a582fa) (w 0x26a61f485b8934f 0x189c40949ab878a 0x6e44d6c2b10566 0x212a4d7c053045e)) (q (w 0xba44d8c85306f2 0x1a9437c88ed0922 0x171c14986b10c96 0x26d6313882c9367) (w 0x23b406d82e90f81 0x191435886ad0522 0x122c37c87010c96 0xacc4da82651366)))))) (q (q (q (q (q (w 0xc5c0cd83bb09fe 0x26bc029822f0372 0x1ac418b89968523 0x26d24d9c6f90c96) (w 0x20dc48787bf066a 0x1be432587051366 0xba4159884e9367 0x1ac432586a511da)) (q (w 0x171c23888370526 0xc5c1cf89b30916 0x26de2f085f89367 0x26bc4d984ab0522) (w 0x14c0cd822f0372 0x26be2c385328523 0x26ce132849f106d 0x5f44dcc2b30fed))) (q (q (w 0x1eaa4ddc83b105a 0xd7c09b815b0a7a 0x9f40dc82b50452 0xacc24f884e937b) (w 0xba417789bb137a 0x26cc142828305ba 0x1914382865d0d5a 0x1bec380864b0c82)) (q (w 0x262a322c48b0df2 0x11c4313884f0566 0xd7a322c9af0c8a 0x26ce09b870185ba) (w 0x262a4ddc471093d 0xfa42818645135a 0x17e425584c707ca 0x18842bc85cb081e)))) (q (q (q (w 0xe7c1b6843f0522 0x15242a580530a0a 0x163c2074291890a 0xdb42dc85b3086e) (w 0x262e2c785b08c8b 0x7e425584c707d2 0x172c304840f0bf2 0xa6c310843f0af2)) (q (w 0x26b6242850506da 0x26f62dc820b0b61 0x152c14881b51359 0x12ac2e585f88523) (w 0x12dc2fc49ad8c42 0x140a4e0c5e3137f 0x26f42ca49c3887e 0x19140fc49c58b62))) (q (q (w 0x26a42fc85e3113e 0x10fc1e281d7138f 0x8bc0dc89c30676 0x1274029850506da) (w 0x8a40eb81b89393 0xf142fc89a91397 0x2724310843f0b96 0x272624e805306da)) (q (w 0x271c10583e90b61 0x18241e281f90bf2 0x188421f85790b96 0xfa44de420b86da) (w 0x6d414d820a938f 0x152c029849d1392 0x189c426420b8522 0xa6c0dc82b31393))))) (q (q (q (q (w 0x172c2f18621045e 0x18240fc49cd80a6 0x130c21f83c4939f 0x27342fc84ab112a) (w 0x14c1b682910416 0x268414b420b8a96 0x38c13284a50523 0x273621b85b89343)) (q (w 0x27461b689a9078a 0x16e24e9c0dd11d5 0x1c6c37249d58476 0x199632486648dcb) (w 0xde424349d78212 0x1bf637e876293b3 0x18d631b86350005 0x14ca31bc64b1291))) (q (q (w 0x197408447638bc2 0x276e2e3848a9293 0x1a9c37d89dd850a 0x8bc114835e93bf) (w 0x16e4211859493c3 0x159c1ee49e38b66 0x279e02f810693cb 0x20824f2c06513c9)) (q (w 0x1cfa4f4c81906f2 0xde441949eb8d36 0x192434749ed9076 0x1ae632486b88d1f) (w 0x252c324c6490d5d 0x22224f7c7030d5f 0x7aa4f8c38106f6 0x1a540f5498f931e)))) (q (q (q (w 0x27ce2e282928d2b 0x100a4fac06507b9 0xbd40fc46eb8dd6 0xc3417d81f885eb) (w 0xc3625585f885f7 0x181c4cf49f78bbe 0x75c0fc81b913f3 0x27ee2dc89bd0452)) (q (w 0x278a4fec0550211 0xa6c0dc81d70c8a 0x27dc46b89ad045e 0xc324fbc54b00a6) (w 0x161429a49ff8bc2 0x1a9c3b0865c9403 0x27de4ff89f68d4f 0x16c24ffc20d0329))) (q (q (w 0x1a1a501c58b0842 0x1d043714a0591ca 0x1242503c6610dc7 0x1de2504c6410df6) (w 0x14d2505c06500c2 0x36c14c4a0d8b26 0x14c21089fa941f 0x5343d04a11881e)) (q (w 0x82c4fb4a1382ae 0x285647a810693ef 0xa50bc9370cb9 0x2172317c6310c5e) (w 0xacc40746318552 0x25340be88c69433 0x1bec2454a1b8bc2 0xabc42e46fb8c82))))))) (q (q (q (q (q (q (w 0x287e0ab8102943b 0x192c32d82af10ba 0x211407184a30e0a 0x2872382c471073e) (w 0x1c1250ec10702ae 0x1c164fb88b1054a 0x1a2a510c8ef0d49 0x288e330868b8e82)) (q (w 0x277a512c39f093d 0x11c451287070c82 0x6c44d088448c83 0x14e4463817d101e) (w 0xe7c2fc84c707ca 0x12142a4819b0a0a 0x1c1441589f71162 0x23e425143e582ea))) (q (q (w 0x38c512c53d13bf 0xf943204a2788e2 0x27dc45887051056 0x1c1614884a287cb) (w 0x1882514c0e304ca 0x286c3204a2b865e 0x28a442281b1101e 0x22c423883e5129a)) (q (w 0xf964fb819b073e 0xa12320c0d10949 0x15e44e74a2d8c92 0x122c50b8102939f) (w 0x28c650b848a945f 0x28ce0b681710509 0x41a51ac05f0f11 0x82c1f24a3781be)))) (q (q (q (w 0x274e0a189d287cb 0xb6a32fc7510cbd 0xc7414c475184ee 0x28ee2388a2e9473) (w 0x188251ec1750395 0x272c2dc4a3f8c0a 0x131c1f4854b00a6 0x27dc1f285df0bf2)) (q (w 0x28fa4fbc505090a 0x152c4fb8a418536 0xaa441b43e587ca 0x8bc51f49f7909e) (w 0x291606e87be9487 0x2254523c4c30789 0x152c5214a4986da 0x12744e885f89487))) (q (q (w 0x292e353828493a3 0x124c4fd4a4d8212 0x29040dc49fb886e 0x29062a580531486) (w 0x29040eb85df13a1 0x22524e8c54b00a6 0x2842520c3bb0986 0x227c26383c10952)) (q (w 0x15242a5850506da 0x292445689fa8953 0x274452084a9096e 0xf942a4854b00a6) (w 0xa5a254c5df0bf2 0xe6429c454984ca 0x27ee032810693a3 0x73a105c20b1145))))) (q (q (q (q (w 0xa5a508c17d0ace 0x36c325c64b0d62 0x12a41f2820a8d63 0xf9603f80a48417) (w 0x12a633189650505 0x1f1a4b2ca07020d 0x1943dd4a0781ba 0x1945084a418f8e)) (q (w 0x17e44e08a469487 0x82c21f85e306da 0x1d9c36f420b80a6 0x29263b38684948f) (w 0x293e16c82d70bb9 0xbd204ac2310129 0x26ac2fc42f58602 0x26b431085cb087e))) (q (q (w 0x272c1b681b9045e 0x19144e749ab80a6 0x24b41414a518af2 0x7bc0fb89e294a7) (w 0x17e41a285df0bc2 0xf1431084c509f2 0x6bc1598a51087e 0xdb42a589cb1356)) (q (w 0x268440f4a5180a6 0x66c5288839114a 0x82c4d582b1073e 0x23d408149a18a96) (w 0x36c0a0829914a3 0x13c43e6883910a2 0x26b418b819b09fe 0x152c4d582b31342)))) (q (q (q (w 0x271c1e249a18416 0x172c4e7843f0bf2 0x6d414d89ad0c42 0x152c029836d1342) (w 0x26ae0a58a269343 0x14a24d6c68f0399 0x295614289c78b8a 0x108e2dc84230b65)) (q (w 0x295e06d8a15141d 0x29660e88a230211 0x296e1e083b7098d 0x150a52ec06503a1) (w 0x22c0534a5f8b86 0x298e28f855094c3 0xf82532c5a903f1 0x25f439149939326))) (q (q (w 0x25f648e848a8e47 0x17c3c24a6791c2 0x3743e44a6980ca 0x299e2388a6694d7) (w 0x7e2536c5e31036 0x40217bc2f7060e 0x26c424641019462 0x29c62e1854694df)) (q (w 0x153a539c46707f5 0x66c2a24a758a3e 0x240c48e84a294ef 0x184253cc471074e) (w 0x29ee24786fd8dfa 0x5e430887230a51 0x1c6c39347238afe 0x1cbe3a0872e94fb)))))) (q (q (q (q (q (w 0xf2c23889e90919 0xbc6178872294ff 0x1552391ca490e55 0x259c2474a49873e) (w 0x1c963a08724891f 0x1d323a0ca710945 0xb6a538c4a511de 0x157c4454a81822e)) (q (w 0x161430e4a838ad2 0x2a1e2e98620950b 0x119c2dc4a898aaa 0x2a3621680829517) (w 0x233231ec63d0005 0x172c5154a8f8346 0x2a4604480a69457 0x188219cc33f0671))) (q (q (w 0x116c2dc4a938b2e 0x2a5e28e8544952b 0x151a167c2cf0bb9 0x2a6e1d38a998a3a) (w 0x198a54ec9cf0c41 0x12c04f4a7d94fa 0x291c1ee4a9f808a 0xe2c299472b8e56)) (q (w 0xbe40fc4a478b0e 0x147c29d4aa18612 0x2a9628f854c9547 0x19e2553c24b1541) (w 0x39c42246798da2 0x174c29d4aa98fae 0x224c1bc88c69557 0x12e0258094955b)))) (q (q (q (w 0xf1a04ac36d0791 0xdc429043c786da 0xf161b683c48793 0xe72241c36f0905) (w 0xdac1cd439d86d6 0x14862b985948737 0x160a2cac5df1435 0x15ac2c045838ad6)) (q (w 0x6ae0b781aa8b03 0xe1a0d6c16f0359 0xd8c1c2438786c6 0xece1b283b2870b) (w 0xe0a2ccc56d0b31 0x5b40c2438386c6 0x61e0b68186830b 0x1b324cac5e71329))) (q (q (w 0x179c50646cd8bda 0x27462f689d0941b 0x28e250dc5591535 0xdac4bc4a9b81ce) (w 0x19160f8864492f3 0xa536c5e514d9 0x18cc001463b8c76 0xe31c80028c67)) (q (w 0xfa00ec6470039 0x1a440f5403f8c9a 0x191e34981ea8c73 0x100a0f5c69703d5) (w 0x1ba4201464d8dce 0x1a4e37684028d23 0x133a201c6ef0805 0x1d142e444cf8e1e))))) (q (q (q (q (w 0x1b9e3a485c88d2f 0x180a2e4c7470b91 0x1d9c33946038eb2 0x1a5e3b086968ce7) (w 0x19da331c71b0cc5 0x1c6c01f46778e36 0x133e38d84ce807f 0x72338c6d10ce1)) (q (w 0x1d6c360401d8da2 0x18e63ad86388d83 0x180a326c75b0c99 0x1d7432946038eb6) (w 0x18ce3ae86328ca7 0x1a42323c75d0c8d 0x1d2c33e46918eba 0x1b463a586d48cfb))) (q (q (w 0x7aa001c73d0005 0x1c4436b41eb8e7a 0x1b5e38886f48dab 0x1a4a31dc7110c75) (w 0x1b1c35f46938e22 0x195e36386568d7f 0x42351c6c70d45 0xdbc008440b8816)) (q (w 0xdae1b5801086df 0x42363c7e10021 0xd8400846e990f2 0xdb61b6801086c3) (w 0x421b8c3710021 0x1ff40084407880e 0x1bbe43880108ddb 0x4237ac8610021)))) (q (q (q (w 0x2124008470f90ca 0x1c6e44080108e23 0x4239ec8690021 0x21d400847459062) (w 0x1d2643680108e8f 0x423a5c8170021 0x1e9400847598f06 0x3e007840e8023)) (q (w 0x103a004c009081d 0x5f452a400d801a 0x24044a28350881f 0x1594444475b863a) (w 0x99c4c7475d8ad2 0xa0c0bd876184d2 0xe3c1fd4767850e 0x8c0cb478388ce))) (q (q (w 0x34007887c8f4b 0xa523f0c8d30012 0x16c23fec31d01ce 0x3240bc58708c6) (w 0x2574141483189ea 0x7fc20c89549093 0x2186294852b0ad6 0x18d2432c59b0b65)) (q (w 0x128425284790752 0x1f1c18e883290d3 0x20642b1882090db 0x231c2b1889290e3) (w 0x1d6e173875a90eb 0x153c2c481af139d 0x147c2cd88650c42 0x166c0d8854e835f)))))))) (q (q (q (q (q (q (q (w 0x1aac392852890f3 0x251636983829103 0x263623a84731319 0x42452aca170921) (w 0x24dc4b78282955f 0x6944c74ab192c6 0x9240fc4ab3833e 0x35431a425384a6)) (q (w 0x2ade0d18a96956b 0x139a55cc2731501 0x5b40e64abb8852 0x3bc05d4abd82de) (w 0x2f408a82750902 0x3ac0018658817b 0x3be150884281d7 0x149c32cc57b127d))) (q (q (w 0x2afe1b1836910de 0x2b0619783350f7d 0x1f82561c0d30205 0x2b1e51f8ac5888a) (w 0x122c564c5c70529 0x197432d893711e6 0x41a565c0db0206 0x68c2a34acd81b6)) (q (w 0x3040648360959f 0x24fc2148ac695a3 0x2b5621487e095a7 0x13f43f04ad7927e) (w 0x34007871095b3 0xde41f04adb8012 0x68414b4add80ca 0x1f403780a895bf)))) (q (q (q (w 0x2a460358a9095c3 0x41a571c33506bd 0x2ad2572c05701b2 0x3d43e04ab581be) (w 0x2ba606d829495cf 0x1b1233cc6790259 0x1b1615f832303d6 0x21f2575c31706bd)) (q (w 0x2422576cae11522 0xd8c24349098be2 0x163449f4aef86ce 0x2bce2c688e295e3) (w 0x160a57ac15b15c5 0x2bde2b5864d0e6a 0x1a7612186390d39 0x1bc622a864d0de1))) (q (q (w 0x42257cc1ff0b05 0xd8c4f24afb80b6 0x15bc2944afd86ca 0x15d4119899095ff) (w 0x5bc0b681ce9603 0x15f41bf87209607 0x2c1e0ae8ae2960b 0x151a584c4ff0f81)) (q (w 0x86c54b4b0b8076 0x1c943a9421b8442 0x14742fa8529161b 0x12441bf898c961f) (w 0x1eda1bfcaef0916 0x2c2a588c3050606 0x275c3ab4b0b8072 0x2c5602f8b138bea))))) (q (q (q (q (w 0x17d258bc74f0be9 0x1d5a58cc6630eaa 0x2c6e2fa81070cca 0xe0a58ec4ff0fad) (w 0x15cc5794b1f8826 0x16e2591c93f1643 0x14742934b258b36 0x2ca602f8108964f)) (q (w 0x24fa595c065039d 0x28fa596c5eb060a 0xff422a4af395e6 0x3c3a243fd87fe) (w 0x10a427d8009001a 0x21042f58305127e 0x17d21ffc845105a 0x1f7a597c68b0ea6))) (q (q (w 0x1a6c39c4b318542 0x4ba599c56b15f2 0x153210fc21d043e 0x2c2a59ac59b0776) (w 0x1941ef4b378a3a 0x2bfe2b58afe9673 0xdaa59dc44d07bd 0x1940844b3d805a)) (q (w 0x2d0622983e0967f 0x122a51bc057146d 0x3437740af815e 0x11145a1c009001e) (w 0x162c2c688e3147e 0x231c2f58305127e 0x74a5a2c8c30c46 0xa5a5a3c17f00b6)))) (q (q (q (w 0x198c0814b498386 0x42451181d29697 0x2d3e3728754969b 0xffa5a8c59b0aa5) (w 0x92c0fc43ff8542 0x2b6e42c8ada96a7 0x21721ffc34707fd 0x1df25aac6290c46)) (q (w 0x195c37b4b5784be 0x195e20b807908aa 0x40a5acc0db052d 0x2d6e2fa87570cca) (w 0x1945894b5d81b6 0x2d86397875296bf 0xc3e2f5830f15e1 0x26445b1c429127d))) (q (q (w 0x28fc27d85a315b6 0xae25b2c5eb10b2 0x21641878b650672 0x2d960e0862916aa) (w 0x24006800f0f89 0x13ec27f85730852 0x2c7418285eb127e 0x2da606d810296cf)) (q (w 0x17d43ab866516ce 0xffe5b2862307fe 0xffc0a1862316cd 0x3c1b643ff96ca) (w 0x2d9e314885296cb 0x1a4e34987370b01 0x2d9a5b5c44b07f1 0x15945a283ff0aca)))))) (q (q (q (q (q (w 0x168c4c843ff87fe 0x167c0da854e968b 0xffc314884e96cf 0x24006873c96db) (w 0x18825b7c8ad001e 0x10a45b78b718b42 0x1814187893f11c6 0x188c45885eb060a)) (q (w 0xffe1ff8b6d115a 0x4a25b6c15915d9 0x189c42d41298186 0x151a5bac3ff16e7) (w 0x2d145694b77834a 0x234c1878339147e 0x73a5a2c91711b2 0x2de6347829f0336))) (q (q (w 0xae25bdc473090d 0x138c3f04b45968a 0x7045ba8b4496fb 0x10842dd4b4587fe) (w 0x2adc39181d096eb 0x165c2cd88cd0346 0x14a42de861096ff 0x23940ff81fb03fa)) (q (w 0x4443484b818ebe 0x90c18f869f025a 0x11342288b810d3a 0x1c5c10f850908a6) (w 0x197432d865f0ce6 0x1f52088c0db020e 0x1fc4088821f89fe 0x159c1a3887b11a2)))) (q (q (q (w 0x210c4488065118a 0x238c54e41118542 0x2b52339c2550496 0x142422585b709f6) (w 0x2dfc339865f0e2e 0x87a32fc8d30ace 0x197c083821f81b6 0x224403288c50222)) (q (w 0x2b4a088c2a11086 0x245c182830f11c6 0x22bc469811111b2 0xf72088cb4507fe) (w 0x16342dd465f86fa 0x1c5e0d181ce8d3f 0xa6248bc379155d 0x5741af4a15942a))) (q (q (w 0x10d42a34a9d84be 0x68c28e855b156e 0x9b4190898e95a7 0x36c5ac829904d6) (w 0x2b562cd8422931f 0x5e40e681ff0a51 0x1ae434788e5131e 0x17224c7c7330e5a)) (q (w 0x11ec2fe810f099e 0x18cc34888d904da 0xecc2db86db0b16 0x2adc2a38ad30b2e) (w 0x21ec46887f1131e 0x156c0d1851d0822 0x97c56a88cd021f 0x16c02b805f0f26))))) (q (q (q (q (w 0x2b52267c45f0796 0xfa2e4c59b0ce6 0x5fc0878087075e 0x1a3c0e881cf0476) (w 0x36c56987330e62 0x5e44f5403f8346 0x73c13583210b32 0x1a2c5ac8299156e)) (q (w 0x196c33088f312ea 0xfc043c1a301b6 0x172446681070ab6 0x1f8406d845f099e) (w 0x210c27f84fb0faa 0x234c46887f10542 0x2d141ff88af118a 0x142201fc1110796))) (q (q (w 0x112c284410f8862 0xebe1dd83f88223 0x292267c4df0fc1 0x4a403a498f8842) (w 0x29405480890266 0x70456c808108ca 0x2bb203ac25f0606 0x2f412f807508d6)) (q (w 0x1ed442d87d50f26 0x5340ab814302aa 0xffc457803f026e 0x1d6303861c807f) (w 0x21b44e08acb1105 0x19441981c11482 0x212c01f82a509fe 0x189c44940bd80ca)))) (q (q (q (w 0x4ce31388a28253 0x7421ffca7d0211 0x27ae330868b0696 0x1872520c57b0e41) (w 0x29f60fc89910b1a 0x2b945618afb0c69 0x20d44f68aae95b3 0x2bb60068b3c95cb)) (q (w 0xfc15289c115c9 0x18dc3424ae5817a 0x1a2634483508c6f 0x2cf6370893715dd) (w 0x5cc5818a050a55 0x13fc3e44a0582da 0xd2e1a58a58968b 0x285406d89c11689))) (q (q (w 0x2704441434b8696 0x1f1a1a5c34b0ace 0xd2c01f4a5989fe 0x2dfe27f87ce8697) (w 0x36c5bf4b81863a 0xd2e1a58b81142a 0x226c186c30d16a1 0xd2c0cd81a31382)) (q (w 0x21321a5c03f0bca 0xfc1a58b839382 0x295a1a5cae5017a 0x13fc3e14a57863a) (w 0x2e1e48b8a58970b 0x68c48b830d1115 0xc7406d8a150336 0x22fa48bc5e5170e))))))) (q (q (q (q (q (q (w 0x28540cd81a3061a 0x2e0427f87cf01b6 0xc3601f85e5122e 0x21542cd8a410b61) (w 0xf84218844b010e 0x197433086e307ba 0x1f7c58480db020e 0x212c4d8856710ae)) (q (w 0x2b941a5830d10a6 0x198c07f4087817a 0xc365118106817b 0x9545a9434b83a2) (w 0x1ac6358865a922f 0x21a511c30f11c5 0x2c22043c03f055e 0xabc520c14302ae))) (q (q (w 0x2d92043c03f010e 0xfda572c3b5077a 0x6e25a9c961073a 0x2d962a8854d0466) (w 0xfca1e4c5770791 0xfca5c0c3f9004a 0x30424d4b87873a 0x2e2e2f285f89713)) (q (w 0xfc0438b8d897a 0x166c4e18552810f 0x28540cd81a31152 0x14143e580db063a) (w 0x18824e1c06502ae 0x9344e781f90676 0x16844e24b8f84ae 0x2e4e2d186209723)))) (q (q (q (w 0x21c5cac6271161 0x140426e8b6e972f 0x20dc4e18b971733 0xfc442884f054a) (w 0x17e40438505098e 0x2924e1c03f0bca 0x18825cbc24d0116 0x213a5cdc5a30686)) (q (w 0x20da5cac087172a 0x2e7601f8087054a 0xa325c7cb8f0b71 0x2b2c3e544998932) (w 0x168451f83170a02 0x130c44a84e316de 0x2dba5cfc5e50bf2 0x168c2d0899116c6))) (q (q (w 0x22b42f28317147e 0x2e8e5b184e69743 0x2b2c3e58b9b1322 0x130c44a8b9f1742) (w 0x179428285f90c0a 0x213c0ab88ad007e 0x2e545ce89c3010e 0x2e5606d87ca9387)) (q (w 0x2e7601f82af1385 0x149a5a0c0611681 0x218a1bbc3770afa 0xc7414a4b9f95de) (w 0x24440f14ba181b6 0xc6c0d382929223 0x2ad40d48296974b 0x2e9e34c86950c76))))) (q (q (q (q (w 0x10ce21984310a85 0x2925d4c73b0b31 0x2d425d5c0a7003e 0x28e20d8c3bb0362) (w 0xe042484a3981b6 0x2ebe2cb8544975b 0x26862a689a10a9d 0x14421f84af0789)) (q (w 0x29c00f8082895f 0x10fc04a401f814a 0x16f42e18a7a8107 0x29ee2df86108b7b) (w 0x16ea5d8c59b0ce5 0x152c0dd4bb38b0e 0x1e22a5c0530466 0x161449f499d933a))) (q (q (w 0x1ffc2ae8808976b 0x18bc3698384976f 0x2ee603f80a8870b 0x2eee2c481910a69) (w 0x153a5dec0e714cd 0x14d2105c54d0416 0x147c3b14bbf8a3e 0x2f0e23e84b09783)) (q (w 0x12425e2c4bd0ffd 0x147c1054bc786f2 0x35c070863c9793 0x2f2e375840310d2) (w 0x24ae252892b0a85 0x16ea5e6c2290375 0x5c41494bcf88ce 0x38c2514bd182de)))) (q (q (q (w 0xf6c030878097a7 0xd8c1b2844b08da 0x17c09f8acc87b7 0x97c08b87810f86) (w 0x1d325eac877122e 0x2d2c3564bd791e6 0x21ca5edc28317b3 0x2bf42b0886f0a3e)) (q (w 0x123437f86e307ba 0x217c43185dd00ca 0xd9425e84b70bee 0x2aba2fbc36306ce) (w 0x29540814bdd829a 0x21fa5efc14d14ab 0xac43fd4be18c4e 0x2f96158881497c7))) (q (q (w 0xac408380650ff5 0x2fa65d0884697cf 0x2f4a5f5c627108d 0x20525f6c36706ca) (w 0x259c1414bef855e 0xab43fd4bf18916 0x23bc3a685f497e7 0x2fde5e9886697eb)) (q (w 0x161443785630a4d 0x2fe61b483630af6 0x241a5fdc46710bd 0x1532483c36706ca) (w 0x14aa5fec5a7076e 0x19e43864bff8aca 0x241e48380e70cf3 0x21fa600c62910d5)))))) (q (q (q (q (q (w 0x19e42534c038c4a 0x153a253c36706ca 0x166c432853503aa 0x21cc0eac5e70a3e) (w 0x15a42ae886f0ff6 0x1d3c5fc85f50ac6 0x2bbc37f89370e4a 0x46427a800e8cf3)) (q (w 0x2bba5fcc4db09ae 0x241b04c05923a 0x108422d8c07801e 0x123c1414c0990ee) (w 0x302e2f38a84891f 0xc0c08e4c0d90de 0x2c342954c0f859a 0x30463fd85650bea))) (q (q (w 0x2ffa5a7cb4f0be9 0x2ffe1b4836302fa 0x21bc1dd851f16c9 0x157c2b2885f10e6) (w 0x2c5a609c7fb0ad2 0x83c0ca4c1591ca 0x306608a87a2982f 0x306e1b48365159d)) (q (w 0x2e742b28bf517a5 0x136c4358bb510de 0x9cc13a87fb023a 0xd9c1b2828d055a) (w 0x2fd618285eb105e 0xd8c43782ad1821 0x30760ba8c1186d2 0x307260fc38f0935)))) (q (q (q (w 0x17ac1828bf5176a 0x119c5d88b2497eb 0x157c42f8873183b 0x23bc3a685f50ad2) (w 0x21ac278886717a6 0xd940c587fb0c46 0x21fc417836710ee 0x30460ba8c1117ea)) (q (w 0x1d344ba8c1b17e5 0x308643785570bea 0x1d543728afd17e5 0x308e43785630bea) (w 0x21cc3118c1d10d5 0x21dc611885f1842 0x13e408d4c2190fe 0x308e14682cd0606))) (q (q (w 0x47c48b8c0f15e9 0x308c1398275023a 0x30842f7862310d6 0x21dc5fa887f1822) (w 0xab46094bf5905e 0x1d3c5e985f510ce 0x123437c893711de 0xd945fa8ad110c6)) (q (w 0x2b46417836306ce 0x3e232bc09d0cad 0x12d449d80b50262 0x158c2ab885f10e6) (w 0x1354435413188fa 0x138443f493b8c46 0xb7455f493b9276 0x1d3c32488e50506))))) (q (q (q (q (w 0x2bca55fc5f50eae 0x21cc5d888650b36 0x99443b8abf0aae 0x2fda55fc5e910de) (w 0x1c9430685270262 0x1a9435588ef0e86 0x2afc43f82ef0506 0xd9c1b2893b0f46)) (q (w 0x20bc132836906c6 0x4c64378ad1102a 0x162c306cb81170d 0x24ee5e784670972) (w 0xbca55fc0db1709 0x180c35d8abf17be 0xeec49d886b0c07 0x21fc42f887304b6))) (q (q (w 0x219c3fd85630aae 0x17d40c082c30c1e 0x252c4768bed17fe 0x23bc3a187250e9e) (w 0x1be437f89370c92 0x4c4431848d0e06 0xda41b1836710de 0x20bc13283470802)) (q (w 0x46a098cad1102a 0xb341858aa11736 0x21fc2f38605176a 0x187235dc8770c46) (w 0x179c302893b8612 0x2e1e16e828295e7 0x4c435d84f110d5 0x2bce2c98af28d77)))) (q (q (q (w 0x2ed25fac60f0505 0x21fc2f388ed05ba 0x1c1c324869717ea 0x1aec4338bd30e1a) (w 0x9941b4836706ca 0x4c45688815105e 0x2cc06283608263 0x3161ed8bfa8167)) (q (w 0xf6e0988c03108d 0x18a443584f917f1 0xf6c098884710ee 0xf6e60c87c28263) (w 0xa0c356866f0245 0x2b4628080088d77 0x47408c82cd16c6 0x13845fac5df10ee))) (q (q (w 0x10840044bf786c2 0x2fe61fd83f7086e 0x2fee1b483631335 0x24fa4d6c9ad0e51) (w 0x45c5cd82dd12be 0x36c32487c311da 0x21dc2438a550e06 0x18142ef836306ce)) (q (w 0x2ffe2448bec92bf 0xac40c987fb1386 0x205418880c3051a 0xd8c1b3815712be) (w 0x257e5fa88470bbe 0xda41b385fb0e85 0x2fd63028b9a9387 0x2fdc431895f06c1))))))))) (q (q (q (q (q (q (q (q (w 0x257e417813110f6 0x219c071814b14a9 0x225fbc3630976 0x136c08c84d709ee) (w 0xd8443b895f10d6 0x21dc2718ad092bf 0x257c16b811f023a 0x1be424642d786c2)) (q (w 0x9941b183671386 0x5f42c2886e92bf 0x1c0c30e8649050a 0x1384431848d12be) (w 0x205413282b30ff6 0xd8c1b3830b055e 0x21ec16b85df105e 0x1924394495f8262))) (q (q (w 0x14b4607c28515a3 0x14b61b4836302fa 0x21ba542c5df1509 0xacc3fd8a850a5a) (w 0x14b62ef861d0af6 0x14b2542c8f90205 0xb64157881504ca 0xb5c4af811d059a)) (q (w 0xb5e098887b105e 0x128a16cc43f0961 0xd9c1b2814d150a 0x2fb450487068a5b) (w 0x14b443584d310c6 0x289a296c0e306c6 0x1f0c43588630286 0x1e8c08a84db09c2)))) (q (q (q (w 0xb62296c3650a5a 0x1fec29688670bee 0x1874214800f0566 0x2d405c85df10ee) (w 0x13ec00740b7816e 0x10a430e42d990ee 0xb622fbc5df0a5b 0x1f0a16cc5df0a5a)) (q (w 0xf6a296c31d0a02 0x217a1edc14702a2 0x20545f384e70986 0x199435c829504ca) (w 0x4545e9870d01c6 0x21ac1ed89070f86 0x14b4085836706ca 0x21dc2fb800f124a))) (q (q (w 0x136c5fb87a287b7 0x24941ed84c110c6 0x2dc42382d910ce 0xd9c24740b78c0a) (w 0x4ac5c242d986c6 0x1ab2247c11b07b7 0x504476812d0cee 0x1f0c40a831d01b6)) (q (w 0x42c24781150622 0x1e8a247c2cd05ba 0x23b440a83111356 0xd945f6870d0c92) (w 0x199450f452d85ba 0x21ac5e9870d01c6 0x218c1b3836509a6 0x123e24788670a5a))))) (q (q (q (q (w 0xd9c1b2814d1449 0x2ac4383452d81c6 0x21ac269886317da 0x3a2fbc3630a5a) (w 0xb6443184dd09fa 0x205413285f710ce 0xc2c18287a30236 0xb74166848f108e)) (q (w 0x20bc43b82d7016e 0x1aea05bc13110f6 0x126a08dc26505de 0xabc42342d7884a) (w 0x53408d88150c4e 0x42c43f87a310d6 0x21ac05b8be08237 0xa5418b8b70891f))) (q (q (w 0x2f4c132870d0d72 0xabc00480e3102a 0x175423e84df10ce 0xd9c43b83650936) (w 0xacc3fd449b8bc6 0x2f4c38486e315fa 0x2fea2fbc36706ca 0x279440a86e111ca)) (q (w 0xacc3fd8b9d0ace 0x21bc1b183650bee 0x126c1cc839110be 0xd84059848f108e) (w 0x4c443d80b70236 0x219a1c8c86b105e 0x21ca247c85f0bee 0x1fec1e281a314c6)))) (q (q (q (w 0x17ec31082b3088a 0xa5434b819b062e 0x38c1b482651452 0x2f4c38686b90e0e) (w 0x2fbc433836506ce 0x2fac247c48f10de 0x21fc1c884b70986 0x4c443d80b710d6)) (q (w 0x123c4234391905e 0x38c0a184a7063a 0x21ac25b84c310ce 0x1a5c2fd8b70891f) (w 0x2f4c4838707062e 0xd940a184fb10ce 0x126e132836906ce 0xc7448384fb10cd))) (q (q (w 0x126e085849a894f 0xabc4238143094d 0xb5c007849b102a 0x2e408a87c3091e) (w 0x178c08d80b30722 0x21ec085882f10ee 0x2ce43580b70262 0x211a05bc5611835)) (q (w 0x50c52a411b82ae 0xd8c3e182d781b6 0x219c43183db10d6 0x2fb21c8c0b3105e) (w 0xf6e57786f911de 0xe44059848f90c6 0x268c48040b3905e 0x13c43e18867063a)))))) (q (q (q (q (q (w 0xe461b3836509f2 0x219a24dc2650d2d 0x178c43184f117fe 0x20bc1b183670bf2) (w 0x129e098887b0166 0x13044338bff10c5 0x17de1b183670976 0x2fec2fdc17d181d)) (q (w 0x20bc2fb84a68d77 0x2ce098887b0166 0x21aa098c4bb0bf1 0x21e24e84bb010e) (w 0x21c40a82650d75 0x1cac05b408790de 0x1b8617488ec894f 0xac41598815108e))) (q (q (w 0x2dc3fd87030c92 0x217c57786f912ea 0x241e2e785f88e57 0xc7409686770d6d) (w 0x36c51c8141025b 0x2e8233bc1a3170a 0x55c5c280db025a 0x2f94132839110d6)) (q (w 0x4b608586770ff6 0x1784437855b0d75 0x205413285f90723 0x19de15982af0ff6) (w 0x12dc25e872b10c5 0x4b609688470cee 0x1e0402a825d03c5 0xf740ba87fb0336)))) (q (q (q (w 0x252c05b85471682 0x1bfc32489750dc6 0x217c24687030df2 0x12dc25e886b10c6) (w 0xd8c1b383650976 0x19de2ef85f906d2 0x1ae45c282b317d1 0x158424687fb0e06)) (q (w 0x12dc25e886310be 0xd8c1b38677124a 0x19de417881504ca 0x17e235dc56117c5) (w 0x1aec42f872b897a 0x19425346bb8bbe 0xac425e87fb10be 0xd9433b86bb0bf2))) (q (q (w 0x21fc2ef882f06c6 0xe6a096c82f025a 0x6cc5a844a789c6 0x10e400646778ff6) (w 0x11425e83f912c2 0x257e2cd854c8d77 0x159c43789618a3e 0x6cc3fd86bb10be)) (q (w 0xf0c5a883c310ee 0x26ae2e685f89347 0xf0c4d580870ced 0x241c25840878a3e) (w 0x19459e83dc8cef 0xd9433b84b710c6 0x1aec3fd885f06c6 0x21c2a8804f0366))))) (q (q (q (q (w 0x4b443983c31346 0x13e059882f10ee 0x178c4318c051375 0x13c43385f906ca) (w 0x4b62478866810f 0x46e5f382af0235 0x2f4c3838937173d 0x166c0628b8e8cef)) (q (w 0x5040a987c30f02 0x21dc1578be7108e 0x1b8c386866501c6 0xd941b38bd30e12) (w 0x217a3e1c4c510be 0x21ac09684c30236 0x2f4c38686650f86 0x219c1b3836501c6))) (q (q (w 0x1f0e2cd89a08237 0x2682483c59b1791 0x268e2cd86210ba6 0x1ae414a89ab862e) (w 0x9940718bd30e1a 0xd9c1b2811b102a 0x20bc027808710ce 0x187414485348237)) (q (w 0x28a6269886a944b 0x20c2542c061020d 0x2c43b811909b2 0x1c2c5f64b3d90d6) (w 0x21ac27c8b3c96e3 0x178c2474b3d8166 0x130c33b4be18bf2 0x219c1b38365010e)))) (q (q (q (w 0x1cc2043c82f009e 0x211a33bc0b716e2 0x199407182b3143e 0x1fec5b8cbed0e1a) (w 0x219c043885f0cee 0x46c439882f009e 0x17b460f404f967a 0x46e303811c810f)) (q (w 0xd7a08ec2ef0505 0x137400646778b5a 0x15a42fa4b3d8a02 0x21fc270811897c7) (w 0x2cf443f4be58c46 0x2c43b862317ca 0x138c27d800c967b 0x219c311887f10ee))) (q (q (w 0x2aec30e4be587b6 0x1c0c338812305ba 0x1e8c08d8491029a 0x2c085836317ca) (w 0x218c311887f0a0a 0x217c59a88728217 0x17d443385630aae 0x24dc477874f17da)) (q (w 0x179c4378aef0df2 0x188c43f810b0b9a 0x21ec0598b3d10c6 0x28a4085c82f009e) (w 0x46208dc82f091e 0x219c00584db09e6 0x42c43580b30236 0x13e027887b1806))))))) (q (q (q (q (q (q (w 0x1fea08dc2650239 0x1c3412d866517aa 0xd9c1b28bd306be 0x219a514c2d3059a) (w 0x59408f8a2909e2 0x211c00584f90232 0x2cc085886b009e 0x12fc096404f905e)) (q (w 0x21fa059c82f0972 0x21fa085c62509a6 0x42c43186250cf2 0x16ea08fc0b310be) (w 0x96c592412d84b6 0x15743fd88730cf3 0x31606285f50ad2 0x1c2447786e30e9a))) (q (q (w 0xd94259886717a6 0x312259c85f06ce 0x1bfc49b86e30e9e 0x217c41784b3173e) (w 0x2ce08f88470166 0x17d2062c00d1811 0x42c5cf411f8aca 0xb6a085c74f126e)) (q (w 0xbd413989cf11c6 0x21dc1258255122e 0x34603404f809e 0x16e421484450967) (w 0x13c514c8770b76 0x2644601404f8a1a 0x161403a450d90ee 0x1434312887f1577)))) (q (q (q (w 0x21dc128824703f2 0x21dc062450d8bde 0x28a2062c42108b6 0x13c42380c50a1a) (w 0x28a62cd85b08a1b 0x1894439887f0b0a 0x1fec08585f50abe 0x13c42380c50a1a)) (q (w 0x13d44188c06809f 0x21dc312887f09ae 0x219c27784b2818b 0x23bc5cf84d1093e) (w 0x47c3a7874d126e 0x31442382ad0ff6 0x21dc1b2804f10de 0x21dc259404f86ce))) (q (q (w 0x42e11585b6818b 0x17d2259c51f0a71 0x158c606450d92e6 0xfcc26b839c92e7) (w 0x219c1d783bb00e2 0x21cc1b3836517a6 0x21bc2b287fb0aae 0x25cc42f84671816)) (q (w 0x23bc3a785f51386 0xd9c24686f9126e 0x218c40a826506c6 0x2ce41780b3009e) (w 0x99405982dd05b1 0x218c0278815105e 0x1be430787428167 0x2cc43f848d05b2))))) (q (q (q (q (w 0x9941b4836306ce 0x218c0278815105e 0x2ce27a80c4809f 0xb62027c04f09a2) (w 0x136443f87a305de 0x994268886309ae 0x2e2c40a460f905e 0x2cc027887b0c1e)) (q (w 0x20bc027887b0bee 0x2d9435d8550809f 0x189c43540b38776 0x17e42ef887f009e) (w 0xe4443945f7897a 0x211c15987fb0166 0x21dc2fc85cd0bee 0x2e3440a8265097a))) (q (q (w 0x130c2474391905e 0x2f841c88867105e 0xe46417839110ce 0x2a2247c6051815) (w 0x183e23285f78102 0x20bc0278b7110d5 0x21cc483886e8d77 0x1aec3fd80b715fa)) (q (w 0x2fb438486e30e5e 0x21ac1c8885f105e 0x285c08240b7809e 0x302a439caef0d77) (w 0x21ca4b9c6050622 0x219c4e08863157e 0xe4442f8065016e 0x27044334873905e)))) (q (q (q (w 0xacc42349c3816e 0x1c0c332810902ae 0x21ac4e1886315de 0x2bf643987fb009e) (w 0x66c4238a391709 0x252c0ba81e30566 0x1e0412e82b1102a 0x192457e805500c2)) (q (w 0x218c57787030d72 0x219c43987fb1386 0x20bc1c8885f016e 0x8043018866816f) (w 0x1d0c4a58bed0586 0xb64314864911de 0x99457787030df2 0x10041b4836306ce))) (q (q (w 0x13c435882f0c46 0x2fca161c0b710f6 0xf6c1828bb5173a 0x21fc16188150bd6) (w 0x13c435882f0c46 0x3002161c0b710f6 0xb6605b887b009e 0xb0e16c82c3108d)) (q (w 0x238c16cc5a1147d 0x24fc26e858d018a 0x16e21b4c5e910ee 0xda4431439188b2) (w 0x10ec2d942c38586 0x2afc08143698b76 0x14b435688670cc6 0x1e8c132814d0506)))))) (q (q (q (q (q (w 0xb74182830b102a 0x21ac417887f0586 0x21ac3118847009e 0x18a405b887b009e) (w 0x2dc43d804f10d6 0x11641c783f2809f 0x16942d940b7876a 0xed62d085b08587)) (q (w 0x16da1edc5a10b71 0x176429944018872 0x14e460b85328a5b 0x14da2e7c5cf0bb2) (w 0x179c49c46038b12 0x1e8e11285988f03 0x20be2c48251179d 0xa7a439c5890a69))) (q (q (w 0x38c41648778682 0x2e04213839c9387 0x116c5c84abf87e6 0x2a9c2d94afd880a) (w 0xa5a553c5851816 0x3c3874b3d91fa 0x2dc644f800d0012 0xbec55cc33b1571)) (q (w 0x95c12681f9139e 0x916122824e9703 0xfec22080470129 0x70c1ee424f87e6) (w 0x249a5c2ca1b074e 0x10941cd4b8d8982 0x2e7e29a802d1723 0x147c5dac5850a66)))) (q (q (q (w 0x2f86016819497ab 0x150c2a382250355 0x2f9619c8a3e8357 0x38c5f3c8fd0529) (w 0x40a5f4c8ef11e6 0x1d841414beb8272 0x38c52882968ec3 0x12f43f487e702ae)) (q (w 0x1f7c3ee8b8b098a 0x5c40b782af054a 0x1adc38588e094a3 0x2fbe48080e717db) (w 0x274a5f9c6270fd1 0x2caa5fbc065074e 0x1fa2595c16d02de 0xde42954bfb8c46))) (q (q (w 0x1fc25ffc17302da 0x11ac1fd4c018c4a 0x30165978b2a9807 0x2d6a53ac1b514e9) (w 0x30743f44c0781a2 0x303628f8b349813 0x1b1a607c50d0915 0x13d4418800f0012)) (q (w 0x18943f487f309ae 0xa943f887ef0c52 0x16145df46c79662 0x15743f587ed0316) (w 0xa5a598c5eb0ac6 0x5bc608c5f517ae 0x38c3f34c1382e2 0x5c40b784f1052e))))) (q (q (q (q (w 0x306e27887e69833 0x136c3cc814b0a7a 0x1f7460c86b70cc6 0x134c3f24c198d8e) (w 0x2cc42b487d8983b 0x1f9c27987b89663 0x1f7460980e301b6 0xab43ec4c1f8d8e)) (q (w 0x1d5c3478b2b1843 0x15946104c238bea 0x7e41258bce984b 0x174c30385350322) (w 0x17ac3f785850c3a 0x1f8c60c87df060a 0x1faa598cc1f1662 0x1f7c60f8b31184a))) (q (q (w 0xabc3f84b319832 0x64c1cd4c199662 0x2e3429a853309ae 0x1fb43f5851f0b0a) (w 0x1f643f185610ace 0x2cc43f885eb0562 0x307e59887f114a2 0x136c3cc814b0211)) (q (w 0x5bc0e7868d0cc6 0xac43ec8c1f02da 0x2cc43f88c190fbe 0x307e26285f89833) (w 0x1f6460c80650fc6 0x2cc43f885eb0562 0x306607182969663 0x1282612c2af0fbd)))) (q (q (q (w 0x64450642918522 0x1ee627f87b8984f 0x12f43f1806514ae 0x1f7c0ab816f0fce) (w 0x1fa415887d9055e 0x17e436387dd1662 0x29443f14c298bd6 0x1adc331810700ca)) (q (w 0x55c61480e3052e 0x5c40b782af0fbe 0x2cc43f486c70fba 0x304a528c2b10fb2) (w 0x12d40434c1381c6 0x2e743ec4c2988fa 0x1f7c18282ad1816 0x1fc459887e90c52))) (q (q (w 0x2d643dc4c2b94a2 0x30aa616c17102de 0x47c3f54c2b8c0a 0xc141568c0b0fb2) (w 0x1fa430286290fbe 0xa5c479874d1662 0x29443f88c2b01c6 0x5c40b786c70fba)) (q (w 0x2cc62cd8a3e94a3 0x4c25e8c31717a1 0xabc3ef8bf30bca 0xe6a615ca510fe6) (w 0x23843f24c2f884e 0xa5c35b870b171a 0x1f7461587e701c6 0x30ae0b8816f0d8e)))))))) (q (q (q (q (q (q (q (w 0x30c60b8816f1831 0x1fa452886270fe5 0x3004612cc251856 0x3082600ca510fe6) (w 0x1f7c61287f10ad2 0xab43ef4c219802 0x30846114c2b9802 0x30943f88c010fbe)) (q (w 0x308c59a87e29847 0xdcc02a8a049867 0x12e423383f31286 0x1fac01f85650fd2) (w 0x30ac3ec8c330a3e 0x127461187e30776 0x1f7201fcc250fe2 0x30943f886c71826))) (q (q (w 0xfc3f38c210d8f 0x1fbc3118c08807f 0x29443f98c250fe2 0xfc3f18c010fbe) (w 0x250e2cd89e2807f 0x17d2502c1490211 0x30ac3ec8a518abe 0x30943f8803f0fda)) (q (w 0x1b7435182429827 0x151c02f84350766 0x25d455e8b030a8a 0x304c3ab874d0d1e) (w 0x7940b9800102de 0x157c60086c703ce 0xfc3f68c2b0fb2 0x157c6028c250fe2)))) (q (q (q (w 0x30943f88c2b0fb2 0xf12000c03f0fda 0x7962a7803f8882 0x5c400082850fb5) (w 0x10d64b181e782da 0x26121c8c5a10721 0x241c3f646a38bc6 0x1fb2363c5610fd6)) (q (w 0x157c31187e31812 0x1f643f885f50ad2 0x2af63f782a70552 0x1fc43138b8d0fd1) (w 0x1f9455e87df0c4a 0x1f7255ec4350e9e 0x5c40b78abd1832 0x122a55ec4350d66))) (q (q (w 0x28cc581c6ad12e2 0x43ed8abd08e2 0x18a449987de957b 0x1c0c32481e69267) (w 0x1fcc60e8c019206 0x10d43594c05957a 0xaa43ee8c31086b 0x1adc3318a1e9813)) (q (w 0x422609cc3101c6 0x1b1a60cc0650cc6 0x30643468b2b1422 0x19400087db02de) (w 0x1b1e24a8bc08d1b 0x1f74155868d0fb1 0x130c0ab87e31826 0x30043f285e90bf2))))) (q (q (q (q (w 0x30143f48abd0fe6 0x2c5a346cc090fbe 0x30061408b1792c6 0x302c604c5a31541) (w 0x2a9e3f78605154e 0x166c3f585570fd9 0x1f7c1978a3f154e 0x30c431485f50fba)) (q (w 0x1a944b188f30e9e 0x1a343f88abd0fe6 0x2a02346cc050fd2 0x1a341424abd84ee) (w 0x43ed816d02e2 0x30161978a3e8d1b 0x306a609c5cd0f85 0x1fcc5f98c198d1a))) (q (q (w 0x159c5ff4bf38bbe 0x23cc51c87b897ff 0xaac51987dd0d4a 0x1f9c00087db02de) (w 0x55c59f47b98d1a 0x12ec25e87e90fc6 0x198c2fc868d0fce 0x1ee43ec8bf30d5a)) (q (w 0x1ee600087db1466 0x1f7a3f2c9c10fc9 0xd7a519c7b90566 0x2f242cf82f717a2) (w 0x53411d87ed0f32 0x4240e58561026e 0x2ffc0328b2b0fd6 0x12ec25e87e90fc6)))) (q (q (q (w 0x1a343f387ef02de 0x1a944798a330fb2 0x198c35587250d16 0xaa43ee894b0d5a) (w 0x1f6c3dc87df02da 0xe7c1fb41cb8002 0x73c2a3837300aa 0x2cc3f6855b0a56)) (q (w 0x17843f58bff0fc6 0x1c940e585f90b9a 0x1a9435589750d16 0x5bc15487dd1296) (w 0x1f9c0b9816d0fde 0x1f643dc87df0d1a 0x1f9400087db1466 0x1fc20b9c68d0fce))) (q (q (w 0xe6a0e5c1730bea 0x14cc27187b9805a 0x1f623f2c5e70a6a 0x158c2b287e30362) (w 0x5cc3f8868d0fce 0x1fac2ab85f48363 0x24cc3ef87ed154e 0x1d3c26d87e90c52)) (q (w 0x5cc3f881e712c6 0x1f7421a8c2c83cf 0x79e34687e703ce 0x10d62c584630b75) (w 0x1fb43f5858510c9 0x5cc3f8855d0ac6 0x1ddc3ec825d0bea 0x258c3a7806100ca)))))) (q (q (q (q (q (w 0x1ab4331814d0212 0x1e640b68171050a 0x1fa400087db03ce 0x79e0b987f11832) (w 0x1fac49781b10fb9 0x5bc5988c0d062e 0x79c3f1868d0fce 0xa144b1874f0396)) (q (w 0x5b400087db02e2 0x18a455387de82df 0x5bc3f685570fd6 0xa144b1874f0396) (w 0x5b400087db02e2 0x5cc3f88c190fd2 0x13c45fd40018fe6 0x1fc434687e70002))) (q (q (w 0x177c49f400182e6 0x5be25f878282db 0x2a5a0b8c5571531 0x155c59b41738aae) (w 0x72e12f8b068363 0x2da0f3c5e71575 0x4ec3ad40b7896a 0x1d6e2ab8b0e8d1b)) (q (w 0x2b72206c40d15f9 0x17a456b47778ace 0x1e662f58a7c8f07 0x3360668007019d) (w 0x1722067c55b156d 0x159445f44098812 0x14744cd45c98abe 0x1f6e0078aec8fb3)))) (q (q (q (w 0x20b23eeca83176d 0x30543ec47df95ce 0x24dc4ec47e38aae 0x17d4558874e8fcf) (w 0x1fae42485f48fd3 0x86c11386370399 0x18de06781a30ab6 0x5f413284cd0d0d)) (q (w 0x17f423a86e68fdb 0x106457c863b0706 0x14a44308019079e 0xdc35787290a56) (w 0x1cd43f681cf039a 0x13c34c86390daa 0x156c2a38ad3051e 0x99431b851d0346))) (q (q (w 0x4067856d02fa 0x180423d86e68bfb 0xe0c4c686e688f7 0x1bac57b86d10bfe) (w 0x25122ffc0010832 0x11ec373862f08e6 0x7fc2fe85ff0c02 0x14ac29483cf0832)) (q (w 0xa3c02786af0e52 0x734067856d15a6 0x156c2a381cf006e 0xf3e000851d0346) (w 0x121a23dc1830509 0x15c0e745ff9326 0x41c24601834a 0x18de12b85ba870b))))) (q (q (q (q (w 0x259c14346d18b1a 0xb74373c48b0dab 0x38c53347ed8c3a 0xa943f8c82d0fdf) (w 0x246c25e884f0fe7 0x82a424c5f30796 0x68c42a8adb0b3a 0x138c13185db052e)) (q (w 0xfd44de87a490c3 0x1e9622c8a5b0b3a 0x13843f9c7f31099 0x302c2e98534925f) (w 0x24bc5ce89338b0a 0x1fe418885df0516 0x24be26d88510562 0x17e42e984bd0fc9))) (q (q (w 0x213c5ce85851816 0xac43fc83110bbe 0x251626d885109c2 0x1f942d283ed0b61) (w 0x174c0fc85f90ec6 0x16140f38c0b0322 0x21523f2c3110bbe 0x16c43d28597019e)) (q (w 0x1fe42ef86130bf2 0x1772309c45910a6 0x120c3d2899b8792 0x65c003802317f2) (w 0xdcc309861d0b1a 0x214c4ec84871096 0x1cbc430828d0fca 0x1c1c38486b9126e)))) (q (q (q (w 0x11c407188e10e1a 0x21644978945093a 0xac43fc83110bbe 0x138442682a5105a) (w 0x138c56d84db10a2 0x1b5e36b87368c27 0x1b8c3928b850a55 0x276437c86ff12ea)) (q (w 0x2b6a384c51d08e2 0x66c2a9859d09ba 0x196c47988ef167a 0x23ac0838855073e) (w 0x184c509806511e2 0x213c07184d310a2 0x1cbe152882d1382 0x1cde47988ef1679))) (q (q (w 0x1cdc3d2c65b0205 0x1cbc48d85f88fcb 0x12142ef85f30ff2 0x1fce3f9872f8562) (w 0x14dc2e982891815 0x1945ee83730ec6 0x21245ce884b0b0a 0x213c09885f910a2)) (q (w 0x213415887f90fe6 0x184c3d085df0e5e 0x11e406b84a28c27 0x2b44295472f874e) (w 0x38c53c47f3850a 0x8744f985449093 0xe9c2a148618442 0x412497c51d11e3))))))) (q (q (q (q (q (q (w 0x230c5a1494581c6 0x13d44f9c4d71187 0x29f606b84a09467 0x36c2fa8bd70529) (w 0x2a9e1d384a29533 0x396072826d052d 0x1d320c3c1fb030d 0x38c08f8ab78e6e)) (q (w 0x1dd40a787969577 0x4f40a2877295bb 0x15d4532414595ba 0x3c3ac4a658aaa) (w 0x1d663c8800d0012 0x12823c8c8e5081d 0x5040834add81ba 0x43b34ae781ba))) (q (q (w 0x2ace0008ab28ecf 0xa317c0010c5d 0x431940038002 0x2636000898c8c67) (w 0x18d231ec0010c79 0x431d46358002 0x1a6600086988c77 0x1a5234dc0010d35)) (q (w 0x431c46958002 0x191e00086468c73 0x21a20f5c00103d5 0x41bf48698002) (w 0x3ae00080ea86ff 0x1a724aac00112a9 0x456c469d8002 0x2bb60008b3295b3)))) (q (q (q (w 0x2ad2362c0010d89 0x45d34ab58002 0x2c1e0008bca95fb 0x6b2000c0010ec1) (w 0x20f23b0c63b0d06 0x200a587c83b0aae 0x16d2595c8a702fa 0x193a2dac20f040e)) (q (w 0x19fa599c0670c5e 0x38c51d4b378c76 0x240068748967b 0x16c25a1c8b9001e) (w 0x100a5c2c58b08be 0x58c1af44038c7a 0x2ede2e28544974f 0x1d3435c8975052e))) (q (q (w 0x16142dd4bcb8eae 0xa125f9c46717a3 0x302451f4bf982fa 0x2ffe06e8a3a97f7) (w 0x7cc18a4c098282 0xdd420141f383da 0x29260cd8a488807 0x303613280e30529)) (q (w 0x2772607c471181d 0x1d5c3a78649126e 0x15d423385b0982b 0x188c5a14c198ae6) (w 0x307602383c49837 0x30862a780530a99 0x283a611c1a3132d 0x4fc0834a0f8346))))) (q (q (q (q (w 0x15d42bc8620984b 0x19940824c2b86aa 0x2aee0d18aba985b 0x14a2618c1a303a1) (w 0x198c5f549ad935a 0x30d607187369867 0x155414f839f0c81 0x30de015839a8c83)) (q (w 0x14ca61cc1750a69 0x16c25f0c53517c2 0x82c45c8c3b88da 0x30f62bb85730aea) (w 0x30ee2b985751875 0x30ac0fa81f104c2 0x30fc31488b8987f 0x98442c8c3d11a6))) (q (q (w 0x30f60fa8c2b03e2 0x30f2564cac917a5 0x15dc2ba854f03ae 0x80410185288aef) (w 0x1d34477849e987b 0x134c2fa889f08e2 0x157427888ad074e 0x235c45c8c19111e)) (q (w 0x30ac42c86250c52 0x23da2bbc5771196 0x22e445680e302ae 0xd14413850b09fe) (w 0xac42fc83171082 0x15d42ef8a3f0556 0x30ac42c81f703ea 0x30ac3138858904f)))) (q (q (q (w 0x15dc469882711ae 0x13e41558344904f 0x15e441388b90c42 0x30ac0fb81f50aea) (w 0x2aca0fbc57711a6 0x1b72413c26704d2 0x1d0236ec3b30c7a 0x14223a0c3b101d2)) (q (w 0x5b416e83510d9e 0x30ac42c823b0ae6 0x15d42bc8621062e 0x15e431388d68af3) (w 0x234c2d8844b02ae 0x98461d88b90aee 0x7d42ba81f103ee 0x7c661588590ae6))) (q (q (w 0xa020fac06503a5 0x158438441f782ea 0x26943918a968aef 0x15cc2ba85b28af3) (w 0x23bc55341f183e2 0x6ac31d86828ae7 0x15d64b889028357 0x5f414046838d5a)) (q (w 0x1c265a783de8d9f 0xa02420c3171819 0x1b641c3485984ce 0x227e1bc8ab0911f) (w 0x74a456cab30a8d 0x14aa11ec179047a 0x5c245cc17f0702 0xf82465c1a50762)))))) (q (q (q (q (q (w 0x68431a43e180ca 0x38431e48d38d2a 0x191c34048d781ae 0x23f43fe4b4f835a) (w 0x6a43a04c1981ce 0x88c11385448e83 0x1abe0be86ae844f 0x242a49ac3791269)) (q (w 0x192449b8c2b93b6 0x15c07081049877 0x18f41d884a2987f 0x136c4674c4191ae) (w 0x252621c8b50f62 0xfd405384430112 0x311649b89028887 0x2b6a623c3411661))) (q (q (w 0x17c0e94c4989b2 0x313615088449897 0x1b0e32386c30645 0x313e0ad81650f99) (w 0x61e0e7818703a1 0x203a628c25f06bd 0xb9c1434c538c46 0x7ac35e4c5582fa)) (q (w 0x3c3a541eb85e6 0x20aa35ec009001a 0x6041434c578c46 0x13e43e34c5985ca) (w 0x317623383f298b7 0x204a62fc5db053d 0x6dc2a84c618c52 0x15c42b7874298c7)))) (q (q (q (w 0x5dc172828698cb 0x31a60ff81d298cf 0x31ae45984f90f9d 0x31b63cf830b1059) (w 0xce25f2c1f117c9 0x31be14f833983e2 0x31c645984db0f5d 0x221c639c4db0f4d)) (q (w 0x31de2c2853698eb 0x14ea42cc2e310b1 0x1d0a63cc5e70c36 0x1512163c293058e) (w 0x1d0e13482671566 0x31ee0bb82eb050d 0x31f63d884db1169 0x31fe28f859b0a9d))) (q (q (w 0x207c26b84f50d79 0x11042d846bd83e2 0x6c00c81ce9903 0x233a641c0e50c7a) (w 0x32160cd81a318fe 0x14ca643c5930329 0x7c44714c898a3e 0x7e60f881f891c7)) (q (w 0xc9a4bcc1f112f1 0x7c44f1432783e2 0x26660f8899893c7 0xbd217dc1f105f5) (w 0x7c417b42f583e2 0x27160f889c485ef 0x2642550c1f11541 0x7c4004499183e2))))) (q (q (q (q (w 0x94e0f882528013 0x3a006c1f10019 0x7c4418400f83e2 0x19ce0f886729063) (w 0x245a3ccc1f10f31 0x7c45c7491783e2 0x288e0f88a22971f 0x2b925d8c1f11761)) (q (w 0x7c40594ae583e2 0x9160f882448167 0x1f6a5c0c1f11701 0x7c44a147db83e2) (w 0x7c60f88bfa9287 0x2352163c26b058d 0x8ec0e64bfb8c46 0x243a541cd82ea))) (q (q (w 0xc6e18d86989917 0x3236004800f0e89 0x1d1a647c00f0e35 0x3246004800f001a) (w 0x1e5a48ec91d154d 0x324e62787ad02c2 0x322a64ac58911c5 0x180a64bc00f001a)) (q (w 0x3c37646038312 0x147429446ed8012 0xbe03e802e9933 0x1f6004800d191d) (w 0xb7e16f82e50d31 0xd0c647c33b03f1 0x32762d189909937 0x5c619887a302e1)))) (q (q (w 0x21423d1c4db0f35 0x18944164c9f8c4a 0x91c12881f89943 0x2faa652c1e31947) (w 0x5843df4ca781ba 0x37409c8b5a9953 0xcf419b81f89957 0x32be0aa877e995b)) (w 0x32c651f84450a05 0x2642659c5a30b71 0x2e1430e85bb045a 0x32d62f5858b08be))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6247244621162532862840330510188548),(1,1805979735667294212),(4,13826097285),(6,13826097287),(7,13826097299),(8,702641815212294172),(14,15975186632399147565061),(15,515044718053547161499015979150),(23,59243416400319521383055493),(31,1076477972109123718),(37,113260906021007),(39,1491011),(58,1139544861982556347),(62,138552291197052),(65,126458200121478),(67,8449581680390569533588),(74,1035945575865442438),(87,186922681163795),(89,75264155684704446714396840),(91,1031442526463713481),(94,235847391821832),(98,13826097219),(102,116560313417877),(103,13208364209366676987945),(114,1396163716931960851),(117,212945636025492529259076435972),(119,1116998822607650870),(128,382851050450894856),(133,1071986467646464175),(135,1585320400450543648),(136,193528073035808),(141,1387177408398270493),(142,1387177408264028189),(143,206716307021865),(148,1135017063770292289),(150,129756332302505),(152,136905574064343),(153,1135023660840157249),(162,711654512695975969),(182,139104932954300),(183,1031448024021803144),(184,906280312082334367367880622150),(185,13208413752811003355174),(194,10773348923201055662084),(195,6004316231099598000573751083728900),(213,487301631484059930168359232224634370834436),(214,10847144907794660253702),(215,1040457420756091049),(216,13208413748962577801223),(229,106115489849489),(230,10921269719486788083750),(234,1139540463600836777),(242,69823804974946436332699782),(243,139103590383803),(245,307041168638452088749129302044),(248,139101174481085),(249,864795044384989340),(250,10920940906132697063460),(251,1387199398966370354),(252,12483674284),(261,1121527164602957921),(269,13208337187768912715823),(271,1117010913141383191),(275,13208337187768711503919),(286,89464348029149190027550728),(290,106115355779241),(295,72241804197143180798927044),(297,106115355779217),(319,18135842874291025558609932),(328,3210102794234831880214),(353,129756265054383),(355,124833028297934009629335590),(356,1270082716897075218),(359,9003029036947452944562),(363,436895897662971935),(364,16980238526),(367,14905446628856040955950),(376,309521885896220999687650746397),(378,106115557138606),(379,106115557081245),(381,103915996954781),(390,163279624388616),(391,16980025517),(397,122105418783589787358388268),(403,106115691282591),(408,13208364209916567396422),(412,12819292332),(421,31433842382079912250097672),(432,80273342496835),(436,15839387824),(437,108311694327940),(438,109411205955716),(439,116008275722372),(440,124804368744580),(443,107599010100150317097787465),(447,102762605831897403118108676),(449,11953868503918762827780),(450,247610980104290664207699984388),(451,11953940565911115702276),(456,13893181616),(461,954875284611965060),(462,1026937276964839556),(471,8523368657784785150088),(473,12027664488512367419398),(474,15839396047),(482,963883583378350214),(483,1035941177416278150),(484,15436906723),(487,59488956659663841706005026728650768388),(493,13960339632),(496,12101532530700077006889),(498,62870636653085369849487502),(510,1513259508011958288),(511,23958126600),(512,130857723093168),(513,17614096571487847391846150224063021060),(515,112709740839044),(516,15503827137),(517,113809252466820),(518,138553767764175),(519,107605761626497342771732521),(529,15973589168),(537,13208337187768711651407),(538,139103322087600),(545,38219645829515324900525405569062936712),(573,1387164214124494853),(577,117661972979858),(580,188571949088836),(583,16980418748),(588,73752334196780272759226532),(589,15385134050509878386741),(595,9335007374382420172932),(596,154485410668594),(599,13423403159),(601,1099005318040944804),(614,229251731570724),(615,1117009819401953400),(646,22885113960),(656,1135037413527748780),(662,1099008066820137156),(667,129757741613220),(670,153937466810400),(676,1396146124611698710),(677,131404995559591),(697,15237474523479968129046),(698,28790415445),(699,31133566489239492303028265),(700,272378244514577812723161440294),(704,1639370194458083372),(705,1639378441399271468),(714,1121531005711491109),(716,201218077605934),(730,130855843766437),(734,4612172461618674303036),(740,1035953266741813289),(743,8449559153044570308740),(763,62871706577752443885592712),(765,1607840595865649193),(766,886396201694690895436865437737),(767,31435207625812043975131144),(768,10920940922624901677063),(769,125907236135081),(774,68916741666351189388239046),(775,7563957791726800871560),(777,1139547607808778304),(791,1751936540138848260),(792,1135044007576961088),(793,1769950938648330244),(794,1787965337157812228),(795,129756332138641),(796,1751958533056086060),(797,1823994134176776196),(798,1842008532686258180),(799,7748447747163028619411),(800,6937173413731375992851509940633687),(801,31435871731111196889497622),(802,130855239811245),(803,1769972931565568044),(804,3547445),(805,1860016886029533206),(806,14352044320389790793794),(809,3219725),(811,24483625863555102776827908),(812,139104597016685),(815,99135754586070623149162501),(817,3514649),(818,3547417),(821,3416349),(822,2793757),(823,3514653),(824,3547421),(825,15973490865),(827,8818611126460476784800),(828,127007553233065),(830,3252517),(833,20737351765),(836,10957658747848140128288),(837,3481897),(838,26296534901074886576562205),(839,3547433),(840,14499618272979467206722),(841,269902968788186869195566759980),(842,1783483730447679532),(843,1878068121400131634),(844,1819512527466643500),(845,1842030525603495980),(846,32038895664264827462058000),(847,139102180999341),(849,16711852233),(851,2531609),(852,3121461),(855,1950114167680049193),(856,1265541735216627743),(860,3547447),(861,22884302856),(862,139100301295668),(863,3350845),(864,3187007),(865,32038895686787773401235486),(866,32038895686789422668677150),(867,9187541525228378857685),(870,1031448573777617060),(871,11363649245956354228265),(872,139102180974737),(874,187470759501860),(875,2990417),(878,212949263467218831024366600196),(880,1387177409069375541),(881,3481929),(882,3514697),(883,382851052330197028),(884,80273342496875),(885,14610298737421724516418),(886,927853684699742248),(887,1026900988382969956),(888,262470492148165809933201719312),(890,900800198816596040),(893,27985092690),(894,1535796200598241340),(896,869299193499615293),(898,26297162157928486757777430),(900,4464580484184322654216),(901,3514711),(903,954843394345042004),(904,864771401797632064),(907,89464348038150891455676424),(908,3514721),(909,1134987379439861884),(912,15385071003414905397316),(913,2941225),(914,3481957),(917,136905573982409),(919,1540287703248609299),(923,1860034478551121942),(926,963850593599782998),(928,108211478896886720403791879),(929,3991983132392807325053001755908692344842821636),(930,819735405523927094),(931,1035908187637710950),(932,1008886589873487968),(933,810728206269186100),(936,9224227824150620070042),(940,113263389048848),(941,544994935452770340),(942,1026930674324283433),(943,3416445),(944,252559716987521837668862312452),(945,1121526064957112516),(947,6247244621162532862840330510475270),(955,12101519022650443767849),(960,139103590695108),(961,9335169511116435325048),(968,126041880375620437686001705),(972,1139548157161939118),(977,1139534412057477148),(978,27649114134),(988,954875284611965093),(993,16711999714),(994,711649014467035166),(1004,107598235332395619655786537),(1005,113263389483173),(1006,1035937876733272169),(1007,7932964725840985636894),(1008,136353267941496),(1009,4464575992129231691817),(1010,391843406701395990),(1011,1878056575655624777),(1012,4464580486932766097461),(1013,544992733543440434),(1014,626473226745202337639444160548),(1015,5839167543),(1016,864791189852430400),(1017,31435797993673398306619428),(1022,11437373174605322534943),(1035,130857253478605),(1043,2150190453584401461496005454520324),(1047,1031448023216267433),(1048,15101165703),(1056,1396220893684228149),(1060,463918596079820855),(1068,1387177408666705956),(1072,886458763716739078921877053478),(1074,15839584432),(1076,119998505561551667107905540),(1078,7379517371482253041727),(1080,8412616116501197168692),(1081,1099004218327802020),(1082,9298185943824139755625),(1083,824256599485046934),(1084,127008761110697),(1086,1116972980930379896),(1088,11400574283493642354724),(1095,15052993570294320373764),(1103,15385039467770274086965),(1110,3991977687542609296293890848450006720660520964),(1116,107598235323386772274356229),(1121,125358151663716),(1125,108203325431501441642864647),(1129,17613609726801645310645872814238875652),(1131,1842020080779714564),(1133,1540287703248683081),(1134,1540287703248683087),(1135,1139547059461750812),(1136,188022327517206),(1137,12953575596),(1138,3416421),(1139,227054990180374),(1140,154487222747158),(1141,391851652635869192),(1142,169328817659957),(1143,3383639),(1144,108202919607636519910301769),(1145,3383607),(1146,2547993),(1147,279253417023766550),(1148,2810137),(1149,154487222845462),(1150,188022327238678),(1151,1396149973036736534),(1152,11437373172956055117855),(1153,22817726549),(1154,56826191963905616159858828),(1155,136904701681761),(1156,7969952822025367494789),(1157,1387144422915194909),(1158,1387154319325175837),(1159,188022327394335),(1160,69520282076803788751044742),(1161,1067452076055625780),(1162,1067469668241670228),(1163,12953534641),(1164,8006697641899207491636),(1165,8006751685094735937600),(1166,12581143376865792696342),(1167,47834460635204),(1168,9150310206077084893214),(1169,855780697969049742),(1170,16980582616),(1171,16711876821),(1172,1099001468877209696),(1173,33249297426094277419122710),(1174,2548021),(1175,108202919607636520111628361),(1176,16779108542),(1177,1139544861512794276),(1178,107598235323379625314820132),(1179,3416405),(1180,1139544861513105604),(1181,9335178535360133603501),(1182,25692699239116720486719500),(1183,139104597409980),(1184,8412724170455587283040),(1185,1135034114992636076),(1186,153937466810376),(1187,954869236693827668),(1188,27917549576),(1189,169328482099236),(1190,136905640345652),(1191,139104060145843),(1192,139104663568468),(1193,139104663273524),(1194,262470492037476332793191841836),(1195,9335178535360133603504),(1196,15839133871),(1197,139103590285487),(1198,3088693),(1199,15503999174),(1200,15504023750),(1201,3416373),(1202,180871810433032),(1203,2793781),(1204,187470289715236),(1205,3136315825087020679204),(1206,31435797993682746101760036),(1207,186922681532467),(1208,3514709),(1209,139103590326429),(1210,3383655),(1211,2941285),(1212,1630405),(1213,139102180974761),(1214,23019036754),(1215,972888033584619529),(1216,972890232944361608),(1217,169330361204789),(1218,136905573966025),(1219,130855843733671),(1220,130855843782823),(1221,130855844028589),(1222,262468981064678267941168398340),(1223,7563957791725995540620),(1224,139100905971886),(1225,12581147876616525348872),(1226,1139536614974398628),(1227,1396149973036736550),(1228,139100905914525),(1229,9224471041622993944754),(1230,2150158270771006118234128973406212),(1231,9224471039422762541239),(1232,136905171460322),(1233,16711999678),(1234,89464348029142593159110694),(1235,15973351505),(1236,1071976021816303792),(1237,16711999551),(1238,267426484283635801780595769380),(1239,1099004218328064196),(1240,8412616123095850721344),(1241,869299193498804257),(1242,864791192402665526),(1243,16711983320),(1244,1121502422301589544),(1245,188022327517254),(1246,15973613741),(1247,136905573982421),(1248,16711868629),(1249,864791189852258327),(1250,1135037963283595468),(1251,13134568226422339821604),(1252,954868682508214356),(1253,100067437764742),(1254,130855776870576),(1255,16845750444),(1256,1031448573777313925),(1257,436896997308620808),(1258,15973613617),(1259,29058400264),(1260,1531279404348096585),(1261,22817710131),(1262,1531393203801333796),(1263,1265559329550417942),(1264,869298093920936096),(1265,1135037963283333292),(1266,12101519016052702871593),(1267,1261030437799772177),(1268,8412616116498780954676),(1269,84930876043463644256976904),(1270,8412616117598292582454),(1271,187470423957540),(1272,1026930671908069381),(1273,1139536065151484004),(1274,12101532526851584983081),(1275,1121513960731312182),(1276,9335151503865019850935),(1277,1261048030589878294),(1278,18791604256),(1279,851279296895164548),(1280,1139544861513105572),(1281,16980492493),(1282,153933574184968),(1283,900806792731754519),(1284,27985092676),(1285,92368641007625),(1286,1139536614974136484),(1287,11437445230550092947487),(1288,89464237222577360865640456),(1289,105563586043937),(1290,2287643984012358369288),(1291,2793753),(1292,1135044008248049704),(1293,13208332683068834390054),(1294,693322593513742443997657481224),(1295,153938137980950),(1296,2810165),(1297,139101174489269),(1298,76473782561670216896233653),(1299,391859901523484704),(1300,15839584464),(1301,134706147893431),(1302,238047824592932),(1303,46734747369494),(1304,18858287186),(1305,139103523577956),(1306,963849490866184201),(1307,1261038134985228295),(1308,1396151622304055327),(1309,47834460323862),(1310,10921215611965601529864),(1311,16980492478),(1312,118210385682465),(1313,10920927395334150496294),(1314,819741999438938135),(1315,1099004218328064201),(1316,1071983720074371111),(1317,154484940881956),(1318,238718270457511944),(1319,1099002567986733211),(1320,206716307038249),(1321,170978085085234),(1322,46733807845398),(1323,2398324448454615752712),(1324,118210922348574),(1325,8523404687681584226503),(1326,10920940906132697063462),(1327,13208364209916567248966),(1328,62870636662092569238446216),(1329,127008962560166),(1330,8523413684433733386406),(1331,5839167510),(1332,109960826789897),(1333,954849988260298775),(1334,1121531003228553238),(1335,102767107283366575700852800),(1336,207263780880406),(1337,1013428676904648840),(1338,1071983720276615343),(1339,13208620918393929523298),(1340,463918596079820822),(1341,1711436585125961788),(1342,188022327492627),(1343,102767107193236858792910900),(1344,75564874335441879278280861),(1345,1035937873579024425),(1346,1261048029985816593),(1347,15973769406),(1348,1071983718196297894),(1349,130856984846512),(1350,1067447680156934276),(1351,9150620954448621805607),(1352,62871559003799854343397511),(1353,16778772591),(1354,130856984895664),(1355,13208364209916567396390),(1356,4464580474287509880863),(1357,11437373174605322436639),(1358,869299194304913553),(1359,6494006103054195196039),(1360,139101174472878),(1361,9003074084491283169444),(1362,130857387729094),(1363,12618036865013211799574),(1364,9297978755151536250903),(1365,9261364533069014925476),(1366,9298185943824139460677),(1367,46733807845384),(1368,1878047778421571637),(1369,2150190453584585897409895756611588),(1370,1787965339640979460),(1371,1697904891965784086),(1372,9224218816401206665373),(1373,4464575992130506776617),(1374,75564874335441879613825181),(1375,71637267500358471861739718),(1376,106115690315806),(1377,153933775626259),(1378,136355482534008),(1379,1139547058858344568),(1380,103374594950228149008785430),(1381,382840056878202911),(1382,1261038134381240328),(1383,108202698242201285109932073),(1384,2924853),(1385,13208332683068297371689),(1386,15503827120),(1387,9335169528158865555576),(1388,14647975838707683164191),(1389,113263389442112),(1390,188022327492639),(1391,11437229051169969717255),(1392,62871559003799854209179781),(1393,869298093987987615),(1394,968386083561201796),(1395,1261055728781877256),(1396,1396149973036711967),(1397,869298093987987519),(1398,37480722140567033904218156),(1399,22817710147),(1400,139104597016749),(1401,139103590424749),(1402,869298093987979421),(1403,37480722203628425615786028),(1404,1639378441399271473),(1405,153934379614213),(1406,421967749342159459622661963987299036446724),(1407,1603340298196131876),(1408,1139542110049312935),(1409,20737335378),(1410,15385147564608570695757),(1411,6936846554941240811728777723265028),(1412,118210385412126),(1413,13208337187768711176199),(1414,3088741),(1415,8486529194685113376822),(1416,869298644079050780),(1417,66527433064456),(1418,544992732268199953),(1419,20737630312),(1420,18858582120),(1421,544992731664138248),(1422,138552894521374),(1423,11953868506667541897220),(1424,139104127295679),(1425,1139544859096899772),(1426,15503851696),(1427,13134568226422474448964),(1428,153934379614225),(1429,8412679160296561352741),(1430,139104060186805),(1431,19932323944),(1432,16980435134),(1433,178283314408939000453610389508),(1434,127008761372873),(1435,1319590975911280644),(1436,12101532530700077023273),(1437,99135754568059523376398344),(1438,47834460512288),(1439,153936527171616),(1440,12101532540045925842961),(1441,123159128408160),(1442,118211727753246),(1443,10920940921525859852293),(1444,93693780387184392930508809),(1445,28789964822),(1446,3837138962656105070600),(1447,262474118076930293647676858374),(1448,15503769766),(1449,68916741666347340694356100),(1450,138551350992993),(1451,869294795519344656),(1452,1396146124410372127),(1453,66527433064470),(1454,544992733207724063),(1455,544992734415757344),(1456,3088743),(1457,139104597156028),(1458,8523413684433464918150),(1459,127008761110703),(1460,153935319138335),(1461,972888033719287889),(1462,5030552625516973389041000359534712),(1463,117661570269270),(1464,116562058641492),(1465,1116998269093740641),(1466,15839371440),(1467,108202698242201285109817351),(1468,8782753830911025701930268279209992),(1469,186923084324932),(1470,1139547058992291960),(1471,125358754791454),(1472,815248850004713617),(1473,1121514517600829504),(1474,139104194502857),(1475,169337474687026),(1476,73752444949314404689027219),(1477,16711876789),(1478,16711950549),(1479,130855843651729),(1480,116561655931012),(1481,16778772655),(1482,963857187447693335),(1483,7674633752569565028492),(1484,1139528367764398166),(1485,16778649759),(1486,1026920227353051177),(1487,73753182891143744275939525),(1488,1396151622304153631),(1489,9335151502765642449052),(1490,11437445232199360462895),(1491,7121298999746992775313),(1492,215511728767022),(1493,7674638256168252850309),(1494,186923755413509),(1495,13208945174268498165798),(1496,15503728817),(1497,125908041703600),(1498,9335151505515361239240),(1499,13208364209916566986790),(1500,62870636653085369849487496),(1501,1099004218327867565),(1502,47834460512287),(1503,1099008066954502308),(1504,1121526065091354820),(1505,972895731307823254),(1506,9187455948035270967336),(1507,186923755413577),(1508,1121527164602982497),(1509,113945317250806005604073494),(1510,1035925232349929606),(1511,129757473218736),(1512,139103590547632),(1513,1540278906820018231),(1514,9335151506615074193608),(1515,3088695),(1516,20736901142),(1517,270245118056071190),(1518,436895897662758920),(1519,436895897662758934),(1520,73753182891143742128226472),(1521,206716306792489),(1522,139104194322604),(1523,12618969110134735167510),(1524,227054990114871),(1525,153933708501014),(1526,170979897286678),(1527,3210116308882340356127),(1528,382851052330197042),(1529,1139536614907257008),(1530,16979976351),(1531,3800466176181677662239),(1532,1387164214124494889),(1533,138546586148961),(1534,127008761307337),(1535,47834460323871),(1536,4464580473187864035364),(1537,972888033585143944),(1538,139104194404535),(1539,83021248921632),(1540,47834460594207),(1541,139105000005820),(1542,1396163717401862197),(1543,66527433515093),(1544,4464580470438883541014),(1545,16712114407),(1546,207263646523428),(1547,1067452079008948356),(1548,12618969110134936494111),(1549,1008919579919884409),(1550,963883583378350217),(1551,136905574064329),(1552,130857387704455),(1553,11437445230550093045801),(1554,1261024939570503688),(1555,1139536614974202029),(1556,1031442526463664276),(1557,12545173125541331902493),(1558,29058318344),(1559,1067469673342738564),(1560,89464348038150891925479432),(1561,235847324770326),(1562,227054990057510),(1563,954875284611965077),(1564,1099008066820259877),(1565,15976758415610691887133),(1566,13134550210374361653293),(1567,153937466695687),(1568,1012738319093439253098075930628),(1569,1035896090862026780),(1570,27985109077),(1571,139103724560543),(1572,1013423178742210624),(1573,10920940892388331913233),(1574,1135013221117165622),(1575,869283249305419806),(1576,869299194304921745),(1577,1134999473195065384),(1578,11363649248705133223965),(1579,1135006070264832052),(1580,1387164214929825837),(1581,123708480487454),(1582,1013428676904665284),(1583,1022421581300023446),(1584,864790092622602292),(1585,1040455772025577607),(1586,227056332455986),(1587,1387144422915153961),(1588,89464532510089730620424200),(1589,125351037239326),(1590,9334903781686459678748),(1591,824256599887757462),(1592,1139536056761974812),(1593,1139534414205222940),(1594,1139520663330553884),(1595,139103590449316),(1596,9335083949869669785764),(1597,1387137825308483613),(1598,1139537156407820316),(1599,15504023718),(1600,129756332417223),(1601,556753465871342752221904209435695251767302),(1602,9298190405637694103591),(1603,76473302878739515617616004),(1604,1099008066954502340),(1605,7600977391658164338740),(1606,927853685639266358),(1607,105015038804127),(1608,126457663291494),(1609,869283245211238428),(1610,130307497402559),(1611,113263389343796),(1612,13134568226422474448932),(1613,12819202207),(1614,139104261480629),(1615,1008911878036856928),(1616,864791192402862134),(1617,12483698857),(1618,837762450564874376),(1619,153937466613789),(1620,8301904127963743830046),(1621,544992735355199517),(1622,105015642783903),(1623,864770299802419233),(1624,1139533865389899934),(1625,13960085679),(1626,1139548158437171381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da65bc50115b5 0xbf44c88ca30b46 0x18142c5861d0842 0x340084cb98bd6) (w 0xe7265dc009001e 0x16a451f4cbd8102 0x33062808b42997f 0x2142661c6bd1055)) (q (w 0x16ca662c805054e 0x1bb2663c59b04a2 0x3464646ed801a 0x332619281f8991b) (w 0x2a2a654cca91071 0x7e2665c25b049e 0xcac6644ccd8c0e 0x100e1bd84028657))) (q (q (w 0x332607680f30e91 0xd7a667c2010309 0xbbc37e4cd1922e 0x3b443e46fd8916) (w 0x7942a84cd381e6 0x20c2d783f483cb 0x62450645af8c42 0x28362cf854e8313)) (q (w 0x1f8235dc6bb0919 0x2ae266ac4d9081a 0x1f8255cc1f9139e 0x336627a8cd789b2) (w 0x1e4a66dca170a79 0x52c5174cdd84b2 0x122c0a58cda99bf 0x33863da8cdb88e2)))) (q (q (q (w 0x91c671c5a50b6d 0x1ed2672c9910c36 0x24744ec4ce799be 0x3114359491d88e2) (w 0x30b6616870c99d3 0x14e429a802b185d 0x30be26c800e8057 0xf7a675c18d0735)) (q (w 0x136c3ce4ced8dc6 0x16340b64cef8296 0x303c151884299e3 0x15cc32d4cf38562) (w 0x339622d8ce499eb 0x66c1cf8b511199 0x338466c88ba99ef 0x91c5454ce1981e))) (q (q (w 0xe2c29b4cf98b46 0x13d43f04cfb8b0e 0x33fe0a08a2e99fb 0x216a680c4f90faa) (w 0x33cc60782ad19c2 0x340e156885a99c3 0x28ba682c5010fc1 0x341e23880e302ae)) (q (w 0x303c6818cf319c2 0x5245174ce18562 0x340e159881299e7 0xc1c684c5a313c5) (w 0x20c46454d0b85ee 0x1e72686c4d9185e 0x343440f4d0f99be 0x11c40718d0f0c4e))))) (q (q (q (q (w 0x20ac313881f081a 0x344e28585f89a23 0xaac4088d110bc2 0xacc4098627103e) (w 0x338460788291056 0x345628f87c29a23 0x204407184db1a1d 0x303c4148d110556)) (q (w 0x2042687c47119c2 0x303c41482ab167a 0x3384687881f02ae 0x303c67088291a06) (w 0x340e26b8c9699c3 0x412687c0590209 0x10dc04a4d1180aa 0x23b268bc3f707f6))) (q (q (w 0x2f641434d198d06 0x122c4b3890a9a37 0x347e18e8bee9a3b 0xa5c690c2230d89) (w 0x349631388d89a47 0x1ed219ec33d053d 0x11c46804d2799b2 0x34a627c87d49a03)) (q (w 0x340645d8d0101ba 0x189c607885b181e 0x34ae60788d910b6 0x1ed4696c139145d) (w 0x3742388cd91a5f 0x34c660784f90faa 0x210c699c2dd11d9 0x34d612d82a715c6)))) (q (q (q (w 0x1e4c69bc4530a11 0x34d409b815d1a73 0x24dc38a87030c92 0x34c445d84710916) (w 0x142269dcc0f19c2 0x243c0808d3d87a2 0x34ec3ea80dd0286 0x1be449b88ef0e2a)) (q (w 0x11c469888bb0916 0xa9c4214d31981e 0x5845818d349a77 0x335c6974b0388e2) (w 0x2c0c3ea80dd08e2 0x16ea581c25b0722 0x14f469d4d2f88be 0x19243328d35026e))) (q (q (w 0x34d6238848b0e06 0x14241cf805516d5 0x3740a1890f0202 0x23bc38a8d350faa) (w 0x132424586f9126e 0x34c44488b031176 0x303c238849d090a 0x299a581cce11a56)) (q (w 0xaac5814b6b81ba 0x34c60a081029a57 0x238269acc090f7d 0x34ee35288ef01c6) (w 0x34d61748d191a69 0x34ac69a8b6b0f81 0x20b269acce109f2 0x275c3814d3f8556)))))) (q (q (q (q (q (w 0x350635388ec93af 0x38c5174d438a7a 0x1efc06e8a2e9a8b 0x35261cf83f49a8f) (w 0x33a46064d4b80aa 0x353e37d86b29a9b 0x28bc2388349181a 0xd2607184711a32)) (q (w 0x1ff26a8c2ab108a 0x354442e4d5384ca 0x34d65818ce11a6a 0x35560a0831d11ed) (w 0x22ca6abc6271169 0x346441c4d598c4e 0x33846adc2e90c4e 0x34826aecd2b1a6a))) (q (q (w 0x35743f84d5f85da 0x35144224d2b9a56 0x22f442e81570556 0x2c0c2388d351a56) (w 0x29a581cb030566 0x353c14a4d2b811a 0x135c3f04d3588e2 0x353e26d8b029a8b)) (q (w 0x34122aac3c50aa9 0xc6a6aec59b170a 0xd0c51f43198632 0x138c682431b8b52) (w 0x136c68e87b48687 0x358619c8cb09a3b 0xbfc4cc8ca30585 0x79c65183689ac7)))) (q (q (q (w 0x1f846b2c5851ac6 0x96c5e84d6789c6 0x303c6a788ba9ad3 0x1f5406e8cfe9a9f) (w 0x303c27c88ba99ff 0x1f5406e8ce69ad7 0x303c2388d4f1ad6 0x283650681f899cf)) (q (w 0x353e60783431605 0x142421883d10cad 0x31640938015093e 0x19c447787150212) (w 0x1be449b86650c92 0x1ed4173848b0e06 0x55c67084711a9e 0x1f521e8cc0f19ce))) (q (q (w 0x303c1e886579812 0x339e6b388c487a3 0x5d46a7c4250a6d 0x35ae68285851acf) (w 0x122c3818649050e 0x1f5467387b505ce 0x11c41e888c51812 0xf466708b03181e)) (q (w 0x52c48586a70a79 0x347445d4ce784ca 0x216a6b6c26508e2 0x35be60783d1054e) (w 0x9646b8c3170e01 0x19243c98c0d11da 0x1ed438181490d72 0x58426d8a2f0916))))) (q (q (q (q (w 0x96607188bb08e2 0x96612c8b6b0fa9 0x210a100c20103d5 0x33845818d6f04b2) (w 0x96660783d110b6 0xd7a5b5c14d145d 0x4dc0aa831719ba 0x1ed41858b3d1a6a)) (q (w 0x210c13280e316d6 0xf4442d8259054e 0x2c0c6708c0f08e2 0x33760ba828484b3) (w 0xe9c4bec97d1375 0x25f61cf897c9377 0x35be27a84d71919 0x2c0c12c82ab1072))) (q (q (w 0x34c606e8d309ae7 0x14146bac4c70bf1 0x12141e58d731aef 0x2c0c12c85df093a) (w 0x20e460f88329ae7 0x32326bcc5df0556 0x2e146a38d7b8a02 0x20f40ab84710b36)) (q (w 0x35e415588330556 0x351e58182591ae6 0x5ac1fa804d0269 0x78421285af059a) (w 0x16ec30f831504ba 0x162c5c2899912f6 0x3446bd8b6308be 0x9f424e8b9b1476)))) (q (q (q (w 0x14fc0ab8505068e 0x18146bc8c090f7e 0x33846a382ab1066 0x2c0c12c85df1ae6) (w 0x2b6a0b5cce10692 0x141cd425989c6 0x66c259899503ca 0x7964a5829702ea)) (q (w 0xacc166c2ab0fe1 0x5f41bc896a8b5f 0x25ee4718cb08fe3 0x7c24cacaf311c5) (w 0x23cc1634b0386a6 0x177c5b18ada858f 0x244e291891299c3 0x2d926a3c6131025))) (q (q (w 0x5544f3403f807e 0x2d960a18a3a93cf 0x9542dd4d7381ba 0x35f64f3877a9af3) (w 0x25b26bfc1551651 0x1fc63f88d818b8a 0x2f0429a84d70f71 0x70c08247b98b0a)) (q (w 0xa44386894b0cca 0x38c13288e10d06 0x30b44704d8388e2 0x5f41bc87f09b0b) (w 0x30b66168aa68fe3 0x28ea201c3630805 0x1c942074d878272 0x362638186ff0c92))))))) (q (q (q (q (q (q (w 0x5f43f6857b0916 0xaa441d8d8b8c0a 0x36362ef84710fde 0x252c0ce81770d89) (w 0x1a0c14b82951a32 0x38c1328d7319d2 0x177c5b18c8c8d8b 0x364663d87669b1f)) (q (w 0x364e07087030c92 0x2a845b5848b0432 0xb646c782dd18da 0x11c40278af311c6) (w 0x36341548d958d8a 0x365e15487f69b1b 0x36362d78d8d0fde 0xabc6ccc2a91021))) (q (q (w 0x36346cec7ef1b37 0x31ac6538c709b1b 0x122c3818d890cca 0x367e238893f0af6) (w 0x36860be8683050d 0x367c16e82a91076 0xb646464d9f8bbe 0x177c5b182a911c6)) (q (w 0x369606e8d869b47 0x20e463684f90f7e 0x2bcc6d18c6d8552 0x367e6c687ef1b3e) (w 0x1ef43ce81391679 0x368e40f84f909b6 0x366c6cf8d8d055e 0x33a414b4d9f9b3e)))) (q (q (q (w 0x19726d3c0e304ca 0x361c3cd4c45988a 0x13e43dd80dd09b6 0x36346cf8d87900a) (w 0x168c5f24d8d8b5e 0x36a64cc83131b3f 0x9644cc833f05b1 0xcfe42986051816)) (q (w 0x169c2d4899919c1 0x359c3f64dab9792 0x1f0465b8d678b22 0x362c4298a6701ba) (w 0x1fe42ef84710c0a 0xa1a2d7c5af1b1a 0x16bc6a34d8b8c92 0xaa441f45af9b1a))) (q (q (w 0x2d244a54d8d81c6 0x196c35286b3020a 0x20fc1328c650d2e 0x15c415982a91016) (w 0xabc41284710ade 0x16bc34bc8571b1a 0x2d262ce85528b5f 0x14022839d07e9)) (q (w 0x1fb45908b3098cb 0x20f441d860502fa 0xaa423886c51b2a 0x1fbc3fb4d8d8bbe) (w 0x36342ad883a9b5b 0xaa46d686c51b2a 0x1b166ce85af0566 0x24dc4a585250919))))) (q (q (q (q (w 0x238438687070c92 0x1fe2246c47101c6 0x163419c4d3f9a7e 0x5f43f68d8d9662) (w 0x1fbc41682ab0ff2 0x351c30285df08e2 0x4240e482869b2b 0xaac33286490ff2)) (q (w 0x1fbc245882d0e06 0x338416e89911026 0x2f2450985a70b52 0x11c46ca88531b56) (w 0x7244eb4ce18b5e 0xcfc3f6848b1426 0x184c2c28813056a 0xb343fc855b10a6))) (q (q (w 0x1b143028ce110aa 0xb362d785df08e2 0xcfe41c84c51065 0x23bc08283d317a5) (w 0x1b1638186f90cca 0x252a670c6a70209 0x7166d38683038a 0x20e463684f51b1d)) (q (w 0xacc6c382a9038a 0x366a0e2c5af059a 0xb3415781c51b46 0x270c3628a6e838b) (w 0x159c3fc82ab105a 0x1b1642584710a46 0x1ee628f85df0f71 0x1214674868303c9)))) (q (q (q (w 0x99428f85df093a 0x214c24287b883cb 0x17e442884c50d8a 0x7142ef85af059a) (w 0xaac424882c8d8b 0x1b1442a85610ff2 0x71442884c51096 0x16bc2ef82cd0bf2)) (q (w 0x2c8c59841c58d2e 0x16be2ce85b8859b 0xb642d48aa115ad 0x179c57988e3147e) (w 0x147c2f38bb48b53 0x1b1611485528d2f 0x179c2998c870a71 0x2cc459085b28f73))) (q (q (w 0x14e2424cbb10b36 0x16ea1c9c3930326 0x245c1c587db08b2 0x22ca3edc5350a66) (w 0x28024e1c8050aca 0x174c3ed4a6f8bce 0x16142f38c0b03ce 0x2a8448b89588fb7)) (q (w 0x25662c28c0b05f2 0x1fd256bc6050b92 0x2022579c8210aca 0x1a5c4034ad795ae) (w 0x2e442994b218fba 0x147c5008585031a 0x1c4c088418d8bce 0x1ffc3ed88068e27)))))) (q (q (q (q (q (w 0x16145ba84e69403 0x2dd606e87d49647 0x32fa5c8c2ad1019 0x2ed6550830911c6) (w 0x31b61538d191085 0x2312643c05f1409 0x72c3c94cbf8bce 0x1bec32e8d7f1b0f)) (q (w 0x3743ea84f91176 0x369a533c47114ce 0x7145334d8f8346 0x36763f788429b2b) (w 0x36546d1c80d054e 0x364c2454d95838a 0x1b9a6c9c47116d6 0x1b9e238863302f6))) (q (q (w 0x186c30c817d0fd9 0x245c5f988c50c2a 0xc1441482f908e2 0x2a8410c8d931176) (w 0xc1418587b51052 0x3654468887b05ba 0x31b230cc1c51122 0x714182882905ba)) (q (w 0x7146ca8619101a 0x20cc3ed883a8c33 0x221c3ed88b298db 0x369e4248ad69b2b) (w 0x36ae607855f0382 0x1bd26d7c13706bd 0x36c60078009001a 0x32a607180dd1951)))) (q (q (q (w 0x2804424855715ad 0x2b5e42488229403 0xa9c6d9c8491079 0x303c2ab8ad7091a) (w 0x34d409b8aea9b6b 0x20840718265167a 0x18141538c0b18da 0x2804156825b1b6a)) (q (w 0x333c4764a01981e 0x36ac5004c6d9296 0x19ee33d8c6c9403 0x186224dc49b1049) (w 0xa9c41d4a019402 0x34d63538286999f 0x36ca56bc55715ad 0x369c1538ad71a32))) (q (q (w 0x207a56bcc0f0aae 0x20643ce8b6b19f2 0x11c40718d190fea 0xb74182830b1542) (w 0x367e6cf87f696d7 0x367c122895b199d 0x36ac5508ad716d6 0xc1417c830905ba)) (q (w 0x1fc2122c6191402 0xf4c48f46198ace 0x38c6078d8507ae 0x20ec0c6883c87af) (w 0x1c1c47047f1854e 0x1f9e07184710fce 0x22ea48fc1e7122d 0x13e43da82191b26))))) (q (q (q (q (w 0x1f5416e830b1542 0x233461680dd14ce 0x19430c88c50b52 0x20a443d88d108e2) (w 0x30b44664a019b46 0x38c3f388c50b52 0x210c5c8806508e2 0x9140e28a010542)) (q (w 0x1fc412283d70b53 0x15a42b18b210aba 0x16a460782450796 0x167456d4245890a) (w 0x14cc10384250b66 0x161428f853517c2 0x157c42988550bce 0x2d221ebc1c10aca))) (q (q (w 0x63442a45a9876e 0xf2c2b1855d10a6 0x2ac42928286831b 0x149638687070c92) (w 0x6361eb818d0ff1 0x331a3f3cd6304b1 0x20b45f287f18b1a 0x155c42a859b091a)) (q (w 0x303c1eb87f91026 0x123612281c510b6 0x19946538cb70f81 0x5d43d0870319f6) (w 0x302c3f687e70916 0x123442985e70b0a 0xf5c3fc881308e2 0x303c0c686051096)))) (q (q (q (w 0x91424281c510b6 0x123622c85ae831b 0x117c2d7c58b0b75 0x181c651848d15b6) (w 0x1f045de882c8fcf 0xc3c2cd8cb717ca 0x212c42a87e7196a 0x15942b185570ff2)) (q (w 0x714122885b181e 0x11642d847e7831a 0x79c0fc8adb0b3e 0xf8c3624a018b0a) (w 0x26442cf85b10b66 0x309c299838b1402 0x157c42588550a3e 0xf8e2c285eb0ad2))) (q (q (w 0x16ec58083ef1949 0x1574123884b0b66 0x302c42a899105fa 0x31dc29a85d30a3e) (w 0x16141f187f90316 0x216c60787e710a6 0x6342f581c5048a 0x7166c6816c831b)) (q (w 0xad2122c59b17c9 0x6341a381c5838a 0xf8c6ae8cfe87c7 0x1b521f1c18d08e2) (w 0xfbe63a848b05ce 0x127424284c70a0a 0x1b1640c818d08e2 0x2cc418d858d191d)))))))) (q (q (q (q (q (q (q (w 0x5f436246d582da 0xf8c44888190bf2 0xf8c0e288c487c7 0x21920e2c18d068e) (w 0xf8e122858d0412 0x2d42362c24d0b71 0x1f9e4de829b07d2 0x6341a383e30569)) (q (w 0x163410485b287c7 0x2f945f788429403 0x357418b87d51402 0x2982533c59b1662) (w 0xf8c0e2424d849a 0x2ff45c287e0838b 0x17342ef88910b36 0x2af40fc41c5838a))) (q (q (w 0x3584302834117ea 0x2e8c1f1c16d0b1a 0x14142ef849d090a 0x29860c68347056a) (w 0x156c558c4c51169 0x31ac0be840f07de 0x199432487251a62 0x15ec24587030dfe)) (q (w 0x177c23885f902da 0xfbe0e28a61031a 0x131415a83e309cd 0xfbc40c85f916c6) (w 0x6341a3849d090a 0x8cc4c443e38bbe 0x8ce0fc8cad053e 0xfbe238861b0fd9)))) (q (q (q (w 0x1422207c2dd1b41 0x1bcc04c88dd08aa 0x82413087070e2a 0x35c2dd86fb0dce) (w 0x104422f858b01c2 0x2fd428088c31476 0x21bc0ab8c090f9e 0x17e4263840f117e)) (q (w 0xd1c238849d090a 0x14140c682dd0bbe 0x1b9e2ad8c98881f 0x1b9a437cab11115) (w 0x1aac2bd89898e4a 0x29860be82870fda 0x21bc5308a331165 0x103c2fc85df0c0a))) (q (q (w 0xb742ef81c508e2 0xff4378440f87c6 0x310428484170dee 0x35fc57d812711ba) (w 0x199433888ef0e2a 0x122c38186f9126e 0x36a43ce8a2f01ae 0x205441282dd08e2)) (q (w 0x131440f818d02ae 0xad440c85df0bf2 0xd1c1f1840f1046 0xaea0e2c1c5031a) (w 0x2f921f1c18d068e 0x24fc2c6858b158a 0x7160e283e287fb 0xfb4207c2070b75))))) (q (q (q (q (w 0x2f0420bcbe10a6a 0x33ec27346f18a3e 0x24fc3f68da902ea 0x127424284c70c0a) (w 0x11c42f385f90b0a 0x307c6988c5a8def 0x19942f3818d0dee 0x1bde238848b0e06)) (q (w 0x2f042fc86f1173d 0x105c3b146f18a3e 0x21be0a587ac882f 0xd1c15a86f70389) (w 0x140ca46f7831a 0x33ec43b820d0376 0x28ec273887781a2 0x302c2428da91736))) (q (q (w 0x55c6b987bd1467 0x174c2ed818d103e 0x206415a8c1f082e 0x121437885f90dee) (w 0x16142f3818d068e 0x103c29a41c5838a 0x81c29a46f797c2 0x7141f14a6197c2)) (q (w 0x19940338108838b 0x18bc38180990c9e 0x8240c1848b04c2 0x117c2c585bb0fda) (w 0x1bb407080d716c6 0x1eec5fa85011476 0xd1c23886051ae6 0x1ffc2ef81570ff6)))) (q (q (q (w 0x19e40387f5031a 0x1eea04cc5df183d 0xad42e985db1466 0x17e420b81571ae6) (w 0x201403385850de2 0x20343ff85df0132 0x6341a38485038a 0x12742428d7480cf)) (q (w 0x177c03383cb0133 0x66c2a941c58a0a 0x181c5b381f887c7 0x52c4eb464f8ba6) (w 0x1940c68c711206 0x186623886188de3 0x1bc603381c50de2 0x1c0c3328cef0211))) (q (q (w 0x207c032818d14fe 0x71603381c50de2 0x302c2e98b9f0ec5 0x282378c5850bbe) (w 0x9c01280090892 0x9840ba85370736 0x16c42dd87ed0412 0x136c28a851703e6)) (q (w 0x11c424e8d7509ae 0x17e42c2818d068e 0x121437886150bbe 0x141435e40258796) (w 0xf2c24e84851aea 0x19c0e280250bbe 0x12742428d76804b 0x2012013c5df0796)))))) (q (q (q (q (q (w 0x942ef80271a26 0x129c591402580ce 0x14cc29a8a61005a 0x7162c285e70a3e) (w 0x2334253c4711375 0xf2c30c88c5038a 0x94414880d090a 0x30e414341c580ce)) (q (w 0xb9c24587030c92 0x302c2e984db0f6a 0x16142f3818d08e2 0x22b228bc619118a) (w 0x2efc4668561074e 0x5d40bb817b12ea 0x9a413387ed0df2 0x347430a848b0b8a))) (q (q (w 0x63443d88d108e2 0x186446285850bce 0x20340e288290a2e 0x154a012c067004a) (w 0x352424f40678536 0x17c0a98b4c838b 0x185632e8d7e8a2f 0x41a30cc5011b61)) (q (w 0x6940e848ad80ae 0x26ee1658314834b 0xa0219ec1b50679 0x2e424149d782ee) (w 0x2e613b899f05b6 0x24c04882370aa9 0x24e2ef8b628123 0x307a2aac55b0fb1)))) (q (q (q (w 0x17bc1c947d98bc2 0x26361b3898c8727 0x2b72519c1ff15d9 0xd8c1c24a7f88ee) (w 0x2ac62af8c30870b 0x330255cc2fb1571 0x36c6aa4abd89f2 0x246118809095af)) (q (w 0x15e2118c1a710c1 0x5f41e745798ab6 0x105e2f08416879f 0x15da430c559125d) (w 0xc2c685457786f2 0x2b760328b4c925f 0x272a576c2a50049 0xedc1c885a918ca))) (q (q (w 0x131c36a850308b2 0x1b5604985df0bf2 0x1274242831109b6 0x8ac4d48b509603) (w 0x131c36a8991045e 0x177c2fc859b1662 0x20ca36ac49d090a 0x1b5460f87a719b6)) (q (w 0x34540c685df1602 0x251603289448dab 0x2624d4c7030cca 0x1b541e585df1a26) (w 0x35ea04cc02515da 0x30243df8605196a 0x63236ac833031a 0x1fbc36a4b019a0e))))) (q (q (q (q (w 0x1e6236ac02515da 0x13e441c4b218676 0x30b406e87bf004e 0x1fbc41e847100ca) (w 0x20140a587a2804f 0xe9c0c68b01144e 0x1b5401388090fee 0x2892013c09915da)) (q (w 0xdcc55740998b0a 0x78421281c48dab 0x162c16e85bb0a4a 0x11c46bd809308be) (w 0x63460487bf02d6 0x359c6bd41c58556 0x18143df81c51076 0xaac40888331812))) (q (q (w 0x9c0c685df08e2 0x2c041a4881e838b 0x28960e287a3831a 0x131440c8ce718e5) (w 0x28940c685df0bf2 0x16942dc41c5838a 0xac40e24a2588b2 0x35bc26341c5804e)) (q (w 0x177c24e84850bf2 0x1e8a513c2ab0796 0xf4c0b547a38a0a 0x1aec37c88ef17a6) (w 0x38c238837913b2 0x20846738c7087a7 0x29e463e46bb831a 0x38c1e58ce703ca)))) (q (q (q (w 0x1aec3058cc3031a 0x289c0c683d30f46 0x4220e2c027038a 0x7120f2c15300c2) (w 0x1aaa013c0270562 0x1a2c1e741c59312 0x109412743d392ea 0xd046828a3f08be)) (q (w 0xff45338c090faa 0x6346838843093a 0xd0c3da46bb804e 0xd0e013818d05ce) (w 0xe7c2dd81e107f1 0x341424f845f0b16 0xf4423883430a4a 0x1aec2f388c5031a))) (q (q (w 0x22ec2648657004e 0x9c0c6849d090a 0x1414680818c83c3 0x9c414802503c2) (w 0xd0e2eb829e83c3 0x23141fe8d6b07dd 0x181462388cd0ab2 0x940c683d11052)) (q (w 0xfbe01381e11122 0x6340138d071ad9 0x11c41f78cfe87f3 0x20a41fc8843031a) (w 0x21e446643ef804e 0x17342f388c50ab2 0x22441fc884307de 0x63401283d103c2))))))) (q (q (q (q (q (q (w 0x309a012c0271052 0x79c60581f90ba6 0x7862d8822d1322 0x17ac1fe8c9d17c9) (w 0x946ce83d1861e 0x2c845984025804e 0x40a013c6050636 0x192c32d431b8296)) (q (w 0xfe60bd828487df 0x16a424682290371 0x7860f08bf28453 0x192e00282290011) (w 0x8a432bc04507e9 0x192c1ce8a5b0b52 0x24c30c422988b2 0xe763e38bf51322))) (q (q (w 0x1866598822f18fd 0x18144b98cb509cd 0x147c2d389a08c97 0x1aee26389248b4f) (w 0x13d4418800f1915 0x21e63ae87fe8f47 0x172440385571011 0x20142af88b492e7)) (q (w 0x1f7432589729313 0x303c18783391662 0x6341a382bb0572 0x268624280250be6) (w 0x201a122c30f0489 0x1d763ae88790ac6 0x94607824512e5 0x309c3278098848b)))) (q (q (q (w 0x782327c5eb0a3e 0x161432787dd08ce 0xae415d8c0f048a 0x942f9818d068e) (w 0x173430e41e19342 0xa6c2c68a010a9e 0x1814598859b0672 0x26442d185b0848b)) (q (w 0x18143258c0b08ce 0x18a40c6464b8b0a 0x8345f0464f804a 0xce243cc51f177e) (w 0x1f323f8cb310fe2 0x20e45c28d1f1982 0x158c2cd87f1110e 0x18a4607881f1166))) (q (q (w 0x2686012818d03c2 0x3c3e28bef0e95 0x13e464688310012 0x118c2c585b08e97) (w 0x13d418b87f10e96 0x7844d08b310b36 0x20842ab88228e97 0x25064a088b49343)) (q (w 0x6346078a018c52 0x3242513c74b004a 0x27cc27a855709ae 0x94607874b09ea) (w 0x16140ea474b944e 0x2af20eac1e10e96 0x11c432786051ace 0x329a4f9c74b0bce))))) (q (q (q (q (w 0x122c3818a278cca 0x1f3449f8da90f5a 0x16142f384710c9e 0x1f3252dc9f30e96) (w 0x296c32788391a3e 0x207a327c18d13e6 0x940c6864f0c52 0x3c1b88a6e8c9f)) (q (w 0x13d40ba8009001a 0x11c430287ed09ae 0x193c3a585850bce 0x16c42d08d028fdb) (w 0x208c2ae881908ce 0x16140ea864f0fda 0x7560128c0f0e96 0x32e45f284451921))) (q (q (w 0x1114461464f861e 0x193c2ab8cb917ca 0x1efa327c7f1061e 0x9c3e6474b804e) (w 0x634604874b1a0e 0x7840ea864f03aa 0x303c5008025181e 0x1eba013c025031a)) (q (w 0x256c4c8464f8aae 0x174c60582fd1946 0x9c0ea818b14de 0xa8c0ea402783c2) (w 0x155c44542fd83c2 0x157445f47ed8ac6 0x1f123f6c7ed1112 0xdb42a647f1801e)))) (q (q (q (w 0x20c4007800906e2 0x7842cd8cb909ea 0x310a4adc02703aa 0x182c26d8cdf0c9e) (w 0x634013850508e2 0x256c17e8b0f01c6 0xdc2012c025181e 0x636006800f0012)) (q (w 0x135c2e98c0b19ca 0x9c012818b14de 0x1e4a012c1e103aa 0x2e34443402780be) (w 0x78627087ac83ab 0x19417ec17d1499 0x23ee47d81028c9f 0x9a406b8bd90509))) (q (q (w 0x11e406b88fa92b7 0x23a6474810291f7 0x316414381830001 0x1e464b187908003) (w 0x147c2fc8585082d 0x280626e86ec93e7 0xb62526c2a91069 0x98c14f4a5b865e)) (q (w 0x1e462b2879094cf 0x1b32537c4d716e1 0x13743f04aed8a3e 0x2c8611581f89603) (w 0x32ea591cced0cc1 0x2dae2708b4989ba 0x225a000c2df0001 0xc6c50f87ad09c2)))))) (q (q (q (q (q (w 0x24a16fc02501c6 0xc5c16c8b43170e 0x196c4b188f3181a 0xb325c3c2650cba) (w 0xf425242cd976a 0xdaa5c8c0e9052e 0xe641ca800d001e 0x1641d488ea8733)) (q (w 0x22b607088ac8753 0x2a121d4c0e10751 0x13042fc4b9f82a6 0x29160718a449747) (w 0x325a5dec4050a05 0x2240504be189ba 0x3a60748ade8113 0x1b3a56fc5e7177d))) (q (q (w 0x258c5fc4bbf84ca 0x237e17388de97df 0x21a2fec9750bf9 0x17a42c2838f0a5a) (w 0x65e0cb828c8a5b 0x15ec49f82dd050d 0x1d5c324817d0eb6 0x1cda5f9c55f0bea)) (q (w 0xbac6904c278346 0x23cc4768c0d052e 0x40c32e865b12c6 0x1aca616c0e304ca) (w 0x310e1328c3997de 0x1fcc355868b1905 0x3a4072863308f6 0x5f42ad851d1886)))) (q (q (q (w 0xa0a072c1a304ca 0xc8418f869b05d6 0x197432d896317d2 0x7c2074c265194e) (w 0xa0a34dc3fd065e 0x88c0748323057e 0x258c4798c0d052e 0x994081865d0cb6)) (q (w 0x53434d884301c6 0x1ed43b487710d82 0x182c1a384e10c56 0x1ff2074c8d10bd2) (w 0xc8e13288df14a6 0x216c1918d050fa9 0x32c2191c4dd01d2 0x2c0234dc4dd1a0a))) (q (q (w 0xce42c6820906d2 0x210c34d85e907fa 0xc8e282849d0646 0x40a1b4c55716b5) (w 0xc845a743fd9a82 0x1cdc17582e11722 0xff447988ef17d2 0x1ec409e8ca70cb6)) (q (w 0x291413288c90fa2 0x155c46042e1851e 0x30b416e88c91816 0x38c0a68b5b07fa) (w 0x1b0604589228d37 0x9942af81a31821 0x237e2808a008ed3 0x13743028c0b1185))))) (q (q (q (q (w 0x294e26e8cb69247 0x25ee49f858d12f5 0x186c5c8c4010a05 0x30b60be875a9823) (w 0x1002623c33503e1 0xf12200c61b0412 0x5345ed4c65887e 0xada635c26501c6)) (q (w 0x23f41414c7184fa 0x197432d896311de 0x40a63ecbeb18e7 0x18543c94c7398e6) (w 0x21e62c288788c2b 0x309a645c0dd18e5 0x170c24f4c8f81ce 0x269611d89a49933))) (q (q (w 0x39c6068c330d6d 0x2a842d18c109867 0xbe448b8505093a 0x141424e85e912f6) (w 0x248c5f98c9092f7 0x13742f488df188e 0x1a6c6464c478a02 0x18141a382a71692)) (q (w 0x140426e812b09c2 0x3a44bd82cd188e 0x29c42fa40e98bd2 0x38c3b4469b81ce) (w 0x1f040a18c8a94e3 0x2cc41704c4785ba 0x30cc1eb8557062e 0x16845f2882d1956)))) (q (q (q (w 0x138442987a115b6 0x311c49f8c0b0b1a 0x181413e85e90f82 0x18a426e8cb709ba) (w 0x1d32074c32301d2 0x2d6a170c11f191e 0x323c3d243238286 0x168c24e8c1087af)) (q (w 0x1f0417087f9048e 0x23bc5f342e19322 0x17d43ab874d0d72 0x204c28282e097cf) (w 0x304621c85b085c3 0x137456d85850b46 0x204c4c882e110a6 0x2f9e2b28be685c3))) (q (q (w 0x2cc4115861b10c9 0x204c4c882e110aa 0x214c073836885c3 0x154a1b4c6051816) (w 0x10e45f387f9130e 0x21545988317087e 0x214c56d85a106d2 0x181407382e11816)) (q (w 0x13843d0813d09ba 0x358441642e18f82 0x25ec409830f05c2 0x18a40748505093a) (w 0x14041828c9685c3 0x1b6458f850886d3 0x149c3a08a1b1906 0x239447789750e32))))))))) (q (q (q (q (q (q (q (q (w 0x1d540bf86b90d1e 0x1d6c3ab874f0e9a 0xa3c02781a3023e 0x1d12293c51d0aae) (w 0xab446f85270542 0x325c0078009029e 0x15ec3ac800d1922 0x24fc0e589231692)) (q (w 0x1374166850106d2 0x53e27085e9004a 0x279a1b4cbcb0be9 0x126429d452781c6) (w 0xb84074814e8933 0x53e31482e114a6 0xb3440683d71199 0x210c07385e9055a))) (q (q (w 0x23bc60c42e187a2 0x196c16f43d791e6 0x210c3ea850507ae 0xb7e42d882907a2) (w 0x1d065f4865b1a61 0x1f5409e82e105bd 0x3a441484e10f6a 0x137468240e9829e)) (q (w 0x238a074c0e9029e 0x140a0a7cb0319e2 0x16da16fc505093a 0x16e2170c58d0412) (w 0xc546d483450456 0x10e416c82cb05c2 0x1e7a170c2df0b42 0xad218ac82d05ce)))) (q (q (q (w 0xb7c16c833912f6 0x25ec170816d0b1a 0xb444cd475981d2 0x91c0eb834516a2) (w 0xaac2fc85b90926 0x10e41708c0b0eb2 0xb7c2d082d9087e 0x25ec07486050bd2)) (q (w 0x7b40f7834485a3 0x28040728d7a83db 0x2c0c49182b30552 0x1dc40628c91192e) (w 0xb3431585010ed6 0x17cc2f4860b068e 0x130c12740c589ba 0x23c428486f50896))) (q (q (w 0x1a9435689750e32 0x127428e855b0d9e 0x1ee446140e58b2e 0xb9c2ee826301ca) (w 0xdbc1b5837102a2 0x345a48c910dda 0x28fc529800f0012 0x18142f48b310a02)) (q (w 0x9ea072c4e109ba 0x32320f7c33b0682 0xb9c07282ab18d6 0x7bc2708b49196e) (w 0x341b8836f0bba 0x3c30285e90012 0x140464b84dd0a02 0xb4407484dd018a))))) (q (q (q (q (w 0x5f42fd86e6818b 0x23bc47e40e584ca 0x9ee03289d283df 0x20ea0f7c1ef0cb5) (w 0x2fdc41942d18552 0x2f645fc42df8f7e 0x2c8c08442e1829a 0x16cc21d80088677)) (q (w 0xc241ac81950b76 0x14cc29b85d31816 0x161426e85f9092a 0x1c8c50843098bd2) (w 0x34d408443459436 0xf7a249c2e70877 0x12a450f45fb92ca 0x1b1a254c26505ce))) (q (q (w 0x17a4391c5f90b0a 0x125c00281968eb3 0x17a411789910372 0x125e07188e8832f) (w 0xabc2708a13074e 0xf5c32d8a1e8ed7 0x184c4c2876b073a 0xe762f482af01c6)) (q (w 0x65c5a8843f1401 0x1f0c2fc8b310bb6 0xa3c2f4830f1012 0x2cc416c8c908ed7) (w 0x1dc418b8be88ee3 0x1dac03281070cb6 0x38c2708a1309ba 0x125429b476b855e)))) (q (q (q (w 0x161460585f90512 0x36c23b8c6050bd2 0x176c0cb8553087e 0x1f0c2fc8b310b36) (w 0xc3c26e876b1116 0xe7414785e9130a 0x35ec16f439d8ee2 0x2d4216fc2a50fee)) (q (w 0x274c2ed839f032e 0x1f0c2fc8b310e96 0x1fdc41e883300ca 0x1dc41ce82df054a) (w 0x17a426e830f130a 0x41c4f58a14832f 0x3a40cb80c485bf 0xe761578612832f))) (q (q (w 0x3a40cb82b10189 0xb7458b8286818b 0x2a74643878a81d3 0x1f343ab832d0cca) (w 0x3a415b8cab0bea 0x270c0be84e10f5a 0x207c45d88051166 0xa1a074c4d3018a)) (q (w 0x18c384419795a2 0x1174443878b074e 0x16942db844b08b2 0x22d44c484dd1686) (w 0x17a443c83591542 0x36ba384c8050b0a 0x1943e68109065a 0x1d5c33282b71956)))))) (q (q (q (q (q (w 0x365448f85690bea 0x1eb440285230e12 0x338a384c8bb09c2 0xbe617c8aa1122e) (w 0x31407484d30e11 0x137455e8d6081d3 0x1d2e3fe87cc8e13 0x10062d0840117c9)) (q (w 0x100441c82651801 0x5f426e82dd1686 0x1d2a3b5c0c5103e 0xa0435288f30a02) (w 0x2d0c41c82e704ca 0x163427087090f5a 0x270c0be876b127e 0x20142f4849d1166))) (q (q (w 0x31442884dd103e 0x1f3411d868c8e97 0x168421c85010b6e 0x1eb45a184011072) (w 0x1d2c2c28c0b09c2 0x22ec428860509ba 0x3a607480c5103e 0x3a2346c06515cd)) (q (w 0x2aec41c40e989a6 0x17a416682a1116a 0x286a3a5c8b3100a 0x2f9415c476b8346) (w 0xc3c3a58b430b42 0x31407488bb09ba 0x1dc616181f88e97 0x13745a184990322)))) (q (q (q (w 0x247c0f385d30bae 0x16142f483051816 0x126622e878a83cf 0xd4411d82410b6e) (w 0xc7454d88f30d92 0x68c28087cd0276 0x186420088b51072 0xb744c88b430b46)) (q (w 0x79c42884dd127e 0x20143d6874b0b0a 0x3a427080c50bd2 0x5fc1be852a81d3) (w 0x3a20f3c5670277 0x123444340e989a6 0x186645985631282 0x1eb465585010f99))) (q (q (w 0x13745a1861909c2 0x22ec07480c504b6 0x1004578474b818a 0x20e2384c5e90e12) (w 0x207c38482e71a86 0x1c26428814b093a 0x20e4071814b16b5 0xc3e2d0830f17ca)) (q (w 0x186444381d70b51 0x1c2418785631282 0x137427087ad1686 0x3a4459874b10a2) (w 0x2d0a074c0c51176 0x328c3b8430f89ba 0x16142e986070312 0x96c1618aa08b53))))) (q (q (q (q (w 0xc3c2d08c108587 0x134c06280e90b0a 0x236c2e188f081d3 0x38c32146078b2e) (w 0x1862321c1a30c33 0x2b9a30cc1a3074e 0x22d2384cbe90cb6 0x2e1c081474b8346)) (q (w 0x25123b8c0e30296 0x9940be87b99496 0xacc402839d103e 0x20e23fec8511166) (w 0x3a442887fd0552 0x10fc2a947fd818a 0x66c0d188b50b3a 0x314071806505be))) (q (q (w 0x3a43b8881e91bf 0x20141588923818a 0xc3c074814b11be 0x237e06284e10f5a) (w 0x25960a5817d0925 0x1944b282a5103d 0x237c41c82ab100a 0x1eb445980e90ffa)) (q (w 0x31444380c509c2 0xc261ce83088ffb 0xc242d482c31815 0xb0e2c28851061e) (w 0x19429b81750925 0x207c2fc84950296 0x1eb440282c30b0a 0x17e2184c5e909c2)))) (q (q (q (w 0xb7c0d188b50d8e 0x20e40a5806501c6 0x13843d68309054a 0x161444385e9100a) (w 0x31407487fd0586 0x1dc4158881e85bf 0x20e46b283098f5a 0xb0c16f82ab061e)) (q (w 0xb7e3fe80c501d2 0xe7626185e90bf1 0x78216fc0e905be 0xac441c88511246) (w 0x159c40282ab0566 0x78616f80e9018a 0x20142b087231169 0xb0c45946c78bd2))) (q (q (w 0x1b1c6b2830e8587 0xaac41c82c30612 0x3140f088b30d8e 0x221a0f0c2df01d2) (w 0x3a406281e1073a 0x3a618e8740818b 0x1872062c4d30189 0x5f43ad857b1606)) (q (w 0x47a0f0c8010c0a 0xa8441a876b16c2 0xb3444d81e11036 0x78606280251002) (w 0x218441a85971455 0x24043e442c38ed6 0x28ac18b8335106a 0xb0c44d859b1662))))))) (q (q (q (q (q (q (w 0x1d5c3a686b912ea 0x20040f0895317c6 0x12920f0c0c5004a 0x1d34161c8ef01c6) (w 0x1f22184c5f505bf 0x165c51f83350d36 0x17d43a6897510c2 0xe9c2b180c5004a)) (q (w 0xe74424889a873b 0x21340f082a7106a 0x78601280c50c52 0x2c0c16c809316e1) (w 0x1aea1cec8a1029e 0x78434dc8a1093a 0x3144418899112e 0x13d453741e1804a))) (q (q (w 0x31401281e10d8f 0x1c8e2c685b683c3 0xad23a0c5c7154d 0xe7c564476b84fa) (w 0x196c2a988f311de 0x285408387718336 0xa9440d47fd81c6 0x248e302895891bf)) (q (w 0x3140f08629109a 0x158430c4953804a 0x225c4a9869a8c33 0x255a34dc025018a) (w 0x213448a825b0c0a 0x179c291860b0c52 0x254c15988a092a7 0x29bc22d83b492a7)))) (q (q (q (w 0x314012860b122a 0x78634d81e10a46 0x226c4008abb1131 0xed606280251092) (w 0x1e1c14f80d113cd 0x140c54b81cb0336 0x1d5c3a6866512ea 0x165c5f985d10bea)) (q (w 0xa845818a3f1036 0xed441a8a5b065e 0x12742b288491136 0x31444c8801112e) (w 0x94062839d004a 0x8a61148b70873b 0x7c64ca81f10fb5 0x1b121cec1e1073a))) (q (q (w 0x38c3f243b58b46 0x31440081a30ba3 0x10641c1469b804a 0x1c9436985550dce) (w 0xa1c4ad86ab0c5e 0x1ea44b2805700b6 0x31443182dd1b52 0x5f40f083cb004a)) (q (w 0xce416c8b708d8b 0x1b140b680930b1a 0x1a6c41a82a51036 0x31444c884d1002) (w 0x2e14114469b804a 0x1a6c44d82450b36 0x784450892502ae 0xe7442688970c52))))) (q (q (q (q (w 0x2dc2114c0c5004a 0x12742818c7310ee 0x176c0f982dd1036 0x27cc20b8da90802) (w 0x192c2c28c0b056a 0x181449281570452 0x213431489511142 0x9444b81e1073a)) (q (w 0xb743f54229818a 0xfdc0168b52873b 0x4dc083805503c6 0xc5c0cd839d06be) (w 0xb7c6068297073e 0x1ae433284c901c6 0x9942ab85f50eae 0x212440d88351136))) (q (q (w 0x228415682a704b6 0x226411481e1093a 0x8a41598025018a 0x314012889712a6) (w 0x1a940fb439d8452 0x8bc1f883d703c6 0x2fd451f85b90f92 0xbfc4cc8ca30b46)) (q (w 0x12a43d4826505ba 0xaac41a80e3124a 0x22840f082b11036 0x8a41ce884d0c52) (w 0x7860628025112e 0x2dc428080e90f91 0xaac41a81e10126 0x213431482291142)))) (q (q (q (w 0x3140128897073a 0x31606280250d8e 0x7a074c5011921 0x14f200fc0a50422) (w 0xd9c24f41e1829a 0xdc463c41f786ca 0x340048399001e 0x8ec575421189ba)) (q (w 0xbfe2cb88608453 0x235a1b2c17d050d 0x2cc4464436780b6 0x18ec5d28000873b) (w 0x15b443088c88003 0x1a441128ba887af 0x8961eb88611436 0xfd21ebc3a705bd))) (q (q (w 0x165c47843f1871e 0x1cdc2a084a48803 0x155c429449f91de 0x158c425453d90aa) (w 0xe9c4fa454190a6 0xfec02383f28d23 0x1b16079829e8d37 0x1f9622c845f0011)) (q (w 0x29f232fc05d0cbd 0x1cbc0d5486188f2 0xc943a841ab874e 0x760bf801c864b) (w 0x6aa362c1b70d89 0x7e20d5c8ef12ea 0x18245b3854d0c8a 0x166c5d886210ba6)))))) (q (q (q (q (q (w 0x188c45b4645865e 0xcbc1ce88d509e2 0x215a1cec83f1156 0x13c445b47518c52) (w 0x22ac1ce875110ef 0x1d461528824873b 0x17e246bc00f06d9 0x171c4b648f19826)) (q (w 0x5f42b383790fe6 0x254468a88c092a3 0x12f425b888d113a 0x15bc155880b11e2) (w 0x22ac41f8751107e 0x1d441ce88d08ea3 0xc4c0b6439d9192 0x3c37443138b26))) (q (q (w 0xce416c800d0012 0x30ac3d984e30626 0x42432e8963126e 0x15bc4a880651182) (w 0xc4e31388d502ae 0x2234374c4bd1249 0xc4e31388d50626 0x215c18989c11139)) (q (w 0xa94154880b104a 0x2fec46843138556 0x1d4641f88ab0626 0x202c6058c2d1181) (w 0xa841538b03104a 0x1d44302862910ae 0x22ac2b5831311a2 0x412189c39d107e)))) (q (q (q (w 0xc4c43b439d80ca 0xaa442b43139156 0x1ece2ce8aa48ea3 0x2bfa43bc9830915) (w 0x156c0be833112ee 0x674469456d8ada 0x254e20e807891a7 0xf1a4abcc990865)) (q (w 0x6e21e3c4b109fa 0x25b62a7854d00a6 0xbbc14186a90c21 0x25de06288948d53) (w 0x1fd24bdc5c70df5 0x4e45898065054e 0x260e40c87bd0f3a 0x20724c3c053053d))) (q (q (w 0x29ba4cdc81b004a 0x314269889509de 0x27ce27b87c893d7 0x1f6a4fac379164d) (w 0x22a445385e710f2 0x2f8c2af8565110a 0x200c33187550bea 0x97c5e84879804a)) (q (w 0x287e2b288a71437 0x1d61ac807504a5 0x19444284691435 0x21e4084805f0f12) (w 0x200c15488af0542 0x286e4f58025054e 0x17d2440c88117f1 0x11a450f8a4b982a))))) (q (q (q (q (w 0x17c3c48065110a 0xaa445788790212 0xa9c50d8b2b1006 0x27ac01282a1103a) (w 0xb744ed87ea88d3 0x179c03a887986be 0x1d3c49b8c151656 0x5243c481370bea)) (q (w 0x11b450f4075804a 0xcb415488af00ea 0x52409c87890f96 0xa9c40184db0f56) (w 0x27ac01282a1103a 0x1614453407588d2 0x11a250dc56508d3 0xa9c401874f0f22))) (q (q (w 0x1d42bd82a1103a 0x286c2fa89eb004a 0x27ac01282a71006 0xaa4457407580ea) (w 0x1d64f5802500ea 0x258c49b89db17f1 0x351250dc65d0f23 0x287e03a82a909de)) (q (w 0x2c4c09c84f70f9d 0x14342484a538f5e 0x27a40be8a4a94fb 0x1945294a7d94fa) (w 0x2f1a529ca7d1112 0x294c3ff88070a1a 0xa9c4f582a10eba 0x29f2286c4db143e)))) (q (q (q (w 0x143437688c30542 0x287c3ae89eb09ae 0x29a43ff450d854e 0x260a505cb131416) (w 0x340c40c856909ee 0xa8426d8a1f0fea 0x94c3b94983854e 0x3ac13b8139027e)) (q (w 0x7440cd8039053e 0x19941478b13020a 0xe611d85f50eae 0xd7c01c825f14d1) (w 0x171c23a87eb05ba 0x24dc0bd8aef0916 0x2cbc2fa874f182a 0x19f417581848073))) (q (q (w 0x171c23986eb0fd6 0x1244245837b06ea 0x17d43a78c15126e 0x1e6c3ff87fb085e) (w 0x4e43e341858dda 0x199408280650f4e 0x94e2fa8b5b0eae 0x36c21bac0d101ea)) (q (w 0x614589806509de 0xc4c29184d71306 0x143426d8075051e 0x27ac50f8025054e) (w 0x164c55187d08cfb 0xa3c075832b1616 0x100a075c32d0bce 0x36463a8cbb085e)))))))) (q (q (q (q (q (q (q (w 0x11cc33e80eb0272 0x122c05783730b86 0x5d40bd8aef0922 0x1d3460a893712ea) (w 0xcb42fa82530e9e 0x14140c283750072 0x287c03a828f0626 0x143426d84d70a46)) (q (w 0x260c4f58025054e 0x3ae34b87dc8073 0xe409b81671415 0xa9c242850d01d6) (w 0x309201cc9eb143e 0x2b9462e40eb80be 0x34007800906d6 0xe427784d70972))) (q (q (w 0x209c0e7403980ea 0x22bc2b288a680eb 0x945b841859006 0x13cc07c425396de) (w 0x12e625c8c5c86eb 0x13921bac3750961 0x95c05444db8c0a 0xcc1bf450d88d6)) (q (w 0x19f65d681030212 0x31fa34bc167014d 0x275a3b9c96100a6 0x644c6498385da) (w 0x424248848b0066 0x18a438849d78206 0x20dc012883493d7 0x18c34481d29417)))) (q (q (q (w 0x4ec41340638482 0x1a9438f823d0d9e 0x4ee2ac851d0d0a 0x4ea0e9c2ab1001) (w 0x2004032834511ce 0x227443182e90556 0x226436388a3074e 0x1b1e154884c8d13)) (q (w 0xe9c47546898d12 0x1a2634488de8e3f 0x374473c4f90f91 0x95c2dc46898d12) (w 0x18c3c3859b08da 0xce442682e90282 0x5f42b38317065e 0x228c4d184f90f92))) (q (q (w 0xaac40088df018a 0x18e44c86891136 0x12741e58c131ae9 0xbfc31046899136) (w 0x34409d834312ea 0x314451871f05d2 0xd04154884d02ae 0x274c1a287c90336)) (q (w 0xa9440d81d300ca 0x18c44b8689074e 0x18e44c889d10c6 0x258c477890d154d) (w 0x4ee18d865d0cb6 0x27620e9cb9d1005 0x325a17fc9510b86 0x31440e434389f6))))) (q (q (q (q (w 0x14e460b8762868b 0xb1c32346898bc2 0xb1e1d9898d0db6 0x1cec14b826b0c8d) (w 0x303c16385991616 0xb1e3ab86b90e9a 0xa4c01b80ad0db9 0x8c41138ab10532)) (q (w 0xb1c34786b90346 0x8c62c28ade815b 0x10cc149c3a307b1 0xece23a848a858f) (w 0x11ea1ecc6d90705 0x60c4b188e5138e 0x1a941e986aa8b33 0x28845e943d384ca))) (q (q (w 0x5f44f782fe8db7 0x1cee0a98b288dbb 0x276246fc1430205 0x24362388945142e) (w 0x279a4e3c0c511b1 0x13d45b849ef81b6 0x22250fc4d909aa 0x1b6c4764a2180d6)) (q (w 0xbbc5f846db88e2 0x29f60be895a94a7 0x24dc4728935090d 0x17402c81aa890f) (w 0x24d61e087b28357 0x26b60d1851d1359 0x1ee2249c14b0925 0xe3c2e747b984ca)))) (q (q (q (w 0x2a421e809e9537 0x2a6e54d8086887b 0x41a551c7e507f5 0x16602c81a907de) (w 0x252a552c3210ec1 0x19438b4ad1962e 0x1941868a108e2f 0x284626f8008861b)) (q (w 0x1fca56fc14d16b5 0x17c45c447f38a3a 0x2b9e177828695cb 0x234a572c47f15c9) (w 0x12fc62e4aef85c6 0x18e4137862e95e3 0x7d2137c3830da6 0x348c14a4aff8ad2))) (q (q (w 0xe1e20983869617 0x32223f9c17d0fe5 0x8c62f3823119d6 0x1bf2259c5e10965) (w 0x1aa237ec5c10b8e 0x2c5e37e8a530b7e 0x2c7e38e8c3b0e29 0x1941c2c41b0709)) (q (w 0x49c24880af00ae 0x25c40818afb0212 0x32fa20dc6630cde 0x163c6974b238bbe) (w 0x2ca620284ea964f 0x2cbe21c8421192d 0x20aa5a4c237012d 0x2d4e4e0881d018a)))))) (q (q (q (q (q (w 0x164c19c82d9192d 0x158456e45918b22 0x14dc40c823b02ea 0x208c09e86e90b76) (w 0x10942718bc10f3a 0x13fc59787bd192e 0x1fd4278881f05b2 0x164640885910556)) (q (w 0xdcc56ec06517b9 0x1fd440d88190a6e 0x266c37488110556 0x2e1e0e082b496cf) (w 0xe6c02a80051221 0x147c1b9842517ba 0x2e1c3fa81890a6e 0x1ba440d89bb0412))) (q (q (w 0x5b45b3828f0242 0x6264158b531336 0x62416c8d4f192d 0x20ac0b68b031056) (w 0x244627183428313 0x2d4c4cd81890f3a 0x8d40fc41899056 0xad40ed85ba96cf)) (q (w 0x2a844dd8591051e 0x8341a184e3165e 0x2d4c4cd816d0312 0x7ca0c4c9131056) (w 0xd0c27181891606 0x2d4c4cd891302da 0x4c440f41899056 0x2d4c4cd894d0312)))) (q (q (q (w 0x253409841899056 0x7ce4158b531336 0x1ef2106c4230685 0xc5c4088acb09fe) (w 0x2d4c4cd81571036 0x7cc40f88131056 0x2b743ce45918556 0x1ba4488881913d2)) (q (w 0x20ac5a9899b1036 0x1fd40f9881f0312 0x7ce415814f0b22 0xd0c2c8cb030125) (w 0x24464158b531336 0x36c3fa82ab1021 0xde45578bdf00ca 0x204c0a381891042))) (q (q (w 0x207c27f87bd1222 0x206c415899b09e2 0x24c4cc879d16a6 0x266c37488190686) (w 0x28fc2d1882b16a6 0x6ea0a3c82b03e6 0x11942d74189800a 0x32e00280ca83e7)) (q (w 0xd7c11d8c311b35 0x244625d89248b5f 0x1ef2489c1391599 0x266e18b8335141e) (w 0x18324ddc4bb136d 0x2d9a306c3f3084a 0xb2c2dd85b90426 0x2d9e1998b9296a7))))) (q (q (q (q (w 0xd7a105ca870415 0x13d46864b8785ee 0x2ec459785b89713 0x117c64b4b2f8b36) (w 0x168c5c34b9388b2 0x266c3bd862104be 0x1c3432d86b913ce 0x207c07188e10e6e)) (q (w 0x2064351881b0346 0x2e2459788230c32 0xacc3fa8d9b103a 0x2c9c4e74ba59052) (w 0xe442dc8c970b46 0x35f25e5c609122e 0x2e9439b81630cb6 0x68c40c8b931796))) (q (q (w 0x207c59788230c32 0x366c3fa80e31712 0x2cbe414881d0566 0x17e42b084bd1031) (w 0x20842e285e10a8a 0x166c41180cf16b2 0x23cc4ba86210b2e 0x279c50a865b062e)) (q (w 0x1ef43bd80db00be 0x207c09b815b02c6 0x2e264148b2f09e2 0x166c41185610b5d) (w 0x1a2c31085a305ee 0x27ec50a8661062e 0x13c440f814300ca 0x2cbc27f87bd01b6)))) (q (q (q (w 0x33a2d7cb891052 0x23cc4ba899b1526 0x2a465e83fa9337 0x15412f846b15c2) (w 0x196c4f381070ef6 0x208c2f088211336 0x12f44e088f10bf2 0x50c5c485af1032)) (q (w 0x1ef406d84f1103e 0x16be4148b2f09fe 0x8362cd8bb10419 0x2d041d5801b0c75) (w 0x7ec34e85470d32 0x1c5c0e885c504da 0x25d434586e3052e 0x198418f832111e6))) (q (q (w 0x27ec2b08a150cb6 0x172c395881900ca 0x205406d81a30b5e 0x8344118347104a) (w 0x207c27f87bd0286 0x366c4148b2f09e2 0xacc3fa426d9052 0x9b6414826d0b5f)) (q (w 0x28dc06f81a107dd 0x270441441a18b8e 0xdcc60189e88d3b 0x35fc24880550ef6) (w 0x266c32d86f90212 0x17e42e585e11042 0x1fd46cd869d1036 0x9b43ce814d0566))))))) (q (q (w 0x83441184f1103e 0x68459b469d9052 0x1a2c245818708ea 0xdec32e8661126e) (w 0x2b742b0810906f2 0x12dc40c881b00ca 0x208c0d1869d097a 0x366c3fa814d041a)) (w 0x2054278881f0566 0x61e136879d1052 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,28320028682343657189770627135904773739536898375684),(1,1805979735667294212),(4,13826097285),(6,13826097287),(7,13826097299),(8,702641815212294172),(14,130869946521853812946305029),(15,515044718533180521813973803150),(18,16979255381),(19,1116971880478482441),(21,73752924623208216073109653),(23,59243416400319521383055493),(28,139103321989303),(31,591805162583386717836973244550),(37,113260906021007),(39,1491011),(44,31132533327436932286955527),(49,75264044941172009836642377),(51,1071983718196306103),(58,3300654586388159899672982579534833490765873156),(62,138552291197052),(65,126458200121478),(67,8449581680390569533588),(68,62870046294216368882516103),(72,69823804974946434722029711),(73,139104932700348),(74,1035945575865442438),(76,9335178535359664111797),(86,802292865091793131074211238308153687567997387697980211800558720555079637412397060),(87,186922681163795),(89,75264155684704446714396840),(91,1031442526463713481),(92,5071206583964293841118646878298295),(94,235847391821832),(98,2072663),(101,810733704834072711),(102,116560313417877),(103,13208364209366676987945),(114,3984960646211910934569),(116,126457528705126),(117,1261030437732663313),(119,1116998822607650870),(128,382851050450894856),(133,1071986467646464175),(135,1585320400450543648),(136,193528073035808),(141,1387177408398270493),(142,1387177408264028189),(143,206716307021865),(148,1135017063770292289),(150,129756332302505),(152,136905574064343),(153,1135023660840157249),(157,31133049917344037193621526),(162,711654512695975969),(163,136901278269492),(167,139104932602047),(181,761165517469425729),(182,139104932954300),(183,1031448024021803144),(184,906280312082334367367880622150),(185,13208413752811003355174),(194,9150611998933997396054),(195,968380034837315636),(196,1035923583082487941),(198,15235399884),(203,196266852524068),(210,89464348038147043164749831),(213,68623504908040331697814292930874376201),(214,10847144907794660253702),(215,1040457420756091049),(216,13208413748962577801223),(226,11400574282943886073892),(229,106115489849489),(230,10921269719486788083750),(233,8412679167448890220630),(234,1121513418626170952),(240,1261061227816607773),(242,153936527368209),(243,13134536697924534214661),(245,307041168638452088749129302044),(246,864796144030818462),(247,154487222591510),(248,139103590490305),(249,139101979672721),(250,10920940906132697063460),(251,22951944259),(252,12483674284),(256,307041168638452088749129244700),(261,1121527164602663009),(262,1040449724376055860),(264,9335083942723515293860),(269,13208337187768912715823),(271,1117010913141383191),(274,59487618020630001987182269152577003586),(275,13208337187768711503919),(276,869298092913451057),(280,626468995025186885150669602985),(281,62871005633012736925622422),(286,89464348029149190027550728),(290,16980435127),(294,7674633752569565028488),(295,72241804197143180798927044),(297,1139528367697674444),(300,1139523968308584512),(310,869293694666080308),(311,144293682010075064224725958783734877569028),(317,3579060203604106616863),(319,18135842874291025558609932),(328,3210102794234831880214),(329,99135754595081671299113028),(353,227054990180407),(355,886464203882927368394676707396),(356,1270082716897075218),(358,139104597369025),(359,9003029036947452944562),(360,1121521664493649974),(363,436895897662971935),(364,16980238526),(367,207263780880439),(368,30528955852337957107376150),(376,309521885896220999687650746397),(378,106115557138606),(379,106115557081245),(380,9335115465172194959549),(381,103915996954781),(382,3726481021160122482696),(383,12544240880419003080745),(388,544992735355519031),(390,30528070408617471045271574),(391,1139533865322922080),(393,7181353014),(394,7084369465202650300469),(396,14905446628856175190060),(397,153935990202390),(401,544992736026288150),(402,9224241334949502181530),(403,106115691282591),(405,106115691372716),(408,13208364209916567396422),(412,12819292332),(413,3837283095438648672264),(414,8523220018653901873302),(415,9187455929888497270838),(417,118211191668788),(418,139102583685172),(420,391859901187940405),(421,31433842382079912250097672),(432,80273342496835),(434,1387164214594281513),(435,15089828501748629823497),(436,36574064795469738422878230),(437,108311694327940),(438,109411205955716),(439,116008275722372),(440,124804368744580),(442,557138307605726130160761192582),(443,107599010100150317097787465),(447,102762605831897403118108676),(449,11953868503918762827780),(450,30225802132270614308765700),(451,11953940565911451246596),(456,13893181616),(457,1031448572972146821),(460,125908377256133),(461,954875284611965060),(462,153936527171606),(468,47833655017479),(471,8523368657784785150088),(473,22817710099),(474,13960077457),(482,963883583378350214),(483,569517707998579934007720591494),(484,15436906723),(487,7261835529744121302002566739337220),(488,1139547057448984696),(489,93393320049403090404974596),(491,1697913690206576695),(492,15052921508301967499268),(493,13960339632),(496,12101532530700077006889),(497,130857387474983),(498,62870636653085369849487502),(503,1265541735216627734),(504,8449568166842304348296),(508,1387137825644027909),(510,270246217769025558),(511,23958126600),(512,108207678867607536974618697),(513,262470492295739760873408970758),(515,112709740839044),(516,15503827137),(517,113809252466820),(518,138553767764175),(519,129756332138661),(523,616565474637103358606333870248),(525,129660983885322677324611613),(529,15973589168),(537,13208337187768711651407),(538,139103322087600),(541,270245117116547080),(542,7637744768020833730696),(545,38219645829515324900525405569062936712),(564,1139541012214743126),(573,1387164214124494853),(577,117661972979858),(579,126034354072502719557959716),(580,188571949088836),(582,127007486189744),(583,16980418748),(585,292763115253374984),(587,47833453879328),(588,1008921229388414992),(589,126037158072189611890327607),(591,15237483539475651289110),(595,56630687998025),(596,3578961114515558866966),(599,13423403159),(601,1121523316177797284),(604,1013428127148851396),(614,229251731570724),(615,1117009819401953400),(621,138003743408332),(646,7416370328337436999816),(651,3837215527698396643345),(656,1135037413527748780),(658,12654939368056668258357),(659,10330613578273650974737),(662,9335083944373252595860),(667,129757741613220),(670,8486529200182671515712),(672,8412616123098266935360),(676,1396146124611698710),(677,131404995559591),(682,13134545706772720951337),(694,3948067158065498464297),(697,15237474523479968129046),(698,28790415445),(699,3800484190580992712745),(700,33249260523574189116170278),(704,1639370194458083372),(705,1639378441399271468),(712,139104932700353),(714,1121531005711491109),(716,15385071003414905135109),(723,136904701681871),(724,1139548709803647145),(727,1121502422167355432),(730,130855843766437),(734,4612172461618674303036),(740,1035953266741813289),(743,8449559153044570308740),(744,47832447107104),(763,62871706577752443885592712),(765,31435023117833409923301384),(766,1022569606016082725675769102377),(767,31435207625812043975131144),(768,10920940922624901677063),(769,125907236135081),(771,108211479504873220928626761),(774,8412688191693260398790),(775,7563957791726800871560),(777,1139547607808778304),(778,15348808041206825885737),(780,463918595274367017),(791,1751936540138848260),(792,1135044007576961088),(793,1769950938648330244),(794,1787965337157812228),(795,129756332138641),(796,1751958533056086060),(797,1823994134176776196),(798,1842008532686258180),(799,7748447747163028619411),(800,6937173413731375992851509940633687),(801,3837386685926659776553),(802,15503728823),(803,1769972931565568044),(804,3547445),(805,1139536614034841781),(806,14352044320389790793794),(807,3726571094802541387808),(809,3219725),(811,7674750867053080797319),(812,139104597016685),(815,12101532542244949114885),(817,3514649),(818,3547417),(821,3416349),(822,2793757),(823,3514653),(824,3547421),(825,15973490865),(827,8818611126460476784800),(828,127007553233065),(829,117277168147358637894205444),(830,102769025321361848742297632),(833,20737351765),(836,75264081897717705106325636),(837,3481897),(838,10330568534581466963999),(839,3547433),(840,99135754595085519187116073),(841,269902968788186869195566759980),(842,1783483730447679532),(843,68009752068149049088393352),(844,1819512527466643500),(845,972891882211803271),(847,139102180999341),(849,16711852233),(851,2531609),(852,4612235516959112183837),(855,1950114167680049193),(856,1265541735216627743),(860,3547447),(861,9335174020763913715912),(862,139100301295668),(863,3350845),(864,7010555477762455625873),(865,32038895686787773401235486),(866,8523251546600273862791),(867,1121512867729408064),(870,1031448573777617060),(871,11363649245956354228265),(872,139102180974737),(874,108307599851528),(875,2990417),(877,3210116313280722427957),(878,3726625148993521754153),(880,1387177409069375541),(881,3481929),(882,3514697),(883,13134568225872583925796),(884,139104932782281),(885,14610298737421724516418),(886,113263389245480),(887,1026900988382969956),(888,9335174023512558469308),(890,900800198816596040),(891,73753182891143744007340200),(893,27985092690),(894,4612172453919945285661),(896,869299193499615293),(898,26297162157928486757777430),(900,3210026236889792765960),(901,3514711),(903,954843394345042004),(904,864771401797632064),(905,226513421869088),(907,89464348038160787999891492),(908,3514721),(909,1134987379439861884),(911,3800421132486070943752),(912,15385071003414905397316),(913,1139541561568526509),(914,3481957),(917,136905573982409),(919,1540287703248609299),(923,1860034478551121942),(925,153935990300689),(926,963850593599782998),(928,12618036865012607639574),(929,3991983132392807325053001755908692344842821636),(930,819735405523927094),(931,1035908187637710950),(932,1008886589873487968),(933,8486511133003174191143),(936,136901479456832),(940,1139547610426417365),(941,544994935452770340),(942,1026930677478531177),(943,3416445),(944,252559716987521837668862312452),(945,1121526064957112516),(947,6247244621162532862840330510475270),(948,4464575966839457521686),(949,105565331456053),(952,695794241687438394239148679190),(953,15504023687),(955,12101519022650443767849),(960,139103590695108),(961,9335169511116435325048),(968,1878056575655387177),(972,1139548157161939118),(977,123708749807668),(978,27649114134),(985,127008962633926),(988,3210062261838386896932),(993,16711999714),(994,711649014467035166),(1004,136904567431369),(1005,1139536613296578748),(1006,1035937876733272169),(1007,7932964725840985636894),(1008,136353267941496),(1009,4464575992129231691817),(1010,14027399301),(1011,71939609640224122585145517),(1012,4464580486932766097461),(1013,544992733543440434),(1014,1035953272043544681),(1015,5839167543),(1016,7600977379562731110430),(1017,31435871794160492026937385),(1022,71939609054679745840807944),(1035,130857253478605),(1043,2150190453584401461496005454520324),(1047,1031448023216267433),(1048,15101165703),(1056,1396220893684228149),(1060,16980435137),(1068,1387177408666705956),(1072,22951944211),(1074,15839584432),(1076,119998505561551667107905540),(1078,7379517371482253041727),(1079,1008892084880941089),(1080,8412616116501197168692),(1081,1099004218327802020),(1082,9298185943824139755625),(1083,1531393203801391157),(1084,6896497167527202507179475872686133),(1086,1116972980930379896),(1088,267426484283635804529978843172),(1095,15052993570294320373764),(1103,15385039467770274086965),(1110,1261055727171272711),(1116,107598235323386772274356229),(1121,125358151663716),(1125,108203325431501441642864647),(1129,2150098843603716459575852614696964),(1131,927853686780117124),(1133,1540287703248683081),(1134,1540287703248683087),(1135,153938137702422),(1136,188022327517206),(1137,12953575596),(1138,3416421),(1139,123709285892126),(1140,47833453690902),(1141,391851652635869192),(1142,169328817659957),(1143,3383639),(1144,16711999704),(1145,3383607),(1146,2547993),(1147,279253417023766550),(1148,2810137),(1149,5838733331),(1150,188022327238678),(1151,1396149973036736534),(1152,11437373172956055117855),(1153,22817726549),(1154,56826191963905616159858828),(1155,136904701681761),(1156,7969952822025367494789),(1157,1387144422915194909),(1158,3726634162791054237737),(1159,188022327394335),(1160,139104932864215),(1161,1261038134314115080),(1162,1067469668241670228),(1163,12953534641),(1164,8006697641899207491636),(1165,8006751685094735937600),(1166,3800484190580992712726),(1167,1139536612759666865),(1168,9150310206077084893214),(1169,16980418753),(1170,16980582616),(1171,16711876821),(1172,1099001468877209696),(1173,33249297426094277419122710),(1174,2548021),(1175,1026926830597570717),(1176,16779108542),(1177,1139544861512794276),(1178,127008962699471),(1179,3416405),(1180,1139544861513105604),(1181,9335178535360133603501),(1182,25692699239116720486719500),(1183,139104597409980),(1184,8486529217774857560160),(1185,1135034114992636076),(1186,1261055729318944809),(1187,954869236693827668),(1188,27917549576),(1189,169328482099236),(1190,136905640345652),(1191,139104060145843),(1192,3726683702386955296809),(1193,9887945740058032709636),(1194,262470492037476332793191841836),(1195,886468435123296013549608493126),(1196,139105000005825),(1197,391842307055550483),(1198,3088693),(1199,15503999174),(1200,15504023750),(1201,3416373),(1202,3726535066004918345736),(1203,2793781),(1204,187470289715236),(1205,3136315825087020679204),(1206,8781690634856698331304),(1207,186922681532467),(1208,3514709),(1209,1035953269896061033),(1210,3383655),(1211,139102583947348),(1212,1630405),(1213,27985092659),(1214,109407246131282),(1215,972888033584619529),(1216,972890232944361608),(1217,11363757328498919055401),(1218,136905573966025),(1219,7342659925882862485639),(1220,8486511172590022500448),(1221,130855844028589),(1222,32039670540121858879045636),(1223,7563957791725995540620),(1224,139100905971886),(1225,12581147876616525348872),(1226,139103590424767),(1227,1396149973036736550),(1228,139100905914525),(1230,2150158270771006118234128973406212),(1231,9224471039422762541239),(1232,8486529193585601749044),(1233,16711999678),(1234,89467041267314542250369062),(1235,15973351505),(1236,1535775306588545065),(1237,16711999551),(1238,267426484357436292723076571172),(1239,1099004218328064196),(1240,8412616123095850721344),(1241,869299193498804257),(1242,864791192402665526),(1243,16711983320),(1244,1121502422301589544),(1245,136904567431383),(1246,15973613741),(1247,136905573982421),(1248,16711868629),(1249,8412724196295184293984),(1250,1135037963283595468),(1251,136347764326487),(1252,954868682508214356),(1253,100067437764742),(1254,130855776870576),(1255,16845750444),(1256,1031448573777313925),(1257,436896997308620808),(1258,15973613617),(1259,102769025321353052179496992),(1260,1531279404348096585),(1261,22817710131),(1262,1531393203801333796),(1263,1265559329550417942),(1264,869298093920936096),(1265,1135037963283333292),(1266,12101519016052702871593),(1267,1261061224729329681),(1269,7084207323526202335329),(1270,8412616117598292582454),(1271,10330613560680525324305),(1272,1026930671908069381),(1273,1013426478283128862),(1274,107598382910852910686052425),(1275,1121513960731312182),(1276,9335151503865019850935),(1277,1261048030589878294),(1278,18791604256),(1279,851279296895164548),(1280,1139527817538895912),(1281,16980492493),(1282,153933574184968),(1283,900806792731754519),(1284,27985092676),(1285,1139528367697477686),(1286,1040455771220181158),(1287,11437445230550092947487),(1288,117111814070405),(1289,105563586043937),(1290,2287643984012358369288),(1291,2793753),(1292,1135044008248049704),(1293,1265567026332999721),(1294,693322593513742443997657481224),(1295,15100780628),(1296,62871558931741709610090631),(1297,139101174489269),(1298,113812943798447),(1299,238050106138653),(1300,15839584464),(1301,134706147893431),(1302,238047824592932),(1303,46734747369494),(1304,18858287186),(1305,4575283464424686755886),(1306,963849490866184201),(1308,1396151622304055327),(1309,47834460323862),(1310,10921215611965601529864),(1311,16980492478),(1312,118210385682465),(1313,10920927395334150496294),(1314,100066162040855),(1315,1099004218328064201),(1316,1071983720074371111),(1317,544992735221162020),(1318,1121512868400496694),(1319,1099002567986733211),(1320,206716307038249),(1321,4612068869479248314397),(1322,46733807845398),(1323,2398324448454615752712),(1324,118210922348574),(1325,139102114029751),(1326,10920940906132697063462),(1327,13208364209916567248966),(1328,73753182891143742128267432),(1329,127008962560166),(1330,8523413684433733386406),(1331,855784545655636019),(1332,109960826789897),(1333,954849988260298775),(1334,1121531003228553238),(1335,1139534415011627092),(1336,4464575984431777882153),(1337,1013428676904648840),(1338,1071983720276615343),(1339,13208620918393929523298),(1340,463918596079820822),(1341,1711436585125961788),(1342,3726634145196720521235),(1343,188022595969055),(1344,75564874335441879278280861),(1345,1035937873579024425),(1346,1261048029985816593),(1347,15973769406),(1348,1071983718196297894),(1349,130856984846512),(1350,1067447680156934276),(1351,9150620954448621805607),(1352,62871559003799854343397511),(1354,130856984895664),(1355,13208364209916567396390),(1356,4464580474287509880863),(1357,567041827846181653771925487748),(1358,869299194304913553),(1359,6494006103054195196039),(1360,139101174472878),(1361,972888033585070213),(1362,16948995741288587545664319651470950404),(1363,12618036865013211799574),(1364,9297978755151536250903),(1365,9261364533069014925476),(1366,9298185943824139460677),(1367,46733807845384),(1368,89464975227449398050234376),(1369,2150190453584585897409895756611588),(1370,1787965339640979460),(1371,1697904891965784086),(1372,815247201609703581),(1373,4464575992130506776617),(1374,13691510880),(1375,71637267500358471861739718),(1376,106115690315806),(1377,153933775626259),(1378,136355482534008),(1379,1139547058858344568),(1380,103374594950228149008785430),(1381,382840056878202911),(1382,1261038134381240328),(1383,108202698242201285109932073),(1384,544992733207896100),(1385,13208332683068297371689),(1386,15503827120),(1387,35737819324447),(1388,14647975838707683164191),(1389,113263389442112),(1390,3579051196404717658141),(1391,544992736026271766),(1392,62871559003799854209179781),(1393,869298093987987615),(1394,972894630655205523),(1395,1387177408263913501),(1396,1396149973036711967),(1397,869298093987987519),(1398,1040457422299799716),(1399,170158797070203461017491916287379673071620),(1400,1013427027637223620),(1401,8412526037911579992116),(1402,869298093987979421),(1403,37480722203628425615786028),(1404,1639378441399271473),(1405,153934379614213),(1406,421967749342159459622661963987299036446724),(1407,10921017467326362361892),(1408,1139547059462455416),(1409,16980123837),(1410,15385147564608570695757),(1411,6936846554941240811728777723265028),(1412,118210385412126),(1413,6287809439765410196378456122703894),(1414,3088741),(1415,8486529194685113376822),(1416,869298644079050780),(1417,66527433064456),(1418,544992732268199953),(1419,563009332753899549),(1420,18858582120),(1421,544992731664138248),(1422,138552894521374),(1423,1589817402068475933),(1424,105015844151468),(1425,139104663568484),(1426,15503851696),(1427,112713432170669),(1428,138553499181212),(1429,8412679160296561352741),(1430,139104060186805),(1432,16980435134),(1433,178283314408939000453610389508),(1434,127008761372873),(1436,12101532530700077023273),(1437,99135754568059523376398344),(1438,47834460512288),(1439,153936527171616),(1441,123159128408160),(1442,118211727753246),(1443,10920940921525859852293),(1444,1076473571243581574),(1445,28789964822),(1446,3837138962656105070600),(1447,262474118076930293647676858374),(1448,15503769766),(1449,114362028630192),(1450,138551350992993),(1451,869294795519344656),(1452,1396146124410372127),(1453,66527433064470),(1454,544992733207724063),(1455,544992734415757344),(1456,3088743),(1457,139104597156028),(1458,436896998315253782),(1459,16778797231),(1460,153935319138335),(1461,139102516789276),(1462,5030552625516973389041000359534712),(1463,117661570269270),(1464,116562058641492),(1465,1116998269093740641),(1466,1116979577060253719),(1467,108202698242201285109817351),(1468,8782753830911025701930268279209992),(1469,186923084324932),(1470,1139547058992291960),(1471,125358754791454),(1472,815248850004713617),(1473,1121514517600829504),(1474,139104194502857),(1475,7121298993149788815517),(1477,16711876789),(1478,16711950549),(1479,130855843651729),(1480,8781713151757471056030),(1482,963857187447693335),(1483,7674633752569565028492),(1484,1139528367764398166),(1485,16778649759),(1486,1026920227353051177),(1487,1261048032200409105),(1488,1396151622304153631),(1489,136905574064341),(1491,7121298999746992775313),(1492,215511728767022),(1493,7674638256168252850309),(1494,186923755413509),(1495,13208945174268498165798),(1496,15503728817),(1497,125908041703600),(1498,139103724642493),(1499,13208364209916566986790),(1500,62870636653085369849487496),(1501,1099004218327867565),(1502,123159665287326),(1503,11363649245956488470569),(1504,1121526065091354820),(1505,972895731307823254),(1506,9187455948035270967336),(1507,186923755413577),(1508,1121527164602982497),(1510,1035925232349929606),(1511,129757473218736),(1512,139103590547632),(1513,1540278906820018231),(1514,9335151506615074193608),(1515,3088695),(1517,270245118056071190),(1518,436895897662758920),(1519,436895897662758934),(1520,1139527817538994228),(1521,206716306792489),(1524,227054990114871),(1525,153933708501014),(1526,170979897286678),(1527,1878056573507878953),(1531,3800466176181677662239),(1532,1387164214124494889),(1534,127008761307337),(1535,47834460323871),(1538,139104194404535),(1539,83021248921632),(1540,47834460594207),(1541,139105000005820),(1542,1396163717401862197),(1543,66527433515093),(1545,16712114407),(1546,207263646523428),(1549,1008919579919884409),(1550,963883583378350217),(1551,136905574064329),(1552,130857387704455),(1553,11437445230550093045801),(1555,15237474523478155927574),(1556,1031442526463664276),(1559,123708883837075),(1562,227054990057510),(1563,954875284611965077),(1564,1400675013006606377),(1566,13134550210374361653293),(1567,153937466695687),(1568,1012738319093439253098075930628),(1569,1400675013140848681),(1570,18858303573),(1572,1013423178742210624),(1573,10920940892388331913233),(1574,1135013221117165622),(1575,869283249305419806),(1576,869299194304921745),(1577,1134999473195065384),(1578,11363649248705133223965),(1579,1135006070264832052),(1580,1387164214929825837),(1581,123708480487454),(1583,1022421581300023446),(1584,864790092622602292),(1585,1040455772025577607),(1586,117661167575174),(1587,1387144422915153961),(1588,89464532510089730620424200),(1590,93098061459255695694430212),(1591,824256599887757462),(1592,136351657033781),(1593,391846156487098390),(1595,139103590449316),(1597,1387137825308483613),(1598,3210003713942242959382),(1599,15504023718),(1600,129756332417223),(1602,9298190405637694103591),(1603,153934379589649),(1604,1099008066954502340),(1606,113263389360182),(1607,15237474523478155927583),(1608,126457663291494),(1609,869283245211238428),(1610,130307497402559),(1611,113263389343796),(1613,12819202207),(1615,1008911878036856928),(1616,864791192402862134),(1619,153937466613789),(1620,7121262956101197553687),(1623,864770299802419233),(1625,13960085679),(1627,112163072237632),(1629,113263389147164),(1633,98964368785460),(1634,1008906928287907880),(1636,8264965591174996852832),(1637,4665511347147453021144332090482857),(1638,139105066664108),(1640,869299194305134752),(1641,9150409306713055330424),(1642,9298276031216628244600),(1643,1117016416471720056),(1644,136354542624888),(1645,391859901187940381),(1646,169335864074290),(1648,20736819208),(1652,20871569493),(1657,382851050249568273),(1658,10367534088020646502422),(1659,1116958685131235367),(1660,123708548440233),(1661,125907840344228),(1662,136354543009912),(1666,136353133355128),(1667,436896998315532343),(1668,1135032462235525292),(1671,153936527015943),(1672,18791604246),(1674,16711999717),(1675,69521204585161854402232454),(1676,391859900852396085),(1677,270245117116547094),(1682,1135043453593067585),(1683,136354542321692),(1684,136354542321694),(1685,62871780364728738858016904),(1686,382851050383843350),(1688,153937466892319),(1689,169337474703413),(1691,1585320400047570961),(1692,106394622359732250860920864),(1693,169880385658935),(1694,12986944717192318681097),(1695,1121501864626929704),(1697,391846156621488160),(1698,1139547060267761784),(1699,1139547607807819828),(1701,936859236565573641),(1702,391859900986613813),(1704,623997041667660660317367050293),(1705,11437373174605322559519),(1707,1035951067986968641),(1708,1026943868732211265),(1709,67706561076259851942240309),(1711,309517048717031858147919454238),(1714,1139536613699035293),(1716,1139536613766340777),(1720,869291495843684413),(1721,53332153114655),(1724,129756332302509),(1727,153938137784337),(1728,31435797935134300738838564),(1729,391859900516835369),(1730,47834460241928),(1731,9150454358652784410640),(1732,12581165904211053289513),(1733,238048294379556),(1735,3800421139084684468265),(1736,6247244621162532862840330309050374),(1739,1121502421362065448),(1740,1121502422167371828),(1741,136902150111284),(1742,1116992771199787093),(1744,3726634162790181806121),(1746,47834460315677),(1750,819747496997330984),(1752,113263389507656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207441489451b31 0x1c0c33285af030e 0x61c40e88291206 0x366a0d0c8191036) (w 0x207c0a68a3b01c6 0x20a440d81a1098a 0x61c40e826d0f3a 0x1ff418b820a8343)) (q (w 0x19430c88230b36 0x20741598d9b0fea 0x5342428919030e 0x9b43ce84c1103e) (w 0x17e20d0c8290342 0x6846cd80e314da 0x61e0c3881d1052 0x68640e8a3b1035))) (q (q (w 0xbdc183859f13c5 0x153c02989ca84db 0x26a448145af8a9a 0x2ff456a8c968d3b) (w 0x2064411851f1762 0x303c57985690abe 0x2b23bdc1c1030e 0x2b6067854715a6)) (q (w 0x2634067c4330a11 0x2c4c24580570b86 0x1ef4208814315f6 0x13c427f8343103e) (w 0x157c3bd881d104a 0x1d3c49b87570cca 0x1d5438c874d12ea 0x61a3cec18714a2)))) (q (q (q (w 0x1e7441148158c46 0x8363bd881d041a 0x247a3bdc45f1765 0x32223cec24b1542) (w 0x20961cc88198b0e 0xf12224c4491691 0x100a48cc9610ee6 0x7a1d5c3ab0746)) (q (w 0x7e124815d0116 0x3184106812d0fe9 0x117c2c584dd1036 0x51c41483450686) (w 0x2e9a35ec6bd0c16 0xd1462b491f84be 0xee41f8498d893a 0x13ec5f043f180da))) (q (q (w 0x32e00580ca9337 0x21da4d4c1551509 0x1c5449b871d0c92 0x10c621889569397) (w 0x82616582091641 0x4d2165c4611441 0x9dc08b829f0096 0x10dc4ea81d08097)) (q (w 0x31fc2cd83c50336 0x89221bc9610ee6 0x641c142258a7e 0x34c06c86348707) (w 0x17bc28f8bba88c3 0xa7614e863e92af 0x6d453a8235053d 0x3c52383c4846b))))) (q (q (q (q (w 0x147c2a884410c7f 0x2756240800b0bde 0xe6c4f4cbfd001d 0xa2429c8535084e) (w 0x1c2f7851f0172 0x2e6240847f0baa 0x2e414d89d50a9d 0x3c431f40b98a3e)) (q (w 0x15442a7829f0882 0x2e42ee82d50016 0x3c62f7851f04e2 0x14e429a842713d1) (w 0xa74060828b0056 0x147c05c8a4f01e2 0x2eec0fc40b98bde 0x2e42f7851f036a))) (q (q (w 0x7e4145887281e3 0x17bc13880b1046a 0xa32058c51f0172 0x17bc0c885350426) (w 0x2e407880b1141a 0xb3a058c2710a3e 0x162414681f90906 0x64c1c985350056)) (q (w 0x189c452402b8bde 0x6dc015836c8173 0x147c2a7854d14ea 0xae2cd80b104e2) (w 0x64c29c89d106d5 0x153c2a681b706da 0xac05885ef0a3e 0xdb44af402b8b36)))) (q (q (q (w 0x6de1e18c6281e3 0x64c29c83970011 0x6dc05885ef06da 0xac4b083c10a3e) (w 0x2c60a087968057 0x6de40080251005 0x294a109c3990a65 0x17b4109423588e2)) (q (w 0x228401288ae8427 0xa7626886ec8517 0x18d2167c6271175 0x1f8216acafb115a) (w 0x134c537439789a2 0xc3e269830e8783 0x26ba102c20512a5 0x158434843c38bc2))) (q (q (w 0x14ce1048b528907 0x8c21e7c265079d 0x158438b42318b0a 0x121e1bc84868a9b) (w 0x21a22a7c55b0fe5 0x90428b455183ee 0x2662f380988a2f 0x9ba31fc55b1359)) (q (w 0x37c02c426f86c6 0x6ae03281aa80b3 0x233a1b2c96306c9 0x231a348c8930aba) (w 0x20fa38bc8cf0aae 0x126e2b8856f0936 0x11c40828d4b0945 0x20622b7c7070cba)))))) (q (q (q (q (q (w 0xdb44b045718716 0x3c00680090fe7 0x20642c38a289033 0x21a628f846717fa) (w 0x1fe237ec6fd14a5 0x1dea439c8550abe 0x1f4456ccfb03b6 0x233c2af880f09ea)) (q (w 0x254e0128c0f10d2 0x1894324894b1025 0x32842388bd30e1a 0x96c0ee83f5073e) (w 0x33ec0c581750716 0xdac37d856e92bf 0x3c004800d01c6 0x1dec2388391191a))) (q (q (w 0x13d456d456f88ce 0x254c4af825b0c4a 0x15be6d6856f08ce 0x199412f80eb0f1d) (w 0x1f44648870d0ef6 0x21cc27c84f511c2 0x157c41e80e30c4a 0x21a4607856f0382)) (q (w 0x142c127456f92a6 0x142e1c585870b62 0x119c24e84f51922 0x33ec376487390d2) (w 0x2f3c2d08251040e 0x254e2338589137a 0xfd413b81d9053d 0x20c1b581f901f6)))) (q (q (q (w 0x13e4418800f0012 0x254c23388ad09ea 0x1bb20ecccf90abe 0x13d419c81d90a16) (w 0x21a4233849d12a6 0x303c439855f0ade 0x764012840c83b3 0x15be497835e8a17)) (q (w 0xab4411486982ca 0x238c43487b1162e 0x15ec01287170b1e 0x7644b9825b0b76) (w 0x142c6488467181e 0x2c5c15689a08a17 0x16ec2bd80250e2e 0x119c0ec897304b6))) (q (q (w 0x35c414a4823981e 0x38c1328d1919d2 0xa9c1568b0f1042 0x155c41187af02ca) (w 0x303c4b9825b0a16 0x189429e450b83b2 0x9460787170a16 0x1594407450b83b2)) (q (w 0x2ec45924821918e 0x271421485b09047 0x76423380250b36 0x158c46141d98a16) (w 0x116c2318db11032 0xe6a285c59b137a 0x16ec22d84630012 0x1fb412885890c06))))) (q (q (q (q (w 0x2152285c50b0fba 0x118c5d9825b0c4a 0x212a40cc8cf1922 0x118c5d9825b0c4a) (w 0x303c2ae88931b62 0x1fb440c81d9004a 0x7640128c0f0fba 0x2ec431285409033)) (q (w 0x166c48c887513c6 0x9424e84f51032 0x121460781d90a16 0x224c2b4880e8a17) (w 0x1d7612d875c8a83 0x206644d855f1001 0x21a6231845b1185 0x21ce45380251131))) (q (q (w 0x213a43ac1fb0a51 0x22b642d884d0a16 0xafe16082bf0529 0x1614160caab1815) (w 0x186444349538bce 0xb2e04082ca92bf 0x1baa4d0c8ef0941 0x198c3858ad914fe)) (q (w 0x1bae35986b7160a 0x26b60718bed141d 0x26be27a84d91b61 0x26bc3d38da518b5) (w 0x274606288a8935f 0x1a9408189b311d9 0x31440749b38cb6 0xf7c1c383dc93ab)))) (q (q (q (w 0xf762b8807c870f 0xa124f4cad70fad 0x19844b1868b00ea 0xe7203ac0ff0cba) (w 0x122455340ff942e 0xacc42e448988e2 0x276623889d8941b 0x2b5c50bc4f90fad)) (q (w 0x13543db4a21908a 0x2174510882a9453 0x203c15982b10556 0xc7403287089443) (w 0x28de4868a208e13 0x233c2d3c5a71231 0xf2c24e8a210c32 0x1f251bca37118e))) (q (q (w 0x17144b54a4f89a2 0x4c44584a6d92a2 0x17c0a9834a94df 0x252c69d88b094eb) (w 0x28844a6859509e2 0x13142fc8b8d1146 0x224c51b8a6e8b2b 0x28de5c688a30b2a)) (q (w 0x17844a686dd118d 0x228c2ca8893146e 0xa5a2caca21171a 0xa940a346dd9872) (w 0x165451bc845129b 0x2a9c47c839c94df 0x37450b48f988e2 0x22c451088cf11f2))))))) (q (q (q (q (q (q (w 0x285e26088a30976 0x11b403e85870ded 0x178413e8a210382 0x224c5378a170a3e) (w 0x5043ca87d709ee 0x18c442246f782a6 0x1bdc6228108942f 0x224c0328595142e)) (q (w 0x228c25d88b11442 0x5f453646f78982 0x29bc37b88c7155a 0x130445888a308e2) (w 0x1bde4498a210976 0x254438185c51459 0x253417fc17d05fe 0x28844498595108a))) (q (q (w 0x2594514494d918e 0x231c03282a51056 0x228c31888931442 0x26dc2ca8845129a) (w 0x25f430646318dee 0x119c27988b108e2 0x13143ec86a31146 0x2ffc45846f78c62)) (q (w 0x1bdc3eb814109e2 0x1a8c15488a310ba 0x16563188595108a 0x1e52318cd8112d5) (w 0x68c2bc46f782aa 0x143603f850c929b 0x25ae2ca850b11b1 0x233c2af82a7101d)))) (q (q (q (w 0x28ec07188450c8a 0x303c4b588bd16aa 0x108c03e497d91b2 0x28a617b85a31443) (w 0xcd454e825f0a02 0x55c42e81550f2a 0x50c3eb814d0f6e 0x25f64b588bd12fa)) (q (w 0x96c4328c95035d 0x25ac48388bc835f 0x1f9c19c490792fa 0x71c50e47e78b36) (w 0x1ae46068299028e 0x2fa4470865b0e1a 0xc5c3f3884501c6 0x224c478859b0416))) (q (q (w 0x22f448388c70ace 0x241e407897d12d6 0x211250ecbed0531 0xabc152885d1a0e) (w 0x28b64be896b117a 0x176c0ca8189053d 0x105c2d88207045a 0x161c67d845f0ef6)) (q (w 0x1f5c1a0850100fa 0x55c51d80d101ba 0x363c42282a910ba 0x17842fc8a2d1056) (w 0x156c2b088c71126 0x25ac45e8907119e 0xf4a0c4c80f12fa 0x360c415422d8702))))) (q (q (q (q (w 0x2ef44e24417901e 0x149c3ca4907971e 0x105e516841694db 0x211231fc1790c7d) (w 0x21744be84170552 0x25f420b8a36945b 0x29be2cd820a946f 0x1f422f89bd0465)) (q (w 0x140431085d70c12 0x195c0dd42338682 0x95c593454b8a96 0x152c14f827703f2) (w 0x18c428b83730f2a 0x145e22f880f02fa 0xe2c3b1854b18bd 0x117c28b88c70b0e))) (q (q (w 0x29bc11985a300fa 0x3743eb83410a02 0x11c40ab8a3b01a2 0x21140c4896b117a) (w 0x25f45168a37082e 0xbfc4db88c68467 0x25ac242849d098e 0x224c4078a3712fa)) (q (w 0x35444be42338466 0x8cc4be8a0d0466 0x105c1588146882f 0x292119c97d0466) (w 0x2cd445845178856 0x147c5fe807c8caf 0x8cc45185ed0ae2 0x1504407855f119e)))) (q (q (q (w 0x233c28f86571042 0x203c41085410abe 0x228c2f683dc8a83 0xeec1db88b10466) (w 0x8ac13043bb92c2 0x11cc23a84028457 0x2aba1eec4910916 0x25c424844038296)) (q (w 0x20861bc87270caf 0xddc20a834f0b79 0x1ec00e434f86f2 0x115c37986530c66) (w 0x11b4592401d869e 0x136427b8b6e80f7 0x52c0a087ab0f96 0x2e7445280650212))) (q (q (w 0x199429182ff103a 0x47c504874e869f 0x115e1bc82af115e 0xde41a787030921) (w 0xd3c22b884e869f 0x4221a7c2ff103a 0x14821b3c10306ce 0x20aa216c215085a)) (q (w 0xd0a22bc8151336 0xd0e581893f0852 0x20a22dec4d10f45 0x13e43de4653971a) (w 0xe8459d46f38282 0x23cc4778ac88f47 0x1ef406e81a0902b 0x127440986f309f2)))))) (q (q (q (q (q (w 0x6862f981870ca6 0x684329c4f11039 0x207c31381468343 0x17cc0c388130342) (w 0x61e20284e4828f 0x17642e780230d99 0x13962c486368343 0x18de0fc89cf133d)) (q (w 0x20a431286291985 0x11ac54846f3828e 0x16f440d496b84be 0x204c15387f5041a) (w 0x83440d497d8de6 0xa9c1a287f508ae 0x25f440f86231056 0x51c41486f31026))) (q (q (w 0xd0e2f38342841b 0x207c0a3898d1051 0x115e06d8322868b 0xd0c27f88710f7a) (w 0x2044311882b0d7a 0x207c10681471052 0x207c6308345103a 0x2a32106c1471052)) (q (w 0x16f41064215842a 0x20a428586528687 0x8341a1881b028e 0x8362318bb2828f) (w 0xd0e1ee80df1a1d 0xd16030813f1635 0x18722dec50116dd 0x2ba43e542f985f2)))) (q (q (q (w 0x94a30ec317066a 0x194e26984f509ae 0x135c35ec4f516dd 0x116c2108b6e8de7) (w 0x1eac26c86bc8f7b 0x17d43ab86490236 0x22a40a388370aae 0x1ef433c82ad054e)) (q (w 0x134435e46799162 0x2cac52588950f7b 0x213c4538679030a 0x17cc37988b10c4a) (w 0x22ac0d180ac8feb 0x1d344ba875710ce 0x22a420484ec815b 0x16fc2e182f1015a))) (q (q (w 0x24dc5d687ab0916 0x22c408f874f160a 0x2dba056c895069e 0x1ef405684d9081a) (w 0x1fd40a382a1106e 0x229c33c8803030a 0x22c4312884f0be6 0x7343bd40ad8de6)) (q (w 0x13d40d18b6f19f6 0x29442af87570d1e 0x47e23388231152 0xd7c58b82f70f55) (w 0x51c5e788e30af6 0xab412d8cf9105e 0xd7a08fc11f1006 0xb7435c81cd8c3a))))) (q (q (q (q (w 0x9942fa87eb0eae 0x96c45481470aba 0x1f2a178c1af055a 0x13b618b8335141e) (w 0x4e430ec4f90f95 0xb7418187ab0836 0x8ec276835f056e 0x1a3c21b88a91562)) (q (w 0x17d43ab87550d72 0xbc4401856900ca 0x148c2f9811f110a 0x2a2c632411f851e) (w 0x166c5d889610ee6 0x166c28f896c856f 0x2c4c09f87ca85e3 0x97c3c4805f09f2))) (q (q (w 0x1d3c49b8879086f 0x200c4548a510abe 0xcbc1538645028e 0x47e08f88370542) (w 0xe645b785870a75 0x165c31084f50ba6 0x5dc0bd88270a8a 0x1fac14385c502ea)) (q (w 0x157c2f688671156 0x19244ba84370e02 0x29442af87570e9a 0xa8432281471152) (w 0x17cc63844379006 0x97c51a8ab08a77 0xbd40a346798476 0x19e429d835f05eb)))) (q (q (q (w 0x294441b87570d1e 0x47c44a8803086e 0x2dba08fc2b71152 0x168408f825b041a) (w 0x205c5b7411f8b46 0x294208fc11f09ea 0xbc44548a0f17ae 0x1e22106c8371006)) (q (w 0x2214236855d068a 0x6bc41788a90b76 0x245c2c480db041a 0xca447188370f96) (w 0xc5c199832f066a 0x189442780ad023e 0x2a62056c6f31162 0xc5c43288a90aae))) (q (q (w 0xca448b83350f96 0x238c2c68995114e 0x20dc511814704ca 0x302c5ce411f865e) (w 0x34cc60541af860a 0x1d5c32486af114e 0x18140d781470bea 0x6be59888a90abe)) (q (w 0x1d5c3c4868f1895 0x17d4595823b04be 0x2c0c0a38c0b06be 0x157c0d788370542) (w 0x2cc445486051006 0x11a42d941af823e 0x2a842d187eb0aae 0x20dc1af826505ba)))))))) (q (q (q (q (q (q (q (w 0xab4153825b028e 0x47c59888a9035e 0x18a4311884f1162 0x2e42056c0ad114a) (w 0x166c5d883350c2e 0x19f208fcb31059a 0x24dc4ba8719019e 0x1d3c3a687550cca)) (q (w 0x155c28e85f50eae 0x22a405681371156 0x194c44a88a5023e 0x6bc4ac88a6835f) (w 0x4dc5ae41af8c0a 0x155c28087cb015a 0x10e417c8585114e 0x17a426e8b6f0c0a))) (q (q (w 0x194c08f88a9035e 0x72c58a8788835f 0x200c58185030abe 0x6bc41b82a714b6) (w 0x4dc329811f1152 0x119c411411f815a 0x8361568146835f 0x2292156c4671995)) (q (w 0x47c45886230a1e 0x135c45840ad815a 0x213c31488a50c4a 0x18a445286bd015a) (w 0x27d215bc0ad109e 0x51a178c5f5161a 0xd3c44a4305860a 0x36c02f8b1a8653)))) (q (q (q (w 0x56c0b187d70f2a 0x2c744584437826e 0x17c58d80e301b6 0x31443ca88bd02aa) (w 0x15043db84371622 0x1e52234c80f189a 0x27bc02a88930a1a 0x50c58c810713f6)) (q (w 0x238c19a87d701b6 0x22f423487b7086e 0x13542a0880f189a 0x68c1b444378f6e) (w 0x143627a8a4e88d3 0x1f5c09c8b5d0fad 0x143e21b8c4d0a82 0x22f229dca4f09ee))) (q (q (w 0x22c4071853b15be 0x10de21b8c4d0a82 0x10dc29dc12b1639 0x36c58e44378a1e) (w 0x10dc15788d88a1f 0x15060628884886f 0x228a30bc4fb0fc1 0x51a329c8b10466)) (q (w 0x8b42a74679855e 0x20d2116c26517f2 0x1282357c7bf1ae6 0x2b8c35744a181c6) (w 0x1bf43cf85a305ee 0x11ac2dd85b90af6 0x1fdc6bf877d16ae 0x240c38186650fde))))) (q (q (q (q (w 0x32542dd46af88e2 0x1af612f846b06be 0x174c47186770c41 0xdcc29b85390b12) (w 0x1e240aa805f155e 0x178415988030d7a 0x252c16e81751656 0x73235ec2b311da)) (q (w 0x16ec2bd861105ba 0x1e242df825f08d6 0x25c43b28d7f0916 0x1ab432488f30cc6) (w 0x27dc13286bd0d4a 0xacc1a386af1006 0x19dc0b641cd8552 0x5b60a78b03147e))) (q (q (w 0x1b720e6c1cd0ca6 0x23d429346778346 0x97c0d18787052e 0x38c537835f1136) (w 0x1adc0a18b4a8d5f 0xc5c19a8c0d0f92 0x99415988010d5e 0x11ac65946af81c6)) (q (w 0x279c3d4878705ee 0x1adc4b18663023a 0x226c0d182970d66 0x1abc1ac835314de) (w 0x994071816d0ca6 0x73444a8801106a 0x21120e6c2a90566 0x1a8c0e64353818a)))) (q (q (q (w 0x17c5a641cd8cf2 0x156c4a68b5702aa 0x27ba357c23b02fa 0x9940d186b18d62) (w 0x1abc41d878d0f9e 0x8b464646af84be 0x16ec22f8b711186 0x188427f85970d5e)) (q (w 0x13ec2e589b71382 0x308a2e5c4bd0bf2 0x16ca357c2651872 0xaa42e583550c3e) (w 0x19244b889dc8c3f 0x3943948727106a 0x2dfa35ec17d0dce 0x11c22446dd96b2))) (q (q (w 0x2942dc8abf0152 0x1e3412f846b0396 0x198c4768d7f05ba 0x1b7435986b712c6) (w 0x1af441d82650346 0x1ba430f857b085a 0xaa425e89b71382 0xb7457a84488c3f)) (q (w 0x1aa430880a50f62 0x2afc2bd842d077a 0x97c23585b90b76 0x35fc245878f0b7e) (w 0x192433189710eca 0x233c1328bf90d5a 0x187c44d883d117e 0x2cc4db89c10dd2)))))) (q (q (q (q (q (w 0xaa425e85f90b9a 0xbb457e43bd8566 0x196c4b188f311da 0xc7c23a83810cba) (w 0x28bc52a81030642 0x9940a180db1596 0x112427f87ba8893 0x201c404880f0c3f)) (q (w 0xef440587f71002 0x17e44db85cd0166 0x73425e86e91382 0x19e415982a9009e) (w 0x8b43e1888a839b 0x1c061548832877b 0x222415987ff077a 0x17342f185e11106))) (q (q (w 0x9b61ac826c877b 0x1c9e44189c11109 0x36c22d6c5ad14c1 0x19cc2dc84230872) (w 0x106c0f087268e53 0x53408e86ad0cc6 0x99416e82f70f4e 0x4743538a048e4f)) (q (w 0x2a0435887c68f7b 0x273c2ed87bd0f4e 0x245c2d6878514d2 0x9f41af825f04aa) (w 0x16b62d187ff04ca 0x1f1c0a180db11ed 0x1c9c2d68317066a 0x222c0d187290b46)))) (q (q (q (w 0xaa441988891a2a 0x1aba1dec7ff077a 0x168c44582f715d6 0x21409745ad8b36) (w 0x1fc0a180db013e 0xc5c19a88e30f8e 0xf4c445408584be 0x174c16e87c30d9e)) (q (w 0x16c042862106be 0x97c2d6826500aa 0x27e291856e810b 0xcd43e381431599) (w 0x21612f8085013e 0x149c04fca591109 0x2fbc33a412f93de 0x9940978785010a))) (q (q (w 0x4be21c8502810b 0xf4e32e89631295 0x27a042c17d010a 0x1e9c17080e301b6) (w 0x9943ff83bd010a 0x19e40e682a91066 0x53420d40858566 0xc2c47687a70d5a)) (q (w 0x1ffc29186f105ba 0x31444289c11106 0x2140b68892813f 0x27044014085839a) (w 0x11c539416d9002 0x23c40e6c9790106 0x13c423389b70c1a 0x22d411688b28617))))) (q (q (q (q (w 0x225c40288f1136e 0x2292185c2b30616 0x12f444b88051b06 0xc2e159830b098a) (w 0xef625d89af1109 0x222411682b30ffd 0xef447889b71116 0xc2e1858883110e)) (q (w 0x1a8c33c808503aa 0xc2e33c80850616 0x18321dec6a30e01 0x6bc3ec84f1039a) (w 0xaa441c833f08ce 0x21418583bd0e02 0x73626a87a6810b 0x2aca185c17d15cd))) (q (q (w 0x1d442c81cf015e 0x8fc4b189370d16 0x2d344f8865d0cc2 0x27044418aaf1afe) (w 0x2214443878514d2 0x1f1c071816102ba 0x68c61c8b59052e 0x223442f81370ab6)) (q (w 0x1d6444817d04ca 0x29bc5928519110d 0x1ffc03a888b11e2 0x68c5ac40758566) (w 0x196c4798d151116 0x99409b80db0206 0x1e1453487bc847f 0x1f1c0ad815d0f4e)))) (q (q (q (w 0x20cc1328075047e 0x1ffc154835d06ae 0x222203ac0850566 0x27c11fc65d17de) (w 0x57444387851afe 0x224c13287ff02c2 0xef604282b300ea 0x221c04f823f0205)) (q (w 0x221413287ff0262 0x1f1c06d85df018a 0x2141598137077a 0x28ba03ac0751126) (w 0x1d4380409f8b8e 0x8b416688a880eb 0x9450581b7114e 0xaa42ef86e9090a))) (q (q (w 0x8fc3518976847f 0xd6c3ed423f8dd2 0x1fbc400423f847e 0x1df21dec8030fee) (w 0x19945228d7f02ba 0x240c2388703145e 0x2dc228cc1370fde 0x1dec15485190722)) (q (w 0x20e22b7c6a306ba 0x4dc2b78897167a 0x15be3ec86a30552 0x234c0ad8b590f95) (w 0xb8c0bd87ab08ea 0x252c08e89830916 0x258c49b88f311da 0x994455865d0cb6))))))) (q (q (q (q (q (q (w 0x1e240ae87ca8b5b 0x16b40818d7f01b6 0x15bc41b8895114a 0x17e425e8653077a) (w 0x178409b86a30fb2 0x1d411f82a9009e 0xd5c543456f810a 0x8b445487c30b36)) (q (w 0x16b641b88a7112a 0x226c0d78a6f112d 0x225c29387868c1b 0x4743d4816502c6) (w 0x19d6132865b0d4a 0xa5c18b81a30c19 0x2cf433a88f3181a 0x16b409b826501c6))) (q (q (w 0x15bc03a823f0ca6 0x32a4517460d810a 0x183441a84710a32 0x15bc04281370b5a) (w 0x15ec0e28ae68a33 0x5f40b28bcf0f3e 0x16b62bd85ca838b 0x20f40e288390d7a)) (q (w 0xd5c1ae883b108a 0x16b62d680e4838b 0x1f3c47980db1365 0x68c2d684ff0dba) (w 0x16b6132835706ba 0x36c3c7815d0fa1 0x1ab433181031afe 0x4dc2d688bf17f2)))) (q (q (q (w 0x12f42fc85cd0166 0x17c05e45ad84ca 0x1f443c786ad01b6 0x22d40b0816717f2) (w 0x2f61328137117e 0x2f3c0b3c4ff0f99 0x39461c857b16b2 0x2d622e5c1a304ca)) (q (w 0x1ebc3e7811d125a 0x172c459816502c2 0xd742d680bd0346 0x12f42fc85cd0166) (w 0x8b446740bd84ca 0x71405e88a3118e 0x12f42fc85cd0166 0x21403a823f0a32))) (q (q (w 0x202c30f40bd8ade 0x20120e2c80f1002 0x2ca0e2c1c509e2 0x7142fc88090b9a) (w 0x1fdc40383bd097a 0x1d411f804f017a 0x1332042c56f010a 0x40c517865d0b8e)) (q (w 0x1a8c15480848167 0x1d633c82b300ea 0x802042c2650ced 0xa5c14a82bf0446) (w 0x7161dc83f2817b 0x7e447189cf05b5 0xa562238134847f 0x148215fc2a1028d))))) (q (q (q (q (w 0x10a42db42db8852 0xee612a8b2686bb 0x2521dec50b14d5 0x101423383f5035e) (w 0x10a61c680050046 0x142c40085651131 0x6162148cfb030a 0x1d5c177817d1b15)) (q (w 0x17d43d488011132 0x10a467d44478a16 0x13640c282b7088e 0xe42788653054e) (w 0x1f240758786830b 0x10a628583bd1002 0x6162688185057d 0x1d40c284f50011))) (q (q (w 0x1eac28587a8830b 0x2dbc2858b70899b 0x1f12290c4f50a33 0x294427c8757144e) (w 0xdac15686ed0e8e 0x340078cbb035e 0x148425f84d509ea 0xab62788185056e)) (q (w 0x1486454850b1135 0x1e222b7c4d1035e 0x10a43e5880301d6 0x16b612f86968853) (w 0x17d440c81d90159 0x14fc21486630eaa 0x10c2d682a703b3 0x34423380f30092)))) (q (q (q (w 0x3ce22382b68093 0xa843bd814712e6 0x194c0ec825f09b2 0x3b4153853f0072) (w 0x3442b78049080e 0x1364079404989a2 0xe432982a1028e 0x3b63bd89730ef6)) (q (w 0x200c453819b0af1 0x9dc1de8cfb053e 0x245c0ec81950b2e 0x8ec12f82550ce6) (w 0x51c197852101da 0x102402482a70542 0x25cc02580f283b3 0x95448b819519f6))) (q (q (w 0x51c0d780ed04be 0x76419681610542 0x101401c8653054e 0xab427884d10092) (w 0x13d46d84049830a 0x2212076c04909a2 0x3b4441850b09e2 0x1e640a340498092)) (q (w 0x3ce3ce85ba81db 0x16020c2c24d1541 0x76620a84550dae 0x229208fc0c5023d) (w 0x17845ea42a1818a 0x130c25e8a0a855b 0x10562d785b8877b 0xb41cd841f0b75)))))) (q (q (q (q (q (w 0xb62f0876314c2 0x10a631382af1059 0x111e25e84b70559 0x220a22ac5951179) (w 0xbfc442406380c6 0x6dc45388950adf 0x213417f884a8af3 0x192457345ad90a6)) (q (w 0x19e033820a8b5f 0x82e3d382ff0f5d 0x51a2e5c2ff118d 0x50c4fd45cd973a) (w 0x24a2306c8930fae 0x177c2f98887097a 0x5042fd461f917a 0x1941cf844b01ba))) (q (q (w 0x2d444de87cd0ace 0xa6c19c8341110e 0x166c2e986210fce 0x221a14dc8f10f86) (w 0x1f0c25e851b12a2 0x22944e0889711e2 0x20e415488510536 0x201214dcd151166)) (q (w 0xa6e41c829b0556 0xa6c225c2a5028d 0x18c44a429b9072 0x15be2b788a680c7) (w 0x1f3c2fdc2ff0f8d 0xad417f80748ceb 0xabc3fb81470382 0x3142bc46778566)))) (q (q (q (w 0x16b43fc4697828e 0x1ac627c87ba8d5f 0x1ffc44f865d1a62 0x1af61748803100e) (w 0x230c434898b0671 0x103417f85d30c42 0x34544d787c30b36 0x1af42b782a5028e)) (q (w 0x18c34b86af0b2a 0xa940a38b8d1a2a 0x1a5e15582a90536 0x1a5c35ec4c511e1) (w 0x17ec3dd46978536 0x1a5a36bc7cf0bf7 0xa6a34bc29b09e2 0xba463946bd8d7a))) (q (q (w 0x1efc52285950282 0x12ec27c88371416 0x51c33b882d11e2 0x20ec14d8b8d106a) (w 0x7233bc6971a2a 0x27943bb80d70742 0x7940848105047a 0x199434786e3187e)) (q (w 0x276441087030dfe 0x20ec03284030ace 0x20dc5058595009e 0xac4098882d0fee) (w 0x27b433b85e5055e 0x20d468a86bd1066 0x7614d8b8d0d2e 0x35e41d82ff0b99))))) (q (q (q (q (w 0x23c406b849d098d 0x345400e8505106a 0xf8c186423d8796 0x50c4e980dd073e) (w 0x29bc15a80651582 0x70468a883b0b36 0x20da14dc01d04fa 0x8f611e829b1382)) (q (w 0x7411e8429028d 0x8f600e89b51372 0x1d441686270039 0xa6e1a9823d847a) (w 0x32341a9c1d70845 0x166c27d84ab0aa6 0x12dc41a80d70fee 0xef4419829b106e))) (q (q (w 0x7411e8845124a 0xd4c2a940d79a2a 0xa6e15580d6847b 0x1aba1a9c6271235) (w 0xbfc45143a18c4e 0x35a1dec8c7101e 0x138c5b843e3848a 0x12dc12283bc8807)) (q (w 0x51c609829b0bf2 0xef668a80d7054a 0x35c1de82451125 0x10a62a08892877b) (w 0xd041cf89d30fad 0x1942cd8a6f00ce 0x10a41f1880f1162 0x35c14d801d077a)))) (q (q (q (w 0x12f41228652877b 0x304c2fc83bd0d46 0x189c4fb424581ae 0xe821dec245003a) (w 0x34541de84b7097a 0xaa42fc829b003a 0xa940a382451826 0xd0453742a581ae)) (q (w 0xef635188888743 0x35c00e83a10f81 0x35c154801d0c4e 0x189c12243a1848a) (w 0x9ec4254245803a 0x29bc03387e7073e 0x7412287f90b36 0x304c15485f90536))) (q (q (w 0x761d082a501ae 0x1a22033c2b1028d 0x2f1a06bc0050736 0x91647686ad12e2) (w 0x9ee47686570d59 0xa3214dc3cb00e9 0x32da060c2750182 0x1dfc2cd825d0846)) (q (w 0x9740f689e2854b 0x3142d3859b14de 0x74147877f054a 0x210453742a5893a) (w 0xe8600e82b1028e 0xa944d4865b11e6 0xa9600e80e31096 0x246a1f1ca131475))))))))) (q (q (q (q (q (q (q (q (w 0x17cc15283cb0fde 0x357c14142a5803a 0x1adc3568c0d052e 0x23c22a0c26501c6) (w 0x34f43fe42a5854a 0xc5c3858719094a 0x166c53786b71126 0x189c32983a10d46)) (q (w 0x55c00e80e3093a 0xa9615980c5054a 0x7414785150829 0x51a1d0c9b70a3e) (w 0xbb457744159716 0x2ef228ac28f009e 0x195e4e289bd1936 0x19de3ff83791001))) (q (q (w 0x2e52344c4e10f55 0x241b7469781c6 0x1b760e988a48d7b 0x241a194c329114d) (w 0x66c5a8470188d6 0xf062ce83c08e4f 0x200427c87090f91 0x12ec44188950562)) (q (w 0x744268897098a 0x282394c415028e 0x16c44de822b085a 0x1444289804d164a) (w 0x166c2638c1d078a 0xfa432b40a1887e 0x66c2a980a1098a 0x238438686b90532)))) (q (q (q (w 0x26ac68a859b1346 0x74071849d0c16 0x1ca40a382b1082a 0x214425d884e8143) (w 0xf160a08a148457 0x1f34032819b01b6 0x13fc402888716a2 0x7425d84bd0956)) (q (w 0x1314194888487d3 0x34541f488a51006 0x28411583e99356 0x2860a382b1082a) (w 0x115406283e90c25 0x10540a382b10142 0x2af42328b8e8143 0x5040a987cd0f16))) (q (q (w 0x1942cd89ab0ffa 0x221c0a382b1100a 0x214425b88a50986 0x7420a80a10982) (w 0x29bc050c147055e 0x27ec3b88a1487d3 0x1e92289c06501c6 0x203a309c0e317d2)) (q (w 0x1bb427186578c4e 0x55c30986dd09f6 0xc5c28281470ff2 0x7433c806707d2) (w 0x108a309c0a11a2a 0x1f0465b877f1702 0x144c0ab814302aa 0x34542cd8613173a))))) (q (q (q (q (w 0xfa418b80a1028e 0x1af21f4c01d0cf2 0x166c3fe4513801a 0xc5c5374613803a) (w 0xfa450980650c26 0x2752309c0a10cf2 0x19e430987f90c4e 0x169c0e946138142)) (q (w 0xf2c05081470c26 0x127468a8b9c8c27 0x1af605081470c26 0x26ac27f8acb0f75) (w 0x184c25b86bd1002 0xfa45098415003a 0xfa603380a10cf2 0x184e26184b70851))) (q (q (w 0x200445180c51739 0x19c3138d150c26 0x10540a385f31236 0x1af61f480750142) (w 0x51c0e98b9d1789 0x74e1f480a1082a 0x255c04c859f1999 0xac40e9851f1792)) (q (w 0x1af40508147004a 0x194c25e88928133 0x121404c862703a7 0x28435e841507d2) (w 0x149c380877e8d7b 0x29bc18b8be90cb6 0x19c3fc8d150b36 0x1af442584bd109e)))) (q (q (q (w 0x105400e80750132 0x2661f480a10a0a 0x28626184b71109 0x28444184bd1129) (w 0x74c261889287d3 0x12ac11e8db083a7 0x10562cd84bd09f6 0x94c35ec5010f95)) (q (w 0x213c5c281571596 0xad418b84150852 0xa3c03a859b14de 0xfa4050860b003a) (w 0x28604c827d018a 0x182c21484c51149 0x12ec30f4415818a 0x28630580a1082a))) (q (q (w 0xbf220ac075109d 0x19445287ab029a 0x200c2bc84d309c2 0xf2c00e82650566) (w 0x26406288a70142 0x12a45cc869685fb 0x1304452801d0f56 0x26406282fd109e)) (q (w 0x1bcc26342fd89c2 0x31405083cb05fa 0x2841e582ac85fb 0xab617e875905fa) (w 0xbfc40242fd888e 0x424353847a8853 0x198c082444780ba 0x24c5a145798d6e)))))) (q (q (q (q (q (w 0x22cc1bc827b05ba 0xbf425d80a1003a 0x9ee04c82ad09f6 0x28400e82450131) (w 0x13ec0c687c2848b 0x91416e8093055a 0x201c12e8864848b 0x794084878d00ca)) (q (w 0x214c35681570cc6 0xb745da861b11da 0x186c04988c28c37 0x7404c827b048a) (w 0xab427d82fd0142 0x12a406d8b44848b 0x193c40082b3109a 0x99420187a9029a))) (q (q (w 0x225c27d80a1003a 0xbf412288990976 0x28604c82ad096e 0xe72122cce117f1) (w 0x2ad413dc29711ea 0xa3c027869511a6 0x10a444342ad84ca 0x28449242fd9166)) (q (w 0x88c01a8b4e8143 0x192447f810517f2 0xb8c38686b90cca 0x1b6c251870505da) (w 0x22cc44b80e308e2 0x10a613288a5116e 0x105645286270829 0x186e40086db1005)))) (q (q (q (w 0x7420a86831295 0x23c40e984bd098a 0x2640be83cb0142 0x14a42be83828c3f) (w 0xa5c36981c70a56 0x16c47987250c5e 0x91435286ab00ae 0x994147804f17f2)) (q (w 0x1d448d41c782fa 0x170c23c81c68a57 0x74c30f83e901c6 0x741e588f10142) (w 0x99414841c78132 0x187c1f480e30132 0x71c00e83cb11e2 0x2efc4d086a48523))) (q (q (w 0x16c12244798a2a 0x29f40ab852a8a2b 0x71c148851508f2 0xfa444b889d01c6) (w 0x7413285f30c3e 0x23c40e984c3098a 0x71e04c83cb0142 0x2d3a148c4a10039)) (q (w 0xa14476818105c6 0x1ae43248c0d0446 0x99429f82910e1a 0xf2c05088f103a6) (w 0x11e600e81c70132 0x1fbc250c2a51001 0x130c262853f0852 0x28447881d3097a))))) (q (q (q (q (w 0x71c29180990796 0x126c3834429803a 0x10a401e829108f2 0x26413e801d051e) (w 0x12f42628414807b 0xf2c05088f103a6 0xa46250889683a7 0xf414b86b30df6)) (q (w 0x26413281d301c6 0x23c426184c5003a 0x11c4148403d838e 0x13140e3803d03a6) (w 0x7201ec8f10986 0x22620e3c1d30fde 0x23c426181c71a2a 0x1d4425403d807a))) (q (q (w 0x189c1028061038f 0x19a432882c90c22 0x37c00a80030c5e 0x49c09180db01aa) (w 0x19bc3b281090206 0xbbc35686490cc6 0x994147804f023a 0x53404c803d003a)) (q (w 0x12441ea85088007 0x198c4b887190212 0x74e050803d1126 0xf444980651431) (w 0x12cc55642918142 0x5d41488bdd06e6 0x1ab4485894b10ba 0x53400188a303a6)))) (q (q (q (w 0xf4050801d04ca 0x13cc3e441d38132 0xb2644b88950523 0x15bc17e84f30dad) (w 0xb144cb81ad0382 0x814092811303d2 0x18cc32a86670d02 0x15ec5e089f1156a)) (q (w 0x16fc23983730d52 0x37c1648a530922 0x1ef408280db01aa 0xf4147804f0a7e) (w 0x198c35288f305de 0x47435689710cde 0x99405081d308aa 0x265a092c01d0132))) (q (q (w 0x7a4162805f0ec2 0x19543338113040a 0x3f455a8123024e 0xa3c02780db01be) (w 0x19bc35288f305de 0x3f6132811d0d5a 0x88c3b0806500e9 0xa5c47f89b1006a)) (q (w 0x15ec5e080fd0636 0x11d41b980190d52 0x294c24885bf08e6 0xf4147804f0a7e) (w 0x25c433186a511e6 0x264132811d0d5a 0x36c14840fd803a 0x2004159884d0636))))))) (q (q (q (q (q (q (w 0x225c44a888300ca 0x198c01e812501fa 0x74c22a811d0d5a 0x7404c82650142) (w 0x2292089c92701fb 0x3f408984c1096e 0x28400188b08227 0x3f42f189bf0226)) (q (w 0x28456b8b1c8007 0x28442e801d0132 0x231c17f880f0566 0x284451803d1126) (w 0x3f668a89c10132 0x12ac27d823d0319 0x1abc47887c30b36 0x26424286271a2a))) (q (q (w 0x189c5c180fd007a 0x19412240fd81fa 0xab2089c26501b6 0xc7c190847502ee) (w 0x50c5658a2f0166 0x25a4248412581b6 0x2dfa0d6c9f102f6 0x26413281ad024a)) (q (w 0x230401e8889003a 0x6b41598806835b 0x268a0d6c9c11132 0xb5c2fd41d3866a) (w 0x2641bc82b303a6 0x74e0d6803d003a 0x27040e982b31001 0x44c5a241d380ea)))) (q (q (q (w 0x6b40e9807505fe 0x6b64e0801d0132 0x26413e802d0a69 0xb628f85e1007a) (w 0x3f607e8d150359 0xbfc27784d91185 0x13bc37641ad8132 0x1e6a0d6c1ad09b2)) (q (w 0xf417e81ad0416 0x3454159809900ea 0x74e4e08896835b 0x13645b841e9835a) (w 0x1ea2111c4d509de 0x7a425d8223124e 0x12ec47841ad835a 0x265c255872683d3))) (q (q (w 0x227c35988f11356 0x22cc01e8887003a 0x28422a809905d2 0x6b40f4885103a6) (w 0xe00180fd1a2a 0x2e3419482b31005 0x3f601e8003110a 0xb401f858701ad)) (q (w 0x3f428f82b30742 0x9f400e828f171a 0xb6001803d0132 0xfe001803d0b4d) (w 0xca4401825d00f5 0x198c0f28789007e 0x221400e88ed0d5a 0xb442782e9007a))))) (q (q (q (q (w 0x28400188b10132 0x44c401402d971a 0x29bc19a82b30f96 0x26400e8627109e) (w 0xb445280a11162 0xfc453803d110a 0x5ec2a840038006 0x67447786950f72)) (q (w 0x99407188f3052e 0xfe670811c805b 0x1ee177813907f9 0xb206bc7a90f92) (w 0x16e2016c2651306 0xad43398335025e 0x1414152859b14de 0x7404c827d051e))) (q (q (w 0x7b207ec003093a 0x75c11e89e3157a 0x3f4050828f0566 0x166c01e849d0b4e) (w 0x1c2c252839f16a2 0x268c18b8c0d0d6e 0xc00e80e30132 0x11bc2168a9e81fb)) (q (w 0x108c2d985110872 0x6e45d883570b72 0x2d4411780fd056a 0x1adc38584a5073e) (w 0x166c4d18317181a 0x9f414785a711e2 0x127401e80a10132 0xe001801d01c6)))) (q (q (q (w 0xf9c041805303c5 0x2a2c5e7824f157e 0xa041a881750476 0x1acc47989630d92) (w 0x9940a08d53063a 0xba44738467093a 0x13143ec89250b2a 0x2e340018883109a)) (q (w 0x7603a82b1028e 0x1e843ec840d1891 0x11c452983491096 0x1d400e80250466) (w 0x76158814704ca 0xf603a84f1109d 0x13c427c8ba10f95 0xba447686a511e6))) (q (q (w 0x51c00e8265007a 0x1314442403d8562 0x14e2ef89250262 0x74029803d0b29) (w 0x13e452288e0803b 0x13c441b816b0a4a 0x249441d884505d2 0xcfc41a882d0fb2)) (q (w 0x2e34282801d1066 0xaac03a82b1028e 0x29e406e86b0803b 0x51a01ec0031012) (w 0xbb434c40538606 0xc8418f84750c76 0x1641fe8a550036 0x50c05988f7145e)))))) (q (q (q (q (q (w 0x1fec27f87bb01b6 0x1d400188091016 0x5b4157814704ca 0x24c3764099893a) (w 0x365a050c4fb1606 0x2014050880f0132 0x18e433d409989e2 0x69c33b837b0d5a)) (q (w 0xbb438284890aea 0x186c238841705c6 0xf2c4058801036e 0x200c1d380e304ca) (w 0x22c04785028143 0x247c17b85a30472 0x303414b83170336 0x19e412f80e304ca))) (q (q (w 0x1ae433289a90ef2 0x20241d384a50e1a 0x200c07180750006 0x534474408f900a) (w 0x2014047879b01fb 0x1d40018809074e 0x282047c80301c6 0x1d40018809171a)) (q (w 0x2646cb8679011e 0x2662388cf2811f 0x28631d867f18d9 0x25ca089c6230311) (w 0x203c42487dd03e2 0x23c40685f50c46 0x1eec09e8b68825f 0x6dc089416b89fe)))) (q (q (q (w 0x1994242816b1006 0x23c406812f0eae 0x303c0b588028227 0x4bc3ab86650226) (w 0x2802089c08f101a 0x2034311880f09f6 0x188c4ea412f811e 0x2034097816b9006)) (q (w 0x20320c4c801011e 0x6220b5c08f02d6 0x13ec37641138226 0x13840db84e30313) (w 0x58c12f85f6833b 0x1e6c0ce8c52835b 0x44e089808f101a 0x67627f80c51005))) (q (q (w 0x203c2718a5b0dd9 0x1fdc047880d0c46 0x275c0878330836f 0x199449b89750e32) (w 0x1d5c3a7874d0eaa 0x25cc208813d0bea 0x139c2cb87bb100e 0x28fc0ce88091816)) (q (w 0x20045988b030c0a 0x202c311812f101e 0xcbc282808f101a 0x43e0db879b0fee) (w 0x5aa097c91715e9 0xa72087c113021e 0x43c402811389ea 0x67606d834482d7))))) (q (q (q (q (w 0x200428584f11005 0x23c406816b036f 0x6da087c10f100a 0x119405441138226) (w 0x31e063814682d7 0x13e44018c090f75 0x1fe4351880109e2 0xf440141b7811e)) (q (w 0x20140db87ff09e2 0x23c3fc86271002 0x5b624e816c807b 0x244401ec03d101d) (w 0xf20b6c16d090a 0x5b45c68803018a 0x43e08787f8807b 0xf601e81131019))) (q (q (w 0xf44028629021d 0x168c0858620821f 0x24c21085328217 0x2bda089c10f101a) (w 0x316409189f5021a 0x1bfc32486710e4a 0x5b60a88bc70e06 0x27fc14f80051799)) (q (w 0xad429b85db095a 0xc1e1892503e6 0x6de2c584250126 0x6dc403855902d9) (w 0x1424229844d0ef2 0x2c7c08984ff0f76 0x5440858991028e 0xb7427184210f36)))) (q (q (q (w 0x13742c580931002 0xc40487fb0822 0x1ba43ff86050c16 0xf4402808f0ff2) (w 0x314401810f101a 0x3140c488028127 0x23c3fc86570126 0xf4402810f101a)) (q (w 0x23e13a8146807b 0x51a049c5ed1049 0xc040a3410f831e 0x54614681468227) (w 0x51a0b6c905028d 0x3240a340c38186 0x6262f281468193 0x51a0c7c5eb028d))) (q (q (w 0x17bc0a341b78be2 0x74e15181468373 0x51a0f4c271028d 0x62c0a341ed84e6) (w 0x6460c881468317 0xaea0c9c193028d 0x9f40ca41f184fa 0x66613e8198832b)) (q (w 0x51a0f9c289028d 0xbec0a342238622 0x8f64c88146845f 0x51a077c0ef028d) (w 0x9f42e742459212 0x9ce5c0814684e3 0x51a066c27d0199 0xf440a342759572)))))))) (q (q (q (q (q (q (w 0xa261c981468503 0x51a146c64b028d 0xac0a3429195ca 0x32e13e80ca8057) (w 0x51a0d0c27d0341 0x2cb40a340c18182 0x9f613e8a9a853b 0x11ea0a3c437028d)) (q (w 0x22ba151c38112de 0xc44d42a5856e 0x5dc14342ad9142 0xac60308a04855f) (w 0x1d8a15ac54d00e9 0xaee60585850ba6 0xad6355868b0569 0x13b416c859116dd))) (q (q (w 0xacc401834713ee 0x229a162c0031152 0x9941628c391246 0x200c1a389f70cf2) (w 0xad440142c58566 0x27dc00188a90566 0x107c29b42b5868e 0x161c11d82c98b76)) (q (w 0x15840328b6f03a2 0x5d459580750a02 0x1a2c5ac87cb056a 0x99435286ab11e6) (w 0xd1c4fb81a30cf2 0xc45482b31006 0xb262c382c8856b 0x27dc13282b50509)))) (q (q (q (w 0x14da16bc679068e 0x13e42c384c70732 0xb5c0ba850116de 0x1a5c03a83cb136e) (w 0x1a1216bc34713ee 0x2cac52188590bfa 0x9944c181a3114e 0x99413d42fb9006)) (q (w 0xad417d82d70346 0xd1c4fb82c51162 0x1d433c80031152 0xa5a13dc2b31006) (w 0x243f842b58af2 0x7b42ee42c5801a 0x7c17a41ed8c12 0xb5e59f8890803f))) (q (q (w 0x4c217dc0c51a49 0x7fc43a42fd8312 0x87415e8a3283ff 0x7e46218c2301ca) (w 0x168c14e8899129a 0x162c605889b0b2e 0x18145988b03147e 0x2efa072c4111146)) (q (w 0x188c072429d92ba 0x13c427d889716e2 0x21433c40e5928e 0xc06001889b01b6) (w 0x50c14b88f513f5 0x19e444b80db04ca 0x68c18088991376 0x226c03a82b31002))))) (q (q (q (q (w 0x30dc0a843018006 0x1f6c4a984250bae 0xc0e0dc83051816 0x2b6a119c0250465) (w 0x13343da431189a2 0x258c49b88768637 0x1e431a86548663 0xd160bb8c6880f3)) (q (w 0x25c43b28a7b0915 0x1ce21abc6ad0c92 0xbce2c182f30d7e 0xba417386891161) (w 0xe4e13d884e8703 0x16ca1d0c27b115d 0xe82104ca3f0412 0xf4642783a1856e))) (q (q (w 0x13aa1eac381109d 0x161410943e78842 0x1164109c4eb031a 0xe3c1f9842108ce) (w 0x2542b884ea882b 0x127406284179652 0x107e28284150bda 0x84a214c97f0211)) (q (w 0x65205bc0b709ba 0x1dec1dc802904b6 0x2d54275802999f6 0xadc2828c29016e) (w 0x134c150441f883e 0x10542f68416886f 0x235a20bc41f086e 0x147c5768bfd0046)))) (q (q (q (w 0x105c0b784d10106 0x6840434417882a 0x861c780710042 0x1dec10381dd0329) (w 0x2dc01084eb19f6 0xfea0d0c41709e2 0x13c405b81a107ce 0x2dca0d0c38f082e)) (q (w 0x17b461485f90052 0x22ec27880b709d6 0x13c405b85f911b2 0x252014c1a10bda) (w 0x2a2a05bc4050ae2 0x11042da819503ba 0x2541f580211652 0xa420a838f1a2e))) (q (q (w 0xedc1cb821287cf 0x17b420a80b707ce 0x22bc06280290342 0x20a0d0c0290342) (w 0xa420a81a115da 0x5bc27540298d46 0x9f42ec806d148e 0x1406580870a5a)) (q (w 0xfc2014c5ed0052 0x144c138836f08b2 0x712065c38f08fe 0x1ca0b7c00d08b2) (w 0xfcc366846b03be 0x2fc1b6837107ee 0x137c0b780cb010e 0x2a8a014c38f0052)))))) (q (q (q (q (w 0x861c780290042 0x144c0b782890815 0x31c26f80870bb2 0xa61c780210522) (w 0x102c1f984670425 0x84148836d080e 0x1a6a014c029071e 0x912039c16f08be)) (q (w 0xa2043c2890bb2 0x84043838f00e6 0xa631188448043 0x1ce5228697106d) (w 0x21e311814716a9 0x116405fc62300f9 0x31415b40cb88be 0x8425a80cb028f))) (q (q (w 0x5be27082128197 0x1f320d0c47f0a25 0x32c5a141c5827e 0x8425f845f08b2) (w 0x214412d83908197 0x12d415088bd0c4a 0x2142109c021097e 0x168431283910ce6)) (q (w 0x12fc25a82a1117a 0x96c3bd42458042 0x1894096885084e3 0x32c1098b430b0e) (w 0x12fc25a82a1117a 0x10fc1fa42138042 0xe3c2c481950046 0xfd213ec2130196)))) (q (q (w 0xa461c780231902 0x9f41488d790329 0x84c31288510196 0x12fc25a82a1117a) (w 0x16bc3ab427d8042 0x22d426f8a510f5a 0xa8445e85ed0ae2 0x12fc1098805096a)) (w 0x5d413e8b430042 0x13ec021097e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,28320028682343657189770627135904773739536898375684),(1,2040039),(4,13826097285),(6,13826097287),(7,13826097299),(8,702641815212294172),(14,136904298537032),(15,515044718680813020649050218548),(16,125908578640073),(18,16979255381),(19,1116971880478482441),(20,1135007169776459830),(21,127008962437172),(22,68627642574071256218776735126068305961),(23,59243416400319521383055493),(28,139103321989303),(30,1376296),(31,4611924736697375571976),(36,1013416031312355400),(37,4178646852091206847815849136537744),(39,1491011),(41,106115556941876),(44,3800358072196891148295),(49,75264044950195159594098772),(51,16711491636),(57,117659959279639),(58,16711688264),(60,188186834870795995242748231684),(61,4611933745546032029718),(62,138552291197052),(65,126458200121478),(66,3800484172986658922518),(67,9298118372237341630516),(68,62870046294216368882516103),(71,12013690932),(72,69823804974946434722029711),(73,1040457422299840717),(74,1035945575865442438),(76,391859898771750929),(79,46732666994710),(80,6247229765881876970832994345467908),(86,117660697174102),(87,186922681163795),(88,711654507393851420),(89,382835107800809494),(91,73752924569161172321362054),(92,1008923972664475713),(94,51510100117918976274520047852777078806),(95,1135020369486225505),(96,9002970478055991173172),(97,86321663090740),(98,2072663),(99,117108525670452),(100,117107988668468),(101,1031441426683601017),(102,116558702747701),(103,886471457437845056170932953120),(107,524934334982823161543610769430),(114,532378297082370991666768568361),(116,126457528705126),(117,1261030437732663313),(118,1139548157161881652),(119,1116998818513469492),(120,1040455768535515268),(121,1139540463466447041),(126,436896997308604438),(127,187471631818774),(128,382851050450894856),(133,137454792868015),(135,95118829854772),(136,193528073035808),(137,106115557072948),(141,1387177408398270493),(142,1387177408264028189),(143,139102583791737),(146,2150175604047065567884489938690052),(148,1135017063770292289),(150,129756332302505),(151,869298094659068061),(152,136905574064343),(153,1135023660840157249),(157,31133049917344037193621526),(162,711654512695975969),(163,16980295801),(167,139104932602047),(168,9002857882567748780084),(179,123159731503134),(181,7563957791725995524232),(182,56825417196149820548546612),(183,9335083948771299147980),(184,906280312082334367367880622150),(185,13208413752811003355174),(194,626460531142316860569103245448),(195,138553499222223),(196,16712114228),(197,125905424130100),(198,15235399884),(199,16980549684),(200,125905692565556),(201,125905155432500),(202,774711505958502453),(203,196266852524068),(204,1026913085091250229),(206,4464580480334823677969),(208,117112150016204),(210,89464348038147043164749831),(213,8376892688969767052955846305038345),(214,7674768878700193783944),(215,127008694149313),(216,13208413748962577801223),(219,16443416628),(220,16443547700),(226,1008893184392306705),(227,136902620020800),(229,106115489849489),(230,1013427027569082396),(233,12282306612),(234,1121513418626170952),(236,32946918298147842523758608),(240,1261061227816607773),(242,153936527368209),(243,13134536697924534214661),(244,12282388532),(245,307041168638452088749129302044),(246,1099002567986733108),(247,154487222591510),(248,136352328122421),(249,12684927028),(250,10920940906132697063460),(251,22951944259),(252,12483674284),(255,13134550210374361554989),(256,307041168638452088749129244700),(258,1207024624592855044),(260,139104194756797),(261,68916151118271621449981980),(262,12953395252),(264,9335083942723515293860),(265,8449568162991865536608),(266,130302598029444),(269,13208337187768912715823),(271,1117010913141383191),(273,139100905775156),(274,7261357684284088551168453196193858),(275,13208337187768711503919),(276,869298092913451057),(277,9187455935386055524416),(278,3800484189479467655209),(279,103915527053364),(280,76473081517828225705246889),(281,8322211925),(282,4612077878327770497053),(286,139100905914420),(287,7121289987050045800602),(290,8449568166292547903584),(294,7674633752569565028488),(295,72241804197143180798927044),(297,1139528367697674444),(300,1139523968308584512),(310,9298199470020815724701),(311,17613974854745491238302311272268480516),(312,1031437028100153513),(313,797224555756265524),(314,783720903834050612),(317,136903560536150),(318,69218862391227163452637237),(319,18135842874291025558609932),(320,1139547057448484916),(324,1031448572971753524),(325,1139547059529613432),(326,1139536614034841652),(329,99135754595081671299113028),(330,7637807818416556556438),(333,16711753921),(334,13909299928128406593577),(336,139103255052384),(337,12545173134338767101957),(338,16644751446),(342,116556286443604),(343,1387141674136084521),(344,153936527073297),(346,247725469846388744),(347,14362288214),(349,1139547610291929276),(351,12953509940),(352,76473561164708684857049252),(353,227054990180407),(354,113263389163550),(355,886464203882927368394676707396),(356,125907840139428),(357,61964864567030738534408327),(358,139104597369025),(359,1117015861279785025),(360,1121521664493649974),(362,119996218165282677155168274),(363,10331293683944152965152),(364,16980238526),(365,138554371768492),(367,207263780880439),(368,30528955852337957107376150),(376,36573991008493446672064585),(377,307042075775552169938994429980),(378,106115557081140),(379,106115557081245),(380,76473782561670215486791873),(381,1116958684795822145),(382,136904298913844),(383,454910296507981865),(384,75263565325831590744875039),(385,9335083942172886859828),(386,139101174472756),(388,544992735355519031),(389,11363757354887399415837),(390,30528070408617471045271574),(391,139102516789344),(392,1013427027972718656),(393,7181353014),(394,7084369465202650300469),(396,14905446628856175190060),(397,9150598488138068492316),(401,544992736026288150),(402,9224241334949502181530),(403,106115691282591),(404,8412679184485817327657),(405,106115691372716),(408,229253879136309),(412,12819292332),(413,3837283095438648672264),(414,8523220018653901873302),(415,9187455929888497270838),(417,102769025321353052179472439),(418,89464532510094128935411720),(420,391859901187940405),(421,31433842382079912250097672),(423,7895661374394757357609),(425,65591309826833867824857160),(427,1391681011582672956),(430,130855844028592),(432,80273342496835),(434,1878056573977665577),(435,15090697708023262289952),(436,36574064795469738422878230),(437,108311694327940),(438,109411205955716),(439,116008275722372),(440,124804368744580),(442,557138307605726130160761192582),(443,107599010100150317097787465),(447,102762605831897403118108676),(448,7896165777551680577589),(449,11953868503918762827785),(450,30225802132270614308765700),(451,6653432566578965862610439078215684),(456,13893181616),(457,136903559659584),(459,1117016416941883512),(460,125908377256133),(461,954875284611965060),(462,153936527171606),(464,14362878038),(468,47833655017479),(469,262474421489152474352848510994),(471,8523368657784785150088),(473,22817710099),(474,13960077457),(476,112713432309933),(477,1135034115059949692),(478,1121521665835827272),(480,1139542112868245588),(481,1121522216464916676),(482,19647332212721736380235784),(483,569517707998579934007720591494),(484,15436906723),(487,886454532439467932373360123908),(488,14362001472),(489,154485075124260),(490,7896165835827206135861),(491,1697913690206576695),(492,15052921508301967499268),(493,13960339632),(494,12544263398417475641350),(496,12101532530700077006889),(497,7084252339178490732566),(498,62870636653085369849487502),(500,1121515609998917704),(503,1265541735216627734),(508,1387137825644027909),(510,270246217769025558),(511,23958126600),(512,108207678867607536974618697),(513,1139527267782991956),(515,112709740839044),(516,15503827137),(517,113809252466820),(518,138553767764175),(519,129756332138661),(525,129660983885322677324611613),(529,15973589168),(532,10331149569310933524512),(534,138554371768461),(536,108211478896886720404004943),(537,13208337187768711651407),(538,139103322087600),(541,270245117116547080),(542,7637744768020833730696),(545,38219645829515324900525405569062936712),(547,3726571094802541314053),(548,20771337624603474639971722296952266783),(549,16711606324),(554,138555176222816),(555,544992736026484767),(560,1787965338030366724),(564,36574064795469738422902806),(573,1387164214124494853),(577,12101528030948740333609),(579,15385052987366054633508),(582,127007486189744),(583,16980418748),(585,292763115253374984),(587,47833453879328),(588,1008921229388414992),(591,15237483539475651289110),(595,56630687998025),(596,3578961114515558866966),(599,13423403159),(604,1013428127148851396),(615,1117009819401953400),(621,138003743408332),(626,125908041441425),(645,123703179010133),(646,138553566339196),(647,1135025311919300631),(651,7674768869354546274446),(652,8301998720051614154873),(656,8486515701484524347494),(659,10330613578273650974737),(665,13960208573),(667,129757741613220),(669,138552894808188),(670,8486529200182671515712),(672,1059714456471250064457429590046),(676,1396146124611698710),(677,591804859687790478531419766951),(678,10920936402533539455012),(679,3800484180133484576809),(682,13134545706772720951337),(694,3948067158065498464297),(696,1099005318041018569),(697,15237474523479968129046),(699,3800484190580992712745),(704,1639370194458083372),(714,138555177050236),(716,15385071003414905135109),(724,1139548709803647145),(726,68916594038346598693904425),(734,117661435682902),(740,1035953266741813289),(741,76170738909512337499529257),(742,1026874047126208553),(744,47832447107104),(767,31435207625812043975131144),(768,10920940922624901677063),(769,125907236135081),(771,108211479504873220928626761),(774,693322591705857941982692057110),(775,7563957791726800871560),(777,1121515618522071112),(778,15348808041206825885737),(779,136353871921272),(780,463918595274367017),(782,123709420126238),(791,1751936540138848260),(792,31435797935134300738854948),(795,9003029036947050184876),(797,1823994134176776196),(798,1842008532686258180),(799,32644797613767974040477737),(800,6937173413731375992851509940633687),(801,3837386685926659776553),(802,15503728823),(803,1769972931565568044),(804,3547445),(806,14352044320389790793794),(807,3726571094802541387808),(809,138552828133500),(812,139104597016685),(815,12101532542244949114885),(817,3514649),(818,3547417),(821,3416349),(822,2793757),(823,3514653),(824,3547421),(825,15973490865),(826,68916151127278820704722974),(828,16711688244),(830,102769025321361848742297632),(837,3481897),(838,10330568534581466963999),(839,3547433),(840,9298194951023394496617),(841,269902968788186869195566759980),(843,117658347823127),(844,1819512527466643500),(845,972891882211803271),(846,391859901724811305),(847,139102180999341),(849,16711852233),(851,2531609),(860,3547447),(861,9335174020763913715912),(862,117661636411422),(864,7010555477762455625873),(865,32038895686787773401235486),(866,8523251546600273862791),(867,1121512867729408064),(870,1031448573777617060),(871,11363649245956354228265),(872,139102180974737),(874,108307599851528),(880,1387177409069375541),(881,3481929),(882,3514697),(883,13134568225872583925796),(884,139104932782281),(885,3467936037169352932579636176921313463501062175),(887,1026900988382969956),(888,9335174023512558469308),(889,139103322161238),(890,900800198816596040),(891,1134986279256858657),(894,4612172453921891459101),(900,3210062267336079253535),(901,3514711),(903,954843394345042004),(904,864771401797632064),(905,226513421869088),(907,9298194966416557285481),(908,3514721),(909,1134987379439861884),(911,3800421132486070943752),(912,15385071003414905397316),(913,1139541561568526509),(914,3481957),(917,136905573982409),(919,1540287703248609299),(923,1860034478551121942),(925,153935990300689),(926,963850593599782998),(928,12618036865012607639574),(929,3991983132392807325053001755908692344842821636),(930,819735405523927094),(931,1035908187637710950),(932,1008886589873487968),(933,8486511133003174191143),(936,136901479456832),(941,544994935452770340),(942,8412616123651780976745),(943,3416445),(945,1121526064957112516),(947,6247244621162532862840330510475270),(948,4464575966839457521686),(949,105565331456053),(953,15504023687),(957,125907840344240),(960,139103590695108),(961,9335169511116435325048),(968,1878056575655387177),(974,139103590424753),(977,99135754568063921825587208),(978,27649114134),(985,127008962633926),(994,711649014467035166),(1004,136904567431369),(1005,1139536613296578748),(1007,7932964725840985636894),(1008,136353267941496),(1009,4464575992129231691817),(1010,14027399301),(1012,4464580486932766097461),(1013,544992733543440434),(1014,1035953272043544681),(1015,5839167543),(1017,1040457417802956932),(1034,15237402456538739040278),(1035,130857253478605),(1040,196269604249673),(1043,2150190453584401461496005454520324),(1048,15101165703),(1068,1387177408666705956),(1072,22951944211),(1078,7379517371482253041727),(1079,1008892084880941089),(1081,1139536064413335652),(1086,1116972980930379896),(1088,267426484283635804529978843172),(1095,15052993570294320373764),(1110,9150598488138068787264),(1116,107598235323386772274356229),(1121,125358151663716),(1125,108203325431501441642864647),(1129,2150098843603716459575852614696964),(1133,1540287703248683081),(1134,1540287703248683087),(1135,153938137702422),(1137,12953575596),(1138,3416421),(1140,47833453690902),(1141,391851652635869192),(1142,169328817659957),(1143,3383639),(1145,3383607),(1147,279253417023766550),(1148,3800421139085892329494),(1149,5838733331),(1150,188022327238678),(1151,1396149973036736534),(1152,11437373172956055117855),(1153,22817726549),(1157,1387144422915194909),(1158,3726634162791054237737),(1159,188022327394335),(1160,139104932864215),(1161,1261038134314115080),(1162,1067469668241670228),(1163,12953534641),(1164,1040457422366949576),(1166,3800484190580992712726),(1167,869299194304897169),(1168,9150310206077084893214),(1170,16980582616),(1173,33249297426094277419122710),(1175,1026926830597570717),(1176,16779108542),(1177,1139544861512794276),(1178,127008962699471),(1179,3416405),(1180,1139544861513105604),(1181,9335178535360133603501),(1182,25692699239116720486719500),(1183,139104597409980),(1184,8486529217774857560160),(1185,1135034114992636076),(1186,1261055729318944809),(1188,27917549576),(1189,169328482099236),(1191,139104060145843),(1193,1139536612960993444),(1194,262470492037476332793191841836),(1197,391842307055550483),(1199,67707225059972261620408361),(1200,15504023750),(1201,3416373),(1202,3726535066004918345736),(1203,2793781),(1205,7416460400330923974791),(1208,3514709),(1210,3383655),(1213,27985092659),(1216,972890232944361608),(1217,11363757328498919055401),(1218,136905573966025),(1219,7342659925882862485639),(1220,8486511172590022500448),(1223,7563957791725995540620),(1225,12581147876616525348872),(1228,139100905914525),(1230,2150158270771006118234128973406212),(1234,89467041267314542250369062),(1235,15973351505),(1236,1261061226876813329),(1238,31133049971385583588941855),(1242,864791192402665526),(1243,16711983320),(1245,136904567431383),(1248,16711868629),(1249,8412724196295184293984),(1250,1135037963283595468),(1251,136347764326487),(1252,954868682508214356),(1253,194069507047477),(1254,130855776870576),(1255,16845750444),(1256,139103657705574),(1257,436896997308620808),(1259,102769025321353052179496992),(1261,22817710131),(1263,1265559329550417942),(1264,869298093920936096),(1267,1261061224729329681),(1268,9297870650064822001717),(1269,7084207323526202335329),(1270,8412616117598292582454),(1271,10330613560680525324305),(1273,1013426478283128862),(1274,107598382910852910686052425),(1276,9335151503865019850935),(1277,1261048030589878294),(1278,18791604256),(1281,16980492493),(1283,900806792731754519),(1284,27985092676),(1285,1139528367697477686),(1287,11437445230550092947487),(1288,117111814070405),(1289,105563586043937),(1290,2287643984012358369288),(1291,1135044003617046582),(1293,1265567026332999721),(1294,3210116308882340233238),(1295,15100780628),(1296,1135037961806938236),(1298,113812943798447),(1300,76169927563578650085531772),(1301,134706147893431),(1303,46734747369494),(1304,18858287186),(1305,4575283464424686755886),(1308,1396151622304055327),(1310,10921215611965601529864),(1311,16980492478),(1312,118210385682465),(1313,10920927395334150496294),(1314,100066162040855),(1315,1099004218328064201),(1316,1071983720074371111),(1317,544992735221162020),(1318,1121512868400496694),(1320,206716307038249),(1321,4612068869479248314397),(1322,46733807845398),(1323,2398324448454615752712),(1324,118210922348574),(1326,10920940906132697063462),(1327,13208364209916567248966),(1329,127008962560166),(1330,8523413684433733386406),(1331,855784545655636019),(1334,693322589639669468495813730345),(1336,4464575984431777882153),(1338,31434469602905265436540945),(1339,13208620918393929523298),(1343,188022595969055),(1344,75564874335441879278280861),(1345,1035937873579024425),(1347,15973769406),(1348,1071983718196297894),(1351,9150620954448621805607),(1354,130856984895664),(1355,13208364209916567396390),(1358,869299194304913553),(1362,16948995741288587545664319651470950404),(1363,12618036865013211799574),(1364,9297978755151536250903),(1366,9298185943824139460677),(1367,46733807845384),(1371,1697904891965784086),(1373,4464575992130506776617),(1374,13691510880),(1376,106115690315806),(1377,153933775626259),(1378,136355482534008),(1379,1139547058858344568),(1381,382840056878202911),(1383,108202698242201285109932073),(1384,544992733207896100),(1387,35737819324447),(1388,14647975838707683164191),(1389,113263389442112),(1390,3579051196404717658141),(1391,544992736026271766),(1392,62871559003799854209179781),(1393,869298093987987615),(1395,1387177408263913501),(1398,1040457422299799716),(1400,1013427027637223620),(1402,869298093987979421),(1403,37480722203628425615786028),(1404,1639378441399271473),(1405,153934379614213),(1406,421967749342159459622661963987299036446724),(1407,10921017467326362361892),(1408,1139547059462455416),(1409,16980123837),(1411,6936846554941240811728777723265028),(1412,118210385412126),(1413,6287809439765410196378456122703894),(1417,66527433064456),(1418,544992732268199953),(1419,563009332753899549),(1420,18858582120),(1421,544992731664138248),(1422,138552894521374),(1425,139104663568484),(1426,15503851696),(1429,8412679160296561352741),(1432,16980435134),(1433,178283314408939000453610389508),(1434,127008761372873),(1436,12101532530700077023273),(1438,47834460512288),(1441,123159128408160),(1443,10920940921525859852293),(1446,3837138962656105070600),(1448,15503769766),(1450,138551350992993),(1452,1396146124410372127),(1453,66527433064470),(1454,544992733207724063),(1455,544992734415757344),(1456,3088743),(1457,139104597156028),(1458,436896998315253782),(1459,16778797231),(1461,139102516789276),(1462,5030552625516973389041000359534712),(1463,117661570269270),(1464,116562058641492),(1466,1116979577060253719),(1467,108202698242201285109817351),(1468,8782753830911025701930268279209992),(1469,186923084324932),(1470,1139547058992291960),(1475,7121298993149788815517),(1478,16711950549),(1479,130855843651729),(1483,7674633752569565028492),(1485,16778649759),(1487,1261048032200409105),(1488,1396151622304153631),(1489,136905574064341),(1492,215511728767022),(1493,7674638256168252850309),(1494,186923755413509),(1495,13208945174268498165798),(1496,15503728817),(1497,125908041703600),(1499,13208364209916566986790),(1500,62870636653085369849487496),(1503,11363649245956488470569),(1505,972895731307823254),(1507,186923755413577),(1511,129757473218736),(1512,139103590547632),(1517,270245118056071190),(1518,436895897662758920),(1519,436895897662758934),(1521,206716306792489),(1524,227054990114871),(1525,153933708501014),(1531,3800466176181677662239),(1532,1387164214124494889),(1535,47834460323871),(1538,139104194404535),(1539,83021248921632),(1541,139105000005820),(1543,66527433515093),(1546,207263646523428),(1549,1008919579919884409),(1551,136905574064329),(1552,130857387704455),(1553,11437445230550093045801),(1555,15237474523478155927574),(1559,123708883837075),(1562,227054990057510),(1566,13134550210374361653293),(1567,153937466695687),(1568,1012738319093439253098075930628),(1575,869283249305419806),(1578,11363649248705133223965),(1587,1387144422915153961),(1591,824256599887757462),(1592,136351657033781),(1593,391846156487098390),(1595,139103590449316),(1597,1387137825308483613),(1598,3210003713942242959382),(1599,15504023718),(1602,9298190405637694103591),(1603,153934379589649),(1604,1099008066954502340),(1606,113263389360182),(1607,15237474523478155927583),(1608,126457663291494),(1609,869283245211238428),(1615,1008911878036856928),(1619,153937466613789),(1623,864770299802419233),(1627,112163072237632),(1634,1008906928287907880),(1636,8264965591174996852832),(1640,869299194305134752),(1641,9150409306713055330424),(1642,9298276031216628244600),(1643,1117016416471720056),(1644,136354542624888),(1645,391859901187940381),(1646,169335864074290),(1648,20736819208),(1658,10367534088020646502422),(1659,1116958685131235367),(1661,125907840344228),(1662,136354543009912),(1666,136353133355128),(1668,1135032462235525292),(1672,18791604246),(1677,270245117116547094),(1682,1135043453593067585),(1683,136354542321692),(1684,136354542321694),(1685,62871780364728738858016904),(1686,382851050383843350),(1688,153937466892319),(1691,1585320400047570961),(1692,106394622359732250860920864),(1695,1121501864626929704),(1697,391846156621488160),(1698,1139547060267761784),(1699,1139547607807819828),(1702,391859900986613813),(1707,1035951067986968641),(1708,1026943868732211265),(1709,67706561076259851942240309),(1714,1139536613699035293),(1716,1139536613766340777),(1721,53332153114655),(1724,129756332302509),(1727,153938137784337),(1730,47834460241928),(1731,9150454358652784410640),(1732,12581165904211053289513),(1735,3800421139084684468265),(1736,6247244621162532862840330309050374),(1742,1116992771199787093),(1744,3726634162790181806121),(1752,113263389507656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd40228043053d 0x168419c86208087 0x162453888391686 0x1b3429b88b50ba6) (w 0xe3c13e8aed19f6 0x84c40284b5114a 0x2d0a022c021097e 0x261a13ec5d3148e)) (q (w 0xafc64f405180a2 0x12fc25a82a1117a 0x1d32148c0450042 0x22d452881a3186a) (w 0x23c2ee43b7900a 0x258414481a106da 0xedc28f85710ee6 0xa4441c824504fa))) (q (q (w 0x12fc25a88a50bda 0x11602282130042 0x23e2c481910a6d 0x21c1dd8a71119d) (w 0x114062803d0c46 0x16c4222816e810f 0x8425f858509ba 0x12d404382b68427)) (q (w 0x12d415b40878042 0x168454342458042 0x180c4718b5484fb 0x314022838f010e) (w 0x33ec0c6827d048a 0x14bc0968b5484fb 0x21c02280cb04fa 0x1f2096c245018a)))) (q (q (q (w 0x2d5412d827d8722 0x91406280450c46 0x17b40968a47010e 0x9c41c880be810f) (w 0x32c6b4825b008a 0x8425a8146817f 0x2fe02280bf16aa 0xce431085a10319)) (q (w 0x14dc2c480290ba6 0xe3c67d8c770d9a 0x22096c087008a 0x8c1fa80b7087e) (w 0xe3c2f68195000a 0x4b401080cb096a 0x16242074023817e 0x8e09680cb0046))) (q (q (w 0x8c02282bf16a9 0xa2011c0cb0426 0x21c01180cb0426 0x1440214023808a) (w 0x176c1c7808f0672 0x238c42d40298d9a 0x23c25f88bb0c4e 0x8401184c3071e)) (q (w 0x149c61a865a8087 0x29c0b18214808b 0x1ac1fa804d0146 0x68c022879304be) (w 0x12fc45d820d101a 0xe3c29b84b5115e 0x210c0028aed119a 0xd4c01180210986))))) (q (q (q (q (w 0x22ec24283cb0052 0x842618023097e 0x12141e58352800b 0x12fc26180231176) (w 0x14c27540298042 0x2eac3c940518182 0x68c2dc8045046e 0x203417a835b06b2)) (q (w 0x21f4064820d02a2 0xa415f884300a2 0x12fc45d85ed000a 0x2bb44668cfb0c16) (w 0x130c25a8023115e 0x1636685db0042 0x16ac2e980430c41 0xe3c36680050a6e))) (q (q (w 0x130c01182ce800b 0x216a014c021097e 0x8c0148043857e 0xd4a022c0210986) (w 0x854051405191c6 0x16ec1c88095009a 0x15412f83f5164a 0x38c29381070f26)) (q (w 0x31fc466404d915e 0x30d4043c19b0346 0x4840a6804d0cb6 0x2584547404d915e) (w 0x23ac32d839f186a 0x1e4c0aa805f13ce 0x1ed402980e3123e 0x64c014885b009a)))) (q (q (q (w 0x140c5880d00a2 0xe3c04780451086 0x12fc45d84b5115e 0x121401084c30046) (w 0x55408840298796 0x1e4c4f386650e3a 0x62c406802908d6 0x11442180e3000a)) (q (w 0x130c45d84b5115e 0x271c0108023097e 0x12d42618023115e 0x31445740058042) (w 0x12d426180230053 0x2b1431040458042 0x1624313885b11c6 0x33ec36685370ba6))) (q (q (w 0x236425f88bb071e 0x842618023008a 0x5341778d42809b 0x97c013843a80a3) (w 0xbbc138877b101a 0x22ec3da84eb029a 0x19cc1c8402791b2 0x9c26f87e10b42)) (q (w 0x8c0228005097e 0x1340ba80210986 0xf2c02288d906a6 0x8c25f88bb090a) (w 0x145a002c0210986 0xbd400f82490116 0x67c6c8401f82ba 0x70c41382848043)))))) (q (q (q (q (q (w 0x124420989d68047 0x164c0c882c0804f 0xd7c1828327031e 0x2f2022c3050f3a) (w 0x1fac3ab81390d72 0x36c2fa8ad116ba 0x134c145404d84ca 0x9405640a38536)) (q (w 0x13c408f80a2815b 0x2de06283a08147 0x220a05ec0c504f5 0x2f414540bf8c32) (w 0x3fc24540bd89a6 0x16142d482f88183 0x26ec064cc7108b6 0x2f659180bd051e))) (q (q (w 0x134c05e84fb10e5 0x134c277828a817b 0x3fe159803c8197 0x21407f411185fe) (w 0x2f42698111055a 0x222a096c0db0196 0x220c00e87ff045a 0x4b44f9401d8006)) (q (w 0x2f4065801d0222 0x47a00ec4d30146 0x134c3e4801d09fe 0xd1c3058563009a) (w 0x2f6269889d003a 0x182c48a845b01e5 0x2f626980bd1132 0xa3c064c5e70191)))) (q (q (q (w 0x2822065c01d0be6 0xd0a079c74f06f2 0x199449b80f31182 0x32c2fa87570e9e) (w 0x2f600e80bd085e 0x1fb43ae859d1529 0x28c06580bd01e7 0x13452c40bd803a)) (q (w 0x2b444683470c16 0x28c05e8883003a 0x17cc064404d89a6 0xa3c00e804d01e6) (w 0x10d46d8401d8146 0x22144888c7104b6 0x220c00e828f004a 0x230a026c0a309a6))) (q (q (w 0x158c00e80a30462 0x15a401e825b086a 0x96c21a8c91009a 0x15a401e855d003a) (w 0x324205ec4d3009a 0x135c064c7e10006 0x3514159803d0ac2 0x13600e804d017a)) (q (w 0x230a05ec01d1a89 0x135c00e8b710222 0x2f403a89bb09a6 0x254c37740b7816e) (w 0x3c006837306f2 0x5d42488db10012 0x28c476894b05ba 0x24dc3ab8649003a))))) (q (q (q (q (w 0x2dc02685f50e9e 0x134c00e84d716e2 0x136106803c803b 0xf205bc8830ad2) (w 0x2c641068883073a 0x7433c88a1016e 0x64c1cd40bd8146 0x17d2022c303008a)) (q (w 0x1c8c19340cb816e 0x8ec44d835f0782 0xf405b81f50a9a 0x32c3ab868f041a) (w 0x2dc422d80a31106 0x1f24182816109ae 0x19e445080bd01b6 0xd5434f40f3803a))) (q (q (w 0x234c0e8411f864e 0xd7c668823b057a 0x3cc0bf8179023e 0x13c22d80451132) (w 0x35405b889d051e 0x83401e806516e2 0x135c06587570d1e 0x36c3e48161060a)) (q (w 0x19e44508883017a 0x11626980a3003a 0x13c405686790515 0x11600e8045090a) (w 0x2402051c63d07b1 0x74c01e40ad863e 0x2f62ac89f4816f 0x20da065ccdb0f59)))) (q (q (q (w 0x3ce41c88350a16 0x47e29184e10651 0x15ec01189a50b75 0x1c0c6c4868f0c92) (w 0x11ac5b7842f0cfa 0x22ac084873b0f12 0x22a42ad84e310ce 0x17e41f488850006)) (q (w 0xb9c3d5811f0bbe 0x1bcc452815705ca 0x17e408f83e91436 0x47e17387ab0bbe) (w 0x24dc15183d51129 0x47c57d865d12c6 0x55c16e848f114e 0x47e1a386f3114a))) (q (q (w 0x1b9a02dc05b0875 0xa1c35587250cb2 0x47c2ef80031152 0x70424788a71656) (w 0xa7c1b9854a825b 0x1dac0fc82770922 0x14cc36883b5147e 0xfa4081846b01a2)) (q (w 0x198c4b88789110a 0x10ec356805f00ca 0x22940ab8003050e 0xd1c0e085f90de6) (w 0x4b6096811f0bbe 0x7240e18baf0b61 0xcc455783ed0e5a 0x125428d8895098e))))))) (q (q (q (q (q (q (w 0x161429b853506e6 0x47c09681751656 0xc45485df0bf2 0x70437988a502ae) (w 0x125414684c6823f 0x16142ef85370bf2 0x47c37988a50b9a 0x51e002828c825b)) (q (w 0x47c37988a50b9a 0x5fe0f986f082f3 0x5fc26e850102dd 0x1a144798a390f96) (w 0x5d40bc88850a9a 0x112c41b81a3025a 0xc454811f0b9a 0xf208fc6f3114a))) (q (q (w 0x2e8435e412d80ce 0xaac41b86a511e6 0xe04141811f007a 0x2dbc155883704ca) (w 0x19c08f803d09ba 0x16f20b7c11f007a 0xb9c3e587ab09c6 0xf4155883715ae)) (q (w 0x47c01e8067023e 0x31dc0ed8bb282f3 0xe120c9c4250842 0x4240938491002a) (w 0x3541e5866f12e2 0x131c356865d01be 0x17e447683310952 0x2254452815700ce)))) (q (q (q (w 0x35945b7419f8a46 0x177c0c9819f0f56 0xf415588370de6 0x64e0bc816f023e) (w 0x1ab432e89710cf9 0x10bc03388ed0662 0x55c45584e316de 0x47c01e82ab106e)) (q (w 0x1bcc452816f112a 0x67e0c988a702f2 0x26c03b831906a1 0x49c5d6863b1666) (w 0xf2c33789710212 0x1b2c32e80df01aa 0xcc425484c70d5a 0x1eac033892511da))) (q (q (w 0x55c43388ab033e 0x47c01e82ab106e 0x229c0bc86f3114a 0xe4c0b788950326) (w 0x26e198874e80ef 0x47e0c7830516c5 0xf20b7c25b0079 0x2ee413a41798316)) (q (w 0x1d220c5c24d04e6 0x137400641938c46 0x24645d889cc833f 0x2d0a0e1c9610b36) (w 0x13ec5a141f38846 0x13ec2048b4283eb 0x2c9421c8b42841b 0x84e2cd8bb10846))))) (q (q (q (q (w 0xafa073c0e70e6d 0x171461e42159486 0x7ae10081eb050a 0x85a118c2ff0079) (w 0x238c1af421784aa 0x9262c6893a848b 0xf240d089f903f1 0x17a4598858b0b46)) (q (w 0x93600188a88343 0x1e5a12dc5011421 0x9c60a5814109f2 0x50427a84d90589) (w 0x225a138c27109f2 0x22944c48c0f09be 0x74c27f88bb1686 0x1eb43e6844b0a02))) (q (q (w 0x52c0a0815704e2 0x9ce1a7888484e3 0x13e407d84d91061 0x3ec27a8c2e81f7) (w 0x2c60a580b081f7 0x3ee27884f901f6 0x9ee0ab81410f99 0x96c44b428981ea)) (q (w 0x229466489c3181e 0xac00181571176 0x3ec13d81d30512 0x55c437425b84e2) (w 0x3ee07d825b0513 0x96e05884f90511 0x1f2c28584d50f91 0xc0a087d509e2)))) (q (q (q (w 0xa3612d827109f2 0x1bc60784ff04e5 0x137c212802f112e 0x5b43a480c3021e) (w 0x140403f89c31686 0x55c3c588bb1166 0xcf413a822f02a6 0xa3413d83410d8a)) (q (w 0xc09b81e904b6 0x3ec0e9803d0056 0x142c3c3402f84e2 0x1e2a061c7890f26) (w 0x20404440fb82ae 0x43e0a587b48113 0x32320e9c4d50f3d 0x138420141e989c6))) (q (q (w 0xe4022874484b7 0x1bbc327803c84e3 0xaec33c82b304c6 0xdc403a8b030bba) (w 0x534302836f06d6 0xa3638d82710e92 0x6842ab8b5d0e89 0x28fc247893f0dde)) (q (w 0x1cf427f87c51606 0x534146887d018a 0x1d1c124801111c6 0x102c166860509c2) (w 0x1c6c13887490bd2 0x926314887c8343 0x922138c0c50e35 0x1c4426987491382)))))) (q (q (q (q (q (w 0x9c439e871b0342 0x1f1422b87448343 0x1c4401e84ff054e 0x1d2460a862902fa) (w 0x155c124c5f509e2 0x1d1c1b587810dde 0x1ba443e8371166a 0x102c20382531b62)) (q (w 0x9c60d0870f0e36 0x123c15382310ddd 0x13fc2588b0301f2 0xdbc1b686290e22) (w 0x102c203871b04a6 0xf2c0d084cb0e1e 0x3e62f9850504e2 0x102c20384f104a5))) (q (q (w 0x1c6c07c87490342 0x55c1bc8a5481f3 0x2b5c27f87c48463 0xbfc01e82ab0e8a) (w 0x1c6c12980f90fc2 0x1c3c138840b080e 0x444388428d8342 0x1f843c086ef051a)) (q (w 0xdac1b8827101f2 0x101c38d81a10e1e 0x12ec1ba40f98816 0xf422585cd0e92) (w 0x94c1b7836d00ce 0x8cc20584070e36 0x19e07c81a10e1e 0x3ea088c0c500ed)))) (q (q (q (w 0x5744b540fb82a6 0xa360ac82ca84e3 0x6b2049c4050125 0x15ac34941ad88ca) (w 0x7e029801e8523 0x12a101c20305e5 0x155c0b8404b866e 0x946128803c82e3)) (q (w 0xf214dc2ab0079 0x97401e42a7854e 0x91e123803c84bb 0xf20ebc1d70079) (w 0x1a401e41dd83ba 0x1b6036803c80d3 0xf20d9c1b30079 0x76c01e407180e2))) (q (q (w 0x77e0ef803c83b7 0x6f201ec1e30079 0x7040dd41bd8382 0x6560e081948377) (w 0x9820ccc1c10331 0x70415c41e38382 0x7c60e081f084c3 0x1daa155c1c118e1)) (q (w 0x2d9c4f541c18382 0xdc430281ed01da 0x1c6c1b780f9031e 0x1d22033c06710fa) (w 0x94c03380ed89e2 0x68438d84070816 0x68615f871080cf 0xdac1b8893900cd))))) (q (q (q (q (w 0x19e38d80f9031e 0x7b65a180f98c46 0x94e37a84b91835 0xace0dc81790a71) (w 0xae62ae89610e8d 0x26da160c6270e21 0x3fc16042c5897a 0x19a166c0670597)) (q (w 0x189443e42e58c4e 0x19c17287490262 0xafc3a242e58372 0x66c53187470a9a) (w 0x14e40ba836d039e 0x1941b583710372 0x21f20e7c2e50e22 0x258433c874714a2))) (q (q (w 0x1c440e7868b0ea6 0x6520e7c36d05ca 0x17843b18539041e 0x19c2788c1a85cb) (w 0xb9443e840b080e 0x73e0e7837106d6 0x19c31182cb10f9 0xdb415c81cf839e)) (q (w 0x19c1b5825301da 0x94e205840706da 0x19c0e785610595 0x102c4dd8b430192) (w 0x21f416286f5080e 0x12e40f640c984a6 0xdb437a84070816 0x3e43a441cf86d6)))) (q (q (q (w 0x94e064873c83db 0x1d4388862701d9 0x17d443e42b980ce 0xae64b1874f0572) (w 0x1c4403a8a4b10f9 0xbfc15c828705d2 0xae6033855b02fa 0xae4165c0c90ddd)) (q (w 0xbfc59a86f48573 0xb2c15c874706e2 0x1bbc2b181ce8573 0x3c61b880f0839f) (w 0x32437781cf0491 0x2b5c27987c48193 0x3fc14d87110e8a 0x21f415c82cd0e92))) (q (q (w 0x270438740c98192 0x3e443e40c98192 0x31f2064c0ed0192 0x1cf427c87c501ba) (w 0x4403382ef0192 0x3b60f6801189aa 0x3fc30c82a90e89 0x21f400180750e8e)) (q (w 0x32439e871101da 0x443a480670c4e 0x2b5c27c87c48023 0x3b603386270e92) (w 0x1c44076829b0e89 0x142c0c940ed81fe 0x32439e806701f3 0xfca0e7c0110e1e)))))))) (q (q (q (q (q (q (q (w 0x7b623384c50106 0x1d438886270e92 0xb9437782ff0dea 0x73c43e800301da) (w 0x19c06480110e1e 0x7b2008c37106d6 0x1d12064c00306d6 0x44076c6190896)) (q (w 0x1d1c24e80c90dea 0x38c48e41cf8006 0xacc22586ef0e8a 0xdac06486f5039e) (w 0xc3a3801106e2 0x4409640c9893a 0x1d1c00880ed039f 0x1d416040ed8006))) (q (q (w 0x19c064874901da 0x18644c286f48193 0x1d1c0088189039e 0x326064870f0006) (w 0x3243a280110895 0x73c43e40c990fa 0x73e064825281db 0x3b42e682fd0e91)) (q (w 0x21f4064873d039e 0x18940d040c98022 0x324008806701db 0x32427881928343) (w 0x3e406441cf80ce 0x3e60e7873d00ce 0x3242ab80f10e8d 0x9261d382c283db)))) (q (q (q (w 0x5c423b8c410e7d 0x1cbc1d38975044a 0xf7c219817191de 0xddc32f82490356) (w 0x1d3c4728361074e 0x14743aa86e512ea 0x17d43a680f10e8e 0x73c39e806703da)) (q (w 0x2bc40c940f18192 0x3e4387836b073e 0x32403380f10dea 0x1cf40f685f505be) (w 0x1d12078c0c9039e 0x4403380f101da 0x1d1a033c6ef0192 0x6843a286190fe6))) (q (q (w 0x19c00282b30dea 0x73c39e80f90e1e 0x19e1b583710022 0x231c2fa8b6102e5) (w 0x1c5c06e83228193 0x194c44980050a7e 0xd408240ed893a 0x6dc0a840358362)) (q (w 0x3e612e816a81e3 0x24f20a8c3b30c75 0x6400a827f0b8e 0x1d442b4015802e) (w 0x1ba4425401791a2 0x6603a885d109e 0x99423d89671759 0x171c2e1888082d7))))) (q (q (q (q (w 0x5ce0be8d890916 0x64e128824703f1 0x224445783a7121d 0x161c1ca85368343) (w 0x73e0b785ba8363 0x7b627c8b7511d5 0x10605480410149 0x159457f8b470145)) (q (w 0x29613482848147 0xde01b803b0209 0xee3e680db0109 0x2142112c6251989) (w 0x22ca123c6250426 0x6cc2a94249936e 0x11d457e4251877e 0x226232808884a7))) (q (q (w 0x11f41e380471785 0x14443427f8006 0xae667082868567 0x3841d889df187d) (w 0x15fc0c0852881c3 0x214410688b48583 0x25042ae82b2841b 0x13ec18742c3916a)) (q (w 0x166c5018b428597 0x91c45e82a109f6 0xfec25583f4848f 0x1dec67d81dd059b) (w 0x7d40eec45f0716 0x1574443855f1282 0x2d0a172c247116a 0xbce2dd84270722)))) (q (q (q (w 0x189445e82e50541 0x21440b782f285f3 0x91c45a42f385f2 0x93a181c55f05fb) (w 0x91c17282c30992 0xc0c0b782f30b72 0xbce17c88510be6 0x1f3417cc13f17fd)) (q (w 0xb0c4528897157a 0x1e2c22f824705ca 0xbf2123c2f308d6 0x91e12388870aba) (w 0x7d6150811f03e9 0x1faa161c0d114cd 0x2fac18f832103d6 0x1ae406d826511fe))) (q (q (w 0x23943ab86490cca 0x22cc0fa85f50e9e 0x13fc3e68b031816 0xd1c12388b70c0a) (w 0xa820f5c2a10c16 0xd40a841f58596 0x24dc4ba82a3152e 0x1d3c3a686650c92)) (q (w 0x165c45985f50eae 0x18b4602848f0ede 0x182c1a3886b041a 0x7d444b88390542) (w 0x17d201ac24703d6 0x225c01a82dd0136 0x20e415f824703ea 0xb74198403583d6)))))) (q (q (q (q (q (w 0x221c1108a5c83d7 0x22cc01b80050ece 0x5f40bb85470a8a 0x171414f82a70336) (w 0x21ac141828704c6 0xcbc10988b5116e 0xb740f58897006f 0x154307878a82ef)) (q (w 0x2d6c0828137027e 0xbdc12584fb1686 0x3d43e68beb0f5a 0x19244ba817701a2) (w 0x1d3c3a686650d1e 0x3d615f85f50eae 0x1eb43e6813916b9 0x3d441c805309fe))) (q (q (w 0x168c27d81f282ef 0x46c3d682f70496 0x17d43ab864902ee 0x3d645e80f51072) (w 0xd7c09b8b5d189d 0x23fc3b4831702de 0x192408e87ad0d72 0x5de13285f50eae)) (q (w 0x5dc0f5c0db02cd 0x40a0f9c213116a 0xc5c339835f026e 0x1ae423482990b2e) (w 0x68c2fa87570cca 0x7cc02681eb03eb 0x1e2a0f9c213116a 0x3642106c91f162a)))) (q (q (q (w 0x36410687ad05de 0x13fc09b87cd16b6 0x21ac0dd821913c2 0x17d43ab8649116e) (w 0xb0c08e42198426 0x17d43ab864916b6 0x88410687ac8443 0xcbc15f82a70432)) (q (w 0x1e2c27f81c4841b 0x71609b835f04be 0x866153832f162a 0x47401b89db112d) (w 0x24dc324868f05de 0x19943a689750e9e 0x1e2a110c5f50eae 0x8843d6891f0432))) (q (q (w 0xafc0e2820d01ee 0x3d40f98839065e 0x12c09740f5917a 0x3743e68c930a02) (w 0x247c3c5805f1636 0xafc19782210f5a 0x2a043d640f7854e 0x9dc09f81490f9a)) (q (w 0x245c12a878b139e 0x4dc1af825f0496 0x301c07b412f865e 0x309c3a640f7825e) (w 0x38c0bb85f5009a 0x84c45a80f71072 0x44c68482f481ef 0x5bc49787ad0236))))) (q (q (q (q (w 0x221c00288b31576 0x1d5c16f8649074e 0x225c10988b50bea 0x44e45e80f7181e) (w 0x229408982251071 0xd412388bd01ea 0xe9c15988b2825f 0x5de47e84a50d9e)) (q (w 0x225c0bb80d1006d 0x199407b82dd181e 0x23bc3ab86490d1e 0x22d4528874d12ea) (w 0x4bc15f88a50426 0x3d445281131072 0xd61238035117a 0x2d8c11e84210215))) (q (q (w 0xde0c786050b16 0x1eb427d84e31685 0xcc207ac8bd0542 0xb2c44b80f505ce) (w 0x22f415085f50e9e 0xdc5a140f590a2 0x22f415084fb01ea 0x91c01a88510c4a)) (q (w 0x13ec01b8ada806b 0xdcc3f440f59606 0x26c52840f78a6e 0x3dc0ed85ba8137) (w 0x213464488550136 0x2b6c26e84250842 0x13ec16e85e70b0a 0x26e24780f51606)))) (q (q (q (w 0x212c00281dd09cd 0x166c42a855f0aba 0x2c0c12c809b0412 0x26e247858509f6) (w 0xb4c4ba8a77053d 0x301c05d874d105a 0x51406685f516ba 0x165c27f82790f82)) (q (w 0x16ec2d8819304ba 0x214c28e85570902 0x13742c580370842 0x13ec12c809b15b6) (w 0x166c5018ada8177 0x19c27d80bb10aa 0x5f42b28a4a8177 0x137401b884d019b))) (q (q (w 0x13ec42980bb15b6 0x80c14e40bb8136 0x31bc3ad8a510f3e 0xaf405a81bb0f62) (w 0x238c0fc823f1662 0x19c0cc817d042e 0xb1c57b40f78f5e 0x25d43728b7b0302)) (q (w 0x1d5449b84870e42 0xde428e874f0e9a 0x2d9c07b81ce8227 0x47c27184110c0a) (w 0x162c2158421129e 0x4f45ae883a81ef 0x172407b80cd0f9e 0x238c59881bb18de))))))) (q (q (q (q (q (q (w 0x66410b823f016a 0x162c4a7842b023e 0x3de033860516ce 0x31bc07b80e51069) (w 0x8fc59880b50376 0x73c0cc821711c6 0x47c4a784210856 0x19c04d84dd0b16)) (q (w 0x13fc3028b671606 0x13ec033800f0176 0x1c603882cc816b 0x73a05dc4570fa1) (w 0x1f02072c58b0842 0x2d643e740f788ae 0x3dc07283cf0346 0x1ae434789750176))) (q (q (w 0x26c2fa87570e9a 0xe3403840bb84ca 0x2ec2e487ed0fca 0x26c27d84ff0012) (w 0x31415b80b50026 0x1c601a86290c46 0x137407280cd1069 0x1c4416883b0012)) (q (w 0xadc05a809b09f6 0xd43148623018a 0x2ccc227850880e3 0x34c49b871906fe) (w 0x1d3c3aa811301b2 0x4f42fa8adf1626 0x2c2442687a1019a 0x211c42988550a7a)))) (q (q (q (w 0x138c26e84110026 0x16ea009c4fb0012 0x4641928421122e 0x138c00984ff1606) (w 0xa3c18980090b16 0x26c27d860500e2 0x31415b80b5000e 0x1e01a86290c46)) (q (w 0x13ec00380370011 0x188c06282b7016a 0x280a003c0350c52 0x1c00480138b36) (w 0x31415b84fb016a 0x1e01a86290c46 0x4e27d80130019 0x4642108d79047d))) (q (q (w 0x13fc2c584e3129e 0x1c6581860516ce 0x1c640c180cf06fd 0x1d5460a893712ea) (w 0x14742fa874f0e9a 0x1c400640b5827a 0xadc003800b09f6 0x162c006400b818a)) (q (w 0x2d4584407189f6 0x215c01882590f42 0x214c00988550a7a 0x67a009c4fb0136) (w 0x1c449f409b89f6 0x2134009818f01ea 0xadc003800b0136 0x1e01a8629018a))))) (q (q (q (q (w 0x1dcc467855f03e9 0x211406d804d0b9a 0x1f5c11982bf00a6 0x2e242865309fe) (w 0x21143ca832f123d 0x1f5c0a18b5d1afe 0x1994242865309fe 0x233c2af8a510eae)) (q (w 0xc8410083d28027 0x2b2c5ed8103063e 0x2114132814301b6 0x48446a8013054e) (w 0x121432984ff0fae 0x2d9c21184da8027 0x32038c24b0b46 0x166c5d8809b8846))) (q (q (w 0x2c03882f70026 0x2d5424284e9030e 0xd43148623000e 0x231c06685cc8017) (w 0x5d44a540138466 0x165c04d4071807a 0x1924038819b0192 0xe4403685f50eae)) (q (w 0x2114463855702de 0x166c128406d854e 0x233c036804c8137 0x1522036c0050136) (w 0x26e422819b0a1e 0x2d63ca819d1639 0x2d205dc55d15a1 0x2ec0ba803d00d2)))) (q (q (q (w 0x1ae41eb82b70136 0xa9c2fa88450eae 0x224c2ae816f009a 0x188c5aa88a300da) (w 0x83c023803c80d3 0x6cc4a185b316a2 0x1a4467859b0ee6 0x11e5aa862302de)) (q (w 0x308421184390319 0x1a65d8859b164a 0x28cc317826707f1 0x28c57c821b0e6a) (w 0x19244ba806d814a 0x10443ab874d0d1e 0x1f8c0068a510eb6 0x2aec42282bf02fa))) (q (q (w 0x26e2af803110fe 0x141c1b38afb111d 0x1b941d38b390906 0x1d5420880b58cca) (w 0x157c5f1800d0eae 0x231c00288930a02 0x2c7428083d10136 0x21fc5aa86290fae)) (q (w 0x26e02386231146 0x2d7a05dcbf707a1 0x14449855f0286 0x1a446788a3118e) (w 0x28c39c8af88193 0x106457d80a50c7a 0x1d6c332868f0c92 0x1f8c528817d0eae)))))) (q (q (q (q (q (w 0x21fc24e85cd0286 0x3b2018c5230062 0x32401883d10176 0x11c03488cf0136) (w 0x2d5431186290016 0x852005c035000e 0x2112018c6410336 0x174c2eb8031128a)) (q (w 0xc6463859b0c42 0xcbc19a8aa90c19 0x199434788ef0062 0x70c2fa87570e9a) (w 0x5c2018c3cb0ad2 0x239437281e70f46 0x14743a7874d0eaa 0x15a443f88c70bea))) (q (q (w 0x2d43aa404780ca 0x11c2918be30eae 0x1f5c280807d0822 0x15a401888cf17ee) (w 0x2d5431483d110fe 0xc601a8623000e 0x1f8c208806d0eb5 0x140415f807d02fa)) (q (w 0x2aec46587d7108a 0x1924347887f01da 0x17d43a689750eae 0x224c00288c70aca) (w 0x29b442240479146 0x10244e2864508d6 0x199402388cf0b36 0x231c2b285f50eae)))) (q (q (q (w 0xf440188893000a 0x1c4518b550c52 0x1f2018c0350c46 0x86c13740478812) (w 0x28c57d8c3d17f2 0x1804052814306ca 0x192447289750fae 0x106427f86650d1e)) (q (w 0x1d6c3ab874f0e9a 0x17340be8a510fc6 0x159424e88d510fe 0x11c46788c70a3a) (w 0x228c449800509f6 0x1f5c0a18108808f 0x29443ab86650a76 0xc32034c8cf00ca))) (q (q (w 0x50c58d406d8336 0x2c7406d856900ca 0x11c0348645108a 0x1c5aa86230062) (w 0x143c1b44031806a 0x166c467855f0346 0x13ec51040478b2e 0x194c023867300d3)) (q (w 0x1dec13e4047890a 0x19946bf879504be 0x19144678a510eae 0x28e32288ce8137) (w 0x2c72009c09b0025 0x12143298b130286 0x4e009889300ca 0x2114009855f0145))))) (q (q (q (q (w 0x2d543118031008e 0x1a2009c035000e 0xc6329816f0b36 0x15ec2c382f1118d) (w 0x18458940479126 0x16ec23287950dee 0x1a4427d807d008e 0x233c329816f1126)) (q (w 0x2112023c4850062 0x1f5c0a18b5d054e 0x5bc3bd871709fe 0xe44242865300fa) (w 0x1214018804702de 0x1c5c00286908063 0x36c58e82b6808f 0x1c2034c62301c6))) (q (q (w 0x2c6c3ab80550c92 0x166c0df80470bea 0xa9c422816f0b46 0x108c21c807c808f) (w 0x11e0b780470b72 0x1f5c2808a290395 0x53437b81430f6e 0xa9c4228069008e)) (q (w 0x4c01888a302de 0x188c0038b550016 0x2d54009804d006a 0x13c4003c035000e) (w 0x4e06282b70017 0x2c32986251159 0xc600980070be6 0x197c1ef843102e1)))) (q (q (q (w 0x25d40d586e506ee 0x1d343aa88e511de 0x14742ae83a70e9e 0x1c2788652806b) (w 0x1c28686250026 0xc2023c6250026 0x1c02384f50622 0x11e2e588a28063)) (q (w 0x1a646786191089 0x24007800d0021 0x1c622d83da8023 0x220c1d3855d0611) (w 0xadc29080f30a16 0x1f600385050016 0x4204dc165170d 0x1f4268800709ea))) (q (q (w 0x46018804d000e 0x3232051c0ad0059 0x296003807d09a2 0x1c27a86191b61) (w 0x134400384f51922 0x1c03e84f5014a 0x4600582b70022 0x3c006800900cd)) (q (w 0x2c94211845b0013 0x16da006c59b02de 0x24007c4630b1e 0x245c231835c80fb) (w 0x24c427a86090012 0xc400380110b36 0x95427a807c814b 0x1c01880a511c6))))))))) (q (q (q (q (q (q (q (q (w 0x22008c0110b36 0x29627a807d89a2 0x2205ac2ab0019 0xa9c00840bb89ea) (w 0x181c2db40c98062 0x23bc4ba88990b0e 0x2f8c431874d006a 0xadc32985210a16)) (q (w 0x4c0648a8309e2 0x242318049051e 0x1c018801109ea 0x23bc4ba8606806b) (w 0x14845f1874d0ce6 0x5bc54184f1056e 0xc40088049006a 0x13d400484d1000e))) (q (q (w 0x23bc3204035800e 0x17d431b874d036a 0x175c15b8bb1001e 0x15a427885d30baa) (w 0x166c00689311456 0xcbc27a8009006a 0xc400380110092 0x3e277807c801b)) (q (w 0x171c23b83f9160d 0x13dc004401191b6 0xf40cd8548806b 0xfc352805511e6) (w 0x1462064c2650236 0xc417b82450772 0x119c2dc85a30722 0x336006800709e2)))) (q (q (q (w 0xb6c06185310885 0x350c0ef820f0292 0xc6c06b82ef0192 0x2f3c07980e3019a) (w 0x119c0d7816f0092 0x4c28285f31146 0xadc28583cb0062 0x326006800709e2)) (q (w 0x1242908a7101e5 0xadc05280c9035e 0xc4003850509e2 0x1e7a064c00d0796) (w 0x3364228835162e 0x194c039850b01ad 0x15ec06684f1056e 0x4c0b78049179e))) (q (q (w 0x5840b2800d0796 0x4e00380310192 0x16e412783890011 0x119c0d7816f0722) (w 0x1c00984f1097e 0xaaa009c00d0062 0x4c00683cb0092 0x13401880070be6)) (q (w 0x2adc52840138062 0x38c0d7889b0346 0x2c15b80f30a16 0x1c28280130092) (w 0x294018800d0796 0x2340044007800e 0xb2403880088017 0x138c004400d82f2))))) (q (q (q (q (w 0x13ec004401389f6 0x12606d88de8063 0x22038c6271071 0xc201bc4fb006e) (w 0x2360b7859b0846 0x32663f81d70019 0xa6414b826b0d85 0x33e1328982819b)) (q (w 0x34e2cd88170011 0x4603287a30021 0x564307800b014d 0x2c22e80088017) (w 0x2e0ac825d0c1e 0x24c3f040d780aa 0x65c2aa4093926a 0x171c31840d982fa))) (q (q (w 0x3962ad817d0a9e 0x7c2076c9fd07f5 0xbb415740f3868e 0x155403283fe81eb) (w 0x1940f582b481ef 0x8b445982c5110e 0xaa441c82650346 0x210a089c003116a)) (q (w 0xc844aa4119854e 0x36c1fe88f705c6 0x46c17683fc8237 0x2ec4211411b81b6) (w 0x210a018c59b0062 0xeaa01cc0450072 0x2f72022c47508e6 0x28ba02ec37b00ba)))) (q (q (q (w 0xc7c17588f304a6 0x2f6c32d816b0642 0x2fac46288a111ee 0x1f54605878301b6) (w 0x13fc3028b0309f6 0x1ed40a6887b11a2 0x87c5ed411f84ca 0x53408f88d905de)) (q (w 0x233408c82650f6a 0x2b1a08fc08d1176 0x36c0a188f7062e 0x47c27184ff0faa) (w 0x22090c1191176 0x4f627d812f89be 0x2284557801b02a1 0x6a401e813d00aa))) (q (q (w 0xa145ac81750336 0x258c49b88f30d32 0xbb432e865b0642 0xff408188f705c6) (w 0x9940b7887b11a2 0x23446680db0286 0x47c45d84ff0faa 0xf608c812111b2)) (q (w 0x2364046c4fb1601 0x3e208fc85b0c4e 0x13ec0b487e10856 0x4243c9805509fe) (w 0x2284198865d0562 0x55c3da82e7023e 0x224445d803d10b6 0x236427d8b7c81f3)))))) (q (q (q (q (q (w 0x22ec07c811f8c4e 0x49a07cc03d10b6 0x113c04e80270cda 0x1f545618b330a12) (w 0x424019801509fe 0x272c198865d0206 0x189c46c808d1142 0x55c43d88d105ce)) (q (w 0x1ed2013c3cb10b6 0x22ec07c8027023e 0xaaa013c03d10b6 0x22019ca9d065a) (w 0x4344ce403d89fa 0x10ec091812702f6 0x19744b18c7b0cd6 0x33744a9409d8212))) (q (q (w 0x23141b982dd0b8e 0xbfc56e83310916 0x24dc4b1808d1142 0x53403281090cba) (w 0x151c1d2862e81f3 0x158441387350522 0x1f544668581021a 0x184427f8645083a)) (q (w 0x9a40be817b1086 0x48c09385c10b8a 0xbbc08e8ae711da 0x25d463d80f911b2) (w 0x196c33589630ebe 0x224403281090cba 0x3e60a6887b11a2 0x16ec198846b0c29)))) (q (q (q (w 0x1f6c2c2879d05ba 0xcc0ae8184821b 0x2b643b6862a8243 0x15423581210faa) (w 0x19746bf81090f26 0x228408688c50f22 0x53443d860b011a 0x9c3da885b01f2)) (q (w 0x10441c1408d9176 0x233430b86d90aaa 0x11ac05583af0c7a 0x19bc3c981030246) (w 0x17c02b87250cc6 0x16c35586ad00aa 0x23140be8ae70876 0x21ec2428005096a))) (q (q (w 0x185a055c2ef0796 0x2bc03c410d8ef6 0x25c42bf857d024e 0x2b9c35683570cde) (w 0x97c08688c502fa 0x35fc084879300ae 0xcc432e8afb0206 0x236417780ab1142)) (q (w 0x21ec42d80f9011a 0x1ed445d814d004e 0x185a02bc02701e6 0x34e203cc05709be) (w 0x210c197808d923e 0xcc438e812505ba 0x2abc32e866506f6 0x13fc3ea814305ae))))) (q (q (q (q (w 0x234442d80791142 0x224403288bb00ae 0x15c45d811f004e 0x5d467d861680f3) (w 0x24dc24585c7050a 0x97c08640ab92c6 0x2ac32e8d7f0f26 0x1540d686168157)) (q (w 0x19746bf81090f26 0x50c05588c50f22 0x4f445084ff0faa 0x15c01388bb10b6) (w 0x22ec02b811f00f2 0x1134149402789e2 0xf742e18b7680af 0x264c24840798916))) (q (q (w 0x25d452f848a8157 0xf3432e865b126e 0x2ce2057caaf0212 0x24dc371848b008a) (w 0x194055865d0cc2 0xde423a80a0808b 0x197452a8a2f12c6 0x112024c04901b6)) (q (w 0x36c15a40a1815e 0x2be19889488157 0x422079c2e70296 0x122050c0650142) (w 0x1640598a550036 0x1f2200dc14301b6 0x99400d40498602 0x2134423884b1612)))) (q (q (q (w 0xc07f88551a7e 0x13c4428401b9382 0x6e013801b01fe 0xc45f82ff1135) (w 0x209c3458a428167 0x193c1be81fd0cc2 0x3dc21d8b4d0212 0x293207bc06502fa)) (q (w 0x1a8207cc2d105fe 0x874121817b02a2 0x15340e88971068a 0x1ab41ab8c231afe) (w 0x23b4359865d0d0e 0x1584147804f0662 0x99403282b501be 0xbfc44b40df8346))) (q (q (w 0xbfc41d411f9166 0x9fc044803c8243 0x1f043ef877f078e 0x4dc0a181551426) (w 0xa3c25b847d0006 0x2264e08026807b 0x1bc2091c14301ed 0xdec557413d9606)) (q (w 0x226c3e88143024a 0x49603288c9107a 0x1f5c64282650155 0x19cc4d340ab942e) (w 0x2840848597008a 0x1532050c56100ca 0x85c35a81750d16 0xc5c03f85891846))))))) (q (q (q (q (q (q (w 0x1dd412f891f048a 0x1e5c050813702aa 0xb7417780db0fa6 0x68c02480df056a) (w 0x13fc03a806504ca 0x1efc0a180a081bf 0x2ac06f8313106a 0xaa409e84ff024a)) (q (w 0x1d40328003093a 0x13fc33a80488143 0x9940d182b501b6 0x20d2055c07500ca) (w 0x48c3e440df8242 0x4862b088631132 0x28405980ab01f1 0x9c00d808900ea))) (q (q (w 0x20e408980488113 0x26ec15484ff096e 0xec4594049936e 0xaa40078839116a) (w 0x47c024800309fe 0x1d4044804909e2 0x1e2007c01b004e 0x24dc4ba844d079a)) (q (w 0x42432e865b008a 0x21343e08143155e 0x26dc25b822b09fe 0x15840328857093a) (w 0xee425800310aa 0x13c4428803d01ed 0xec42985ad0382 0x211c42a88570ac2)))) (q (q (q (w 0xc00d800f1096 0x12642d8400f804e 0x2432e85a503ca 0xb744cc84e30662) (w 0x3cc3d686f10b0a 0x26ec44b888700ca 0xee03888448037 0x10945e881db0a6d)) (q (w 0x168c4cc84e70842 0x141437885850412 0x189c467403d9382 0x1e631389e88093) (w 0xa6c01e803b09fe 0x13fc3e8403d8a0a 0x226c1bc8a5501b6 0x55c44588bf107a))) (q (q (w 0x1ea406d84a88113 0x28641a87c904b6 0x35435c86490001 0x111c11880018e06) (w 0x1f3c3e98059178e 0x55c1328ad70f8e 0x2ce10281268157 0x118433880d58caa)) (q (w 0x2f7c3818061017a 0x2f1c079805d1042 0x7a43cf89ed062a 0x2ac41d88330f7e) (w 0x13c04484ff0142 0x55c1a384fb0536 0x452a405d8006 0x23545568bc7088e))))) (q (q (q (q (w 0x99402c8627118e 0x13c01d813302ae 0x12414d81290a0a 0x2704001803d00ba) (w 0x15c228809c8003 0x14dc69b837307c2 0x19940ba86e30e3a 0x1584084843b0cc2)) (q (w 0x218c3e487a900ca 0xf60ab88831136 0x242c01181c9176d 0x106c356828718ce) (w 0x19442f888b0f4e 0x19743968afb0212 0x8242cb803d0662 0x1bc42c2801305ba))) (q (q (w 0x148c4e081570006 0x704147831309fe 0x8e24e83470002 0x11341a681a507b9) (w 0x11449b83310d16 0x4cc084865d0cc2 0x4a402480650ac2 0x70414783130046)) (q (w 0x55c1a38003093a 0x282011c0011382 0x20ca01ec4fb09fe 0xf427f80ab01be) (w 0x2704001804f0112 0x9c00780230002 0x220c090889a807b 0x195433780b2808b)))) (q (q (q (w 0x5cc62a8ad90d5a 0x222c44487c70ab6 0x17c032865d10be 0xb9c07980150662) (w 0x4c18980450416 0x127401e828f09fe 0x44e081570006 0x4e013800f0046)) (q (w 0x4c0948627008d 0x3c4e080010046 0x2b5c0b34001804e 0x26ec009c29b1072) (w 0x9ec17480ae802b 0x19400d84ff08aa 0x26ec44b8887002a 0x13c400940159382))) (q (q (w 0x13c408f88868027 0x270400080150026 0x1422000c027001e 0x197438a83730852) (w 0x20b414d879101ca 0x214c3e081430892 0x644238855109a 0x1d4001849d002e)) (q (w 0x12f44db89c10796 0x3e013800109fe 0x39432e837301d9 0x189c45188c70f22) (w 0xec14d800908be 0x3c0ab804900f2 0x270437480030a0a 0x13fc25e84fb136e)))))) (q (q (q (q (q (w 0x2602007c0270002 0x4241b9800900aa 0xcc414d865d01b2 0x9ec1748ad71072) (w 0x22d412488970f9a 0xc007845510a2 0x27041e580750dd2 0x13c427f84bd09f6)) (q (w 0x22ba000c0270002 0x31ca007c001138e 0x15ca009c15705ce 0xfc082865b0b8e) (w 0x224445782a700ca 0x133c3da40158002 0x22bc1d380fc8033 0xe5a00dc8910002))) (q (q (w 0x6c00c40238a02 0x233428080231176 0x6e4978af48033 0x1443da81c31762) (w 0x22bc06288d91086 0x6442d86450002 0xe7c3d98396804f 0x171c0be84a3118a)) (q (w 0x31446c811d15ce 0x19744b18001115e 0x1ed4082865b11de 0x2d4153806509aa) (w 0x216c00c80271176 0x367445740199122 0x30415340278002 0x644508471004e)))) (q (q (q (w 0x4448885b115e 0x6407181188033 0x9e00088af10b6 0x258c47786e30021) (w 0x114432e865b0cc2 0xe9c0a6833b0212 0x4ba01dc56100ca 0x1163da803d8a02)) (q (w 0x22bc468887b0076 0x9c46688910002 0xee0e188c4804f 0x53421d804782fa) (w 0x22bc06288d905de 0x15e44880650002 0xcf411c85db0121 0xd7c17b859f036a))) (q (q (w 0x12a02cc15b065a 0x97c48b8117052a 0x164025c15b065a 0x9c15380570f6a) (w 0x64071884301a2 0x9e42d8001115e 0x9e01380231175 0x15e00084a7115d)) (q (w 0x1cb432480210a8d 0x294c19887030b8a 0x8cc23882ef1206 0x224402b88cc8043) (w 0xea02bc0271142 0x228402b82a705fe 0x640718843004e 0x216c00088af1122))))) (q (q (q (q (w 0x210c02889c68033 0x1ed2013c001115e 0x6400280270036 0x231200dc85b02de) (w 0x2284002801b010a 0x210c07180190fde 0x6e4668001115e 0x5bc04d8a2519ad)) (q (w 0x228413282350f6a 0x236400088af014a 0xc5c6a640278072 0x22bc05288a1004e) (w 0x22ec15580011086 0x6e00c885b0036 0x5bc0ad826d15c5 0x1ed43f788a1000a))) (q (q (w 0x31446c884300a2 0x9e1558001115e 0x1f8404d83b9064d 0x5bc2dc848d0b3e) (w 0x228411a87b50556 0x9c45d8467014a 0x99400d80c511b2 0x216c00088af1086)) (q (w 0xa9c42d401b8032 0x35201dc01b004f 0x19bc02f86e705aa 0x10ec02d87250cc6) (w 0x2b9c17786ab0d5a 0x15e0be814d12b6 0x4457887b001e 0x2314022803b119a)))) (q (q (q (w 0x1422022c019000a 0x53437e805703b2 0x19946bf89370e2a 0x8cc381864901ea) (w 0x240c37c88ef11ba 0xbdc019405988e2 0x334c08a81350116 0x1643da8ae116da)) (q (w 0x1e4c235825f02ba 0x240c38186651afe 0x233401d80451142 0xcb400c83cb10f6) (w 0x4457885b0036 0xce00d885b0c8a 0x2f3c12f8c870f25 0x1bf4381857b0cca))) (q (q (w 0x11c401c88d91206 0x1f8201dc001115e 0x3684462877b144a 0x22bc1af809b05ba) (w 0x28c408240458002 0x1e4c02f804b01a2 0xec3da804504be 0x2284238832d054e)) (q (w 0x248400088af0046 0x6400d80331176 0x40a00cc85b0256 0x643ea814301ba) (w 0x1c343328001115e 0x643ea88cd0342 0x23ec552401b8002 0x50c06e88f70ba2)))))))) (q (q (q (q (q (w 0xea40e188c5088e 0x50c43d884304ca 0x14fc44880190faa 0x6c42d8001115e) (w 0x28a011c85b054e 0x1b4462403391e6 0x70c2cd832f1512 0xe7c4b180331086)) (q (w 0x27ec4e9865d0cb6 0x31446c802300ca 0x216c46888910036 0x643ea814301ba) (w 0x166200dc001115e 0xeb408d8afd0afa 0x29fc43081a70582 0x39c24f80ad121e))) (q (q (w 0x196c47288f311de 0x9940a180dd0cba 0x231400781030a3a 0x21ec3f788a1000a) (w 0x1f540a180dd11a2 0x22bc466801b0032 0x9c421400f8002 0x4ba007c00f0047)) (q (w 0x14445087b50722 0x5bc00d88430fde 0x22bc06288d910b6 0x216c00786450002) (w 0xb840f78ca6801f 0x23f45fc402781ba 0x197432d896311de 0x16dc11b82f68097)))) (q (q (q (w 0x10b4195825f123e 0x58c05480a700fe 0x1543c9846b04be 0x1384025810701d6) (w 0x21442180270f6a 0x2ffc4508005118a 0x50c06e885b119a 0x445780190faa)) (q (w 0x3a00dc00f0036 0x216c00d86450556 0x37403d8d26801f 0xe446c80190faa) (w 0x22bc42d800f1176 0x6e42d81190002 0x135445040278556 0x543da889111f2))) (q (q (w 0xe446c8027119a 0x643ea80dd0036 0x22ec42d8001115e 0x11c15c4015801e) (w 0x643ea80dd05de 0xe446c8001115e 0x19442d800f1176 0x6e00a88910036)) (q (w 0x6d463784af14c9 0x174c2eb8609060e 0xcbc310835f0136 0x59401380150b36) (w 0x22ec42d801b0f6a 0x216c00a8bb1001e 0x5bc1c88cd6802b 0x363c00788bb10b6))))) (q (w 0x1ec3da84d51142 0x22bc00c87d501ba 0x22ec01c88d90002 0x6e00a885b001e) (w 0x11c8cd0046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,2040039),(2,15369674953),(3,121),(4,1687756),(5,716158662146588712),(6,1031448021537554472),(7,1116958684795633717),(8,31243255239406099325964956026828469540354276106281),(9,3579060199204919156758),(10,1117002666804248629),(11,65977878904896),(12,1116980126815879221),(13,9150125549144366309429),(14,1139534413735321653),(15,7674714833305776300084),(16,144297005627726728850032801125157212233734),(17,9150620954449225883688),(18,16979255381),(20,139104865665144),(21,127008962437172),(22,68627642574071256218776735126068305961),(23,100609676443681),(24,15503909057),(25,68627642574071256218776733476666548255),(26,15101165727),(27,16980303924),(28,1139547060267655288),(29,5030594715478936105588878926487581),(30,14295490717),(31,4611924736697375571976),(32,7674638256168252833927),(33,1116993320955412532),(34,2765598692148794483787475750227842477484056617),(36,1135033556780458049),(38,12952436776),(39,1491011),(40,4612122915423690072093),(41,106115556941876),(43,2535556246633507596799176966742045),(44,2089328375841016264846073097691165),(45,2213848002167801380869),(49,75264044950195159594098772),(51,9798992004),(52,76170812957718852141654057),(56,1008906380478259254),(57,117659959279639),(58,16711688264),(59,139104932773974),(62,15101239502),(65,126458200121478),(67,9150616450848994435111),(70,58491062330020290099304033401010987040),(71,125907236134964),(73,9150625517982371717240),(74,1035945575865442438),(76,391859898771750929),(79,46732666994710),(82,1843413),(87,382838957232357384),(88,86871888109601),(91,12281348136),(92,1008923972664475713),(93,1843404),(95,64080447601123426092638249),(97,9150598488138068394000),(98,2072663),(99,117108525670452),(100,1040457423103885352),(101,67705601714963629851811895),(102,6287809439765188794913876024213526),(103,11363757329598632009769),(105,127008962781390),(107,716158662145802249),(108,3800484180133954363433),(111,68916593957216383788294185),(112,463918595878232071),(114,3800484189480340070441),(115,1860034478551121951),(116,126457528705126),(119,1116998818513469492),(120,7859159749997756579892),(121,382841706011402248),(122,1387177408263987241),(123,2150192940648814850214238471135264),(125,123154966519841),(127,16711688232),(128,382851050450894856),(133,137454792868015),(134,9150616503085595754616),(135,1116978477548445729),(136,16980582614),(143,68917036814194787297435689),(148,1135017063770292289),(150,16710533160),(151,14295875741),(152,136905574064343),(153,1135023660840157249),(157,31133049917344037193621526),(163,139103590490164),(167,139104932602047),(182,56825417196149820548546612),(188,125905154768936),(191,76473745600614878980382772),(196,16712114228),(197,62870046294222966287826996),(200,125905692565556),(202,774709854475821097),(215,127008694149313),(216,125908377247908),(219,16443416628),(220,16443547700),(222,1035927981061619753),(224,105565330513961),(225,1040457422366900417),(227,136902620020800),(229,106115489849489),(230,1013427027569082396),(233,1013427026360975388),(234,1121513418626170952),(240,1261061227816607773),(241,7084346957107567919145),(246,74961702391419966868160520),(251,22951944259),(255,13134550210374361554989),(261,68916151118271621449981980),(264,9335083942723515293860),(271,1117010913141383191),(273,139100905775156),(275,13208337187768711503919),(276,869298092913451057),(279,103915527053364),(281,8322211925),(290,869298093988085920),(294,136903559790678),(301,139102046625876),(302,11879456808),(304,136352328237097),(312,905329638645047431),(313,7896107239004271452201),(314,783720903834050612),(317,123155906043937),(320,1139547057448484916),(324,123155771826209),(325,1139547059529613432),(326,7564070381167729320071),(333,16711606312),(338,16644751446),(342,116556286443604),(349,1139547610291929276),(351,12953509940),(354,136904567349449),(359,1117015861279785025),(364,16980238526),(378,106115557081140),(379,106115557081245),(380,47834460315665),(381,1116958684795822145),(386,139101174472756),(389,11363757354887399415837),(397,9150598488138068492316),(413,3837283095438648672264),(415,9187455929888497270838),(420,391859901187940405),(421,31433842382079912250097672),(451,6653432566578965862610439078215684),(457,136903559659584),(459,1117016416941883512),(460,125908377256133),(478,1121521665835827272),(481,1121522216464916676),(482,19647332212721736380235784),(488,14362001472),(497,7084252339178490732566),(498,62870636653085369849487502),(503,1265541735216627734),(512,108207678867607536974618697),(516,15503827137),(518,138553767764175),(542,7637744768020833730696),(549,16711606324),(554,138555176222816),(577,12101528030948740333609),(585,292763115253374984),(587,47833453879328),(626,125908041441425),(659,10330613578273650974737),(667,129757741613220),(672,1059714456471250064457429590046),(678,10920936402533539455012),(694,3948067158065498464297),(699,3800484190580992712745),(714,138555177050236),(726,68916594038346598693904425),(742,1026874047126208553),(744,47832447107104),(767,31435207625812043975131144),(777,1121515618522071112),(779,136353871921272),(780,463918595274367017),(782,123709420126238),(799,32644797613767974040477737),(801,3837386685926659776553),(803,1769972931565568044),(804,3547445),(806,14352044320389790793794),(809,138552828133500),(817,3514649),(818,3547417),(828,16711688244),(837,3481897),(838,10330568534581466963999),(843,117658347823127),(845,972891882211803271),(846,391859901724811305),(849,16711852233),(851,2531609),(861,9335174020763913715912),(864,7010555477762455625873),(867,1121512867729408064),(874,108307599851528),(880,1387177409069375541),(881,3481929),(882,3514697),(885,3467936037169352932579636176921313463501062175),(888,9335174023512558469308),(900,3210062267336079253535),(901,3514711),(905,226513421869088),(911,3800421132486070943752),(914,3481957),(917,136905573982409),(919,1540287703248609299),(928,12618036865012607639574),(929,3991983132392807325053001755908692344842821636),(933,8486511133003174191143),(936,136901479456832),(957,125907840344240),(978,27649114134),(1004,136904567431369),(1015,5839167543),(1034,15237402456538739040278),(1068,1387177408666705956),(1078,7379517371482253041727),(1110,9150598488138068787264),(1116,107598235323386772274356229),(1138,3416421),(1140,47833453690902),(1141,391851652635869192),(1143,3383639),(1145,3383607),(1148,3800421139085892329494),(1153,22817726549),(1158,3726634162791054237737),(1159,188022327394335),(1161,1261038134314115080),(1162,1067469668241670228),(1164,1040457422366949576),(1166,3800484190580992712726),(1167,869299194304897169),(1170,16980582616),(1173,33249297426094277419122710),(1176,16779108542),(1177,1139544861512794276),(1199,67707225059972261620408361),(1201,3416373),(1202,3726535066004918345736),(1210,3383655),(1213,27985092659),(1218,136905573966025),(1223,7563957791725995540620),(1236,1261061226876813329),(1238,31133049971385583588941855),(1242,864791192402665526),(1243,16711983320),(1245,136904567431383),(1248,16711868629),(1252,954868682508214356),(1256,139103657705574),(1257,436896997308620808),(1271,10330613560680525324305),(1277,1261048030589878294),(1283,900806792731754519),(1285,1139528367697477686),(1287,11437445230550092947487),(1289,105563586043937),(1290,2287643984012358369288),(1294,3210116308882340233238),(1295,15100780628),(1303,46734747369494),(1310,10921215611965601529864),(1312,118210385682465),(1314,100066162040855),(1315,1099004218328064201),(1316,1071983720074371111),(1323,2398324448454615752712),(1338,31434469602905265436540945),(1348,1071983718196297894),(1358,869299194304913553),(1363,12618036865013211799574),(1374,13691510880),(1376,106115690315806),(1383,108202698242201285109932073),(1387,35737819324447),(1390,3579051196404717658141),(1402,869298093987979421),(1412,118210385412126),(1413,6287809439765410196378456122703894),(1422,138552894521374),(1438,47834460512288),(1458,436896998315253782),(1461,139102516789276),(1468,8782753830911025701930268279209992),(1478,16711950549),(1479,130855843651729),(1483,7674633752569565028492),(1485,16778649759),(1487,1261048032200409105),(1489,136905574064341),(1492,215511728767022),(1496,15503728817),(1503,11363649245956488470569),(1517,270245118056071190),(1524,227054990114871),(1531,3800466176181677662239),(1532,1387164214124494889),(1551,136905574064329),(1562,227054990057510),(1568,1012738319093439253098075930628),(1578,11363649248705133223965),(1593,391846156487098390),(1602,9298190405637694103591),(1607,15237474523478155927583),(1619,153937466613789),(1623,864770299802419233),(1627,112163072237632),(1642,9298276031216628244600),(1643,1117016416471720056),(1644,136354542624888),(1645,391859901187940381),(1658,10367534088020646502422),(1659,1116958685131235367),(1661,125907840344228),(1662,136354543009912),(1666,136353133355128),(1672,18791604246),(1677,270245117116547094),(1682,1135043453593067585),(1684,136354542321694),(1685,62871780364728738858016904),(1686,382851050383843350),(1688,153937466892319),(1695,1121501864626929704),(1697,391846156621488160),(1699,1139547607807819828),(1707,1035951067986968641),(1708,1026943868732211265),(1709,67706561076259851942240309),(1721,53332153114655),(1727,153938137784337),(1730,47834460241928),(1731,9150454358652784410640),(1744,3726634162790181806121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x144b1830b1189 0xec65388a10cba 0x643ea8001115e 0x3c45d803911b2) (w 0x9e011801510b6 0x11412f82f90f25 0x13540b288a1065e 0x210c01180270f6a)) (q (w 0x445788cd0036 0x3c45d80190faa 0x31ca00cc01510b6 0x6e06e813905de) (w 0x22ec00a81af0031 0xa2007c85b001e 0x3c69280158002 0x6626c80ba801f))) (q (q (w 0x258c47787410505 0x8e082865d0cb6 0x4457801b1a51 0x236400788bb0f6a) (w 0x3c45d8019002a 0x5626a88ba801f 0x25a00dc4091a09 0x9e03f83e50082)) (q (w 0xe600180e31079 0x217201dc051119d 0x10602880e30276 0x22c2022c17b00b5) (w 0xaa4505404780ee 0xc4e888830c32 0x12e02382331146 0xc42a82a91079)))) (q (q (q (w 0x13144db889880a3 0x3c000839280b7 0x3c023862700bb 0x2e34452406d8002) (w 0x4007889500da 0x2e456b861c80db 0x3c000804700ba 0x1dc14d883680ef)) (q (w 0x2ba03bc00f0002 0x19427c87cb0282 0x17405c82e900ee 0x4007804700da) (w 0xfcc34d808280db 0x229c06c807986e6 0x221426284670fb2 0x17417480b900da))) (q (q (w 0x4454804700ee 0x233a02ec00f0006 0x3c001800113a2 0x4088884480db) (w 0x44442e4077801e 0x3c07f800f0002 0x20e07f800e80f7 0x21600780010221)) (q (w 0x26a408280d70efd 0x215c09585410cc6 0x50c24b408981c6 0x1043d080890f82) (w 0x214442a882d074e 0x174001829b0106 0x10603d860b001e 0x1d442586a31099))))) (q (q (q (q (w 0x106007804100f7 0x1040418b8d1099 0x1fbc69f4041801e 0x3c020808300ba) (w 0x38c0ab88e88083 0x44422a408380ba 0x1b41d380010106 0x1b6007804100ba)) (q (w 0x17e2041c6bb1145 0x22600785e30c26 0x228a048c50104b5 0x403680890222) (w 0x3444005406d801e 0xa2413d80fb0cc6 0x38c3708d430d5a 0x1b4020805d05d2))) (q (q (w 0x20e431380770017 0x3a005c0410016 0x1684004406d971a 0x4088859480ef) (w 0x172044c00b001e 0x22402082e91a86 0x52c50f87a88113 0x2c020806d0112)) (q (w 0x22403688348113 0x2e007829b0016 0x1740208d5b0465 0x22627c807280db) (w 0x11c427c8a45145d 0x25e02e800b00da 0x11b45c784d900ed 0x1e7c3df877d00ef)))) (q (q (q (w 0x25c0a5814102a6 0x10402e806d0692 0x2e007829b0016 0x22d442a801d1079) (w 0x282a00ec00f0006 0x7430c883909a6 0x76005805d0002 0xfc44d84d50f61)) (q (w 0x20f401c82650d3a 0x740348065116a 0xd62688034803b 0xd43df813903a5) (w 0x10603a81c0807f 0x140a036c3470381 0x53c26e82d901d2 0x6c400440978006))) (q (q (w 0x2efc2808175117e 0xb458587d110b2 0x258c47980cf0066 0x2324005865d0cb6) (w 0x20f4132805d0072 0x263a016c00f0006 0xbdc004808b0102 0x97c3e88af50a02)) (q (w 0x27ec3c781370286 0xec3d8802d0a4e 0x1fbc44d809700d2 0x442a883d0072) (w 0x174005800f0006 0x1374025402d8a0a 0xce1e5800300d2 0x20ec02b812f0f3d)))))) (q (q (q (q (q (w 0x14040048033009e 0x2c30c8bf70f7e 0xce000800f00ba 0x1924372870b0021) (w 0x462b087330e62 0x174c28d84010c41 0x241cc83c28073 0x4401c80330077)) (q (w 0x104441f8561009e 0x1efc2808ac10012 0x174005861917ee 0x26dc06f4011801e) (w 0x18644168011098e 0x3c0008505005a 0x461e5800b00ba 0x3c001805d003a))) (q (q (w 0x2e3441c401d8016 0x20d404488f8805b 0x7430c8839005a 0x17400780010022) (w 0x189c03440118016 0x2c0368010803b 0x46005800f0082 0x3c008828f00a1)) (q (w 0x44154800e805b 0x22cc01a87ce8067 0x10600281d48073 0x11dc620404b877a) (w 0xe1c36986d90c9a 0x113447786e30e5e 0xcec32d866108a2 0x53407b80450212)))) (q (q (q (w 0x1161d3856100ca 0x1f0442e80910f41 0x4402280518552 0x174005802d17ee) (w 0xaec42e4057801e 0xaa4429406d8552 0x1b8c241837300da 0x3c07b81090cc2)) (q (w 0x1584032801100ba 0x534028406d8016 0x4402b82dd00da 0x2c0168bf7001e) (w 0xf43d0405180ba 0xce5fb80330f82 0x1b1c022805d0016 0x2c016800f0022))) (q (q (w 0xcc016405780ba 0x15c177805d0016 0x3c00886c700a2 0xce008800f0ea2) (w 0x3c00882a9108d 0xaa45c6885080a3 0x4436380510066 0xce007807b001e)) (q (w 0x16b400c84c7136d 0x38401082a90f42 0xb43a88561074e 0x3c00083cb00a2) (w 0x11c424280110016 0xfd2010c03300ba 0x95c04a819500de 0x1dec1468cfb0716))))) (q (q (q (q (w 0xc00085010012 0xb6235800f0016 0x14745fc88b90e85 0xb42cb88530ab6) (w 0x11ac6b987c1171e 0x1c946bf80f50efe 0x1bfc332864912ea 0x240c3d087030df2)) (q (w 0xcc119800b00b2 0x21544258847002e 0x3c001802100ea 0x1e4072401780ba) (w 0x131423387d910a6 0x212c42a801710a2 0x4019802100ea 0x5e007800b0006))) (q (q (w 0x140400484dd0091 0x860078003002e 0x4c3d884e10091 0x17401087d101ba) (w 0x226c0078003002e 0x112010c00f0006 0x1404108403385ce 0x5d43e988c11266)) (q (w 0x189c249803311aa 0x845fb8065002e 0x3c2f1805d0016 0x1edc2808b6a8067) (w 0xf43eb40458f2e 0x2fdc019804509c2 0x2c00b80210c4e 0x4313808300ba)))) (q (q (q (w 0x14141e58017001e 0xcc2b680f68067 0x2c2b0801702ae 0xce02e8021074e) (w 0x120c36f88ef03ed 0x174010803306c6 0x2e3445a40218016 0x8400780031136)) (q (w 0x3745c687cc8067 0x137455e80b111d6 0x2de4399404589c2 0x165c495854301a2) (w 0x146c0d8862102ea 0xec00485d30bb6 0x2e343e683410a02 0xcc1d385610072))) (q (q (w 0x174005801100ca 0x8a01cc00f0042 0x1154174803901ba 0x2c0328017008a) (w 0x8402e8033074e 0x13e444b4023801e 0x23aa01cc0210046 0x1f2401dc0dd0282)) (q (w 0x19400b80230072 0x17401983a70016 0xd409787ac8047 0x429180630a02) (w 0x8c4b283cb0022 0x2c00b80650042 0x13543cb4039801e 0x18c01c803b0f9a))))))) (q (q (q (q (q (q (w 0x4011852312ca 0xf2c00b8011001e 0xe9c005802100ca 0x1ec2008c05d0066) (w 0x3c00188b50032 0x17411980f30c4e 0x2c00b80650022 0x26dc27c84c68043)) (q (w 0x47c00c820a8047 0x2c00780010046 0x8cc31384850796 0x1e5a011c01700ba) (w 0x37401187cd0032 0x189c079802111f2 0x17403280110466 0x4a2008c0170016))) (q (q (w 0x5c280800909ba 0x66008800f0d46 0x4c3d384e10251 0x443518019140e) (w 0x4e007801700ba 0x81c2e9810b03c5 0x1dec67d8a470b0e 0xd1c00585e1005a)) (q (w 0x1404004845f002e 0x189c3294019801e 0x5c0008013010a 0x329c3538c548027) (w 0x221c01a87c7039a 0x2c02e804b0d46 0x4c0078011002e 0x3740a08d1a8043)))) (q (q (q (w 0x194c27c82e90f92 0x131402d892502fa 0x4c0108883112e 0x3c005805d0002) (w 0x221a000c011002e 0x8cc313801109f2 0x4e000801700ba 0x3684459801909d1)) (q (w 0x1214005801309f2 0x8cc31382e9004a 0x4e000801700ba 0x34c45ed897b0cb9) (w 0x281c010c1410033 0x8e11982e90f8e 0x9ec3e680dd0031 0x66119862705d2))) (q (q (w 0x1f643e780dd0041 0x368411982e90032 0x8cc17480130046 0x2c02e80110002) (w 0x60038017001e 0x2462005c4dd0011 0x103403e400f89ea 0x33ec0044011800a)) (q (w 0x5e27a80d28027 0x1fc12b843d025d 0x86000804c8033 0x2362011c0010259) (w 0xda016c0071382 0xb601680338002 0xa600388d90052 0xa201cc6191199))))) (q (q (q (q (w 0x112c034403b8046 0x11c00180051126 0x401d802d0052 0xa401681108077) (w 0x5d407840298076 0x3c466402d84c6 0xee3138028801f 0x22ec01d804d10b5)) (q (w 0x22ea022c001000e 0x8442d40498076 0x13627a83968097 0x2332022c007008a) (w 0x13540244017802e 0xb42a64049800e 0x1984479868b052e 0x41c00081a30cb6))) (q (q (w 0x13fc3ea80db0286 0x135445d80c700ca 0xb600087b500a6 0x216c01680311199) (w 0x1ed444880450092 0x2ea2016c007000a 0x2b3c2a286470746 0xa5c2a685c503f6)) (q (w 0xc7c47989750d16 0xd2c32d86610642 0x1f5406d8913142a 0x53403288d109fe) (w 0x22442b081a3005a 0xb60228007000a 0x22bc01680931199 0x13c445d402d800e)))) (q (q (q (w 0xb600388af005a 0x127414781c304c1 0x1140168619119a 0xb600380051122) (w 0x1c45784f1059d 0x1c42180430052 0x7b2018c001005a 0xc41d3804500ca)) (q (w 0xac46680051122 0x22ec0168843005e 0xae00080070076 0x10a017c001057d) (w 0x1c01688430056 0x12dc4db402b8002 0x26dc015402d8056 0x130401d88a48063))) (q (q (w 0xc6016802b0062 0xb6018802d07a1 0xc6000867910a1 0xee000812d0055) (w 0xa430c86270081 0x355c015802d0076 0xac0018029171a 0xa45c680708083)) (q (w 0x2152014c02b0082 0x71c01d86190cf2 0x40158003000a 0x20b2002c029005a) (w 0xac01480050cf2 0x112c01540058002 0x112a002c001000a 0x5640c540298002)))))) (q (q (q (q (q (w 0xdc457402b8002 0x189c016c23311b2 0x2284010885b0077 0x2282020c001000a) (w 0x400380050076 0x1e4c0e587d48077 0x28f2021c1550286 0x185c3308cfb0d16)) (q (w 0x97c3c9805f13de 0x1f5408680870476 0x2cf4457404589fe 0x1445080450093) (w 0x11600080530086 0x199418b871d0119 0x1f5406d89fb142a 0x194029804309fe))) (q (q (w 0xe2028c0011122 0x224402888af0386 0xec42d8087008a 0xe600388430082) (w 0x4002802d1141 0x27c1f7402d8c4e 0x228410f803b8206 0x840438049000a)) (q (w 0x2284016885b029a 0x210c01c87b5000a 0x1404004402d800e 0x2600081b9148e) (w 0x400281471145 0x8cc16280468073 0x139a01cc02d0072 0x5fc1118537084a)))) (q (q (q (w 0x148c48a88a30de2 0x10600080050a0a 0x11600080371125 0xdc6428a571639) (w 0x55c011804500ca 0x40208233008e 0xdc6a3885c806f 0x1b5201bc0010cf2)) (q (w 0x4b429b8a1300ca 0x16140bf8223060a 0x20d441988450de2 0xb40028039006e) (w 0x144e440378002 0x1394657803a8073 0x106000808f07da 0x2413a85d31735))) (q (q (w 0x50c01d40098002 0x26dc02080090f82 0xb1442780e307c6 0x189c42a80230346) (w 0xf2c03a80030072 0xb41e58075136a 0x433c4039806e 0x4096802c8083)) (q (w 0x68c06d803a808b 0x18644278a411612 0x71c4268855008a 0x10401b80030c4e) (w 0x26d4002802d0072 0xb601680370082 0x19a01bc233008d 0x228201cc06b00de))))) (q (q (q (q (w 0x40b64045800e 0x1260008188808f 0x6e2028c001036d 0x40c840578002) (w 0x16e000822e80b3 0x3ba02ec00105e9 0x42e640678002 0x1ae000828080d3)) (q (w 0x7a029c00100a5 0x40bc401f8002 0x1be00080b680db 0x322006c0010019) (w 0x1c45d40018002 0x1f3413d8a5680f3 0x221c03284ff00f7 0x214401181a30e56))) (q (q (w 0xc45a80570082 0x1f601680071176 0x2428080590025 0x221c50e831d0f9a) (w 0x1eb401181a30c32 0x38c00188b519b6 0xc4002802d112e 0x1c45d807d114a)) (q (w 0x4e2788009805a 0x33f202cc0bf1129 0x1b6036802319f6 0x2e7c3c9825d0019) (w 0x2334553870d0cca 0x224407184710002 0x1b401188a1115e 0x336418d4001800a)))) (q (q (q (w 0x1445088af19b6 0x3a006c057183e 0x3e45788910c32 0xc7434b83c50f95) (w 0x1940d184f90f96 0x15e00188851152 0x13e43e3886d1359 0x1b600280590c32)) (q (w 0x1b4156869d1115 0x34007800300ae 0x1400980070002 0x1c02540018012) (w 0x11b400f8a9c801b 0x22bc30c8890803f 0x215400188ac8097 0x18643ec81c680af))) (q (q (w 0xf4400288ad0046 0xc6c09c803a80db 0x34a445080e319ae 0x68c30c807509ea) (w 0x24003806d0042 0x14009800107a2 0xf2c03a80168077 0x84020800e802f)) (q (w 0x1c01d8057002e 0x2400280010026 0x1cc67a868c8003 0x11c427c88370f7e) (w 0x10441b833f105a 0x26ec01189b7107a 0x20e400388430006 0xb40028001106a)))))))) (q (q (q (q (q (q (q (w 0x213402088a08003 0x194c01b828a8013 0x4e12688ae801f 0xc6a00bc0cb1149) (w 0x8645784711a5a 0x2282007c007001d 0x2362016c0070052 0xb3c00380338066)) (q (w 0x201dc4f1000e 0x11202bc03b0052 0x15c152406d800a 0x840038cd880fb) (w 0x37400386271176 0x14022800f054a 0x16000802900ae 0x3e000802900f9))) (q (q (w 0x1c03682cf0465 0x1c3ea84f9001e 0x160008029000a 0x1c007c02f10b5) (w 0x401480050002 0x2312002c0690003 0x17c6c24057800e 0x14c24e8a9d0186)) (q (w 0x1864020885480db 0x402b407d8006 0x2e280800a80af 0x3140038033115d) (w 0x189c019c00711b2 0x1c01d88ae80ff 0x22ec30580108077 0x4600380330c4e)))) (q (q (q (w 0x1fc45d800119a9 0x440228cdb0f6a 0x1c42180330c16 0x20543d240118076) (w 0xe9c0718141063a 0x210c00888910076 0x18438f4033800e 0x54087406182a6)) (q (w 0x154695401582ae 0x97438f815f072e 0x5417d88bb08da 0xcc3ea80610f26) (w 0x44448891d008a 0xec003884301c6 0xea008c06f00ae 0x29445d401585f6))) (q (q (w 0x1ed2019c00700fe 0xab41458cdb19aa 0x127403f88bb0066 0x4400388430076) (w 0x34011806f0002 0x89c066400d8046 0x4600681a30532 0x8e23580390055)) (q (w 0xae006824114e9 0xbea002c0050019 0x912019c0050d46 0x1540b1825f0032) (w 0x38c29381070f26 0x6600680530086 0x30d46478cf7121d 0x6432d803991de))))) (q (q (q (q (w 0x34351803d0faa 0x640f087b48033 0x3200cc6a310b6 0x15fc31f40398072) (w 0x156c28e801103fe 0xe43ea801b119a 0x23cc4ba80c511b2 0x6432e865b11ca)) (q (w 0x14071803310b6 0x3435188c511a2 0x1c35188430002 0x664c288ba8023) (w 0x4602880070022 0x189c351806b11b1 0x3a019c011000e 0xcc00c400f8d46))) (q (q (w 0x1440088007001e 0x340628068801f 0x71c09480118002 0x3c0038891110e) (w 0xa4026400f814a 0x4440994019800e 0x21342628897008a 0x12403a85f90e56)) (q (w 0x3e00780451106 0x1a400a80030039 0x34000800f003b 0x1ec001874a8067) (w 0xcc01dc8391176 0xce006800f00ca 0x19401980110075 0x46006800f000e)))) (q (q (q (w 0x7600680010039 0x13fc45a86191149 0x7441c88bb0006 0x3c00380110016) (w 0xa445d400b801a 0x4401480148023 0x2a22005c00b000e 0x39c5f4819b062e)) (q (w 0x166c083839f0cb6 0x1f54466814313a6 0x127403988430096 0x1f40064011801a) (w 0x1efc5fb883c802b 0x440068003002a 0x5600683cb00ca 0x5344758a490ba1))) (q (q (w 0x166c49887b50ba6 0x38c4668335007a 0x1274421804b10b6 0x215200ec00d000a) (w 0x104006882d0c32 0x1400a801d0006 0x3400380650796 0x1401888ba800b)) (q (w 0x16005800f000e 0x1c017802910b5 0x1a2002c00b000a 0xab4000800d0c32) (w 0x1274034400b800e 0x2c41a8063002b 0xf2c0028045112e 0x160068001001e)))))) (q (q (q (q (q (w 0x68c032814114ad 0xd43e5400b801a 0x13c441b80130016 0x3438487d48017) (w 0x4e27c80511746 0x20f438f803500e5 0x4c4218003007e 0x19400384f10016)) (q (w 0x13c402c400b801a 0x2c00382ad106a 0x34002800f0796 0x2c00c80048017) (w 0x22005c00b005a 0x2c00280a5000e 0x40348078800b 0x12140024009801a))) (q (q (w 0x3e21580468017 0x2040078b9700b5 0x216c17d8008801f 0x3a009c0071176) (w 0x3352007c02302b2 0x8200cc001000e 0x2c00282a501ba 0x862788012803b)) (q (w 0x190c50783ad0dd5 0x8e00680050ab6 0x2c003828b0031 0x6400e8d288033) (w 0x4e00380210026 0x40068069110d 0x20e40d1807a8033 0x340348065116a)))) (q (q (q (w 0x6400184ff0002 0xa424e80490e56 0x5442840198026 0x4c400680010032) (w 0xda00ac0130092 0x1400980151ab2 0xc7401140198002 0x8645b827b0f9a)) (q (w 0x5e0028015002d 0x2af43c5845f001d 0x5c07180210056 0x156c0d18627114a) (w 0x13c00c8015006e 0x1400680130052 0x5401b80031aae 0xa403880050026))) (q (q (w 0x140098015006e 0x9cc313895e802f 0x4c00a80370032 0x355c002800d002e) (w 0x4c00a80370006 0x15dc4194019800a 0x54014883b106e 0x1400c80170026)) (q (w 0xc6ab8001001a 0x140098015006e 0x140718b64802f 0x17c0aa81008033) (w 0x1400680e308e2 0x11ac0078cb68043 0x643e080210efe 0xa441680e307c6))))) (q (q (q (q (w 0x214c2bb884b10a2 0x213c009800310aa 0x340028017002a 0x307c139400f8002) (w 0x4c00a8049114e 0x4002800d001e 0x186460f8888802f 0x4c0248003117e)) (q (w 0x340008017001e 0x4c0248c1e805b 0x15dc002402f801e 0x5040114031801a) (w 0x1e1403b87c710da 0x38c66d802b0f4e 0x13c007802f111a 0xc42ad81a3051e))) (q (q (w 0x5401b8017005a 0x3e00680050026 0x3400b890d0059 0xbc4454023800a) (w 0x4c001800f0046 0x4c014883a801f 0x5c2bb8001001e 0x20ca00bc005001a)) (q (w 0x3c01780170052 0xa441e40178026 0x4c001800f002e 0xc4017884a801f) (w 0x4c001885510a6 0x400a800f109e 0x22bc27880088007 0xc1e58075000e)))) (q (q (q (w 0x6f4360805c801f 0x9c419a81cb04be 0x6401087d50f26 0x3c003853f051e) (w 0x3400183cb00ea 0xccc20680268027 0x119c12f891f048a 0xc000805302ca)) (q (w 0xd2c1148a148003 0x4061805f027e 0x15c2ad81a30faa 0x3c0718025093a) (w 0x4c45d805302ca 0xc1e58075000e 0x6002800b001a 0x38c000833500d9))) (q (q (w 0x1c00988bb001e 0x2c00283cb00ea 0x30a000c00d0006 0x1f5404c8335003e) (w 0x22ec000831b003a 0x3c24e80e30026 0xc1e58075000e 0x1c4a000c0050016)) (q (w 0x242dc81430072 0x2ec42cd87d51176 0x1c466801b035e 0xc1e580750002) (w 0x2e02080028003 0x14c2298d870021 0x2b7423887b50bfe 0x241bc856700ca))))))) (q (w 0xa3c02b88911176 0x1400180070002 0x13c40018041001a 0x2448682a48013) (w 0x402b80071122 0x6005800d000a 0x4001800700cd 0x16))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h116 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have u46 := (R u110 Z2329 110)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4023,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u37 Z1882 37),(R u57 Z3124 57)⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),Z3500⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z1537,(R u127 (R u111 Z2428 111) 127),Z3713⟩,⟨Z901,Z1732,(R Z2776 u56 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u110 (R u101 Z1933 101) 110),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z401,Z4121,Z401,Z401⟩,(R u92 Z1421 92),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3550⟩,⟨Z671,Z1570,(R Z2537 u81 81),Z3776⟩,⟨Z944,Z1770,(R u127 (R u120 Z2840 120) 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,(R u101 Z1996 101),Z3331⟩,⟨⟨Z495,Z4142,Z495,Z495⟩,(R u21 Z1452 21),Z2261,Z3606⟩,⟨(R u12 Z783 12),(R u127 Z1598 127),Z2604,Z3830⟩,⟨Z989,Z1808,(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4080,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1229,Z2050,Z3436⟩,⟨(R u12 Z521 12),Z1506,(R u110 Z2374 110),Z3653⟩,⟨Z813,Z1659,Z2657,Z3875⟩,⟨(R u92 Z1032 92),(R Z1844 u44 44),(R u121 Z2974 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,(R u92 Z1325 92),(R (R (R Z2139 u10 10) u44 44) u46 46),Z3510⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1541,(R (R (R Z2457 u44 44) u46 46) u47 47),Z3721⟩,⟨Z922,Z1749,(R u120 Z2792 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u110 (R u101 Z1939 101) 110),(R u64 Z3283 64)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u92 Z1427 92),Z2198,Z3566⟩,⟨Z718,(R u127 Z1583 127),(R Z2563 u58 58),Z3783⟩,⟨Z956,Z1774,(R u127 Z2850 127),Z3950⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u101 Z2000 101),Z3339⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R u21 Z1467 21),(R Z2272 u76 76),Z3614⟩,⟨(R u12 Z788 12),Z1609,Z2636,Z3841⟩,⟨Z1005,Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3970⟩⟩,⟨⟨⟨Z173,Z4084,Z173,Z173⟩,(R u57 Z1245 57),Z2055,Z3446⟩,⟨Z532,Z1513,(R u110 (R Z2378 u109 109) 110),Z3663⟩,⟨(R Z826 u76 76),(R u37 (R u1 Z1678 1) 37),Z2667,Z3887⟩,⟨(R u21 Z1050 21),Z1849,(R u121 Z2978 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4034,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1110 85),Z1905,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z343,Z4111,Z343,Z343⟩,(R Z1362 u28 28),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3517⟩,⟨Z634,Z1545,(R u111 Z2466 111),Z3756⟩,⟨Z927,Z1753,Z2796,Z3913⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u85 Z1167 85),(R u37 Z1959 37),Z3318⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1435 92),(R Z2220 u123 123),Z3572⟩,⟨(R u111 Z763 111),Z1587,Z2586,Z3791⟩,⟨Z971,Z1785,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),Z2022,Z3372⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u85 Z1484 85),(R u110 Z2366 110),Z3620⟩,⟨Z793,(R Z1627 u28 28),(R (R Z2644 u116 116) u123 123),Z3861⟩,⟨(R Z1014 u28 28),Z1825,(R u121 Z2934 121),Z3974⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,(R u121 Z1265 121),(R u57 Z2067 57),Z3458⟩,⟨Z554,Z1520,(R u127 (R u111 Z2414 111) 127),Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3892⟩,⟨(R u85 Z1064 85),Z1862,(R u121 Z2982 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u37 Z1911 37),(R u110 Z3203 110)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2161 110),Z3524⟩,⟨(R (R Z666 u69 69) u109 109),Z1554,Z2479,Z3762⟩,⟨(R Z933 u81 81),Z1758,(R (R Z2830 u56 56) u63 63),Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u111 (R u101 Z1986 101) 111),Z3323⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R Z1445 u76 76) 92),Z2254,Z3579⟩,⟨(R u12 Z778 12),(R u127 Z1592 127),(R Z2591 u116 116),Z3817⟩,⟨(R Z983 u81 81),Z1798,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3961⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4074,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1225,(R u120 Z2043 120),Z3427⟩,⟨⟨(R u12 Z517 12),Z4165,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u85 Z1493 85),(R u110 Z2370 110),Z3641⟩,⟨Z805,(R u92 Z1643 92),Z2650,Z3865⟩,⟨(R u92 Z1023 92),(R Z1839 u44 44),(R u121 Z2942 121),Z3981⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4093,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u57 Z2080 57),Z3467⟩,⟨(R Z559 u76 76),Z1530,(R u127 (R u111 Z2418 111) 127),Z3707⟩,⟨Z896,Z1726,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1869 u116 116),(R (R (R Z3099 u116 116) u123 123) u128 128),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R Z3129 u63 63)⟩,⟨⟨(R Z298 u69 69),Z4103,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2112 u109 109),Z3505⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1538,(R u111 (R Z2430 u109 109) 111),Z3715⟩,⟨Z903,Z1734,(R Z2777 u56 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u64 Z3276 64)⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R u92 Z1422 92),(R (R Z2194 u44 44) u59 59),Z3551⟩,⟨(R (R Z694 u10 10) u46 46),(R Z1577 u63 63),Z2541,Z3778⟩,⟨Z945,Z1771,(R u127 (R u120 Z2841 120) 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1206 u56 56),(R u101 Z1997 101),Z3335⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,(R u21 Z1456 21),Z2263,Z3608⟩,⟨(R u12 Z784 12),(R u127 Z1599 127),(R Z2615 u59 59),Z3833⟩,⟨Z992,Z1811,(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨Z160,Z4081,Z160,Z160⟩,Z1235,(R u120 Z2051 120),Z3437⟩,⟨(R u12 Z522 12),Z1507,(R u110 Z2375 110),Z3656⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),Z2661,Z3876⟩,⟨(R Z1038 u116 116),Z1845,(R u121 Z2975 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1894 101),Z3158⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,(R u92 Z1328 92),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3512⟩,⟨Z618,Z1542,(R u111 (R u110 Z2462 110) 111),Z3722⟩,⟨Z924,Z1750,(R u120 Z2793 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1940 101) 110),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1429 92),(R u111 Z2201 111),Z3568⟩,⟨Z724,Z1584,(R Z2565 u58 58),Z3784⟩,⟨Z957,Z1775,(R u120 Z2888 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1217 120),Z2011,Z3341⟩,⟨⟨(R Z506 u76 76),Z4149,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1475 85),(R Z2275 u76 76),Z3615⟩,⟨(R u12 Z789 12),(R u64 Z1615 64),Z2639,Z3854⟩,⟨(R Z1010 u28 28),Z1818,(R u121 Z2931 121),Z3971⟩⟩,⟨⟨⟨Z174,Z4085,Z174,Z174⟩,(R u57 Z1248 57),(R u120 Z2056 120),Z3452⟩,⟨Z538,Z1517,(R u110 (R Z2379 u109 109) 110),Z3665⟩,⟨(R Z829 u76 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3888⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1851,(R u121 Z2979 121),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,(R u85 Z1111 85),(R u37 Z1906 37),(R u110 Z3192 110)⟩,⟨⟨Z346,Z4112,Z346,Z346⟩,(R (R Z1363 u28 28) u59 59),(R u110 Z2144 110),Z3519⟩,⟨(R Z644 u5 5),Z1546,(R u111 Z2468 111),Z3758⟩,⟨Z929,Z1754,Z2797,Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4053,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R u37 Z1961 37),Z3319⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1438 92),Z2250,Z3574⟩,⟨(R u111 Z765 111),(R u127 Z1588 127),(R Z2588 u116 116),Z3792⟩,⟨Z972,Z1787,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,Z2029,Z3373⟩,⟨⟨(R u12 Z513 12),Z4157,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u85 Z1487 85),(R u110 Z2367 110),Z3632⟩,⟨(R u12 Z794 12),(R u92 Z1633 92),(R (R Z2645 u116 116) u123 123),Z3862⟩,⟨(R Z1015 u28 28),Z1828,(R u121 Z2939 121),Z3975⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4089,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1268 121),(R u57 Z2070 57),Z3460⟩,⟨Z555,Z1524,(R u111 Z2415 111),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨(R u85 Z1066 85),(R Z1865 u116 116),Z3052,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u37 Z1912 37),(R u110 Z3204 110)⟩,⟨⟨Z365,Z4117,Z365,Z365⟩,(R u92 Z1372 92),Z2167,Z3525⟩,⟨(R (R Z668 u69 69) u109 109),Z1558,Z2488,Z3763⟩,⟨Z936,Z1760,(R u127 (R u120 Z2837 120) 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u101 Z1987 101),Z3325⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R u92 (R Z1446 u76 76) 92),Z2255,Z3598⟩,⟨Z780,(R u127 Z1595 127),Z2592,Z3820⟩,⟨(R Z985 u81 81),Z1799,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3963⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4076,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1226 120),(R u120 Z2045 120),Z3432⟩,⟨(R u12 Z518 12),Z1496,(R u110 Z2371 110),Z3644⟩,⟨Z806,(R u92 Z1644 92),Z2651,Z3866⟩,⟨(R u92 Z1026 92),(R Z1840 u44 44),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4097,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1282 u81 81),(R u57 Z2083 57),Z3488⟩,⟨(R Z560 u76 76),Z1532,(R u127 (R u111 Z2425 111) 127),Z3708⟩,⟨Z897,Z1727,Z2753,Z3901⟩,⟨(R u21 Z1077 21),(R Z1870 u116 116),Z3105,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2117,Z3508⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1539,Z2435,Z3716⟩,⟨Z906,Z1735,(R u120 Z2790 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u110 (R u101 Z1936 101) 110),(R u64 Z3277 64)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u92 Z1424 92),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3563⟩,⟨(R (R Z696 u10 10) u46 46),Z1580,Z2557,Z3780⟩,⟨Z946,Z1772,(R u120 Z2842 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u111 (R u101 Z1998 101) 111),Z3337⟩,⟨⟨Z503,Z4145,Z503,Z503⟩,(R u21 Z1461 21),Z2266,Z3610⟩,⟨Z786,Z1600,(R Z2616 u59 59),Z3835⟩,⟨Z993,Z1813,(R u57 Z2927 57),Z3968⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4082,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1239 57),(R u120 Z2053 120),Z3439⟩,⟨Z528,Z1511,(R u110 (R Z2376 u109 109) 110),Z3658⟩,⟨Z819,(R u37 (R u1 Z1672 1) 37),Z2662,Z3879⟩,⟨(R u21 Z1045 21),Z1846,(R u121 Z2976 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u101 Z1896 101),(R u64 Z3160 64)⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,Z1339,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3514⟩,⟨Z622,Z1543,(R u111 (R u110 Z2463 110) 111),Z3724⟩,⟨Z925,Z1751,(R u120 Z2794 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u101 Z1941 101),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1431 92),(R u111 Z2203 111),Z3569⟩,⟨(R Z747 u47 47),Z1585,(R Z2566 u58 58),Z3786⟩,⟨Z959,Z1782,(R u120 Z2889 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1218 120),Z2016,Z3347⟩,⟨⟨(R Z508 u76 76),Z4151,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u85 Z1481 85),(R u37 Z2296 37),Z3616⟩,⟨(R u12 Z790 12),(R u64 Z1621 64),(R (R Z2641 u116 116) u123 123),Z3858⟩,⟨(R Z1011 u28 28),Z1819,(R u121 Z2932 121),Z3972⟩⟩,⟨⟨⟨Z177,Z4086,Z177,Z177⟩,(R u57 Z1251 57),(R u120 Z2057 120),Z3454⟩,⟨Z550,Z1518,(R u110 (R Z2380 u109 109) 110),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3889⟩,⟨(R u85 Z1060 85),Z1855,(R u121 Z2980 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R u110 Z3194 110)⟩,⟨⟨(R Z349 u69 69),Z4114,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1364 u28 28) u59 59),(R u110 Z2154 110),Z3521⟩,⟨Z645,Z1547,(R u110 Z2472 110),Z3759⟩,⟨(R Z930 u81 81),Z1755,Z2804,Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z3321⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2251,Z3577⟩,⟨Z771,(R u127 Z1589 127),(R Z2589 u116 116),Z3810⟩,⟨Z980,Z1796,(R u120 (R Z2908 u116 116) 120),Z3958⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u120 Z1223 120),(R Z2034 u56 56),Z3375⟩,⟨⟨(R u12 Z515 12),Z4158,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u85 Z1488 85),(R u110 Z2368 110),Z3635⟩,⟨(R u12 Z795 12),(R u92 Z1637 92),(R Z2646 u123 123),Z3863⟩,⟨Z1016,Z1831,(R u121 Z2940 121),Z3978⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4090,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1271 121),(R u57 Z2074 57),Z3462⟩,⟨Z557,Z1527,(R u127 (R u111 Z2416 111) 127),Z3694⟩,⟨Z883,Z1723,(R u101 (R u85 Z2742 85) 101),Z3897⟩,⟨(R u85 Z1068 85),(R Z1867 u116 116),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4040,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1131 21),(R u37 Z1915 37),(R Z3206 u128 128)⟩,⟨⟨Z366,Z4118,Z366,Z366⟩,(R u92 Z1375 92),Z2170,Z3545⟩,⟨(R (R Z669 u69 69) u109 109),Z1559,(R u57 Z2490 57),Z3764⟩,⟨Z941,Z1763,(R u120 Z2838 120),Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u101 Z1988 101),Z3327⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1447,Z2257,Z3602⟩,⟨Z781,Z1596,(R Z2593 u116 116),Z3823⟩,⟨(R Z986 u81 81),Z1800,(R u57 Z2923 57),Z3964⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4077,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1227 120),(R u120 Z2047 120),Z3433⟩,⟨(R u12 Z519 12),Z1500,(R u110 Z2372 110),Z3651⟩,⟨Z811,(R u92 Z1649 92),Z2655,Z3868⟩,⟨Z1027,(R Z1842 u44 44),(R (R u121 Z2945 121) u123 123),Z3985⟩⟩,⟨⟨⟨Z284,Z4098,Z284,Z284⟩,Z1288,(R u121 Z2093 121),Z3491⟩,⟨(R u12 Z570 12),Z1533,(R u111 Z2426 111),Z3710⟩,⟨Z898,Z1728,Z2770,Z3902⟩,⟨(R u21 Z1078 21),(R u37 Z1875 37),(R u57 Z3111 57),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1890 101),(R u121 Z3138 121)⟩,⟨⟨Z318,Z4105,Z318,Z318⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3509⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1540,(R u64 Z2455 64),Z3718⟩,⟨Z908,Z1737,(R u120 Z2791 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u64 Z3280 64)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u92 Z1425 92),(R (R Z2196 u47 47) u59 59),Z3564⟩,⟨(R (R Z697 u10 10) u46 46),Z1582,(R Z2562 u58 58),Z3782⟩,⟨Z954,Z1773,(R u127 Z2849 127),Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1215 120),(R u111 (R u101 Z1999 101) 111),Z3338⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,(R u21 Z1462 21),(R Z2271 u76 76),Z3613⟩,⟨Z787,Z1606,(R Z2618 u59 59),Z3840⟩,⟨Z999,Z1814,(R u57 Z2928 57),Z3969⟩⟩,⟨⟨⟨Z164,Z4083,Z164,Z164⟩,(R u57 Z1242 57),(R u120 Z2054 120),Z3445⟩,⟨Z531,Z1512,(R u110 (R Z2377 u109 109) 110),Z3661⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),Z2663,Z3881⟩,⟨(R u21 Z1049 21),Z1848,(R u121 Z2977 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R (R u101 (R Z1904 u69 69) 101) u109 109),(R u64 Z3162 64)⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,Z1341,(R (R (R Z2142 u10 10) u46 46) u58 58),Z3515⟩,⟨Z631,Z1544,(R u111 (R u110 Z2465 110) 111),Z3739⟩,⟨Z926,Z1752,(R u120 Z2795 120),Z3911⟩⟩,⟨⟨⟨Z87,Z4051,Z87,Z87⟩,(R u85 Z1166 85),Z1958,Z3317⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1433 92),(R u111 Z2214 111),Z3570⟩,⟨(R Z749 u47 47),(R u127 Z1586 127),Z2574,Z3789⟩,⟨Z969,Z1784,(R u120 Z2895 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1219,Z2020,Z3351⟩,⟨⟨(R Z511 u76 76),Z4152,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u85 Z1482 85),(R (R Z2299 u46 46) u47 47),Z3618⟩,⟨Z792,(R u64 Z1622 64),(R (R Z2642 u116 116) u123 123),Z3859⟩,⟨(R Z1013 u28 28),Z1822,(R u121 Z2933 121),Z3973⟩⟩,⟨⟨⟨Z180,Z4087,Z180,Z180⟩,(R u57 Z1254 57),Z2059,Z3456⟩,⟨Z551,Z1519,(R u111 Z2413 111),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3891⟩,⟨(R u85 Z1062 85),Z1857,(R u121 Z2981 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u37 Z1909 37),(R u110 Z3201 110)⟩,⟨⟨(R Z352 u69 69),Z4115,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u110 Z2156 110),Z3522⟩,⟨Z647,Z1553,(R u110 Z2474 110),Z3760⟩,⟨(R Z932 u81 81),Z1757,Z2806,Z3940⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z3322⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R Z1444 u76 76) 92),Z2252,Z3578⟩,⟨Z777,Z1591,(R Z2590 u116 116),Z3816⟩,⟨Z982,Z1797,(R (R u120 Z2909 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4073,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1224 120),(R Z2035 u56 56),Z3380⟩,⟨⟨(R u12 Z516 12),Z4159,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1490 85),(R u110 Z2369 110),Z3639⟩,⟨(R u12 Z796 12),(R u92 Z1638 92),Z2649,Z3864⟩,⟨(R u92 Z1020 92),Z1834,(R u121 Z2941 121),Z3979⟩⟩,⟨⟨⟨Z261,Z4092,Z261,Z261⟩,(R u121 Z1274 121),(R u57 Z2076 57),Z3465⟩,⟨Z558,Z1529,(R u111 Z2417 111),Z3696⟩,⟨Z894,Z1724,(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨(R u85 Z1073 85),(R Z1868 u116 116),(R u92 Z3094 92),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4041,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),(R u101 Z1932 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z400,Z4119,Z400,Z400⟩,(R Z1393 u123 123),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3546⟩,⟨(R (R Z670 u69 69) u109 109),Z1565,(R u121 Z2516 121),Z3775⟩,⟨Z943,Z1765,(R u120 Z2839 120),Z3945⟩⟩,⟨⟨⟨Z113,Z4059,Z113,Z113⟩,Z1194,(R u111 (R u101 Z1995 101) 111),Z3328⟩,⟨⟨Z492,Z4141,Z492,Z492⟩,(R u21 Z1449 21),Z2260,Z3604⟩,⟨(R u12 Z782 12),(R u127 Z1597 127),Z2594,Z3825⟩,⟨(R Z988 u81 81),Z1801,(R u57 Z2924 57),Z3965⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4079,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1228 120),(R u120 Z2049 120),Z3434⟩,⟨(R u12 Z520 12),Z1501,(R u110 Z2373 110),Z3652⟩,⟨Z812,(R Z1656 u128 128),Z2656,Z3874⟩,⟨(R u92 Z1029 92),(R Z1843 u44 44),(R u121 Z2973 121),Z3987⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R (R Z1309 u10 10) u28 28),(R u121 Z2100 121),Z3495⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z1536,(R u127 (R u111 Z2427 111) 127),Z3712⟩,⟨Z899,Z1729,Z2771,Z3903⟩,⟨(R u21 Z1080 21),(R u37 Z1879 37),(R u57 Z3112 57),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
