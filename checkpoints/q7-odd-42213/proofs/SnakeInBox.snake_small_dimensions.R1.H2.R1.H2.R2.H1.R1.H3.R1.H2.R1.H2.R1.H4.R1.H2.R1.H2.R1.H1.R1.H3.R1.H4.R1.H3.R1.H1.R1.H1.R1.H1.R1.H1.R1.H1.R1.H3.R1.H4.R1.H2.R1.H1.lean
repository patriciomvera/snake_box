import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 15906250925) (lf 1531270608053633044) (lf 3260675)) (node (node (lf 9961593105863934074886) (lf 136354475212896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 846777897163571348) (lf 139103053717661) (lf 3359031)) (node (lf 117657878806662) (lf 1135011022429847708) (lf 2056427) (lf 3539313)) (node (lf 30239724216359) (lf 1712325) (lf 3080313) (lf 15033171998))) (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 9076798001593970114710) (lf 3391763)) (node (node (lf 14161191059) (lf 917611) (lf 14161191059) (lf 14161191059)) (lf 105015642742935) (lf 17248821457) (lf 3227973)) (node (lf 1286173) (lf 140200551866551) (lf 69826572574823) (lf 3416479)) (node (lf 127005875298439) (lf 7315529805) (lf 16846119099) (lf 1335363))) (node (node (node (lf 1105927) (lf 917571) (lf 1105927) (lf 1105927)) (lf 91882494582086001678942224) (lf 14832853203) (lf 3359007)) (node (lf 3556941829) (lf 8254890043) (lf 1062975421309026468) (lf 3391829)) (node (lf 123705863938193) (lf 1630403) (lf 62129856716849) (lf 126453501706256)) (node (lf 6789194545579406164104) (lf 12322920481182758518798) (lf 1153060609606910140) (lf 917539))) (node (node (node (lf 1140924423) (lf 138552693194836) (lf 1140924423) (lf 1140924423)) (lf 12550824083) (lf 51132995575837) (lf 3522857)) (node (lf 2080563219) (lf 4094074909) (lf 6913040425) (lf 3440993)) (node (lf 55528894341157) (lf 1630279) (lf 2056371) (lf 126454307012636)) (node (lf 1433763) (lf 5839167571) (lf 9445881521099733975230) (lf 126455112319016)))) (node (node (node (node (lf 286739) (lf 139650057355316) (lf 286739) (lf 286739)) (lf 15906349229) (lf 117112149942421) (lf 3416479)) (node (node (lf 44533509398537) (lf 15301697636) (lf 44533509398537) (lf 44533509398537)) (lf 1499191) (lf 140202833862875) (lf 3522871)) (node (lf 153933104447496) (lf 8523341883) (lf 68727060930605) (lf 3252619)) (node (lf 56628540203047) (lf 745549) (lf 2056315) (lf 917534))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 1843415) (lf 3375385)) (node (node (lf 12013756563) (lf 16912449643) (lf 12013756563) (lf 12013756563)) (lf 9076626847213796245654) (lf 8634112179769926238370) (lf 3260743)) (node (lf 51129237020685) (lf 4228358193) (lf 69826438291535) (lf 3359103)) (node (lf 1384489) (lf 15906513101) (lf 1711436586065690716) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 1810525) (lf 3195173)) (node (lf 46732801187861) (lf 16845873339) (lf 61029808365639) (lf 3539285)) (node (lf 319523) (lf 55531042086981) (lf 13577312605488510795824) (lf 10469228572)) (node (lf 828759099802173576) (lf 16040845519) (lf 2089087) (lf 16912449571))) (node (node (node (lf 9740061023700435124228) (lf 126458199326806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387141674136125460) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 3691241495) (lf 8389107741) (lf 8121098341) (lf 3539297)) (node (lf 95119098552453) (lf 15503843527) (lf 1126035161941164210) (lf 136349911810076)) (node (lf 1925307) (lf 5839151123) (lf 141304359002337) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 1761367) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146124410372118) (lf 140202699579599) (lf 3375425)) (node (lf 32437673631771) (lf 4228243487) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 100617059377319) (lf 1679555) (lf 8523833435) (lf 11274616867))) (node (node (node (lf 78582687194285503361908741) (lf 15301640259) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7583703087) (lf 16711950549) (lf 3490073)) (node (node (lf 1946329107) (lf 16643981424) (lf 1946329107) (lf 1946329107)) (lf 136901614297269) (lf 59930162274341) (lf 3244363)) (node (lf 10478164998020038557708) (lf 21475344432) (lf 140203773452463) (lf 3506559)) (node (lf 2751782921) (lf 15906480269) (lf 1711436585126035516) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 68725718605909) (lf 3162407)) (node (lf 117108525670547) (lf 16845856923) (lf 1108016365720846534) (lf 3490135)) (node (lf 1368227) (lf 14295867589) (lf 679987) (lf 98966515908636)) (node (lf 876589) (lf 62128917192781) (lf 210015244632126) (lf 98967321215016))) (node (node (node (lf 11342520453) (lf 136353804124246) (lf 11342520453) (lf 11342520453)) (lf 101716973740197) (lf 121510733455517) (lf 3326257)) (node (lf 5838921751) (lf 103916399665309) (lf 1621361844068073572) (lf 3342697)) (node (lf 125905424130181) (lf 127008023109831) (lf 16712130743) (lf 1335326)) (node (lf 4094042157) (lf 14698602707) (lf 141304291852512) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 12214689846) (lf 1597575) (lf 1597575)) (lf 7449468943) (lf 188022327394326) (lf 3293453)) (node (node (lf 1812111379) (lf 15435956326) (lf 1812111379) (lf 1812111379)) (lf 105015777091735) (lf 193520556802128) (lf 3506497)) (node (lf 102814874558611) (lf 69823216705567) (lf 139104127393965) (lf 3219847)) (node (lf 127005875314855) (lf 1794243) (lf 16980599003) (lf 12214255651))) (node (node (node (lf 11074183301) (lf 876611) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 1794139) (lf 3277083)) (node (node (lf 46732801122323) (lf 139654620758136) (lf 46732801122323) (lf 46732801122323)) (lf 136351858475176) (lf 130307497435301) (lf 3359055)) (node (lf 1288046537603203086) (lf 581699) (lf 7584211053) (lf 100065222246416)) (node (lf 97318121824421) (lf 7449747535) (lf 141304224653533) (lf 876579))) (node (node (node (lf 11208417415) (lf 14227955796) (lf 11208417415) (lf 11208417415)) (lf 12550840499) (lf 68725987057741) (lf 3326247)) (node (lf 117110136348821) (lf 4094124061) (lf 1108016365720617126) (lf 3293533)) (node (lf 29140078370853) (lf 125908377247941) (lf 2023635) (lf 116558702215196)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 140204578824383) (lf 116559507521576))) (node (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 103916265447573) (lf 123709890863261) (lf 3424565)) (node (lf 84023517546408279781031942) (lf 139100905971885) (lf 1007723) (lf 3244399)) (node (lf 6641602578041397330052) (lf 1630405) (lf 16577781975) (lf 548894)) (node (lf 7315234853) (lf 1744981) (lf 3195139) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 12080513076) (lf 155653) (lf 155653)) (lf 12684992677) (lf 1531274456545656852) (lf 3293443)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 828761849185206420) (lf 139103053652125) (lf 3408183)) (node (lf 1543675913) (lf 1564735) (lf 1941613) (lf 3359091)) (node (lf 30239321546759) (lf 1613961) (lf 16712130745) (lf 15301640222))) (node (node (node (lf 872488965) (lf 139650191573046) (lf 872488965) (lf 872488965)) (lf 11745419407) (lf 15101255893) (lf 3277077)) (node (node (lf 10403111059) (lf 1925232) (lf 10403111059) (lf 10403111059)) (lf 7010591510958326464662) (lf 1859683) (lf 3293509)) (node (lf 51129237069845) (lf 140200551833775) (lf 69826572574799) (lf 3441021)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 9372081034554964132026) (lf 1597603))) (node (node (node (lf 1006706695) (lf 1597552) (lf 1006706695) (lf 1006706695)) (lf 97318524493969) (lf 14967070875) (lf 3490079)) (node (lf 5704425477) (lf 4228341811) (lf 129757741613220) (lf 3424597)) (node (lf 15033704604) (lf 1728707) (lf 7584194641) (lf 9664552976)) (node (lf 828759099802173604) (lf 16040730831) (lf 1153060609606779068) (lf 1335408))) (node (node (node (lf 2751537159) (lf 139652204838996) (lf 2751537159) (lf 2751537159)) (lf 6863008549520194945170) (lf 68725718556701) (lf 3162411)) (node (lf 3691175955) (lf 8389107765) (lf 8121098343) (lf 3473761)) (node (lf 55528894275589) (lf 56630687948871) (lf 1859795) (lf 10469859356)) (node (lf 1532079) (lf 6107603027) (lf 9445881518900173848766) (lf 11275165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 14832803989) (lf 3449251)) (node (node (lf 10035389090457605750792) (lf 15772450916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 34638307581975) (lf 140202833862871) (lf 3277117)) (node (lf 18790662152) (lf 4228309039) (lf 68726792429645) (lf 3375481)) (node (lf 56628540137479) (lf 745551) (lf 8523849851) (lf 16643981342))) (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 16711950551) (lf 3408153)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 9076653869361651826838) (lf 1876069) (lf 3293511)) (node (lf 51131384569877) (lf 175926021685296) (lf 69826438291503) (lf 3383707)) (node (lf 26940786663461) (lf 15906480325) (lf 1711436586065690684) (lf 14362632278))) (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 3691421747) (lf 53332555817045) (lf 3227941)) (node (lf 46732801122309) (lf 12819325107) (lf 61029808136231) (lf 3359063)) (node (lf 417827) (lf 55531042021381) (lf 1007699) (lf 10469269532)) (node (lf 828759099802157192) (lf 1712209) (lf 210015244730478) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 14362173526) (lf 9731907719) (lf 9731907719)) (lf 1387137825643986964) (lf 139103322218715) (lf 3309867)) (node (lf 5838725143) (lf 68723570810925) (lf 7584129065) (lf 3342691)) (node (lf 125905692598437) (lf 13893165191) (lf 17114800375) (lf 138548935098396)) (node (lf 1053944579064430754) (lf 14430150867) (lf 141304358969569) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 188022327492678) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036613654) (lf 1008928926708973774) (lf 3408193)) (node (lf 50029859676187) (lf 8523341871) (lf 139104127590605) (lf 3506553)) (node (lf 96218610196615) (lf 1794253) (lf 8523833403) (lf 11275624488))) (node (node (node (lf 10000343173) (lf 15302418532) (lf 10000343173) (lf 10000343173)) (lf 3288703017) (lf 2040021) (lf 3522841)) (node (node (lf 3556941843) (lf 16912449648) (lf 3556941843) (lf 3556941843)) (lf 136901614297257) (lf 13134568224772871192612) (lf 3260747)) (node (lf 88521223348365) (lf 21475328048) (lf 131407143362735) (lf 3539327)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 141304224768237) (lf 15302156388))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 3691405331) (lf 53332555767885) (lf 3211559)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 1108016365720846502) (lf 3539287)) (node (lf 1466531) (lf 15369609413) (lf 1666398938913718322) (lf 100066027552796)) (node (lf 385059) (lf 53331750395921) (lf 141304358985919) (lf 100066832859176))) (node (node (node (lf 11342585993) (lf 138552827412566) (lf 11342585993) (lf 11342585993)) (lf 103915996995733) (lf 139103053766813) (lf 3227955)) (node (lf 47832446984211) (lf 139100906021045) (lf 893035) (lf 3178861)) (node (lf 125906229502117) (lf 127007486173319) (lf 17114783975) (lf 11274616862)) (node (lf 3288702989) (lf 14430134419) (lf 141304157634784) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 15772074038) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 14430134471) (lf 3326223)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 23623114844) (lf 3522881)) (node (lf 120407060603027) (lf 69823216672815) (lf 1067481769849749676) (lf 3342715)) (node (lf 127004935774343) (lf 1925339) (lf 16980598971) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 7583703081) (lf 6241869907) (lf 3326235)) (node (node (lf 1946329093) (lf 139654889193596) (lf 1946329093) (lf 1946329093)) (lf 136351858458792) (lf 129757741859012) (lf 3178833)) (node (lf 1288063580369010710) (lf 680003) (lf 62129856946225) (lf 116557896908816)) (node (lf 101716168335525) (lf 5436465167) (lf 141304224653501) (lf 1925155))) (node (node (node (lf 13355901063) (lf 15772319828) (lf 13355901063) (lf 13355901063)) (lf 12148170899) (lf 53332555702301) (lf 3375401)) (node (lf 117110136283269) (lf 8389107771) (lf 9076870067985174806694) (lf 3318163)) (node (lf 29139809902597) (lf 125907840311429) (lf 2023603) (lf 117658213859356)) (node (lf 1433773) (lf 14027432081) (lf 140203773386943) (lf 117659019165736))) (node (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 101716973625493) (lf 139103322218653) (lf 3473717)) (node (lf 118209782145171) (lf 139100905971869) (lf 1941739) (lf 3285391)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 16577781943) (lf 1597470)) (node (lf 7315365933) (lf 51132995510293) (lf 3219847) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 136351522422836) (lf 155655) (lf 155655)) (lf 11611185293) (lf 14295916741) (lf 3326211)) (node (node (lf 44531361898505) (lf 139653010145376) (lf 44531361898505) (lf 44531361898505)) (lf 846776247694688404) (lf 9298167940976811344076) (lf 3424567)) (node (lf 153933104447496) (lf 4228341815) (lf 68727060930661) (lf 3391859)) (node (lf 56628540153895) (lf 114362498449544) (lf 17249018041) (lf 15435874334))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 1761493) (lf 3211543)) (node (node (lf 12013723795) (lf 16643981419) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651925158) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 51131384569883) (lf 105015844192430) (lf 69826572574767) (lf 3506557)) (node (lf 8486285992611741450374) (lf 5167947789) (lf 2072701) (lf 14227767331))) (node (node (node (lf 1543577607) (lf 16643981379) (lf 1543577607) (lf 1543577607)) (lf 97318390276241) (lf 14698569883) (lf 3522847)) (node (lf 5704687637) (lf 4228341787) (lf 1892455) (lf 3473749)) (node (lf 1335331) (lf 1859779) (lf 7584194609) (lf 136349106503696)) (node (lf 792726454291169416) (lf 14966972615) (lf 1139548160517701820) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 1482805) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 5838659603) (lf 4094009373) (lf 7584145449) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1859763) (lf 15771861020)) (node (lf 1925295) (lf 5704933395) (lf 9408965512754617893054) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 14295802005) (lf 3457285)) (node (node (lf 10035389090457605734408) (lf 15301738596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1396149973036711974) (lf 140202833862863) (lf 3277119)) (node (lf 18790645768) (lf 4228309023) (lf 68726792429613) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 8389615707) (lf 16912449566))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (lf 3288719401) (lf 2040023) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653868811560468630) (lf 7315693605) (lf 3342663)) (node (lf 51131384569869) (lf 21475344444) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 22542605918217) (lf 13758931085) (lf 1711436586065559612) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 17046683715) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 68725987057755) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 16845889723) (lf 127008828350631) (lf 3408215)) (node (lf 811043) (lf 11953868503918561476612) (lf 1007667) (lf 10940022812)) (node (lf 385069) (lf 62128917192783) (lf 1720444884832075838) (lf 17046683683))) (node (node (node (lf 11342520455) (lf 15772336214) (lf 11342520455) (lf 11342520455)) (lf 11363464594523139899412) (lf 123709890977949) (lf 3326251)) (node (lf 3691175943) (lf 68723570810909) (lf 8120999977) (lf 3391845)) (node (lf 99517145063557) (lf 15503909063) (lf 16712130791) (lf 139648446742556)) (node (lf 1417261) (lf 14698586323) (lf 141304224751841) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 188022327492630) (lf 3178761)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 101717107957927) (lf 1843297) (lf 3440961)) (node (lf 10404369013426501156891) (lf 8523341855) (lf 139104127590573) (lf 3539321)) (node (lf 127005338443943) (lf 1695939) (lf 114248139091603012690067514) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 15435874371) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 2040033) (lf 3162395)) (node (node (lf 5704425491) (lf 17046683760) (lf 5704425491) (lf 5704425491)) (lf 136901614280873) (lf 130307497681093) (lf 3293515)) (node (lf 8117414155484147122316) (lf 1597507) (lf 1076488969238724782) (lf 9663963152)) (node (lf 2751766537) (lf 1695823) (lf 141304224768221) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 92484965266054652776169490) (lf 68725987057749) (lf 3227943)) (node (lf 99516339626117) (lf 1548349) (lf 1071983720075411622) (lf 3178845)) (node (lf 1859747) (lf 15369674949) (lf 2056439) (lf 10469531676)) (node (lf 876591) (lf 62128917192721) (lf 141304358887647) (lf 11274838056))) (node (node (node (lf 42333143965709) (lf 139652339056726) (lf 42333143965709) (lf 42333143965709)) (lf 99517816152213) (lf 139103322218709) (lf 3375413)) (node (lf 47832447049751) (lf 139100906021021) (lf 909419) (lf 3244397)) (node (lf 125905692565637) (lf 127008023044231) (lf 17114783959) (lf 12080021534)) (node (lf 7315267629) (lf 14698569875) (lf 3162371) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 12214730806) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14967038151) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 138553901154406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642841255) (lf 23623114832) (lf 3547567)) (node (lf 120409073885339) (lf 69823216672799) (lf 1135037413930401964) (lf 3375485)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 17114816731) (lf 548899))) (node (node (node (lf 13221798021) (lf 1597547) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 6241869851) (lf 3490077)) (node (lf 3557007381) (lf 1531963) (lf 129757741858980) (lf 3293521)) (node (lf 1288063580369010702) (lf 811075) (lf 7584211025) (lf 117657408552976)) (node (lf 101716705222823) (lf 7449731143) (lf 139104127525053) (lf 1335403))) (node (node (node (lf 13356032135) (lf 14227996756) (lf 13356032135) (lf 13356032135)) (lf 12550856883) (lf 68725987057693) (lf 3424553)) (node (lf 954848892909928580) (lf 68723570860085) (lf 7584145509) (lf 3375457)) (node (lf 55528894308389) (lf 125908377182341) (lf 2056419) (lf 123155772080156)) (node (lf 1417379) (lf 15101206673) (lf 9445881521099734106334) (lf 123156577386536))) (node (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 103915996881045) (lf 139103053717709) (lf 3506485)) (node (lf 118209782145159) (lf 139100905906333) (lf 1958123) (lf 3457393)) (node (lf 8412526040113556504708) (lf 1712327) (lf 16577650871) (lf 14227767326)) (node (lf 11879686309) (lf 1531274456545771588) (lf 3227907) (lf 126455917625396))))) (node (node (node (node (node (lf 286727) (lf 138550545711156) (lf 286727) (lf 286727)) (lf 15906218149) (lf 14295916693) (lf 3350935)) (node (node (lf 44533509398543) (lf 126459138850916) (lf 44533509398543) (lf 44533509398543)) (lf 846777897163456660) (lf 8265136760400524181660) (lf 3506487)) (node (lf 18790662164) (lf 4228341791) (lf 68727060930637) (lf 3506547)) (node (lf 30239724199943) (lf 647245) (lf 140754200477880) (lf 876574))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 12819226767) (lf 16711868629) (lf 3277079)) (node (node (lf 14161207443) (lf 16644923512) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651925142) (lf 15504023779) (lf 3227975)) (node (lf 33537050976269) (lf 139650796044462) (lf 62129856700463) (lf 3539325)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 68726792364093) (lf 14228414548))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 97318457409680) (lf 9224371956933029675162) (lf 3178789)) (node (lf 29139004465157) (lf 12819341499) (lf 6912794663) (lf 3490133)) (node (lf 303139) (lf 1613893) (lf 7583965233) (lf 138548129792016)) (node (lf 828755251310133384) (lf 16040714439) (lf 1153060608667254972) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 125358687682646) (lf 2751602697) (lf 2751602697)) (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 2080563207) (lf 8389107757) (lf 8121016361) (lf 3514795)) (node (lf 99517413531813) (lf 12027736546106338197510) (lf 1728691) (lf 10469900316)) (node (lf 1532067) (lf 6107619411) (lf 141304359002361) (lf 11275206696)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 990909030104334484) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711958) (lf 140202699612375) (lf 3350935)) (node (lf 17044376608787) (lf 8523341879) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 8389615675) (lf 17046683678))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (lf 3288719377) (lf 1843413) (lf 3473689)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 6778560549) (lf 3162443)) (node (lf 10478164998020038606868) (lf 175926021685296) (lf 140203773452495) (lf 3441023)) (node (lf 26940786663433) (lf 15906611405) (lf 14020088513050138345532) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 53332555816989) (lf 3326245)) (node (lf 99516339626131) (lf 12550824091) (lf 131407143297191) (lf 3424599)) (node (lf 1351843) (lf 11953940561512599404548) (lf 811091) (lf 92369446043676)) (node (lf 483373) (lf 53331750412305) (lf 210015244730430) (lf 17046986878))) (node (node (node (lf 9731907717) (lf 14362214486) (lf 9731907717) (lf 9731907717)) (lf 1387141674136010772) (lf 139103053766869) (lf 3211569)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 8121098281) (lf 3457381)) (node (lf 125906229469349) (lf 15503777927) (lf 16712130775) (lf 286750)) (node (lf 3288703013) (lf 14295916691) (lf 141304291885280) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 1540278906820018198) (lf 3293449)) (node (node (lf 1543675923) (lf 15772467302) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 193520556802128) (lf 3473729)) (node (lf 10404369013426366930962) (lf 69823216705591) (lf 130307497500845) (lf 3187075)) (node (lf 100616656707719) (lf 1794255) (lf 17114833147) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 7583703085) (lf 136354475983060) (lf 3244315)) (node (node (lf 29139004465171) (lf 138555109113976) (lf 29139004465171) (lf 29139004465171)) (lf 136351858475188) (lf 130307497681061) (lf 3342667)) (node (lf 34636696838159) (lf 565315) (lf 1144045712696787118) (lf 98965710602256)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 141304224768189) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 126458065109076) (lf 11208351879) (lf 11208351879)) (lf 12282405043) (lf 53332555767837) (lf 3309863)) (node (lf 117108525670533) (lf 4094124085) (lf 1108012517094375590) (lf 3277149)) (node (lf 1351717) (lf 15369543813) (lf 2023651) (lf 13087506460)) (node (lf 483363) (lf 12396716465226540220432) (lf 141304358887615) (lf 13087604776))) (node (node (node (lf 9887797121271134814221) (lf 125359358771296) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 103916265447589) (lf 139103322218701) (lf 3391797)) (node (lf 47832446984199) (lf 103915996946589) (lf 876643) (lf 3342701)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 17114783927) (lf 12214255646)) (node (lf 4094009381) (lf 8043744303020015894674) (lf 3187075) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 136351656640566) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 118211661586583) (lf 3522833)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 193520556802128) (lf 3178821)) (node (lf 119859250946194) (lf 96114251522628260181950494) (lf 1957999) (lf 3391869)) (node (lf 127005338427527) (lf 6241787981) (lf 17114816699) (lf 1597475))) (node (node (node (lf 7231862348606289805445) (lf 1925315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703057) (lf 14967087323) (lf 3522845)) (node (lf 5704491029) (lf 4228358203) (lf 125909249589412) (lf 3375445)) (node (lf 1288063580368977934) (lf 1614019) (lf 7584210993) (lf 123154966773776)) (node (lf 101716168319113) (lf 7449731087) (lf 1153060609606910172) (lf 1925283))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 68725718556749) (lf 3506473)) (node (lf 1237015) (lf 4094074925) (lf 8121016421) (lf 3408225)) (node (lf 29140078338053) (lf 8412670172895966150788) (lf 2056403) (lf 125354795368476)) (node (lf 1532077) (lf 1728595) (lf 9445881521099734106302) (lf 125355600674856))) (node (node (node (lf 1171471) (lf 15033303136) (lf 1171471) (lf 1171471)) (lf 846777897163571364) (lf 121510330736797) (lf 3522869)) (node (lf 100065692762246) (lf 851282596235411612) (lf 1925347) (lf 3482023)) (node (lf 1368103) (lf 1630345) (lf 2039929) (lf 14362001438)) (node (lf 12685025453) (lf 1531274456545771540) (lf 3252619) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb22cac4f90b29 0xd8c20948bd861a 0x205c271881c917f 0xa8c2ad82aa9183) (w 0x18b438886e08547 0x230e12b82a68557 0x231606a816d050d 0x1052463c58b0b9d)) (q (w 0x152c1fe48c987c2 0x152c2e748cb8b52 0x1bb639086ec919b 0x18a430986cb0831) (w 0x9a2468c10b119f 0x235612588d3818a 0x1a0246bc72b0d95 0x236e31488d98e56))) (q (q (w 0x3141258107051e 0x237e390871e91bb 0x126c2d488e18dbe 0x2396285845911c7) (w 0x239e03180650015 0x23a62ad856509a5 0x18a2475c0f1020d 0x23be20a88ed91ae)) (q (w 0x23c62e7854d051d 0x182c307872f0d0e 0x1052479c6cf0da2 0x92c14748f58aa2) (w 0x23e62cb85be91ef 0x1ca247dc3e107fd 0x23fe38e88fd8e56 0x6fe14281bf0501)))) (q (q (q (w 0xf8407a88f30829 0x240e05e82689203 0x1062482c55105c2 0x10cc3fa490781d6) (w 0x1c2a485c8051213 0x24362c087290e56 0x243e365872b0d7d 0x170a488c7210d25)) (q (w 0x1cac36e49138b2e 0x127448bc729122b 0x104c48784009233 0x1c0c2a9491b87c2) (w 0x1c4433c47038c26 0x247e39086c0923b 0x245436549218dbe 0x15e40cc84d6922b))) (q (q (w 0xdb426b492386da 0x249e37386e4924b 0x24ae24e89298d32 0x1b0a496c9110ced) (w 0x152c2e5492f8e22 0x24ce30787309263 0x7aa49ac5970b81 0x53c0b3816f1116)) (q (w 0x24e618785ce926f 0x244a49dc72b0d21 0x137c43b493d8bd2 0x250646c8690927f) (w 0x25161988943851a 0x7aa24cc43d0931 0x92c135494782ce 0x18f6307863c9293))))) (q (q (q (q (w 0x1b942c0860f0e25 0x19ac36d86b49297 0xaa24a6c1d9071a 0x96c140494f832e) (w 0x19b24a9c0d312a3 0x1c32336c1d90c0e 0x16044aac6770e42 0xa9a4acc94912af)) (q (w 0x2334209495b8aee 0x257e17d85c292bb 0xcc24b0c3030661 0x4dc24e89639252) (w 0x25960fe81ea826f 0x7a4b3c7210ced 0x19f2423c7c7108e 0x25ae36389698dce))) (q (q (w 0x25b60cc857b09b1 0x7aa4b7c2fb0501 0x24ec39449718642 0xcca4bac33112e7) (w 0x1b9c3634977925a 0x15ac2f3858692f3 0x25f615a858692f7 0x25fe0a78151038d)) (q (w 0x1a544c0c7110e1d 0x261648f870c9307 0xf844c3c5810802 0x262e2c885ce9313) (w 0x26362ac85670551 0xaa24c7c599088d 0x11cc1ce49918aee 0x26562a884009327)))) (q (q (q (w 0x722335c66b03b1 0x46c22349978336 0x233420a411b87ea 0x1dc43bd801e888f) (w 0x266622e81308ef7 0x25ba4cdc57d0551 0xc3c149496f84ae 0x267e4a0832c933b)) (q (w 0x268630986810521 0x1c8a4d1c2690cea 0x1c8a48ec269123a 0x25dc13749a58e22) (w 0x21ba4d3c15d0476 0x25124d4c3330476 0x21d4437830f0476 0x12f443349ab8bce))) (q (q (w 0x16c40ab815d0a06 0x182433b871f04ce 0x115417189a90d26 0x26ae12589ab10e6) (w 0x26b62d8850510dd 0xa324d7c8ff0b55 0x267c14649b1861e 0x244438f49b3861e)) (q (w 0xcca4dbc32d136b 0xc343be49b9847e 0x26f61d5851c9377 0x15a24dfc355097d) (w 0x1b444ae49c18b42 0x1a1c305860f0e5e 0x270e187828d0d0a 0x1b3a4e2c2e90665)))))) (q (q (q (q (q (w 0x272639789c78e22 0x154449c89cb8826 0xcca4e1c9c30a9a 0xc5419849cd85c2) (w 0x27462cb85dc939f 0x1a1639787110d09 0x17f24e9c5cf051a 0x2c33389d58e12)) (q (w 0x12fc103851c93af 0x81c0e549d98976 0x4d24edc51d0402 0xbe40f549dd8232) (w 0x1976388865c93bf 0x277a4f0c449081d 0x278e14089df85e6 0xe3400589d50d61))) (q (q (w 0x15a42e982a693ab 0x23842d649e584be 0x251e4a3828293cf 0x99a4f4c35d13b1) (w 0x1c2435849eb8496 0x27be12b828293db 0x12ea4a2c30f1289 0xc3c19849f18a26)) (q (w 0x9842cd856893e7 0x27de125828c93eb 0xbd617a82fd03d5 0x173a4c9c4831325) (w 0xc5424e89f9922e 0x1816303860493f7 0x26f2056c25b0159 0x12f40e584bf0402)))) (q (q (q (w 0x7a303c2b502de 0x9742b449bd819e 0x27fe1a384ba93fb 0x1b7c24d4a0187fa) (w 0x1b9c3684a038c12 0x126a503c687140b 0x282e22a8a098dba 0x283630986cb0825)) (q (w 0x2542505c3e11416 0x231400f8951819e 0x2846067896e941f 0x25ba509c25d03d5) (w 0x184c5044a1581aa 0x104c50cc6cb142f 0x287618789f69437 0xffa50fc5990ad1))) (q (q (w 0x7aa510c4570192 0x16642cd839d0a32 0x264c17a85c70b86 0x2386470849e9327) (w 0x288e24d89290659 0x9a2512c9210935 0xf842094a2785c6 0x26de4db85ac9453)) (q (w 0x24b6134892d0659 0x126a515ca030e3d 0x286448349e793ce 0x28be2198850945b) (w 0x1772518c41d0bc5 0x8ec1984a33883a 0x28de219885c946b 0x6f610d81bd0345))))) (q (q (q (q (w 0x16aa51cc59f03d5 0xb8c1998a3b936a 0x28fe5038290947b 0x2906078824b0832) (w 0x270c521c433101d 0x1f62522c17f06c2 0x14242d54a478866 0x3ac4684a4985c6)) (q (w 0x293621988629497 0x1272319c6110c65 0x2fc3a84a4f87aa 0x294e497872294a3) (w 0x140c1a385a90806 0xffa52ac4bd097e 0x1c8c36385ad0a96 0x19e433e860b0c1e))) (q (q (w 0x295e2fe800a8cf3 0x1b0c1ff4a598bfe 0x9a439185510c16 0x219a361c6790b5a) (w 0x296e28185050976 0xffc487c90f0825 0x15441ff4a5d87c2 0x297e33b86c104d6)) (q (w 0x21ba530c2e30d85 0x28d43ed4a5b94b6 0x42a531c9c3061e 0x140c4714a6580ce) (w 0x29860628a6094cf 0xa9a534c0df020d 0x29ae0a8819d1426 0x15a2536c25704fd)))) (q (q (q (w 0x29ac12e8a6f859a 0x29ae0ce815103d6 0x1a22330c6110cc1 0x96c00f46898c22) (w 0x7aa538c281118a 0x3144a44a73832a 0x1846308867e94eb 0x29b233fc9d703b1)) (q (w 0xac44f749d782e6 0x29e60628a5e94ef 0x29ee0ab8347097d 0x3143608a790806) (w 0x19e633c826894f3 0xb8c0628a7d8a9a 0x9842b44a6194c2 0x2a0622a8a6094ff))) (q (q (w 0xffa541c66703b1 0x152c2d44a8594a6 0x2a26358838c950f 0x2a2e17b82f103d5) (w 0x16c2538c2b514e2 0xb244a34a8d936a 0x16b24a3c5010ac2 0x1c7c1fe8a8f8a96)) (q (w 0x1bf2548c6090d82 0x179c44946fd8dfe 0x179c4594a939122 0x165c5194a95916a) (w 0x2a5e0ef83249467 0xe740f585170979 0x68c2ce859f0376 0x107411082970bba))))))) (q (q (q (q (q (q (w 0x5441a085871462 0xfcc4fa4a9980ba 0x19dc390862a9537 0x1d9a54fc10d153b) (w 0xe41404aa1817e 0x2a9610182809547 0x15a2553c0c504d5 0x29422dbc27f0b6e)) (q (w 0x2a41314a51818a 0x2aa61588a6c8153 0x230a555c6950661 0x145425e4aad8562) (w 0x2ac60748292955f 0x3144fb88db0219 0x2ad62a685ce9567 0x247c3154ab79362))) (q (q (w 0x17dc2fa800a9573 0x283e15a8a0e9577 0x2af630486c107fd 0x1a4c1994abf8c56) (w 0x115c1ff4ac18c12 0x1e32561c0af0ed6 0x1a1c1498ac5861a 0x3c420b86d10c1e)) (q (w 0xf840bf83611042 0xa04545876a958f 0x2b2645580af017e 0x2aa414080391379) (w 0x26f612b82b11516 0x1dac22b836114b9 0x174455819d137a 0x15a2565c34102a2)))) (q (q (q (w 0x2b245654acd814e 0x5440ce82b104ae 0x21cc563836d10e6 0x235c33a4ac786da) (w 0x2b2e1b084129593 0x41c567c0eb0f19 0x1b2c309862915a3 0x2b2e06283e11596)) (q (w 0x3c447588ed082d 0x2b2c4034ad387c2 0x2b1e1b68873158e 0xee436889330b95) (w 0x2a5424e854d0826 0xe340ae84eb154e 0x17fc34f86b1069e 0x2c2fa85fd0bee))) (q (q (w 0x1004031806501ca 0x1afc36e810d020e 0x3141f086290cea 0x126a499c44b08a6) (w 0x28fc20b4acb88ae 0x2b5e06f841895ab 0x282a2a1c543093d 0x27c4f24ad986c2)) (q (w 0xa0401c801f0142 0x279612b82b11552 0x126a51cc5011471 0x1a64372c60f0dca) (w 0x41a56ec33315b7 0x2a9a55cc3ff1572 0x15a256fc1470296 0x12542f74ae187ea))))) (q (q (q (q (w 0x115452d88e295c7 0x2b9651283fe94b7 0xde452d84550a96 0xdb45638ad9099a) (w 0x5440ce89bc94b7 0x54453881a2937b 0x140c2a58a0094e3 0x26b42d885ad10ce)) (q (w 0x126a4d6c71f0d82 0x2806316860b0dc2 0x239c00580ed0216 0x76433385ff0bfa) (w 0x11544d682e705b6 0x26b643587a91052 0x2c573c0ed0215 0x199c2ff85fd11ce))) (q (q (w 0x26a417382db03b2 0x26b4304862b0d26 0x29c410681950fb6 0x2fc3ad89bd1022) (w 0x296c05780b50186 0x21ac4368a810fee 0xd0456c88290f52 0x2b1c1b684cd00ba)) (q (w 0x297c0ae88669353 0x280c4d6c0c514f2 0x280e26681990fb6 0x9c2fb861500d1) (w 0x18240ec8a5f0cc6 0xb5c16f823f0462 0x26cc4a2868301da 0x26ac4d88ab311ba)))) (q (q (q (w 0x280c408830f0496 0x29743d4886b10de 0x314266817f06c2 0x21d4516878e9357) (w 0x26ae2f383611356 0xd3c49984eb1141 0x2c2fa85f70d3e 0x394077867515be)) (q (w 0xa42298337020e 0x1afc2008629021a 0xe32499c3e1018a 0x1a41ea83cf1142) (w 0x17fc30a86b11266 0x2c2fa85fd0bee 0x3940778029066e 0x43456f8401093a))) (q (q (w 0x19d435f86dd020e 0x104c36586130c52 0x3142d2836107c2 0x24ce4d5844b08a6) (w 0x29d42ff802714ad 0x184c0ec86750cce 0x3b416b82df0462 0x26cc4a2868101c6)) (q (w 0x92c4d88ab311ba 0x26c2004667861e 0x1a7c312834f01f2 0x198c33285f70bf6) (w 0xc4c18a82df03b2 0x13ac19883330612 0x18a434886bf020e 0x18c11d8667018a)))))) (q (q (q (q (q (w 0x1c44316494580ca 0x41c501c6950e23 0x38452dc33114af 0x3e252ec77f062a) (w 0x182c3168107026e 0xf341e0849d0dc2 0x1894358838d0a46 0x17e42fe85fb0bfe)) (q (w 0x184c35c8a5d11ce 0x199c0628063128a 0x8ec41487a910d6 0xc543bf413786c2) (w 0x18b430586950662 0x1f6c11d8137021a 0x21bc33388110332 0x20a43d4886b10ea))) (q (q (w 0x26ac229844b1266 0x4de2f3817f018a 0x8ec19883150ee9 0x66430987d10d22) (w 0x270c20987ef0d96 0x1fdc404880307c2 0x7a1e0c17f06c2 0x41a2fdca11142a)) (q (w 0x2ab414080df015e 0xcc4199830305aa 0x1b2c30986290d22 0x1d3c3b3823b0826) (w 0x66412b82b10bf6 0x5442b683610682 0x270c3b645fb80ba 0x270c3bb46258ea6)))) (q (q (q (w 0xa4a316c78f06c2 0xc5451a46b9861a 0x1ae4411881d0fa6 0x184c30786910d0e) (w 0x241c07586cb0da2 0xbec50789338c5a 0xd841a085fb0c4a 0xf0402e817f02a2)) (q (w 0xdb44d485e7026e 0xf8455c45fb87c2 0x17ec22b8a1a928b 0x1a4a2fdc36107c2) (w 0x8ec4d5c331157a 0x66455687db0606 0x179c2b681370782 0x26a41b685fb10de))) (q (q (w 0x127a51ac0bf08ae 0x1a4c36f83310a82 0xffc2e686c10c12 0x204418789b10a9a) (w 0x179c43a817f146a 0x26a41b685fb10de 0x1ca434080bf08ae 0xda41d9839c8e53)) (q (w 0x16d4102837d06f2 0x15a42db85990b66 0x204412b82b114d6 0x1ca41ef85511362) (w 0xf04266817f0682 0x21d4436856d026e 0x26a41b685fb0bce 0x280408345b38d02))))) (q (q (q (q (w 0x115c2d980df0b6b 0x16ce22b8a17017e 0x184c3408ab10efd 0x283c1878a630d22) (w 0x1d6c4de82fb1022 0x21b443a886f0b66 0x179c09b83c10bf6 0x5fc0a883610682)) (q (w 0x4de1b689a900ba 0x1dfa2d9c5970bbd 0xdb42dbc0f101d2 0x17ec51488108bf7) (w 0x17ee365836d06c2 0x21ba0dec1510379 0x2b044d647299452 0x8ec3ad845705c2))) (q (q (w 0x285e43687db1326 0x285a360c9110d81 0xd0439483c11452 0x16cc266815106c2) (w 0x6640ce82b1052e 0xda42c384cf0bf6 0xdb42b689a9026e 0x1c844d643c18d96)) (q (w 0x1d6c08384570c56 0x1f6c4c987f714a2 0x5440cc819d0562 0x17ee436856d0b0e) (w 0x28a42fd899d1021 0x13340bf83610682 0x204418182928e53 0x15b443a85fb0b66)))) (q (q (q (w 0xf8420b45fb82fe 0x1b2c1e087290bf6 0x133c1b083410d02 0x26a409b8369099a) (w 0x28843b643c186da 0x22bc40483e11326 0xac414b85b310ea 0x17ee0a8856d033a)) (q (w 0x264c24d84570ea5 0x208c40d85b30442 0x15b42c381510bf6 0x264c0ca89328bf7) (w 0xf8450d84570c4a 0xd841a088111036 0x18962e4817f02a2 0x16fc1f084491435))) (q (q (w 0x1ca627d850110da 0xee4553854d0b95 0x1ac41a7838d02ba 0x17dc2ff872f0d3e) (w 0x112c2fa85fd0c16 0x1004367849d08a6 0x286c072806511ce 0x1d8c3a783e11452)) (q (w 0x1d6c3a8874b0eaa 0x241451045f594a2 0x43456585f48bef 0x1ca44c98a51020e) (w 0x18940cc819d0562 0x5441b083410bf6 0x4dc1b48587099e 0x18a41b6856d1352)))))))) (q (q (q (q (q (q (q (w 0x184c36e86bf0cea 0xad43fb45f58782 0x21ac437866714c6 0x17ee4e188290f52) (w 0x264c24d84570eb5 0x21b443a85b30442 0x16cc31645fd82a2 0x1a1c14986b90606)) (q (w 0x3c420b86d10c1e 0xda41a085fd07c2 0x133c14485fb0dba 0xf0430986910bea) (w 0x26a42b681370b0e 0x4de1b0817f06da 0x28ba1e0c0eb0eed 0x17ee09b85f586da))) (q (q (w 0x17ec2198a4510c5 0x133c110819d0b66 0x28da2fdc56d026e 0x27343ac45fd826e) (w 0x216c3ec89930476 0x1a4448583690866 0x68c15883410afe 0x15b42c3805d02a2)) (q (w 0x12ec4d388548bff 0x242c3ec82e1017a 0x10cc1bc87590a32 0xd042bf8993073a) (w 0x14042cd81eb0b32 0x104c1ef856906d2 0xd842ff86130d96 0xa541588137099a)))) (q (q (q (w 0x161c02e81510346 0x17ee2fd85fd0ada 0x203a2fec93b0d95 0xad4219890b1482) (w 0xd842bf85fb0332 0x15b42c3813702fe 0xa422fac1370bea 0xdb442845fb8496)) (q (w 0xd8440789c30bff 0x17d42f3886302fe 0x241c3be460b826e 0x1df2316c3610c4b) (w 0x184c3488331062a 0xdb4428862d0d96 0x182c0cc87d90476 0x17d442e85e710c6))) (q (q (w 0x17c08545f5826e 0x199e2a0849c8c17 0x278a2fac4330be9 0x1ac60a881a304ae) (w 0x1b3e20b85510521 0x1b3a368c35d097d 0x42a340c6810d96 0x1d4619987299406)) (q (w 0x1df2473c0f10d01 0x26da488c45d145a 0x24442ff4933861e 0x4dc219886106c2) (w 0x162c49949118bea 0x183e30787249267 0x5440ca8a8b141d 0x1a444dd83309277))))) (q (q (q (q (w 0x214407886810c26 0x1f6442e823b06da 0x1d644de880f1276 0x5fc1b083411222) (w 0x4dc219885b00ba 0x182438f85a89223 0x26762e485ee9327 0x18924d3c2e30b55)) (q (w 0xccc34886130d96 0x6643ec82e30476 0x17d44308a41101e 0x24443fa836102fe) (w 0x30408645f5826e 0x4dc2fa885c8c27 0x16b209bc1370bfe 0x1c7c2fac2690a9a))) (q (q (w 0xcb22ffc6090cee 0x1c5c31a46098d26 0x4de21981368c4b 0x41c318896904d1) (w 0x106448a849c8c6b 0x1b2e36f849c8cef 0x1c7e1f7825f0ad1 0x17d6392867d0be9)) (q (w 0x2152488c929093d 0x13ac42e496989d6 0x26b618e89009353 0x19e617680c90cf1) (w 0x10624ddc30d13ed 0xc542e749c39432 0xb441678568939b 0x68c19085e485a3)))) (q (q (q (w 0x278e0a881e30b3e 0xc02503ca07082d 0x29c1fb4a0f8406 0x28662c58938942f) (w 0x23c0db80670e7d 0x12ec25f83b102ae 0x8ec27588770e7f 0x21fc340872b0cb6)) (q (w 0x1f74409886501e2 0x10d41be837906fe 0x178c2ce83c5073a 0x88c1108a310bbe) (w 0x5440bf81a303ca 0x1740de834106c2 0xcc44a08292837b 0x219452087f88d03))) (q (q (w 0xd840bf84351026 0x133c09b81bd12fa 0x41a4a0c56d099a 0x31446dc29311b6) (w 0x204c3fc885301d2 0x16aa516c48b0f02 0x92c06282e3123a 0x214c44188770a0a)) (q (w 0x10ac43f88130ff2 0x177428085891532 0x28cc213817f145a 0x25041b88a310606) (w 0x13342b681bd12fa 0x12ea0dec137099e 0x21fc27588770a2e 0xe741bc84350fba)))))) (q (q (q (q (q (w 0x14042ce8a39078a 0x67414b85df0bc6 0x15b40a881bd0332 0x4dc26784cd0682) (w 0x22120dec56d0b0e 0x4dc0de83c5886a 0x178e1588586837b 0x12fc48ec3ab0979)) (q (w 0x28b605f8ad29283 0xcca517c1370789 0x3ac3c04a3185c6 0x145c1a984ba9467) (w 0x17940f5859d073a 0xd042b6815113c6 0x21f426784cd00ba 0x4dc0de8a2f0bd6))) (q (q (w 0x133e0ce83690352 0x28bc2f58a3310c9 0x133c20e8137037a 0x17ac43f84eb10ee) (w 0x107609b81bd145e 0x15a4075841b10c9 0x10742e9829d0f02 0x28bc2f584cd0ada)) (q (w 0x214a14ec137037a 0x4dc062841b8866 0x133e52b8332883b 0x179c44182e3083a) (w 0x28bc2f5887f0476 0x174e14e8137037a 0x133c21980bf10a5 0x26f44f2875d05aa)))) (q (q (q (w 0x15b40a885d30ff2 0x21f4266805d0682 0x28bc2f5887f0476 0xa7614e8137037a) (w 0x27622e9c30d0f01 0x196c27588770e7e 0xdfc1be83790e56 0xd841b6886511ce)) (q (w 0x204c11d887d099a 0xa740d182230436 0x6a40bf887f0bce 0x28bc2f5805d02a2) (w 0x268a111c137037a 0x5fc171824b083a 0x66440985e71106 0x17ac09b82230fba))) (q (q (w 0x1d7214ec1bd145e 0x10cc49d8853145a 0xd84078829d0ff2 0x204c43e805d0682) (w 0x4dc11187dd0332 0x88e0de8a2f0bd6 0x219214ec4630cf1 0x6f451785eb0446)) (q (w 0x15a20dec36d026e 0xe6c27f883f142e 0x5c08042238a02 0x2fc3a9437d8036) (w 0x2fc23188fa883b 0x196e29085ca899b 0x253233cc46307fd 0xc9a088c1110226))))) (q (q (q (q (w 0x135a39fc1db03be 0x239e2b6883f894e 0x24ee007800d0201 0x268e12b8aa31551) (w 0x1df24dec0fb108d 0x18cc08249e381d6 0x41655f810493cb 0x162c2318a850b59)) (q (w 0x5ec13f4a17817e 0xaa2516c1df04b2 0x14da517c05b00ba 0x14ac4a64a35878e) (w 0x129c269452b8a52 0x44e089812e9483 0x136a522c5050b55 0x1bba52bc51f06c2))) (q (q (w 0xb1c50746ef8dfe 0xa9a507c2830502 0x135a52ec30301be 0x298e0bf8a5f86c2) (w 0x1c3a535c19d0549 0x26962d6870f934a 0x2322538c8d70e15 0xd41434a799392)) (q (w 0x147c2684a858066 0xa8402c81a29533 0xf844344aa38442 0x8744b24ab190ae) (w 0x2ace2b2827e92cb 0xa0a55ec57309ad 0x18140054abf8aca 0x129c2bc84d68c0b)))) (q (q (q (w 0x13bc276888c9583 0x2b661638326958f 0x16b24b8c32312e1 0x5dc1414ae988c6) (w 0x2bb611282a495d7 0x15dc2cb83230bbe 0x230c11082a895df 0x25cc2e84af184ae)) (q (w 0x2bd6290832f15e7 0x15542cd8af103d5 0x29ae2bd8a6a95ef 0x2b6257cc57b1185) (w 0xa0a56cc8c315e2 0xc5457a4aa5954a 0x1a6e34e869a95eb 0x230a57dc3030549))) (q (q (w 0x272420a4afd92e2 0x2c062c58aff939a 0x2b6612b8ad90501 0x16b257ec57715f9) (w 0x2bbc4ef4b038b16 0xf8450b4b0584ae 0x2c1e0508568942f 0x54584c00d01b9)) (q (w 0x2c3602c82a49617 0x226a54cc3611531 0x129c2684b0f89ca 0x1b1c30785b09623) (w 0x191634e86448c1f 0x2732363c9af118d 0x260c19849af8b16 0xba43a94b138b02))))))) (q (q (q (q (q (q (w 0xba43b04b159042 0x27b43504b17913a 0x25d2350c34f071a 0x2a8a4bac9af062a) (w 0x54c13149ed82a2 0x168e28085a284c7 0x14d21bbc34106ed 0xd14254453589fa)) (q (w 0xfde1a183f68953 0x68a1afc33f06bd 0x5440d341a382a2 0x6960a881a4834f) (w 0x146a29bc4fd0a6d 0x13ec28e451b89f6 0x5ee0a7817a8a3b 0x5f20bcc14f02f1))) (q (q (w 0x15c4556417d829e 0x2a616780a89547 0x2592167c5710bc5 0x13f451a45e3829e) (w 0x1446279851092cb 0x63a287c4f30a1d 0x5240c6418f8292 0x9560a58254831b)) (q (w 0xd9a1a7c337069d 0xcdc1a643678672 0x14b627a852c869b 0x592252c4f70949) (w 0x1b44cb4165828e 0x268e15889a2932f 0x276a51ac0f50d71 0x79c51649db89f6)))) (q (q (q (w 0x14ae27a852a83cf 0x2a301c6030015 0x180400545f98bf2 0xc630680308017) (w 0x76204ec6210139 0x19940ec46018cc6 0x76633481d88c1b 0xe3212ac67304a9)) (q (w 0x1acc1c646218d5e 0x199635a838c8cc7 0x12921c6c6b70719 0x1c142a944a58dd6) (w 0x154e38385528cd3 0x19022cac71b0b29 0x1c8404e46418e56 0x19a63908668813b))) (q (q (w 0xc230ec6ff0c39 0x1b9c31840318dfe 0x190e37386428c63 0x187a31fc69d0c7d) (w 0x1c5c328461f8d3a 0x180638b86008ca3 0x1922310c7170c41 0x1c642fc46498e32)) (q (w 0x183638c860c8bf3 0x1952325c7090c95 0x1c2435346558e12 0x95638482548ce7) (w 0x2a34ec6fb0d51 0x1bec0ec400b8df6 0x198e37d866283b3 0x186230bc6db0c2d))))) (q (q (q (q (w 0x1b6c35146198db6 0x1a9e36d86aa8d47 0x1b62354c6db0d79 0x1b6c30146ab8db6) (w 0x199636d86648c07 0x193a30dc68f0c35 0x1a3c31d464f8d1e 0x196634786588c77)) (q (w 0x7a338c68f0ce1 0xd0c00f4395872a 0xcfe19f801e8687 0x7a347c79f003d) (w 0xcd400f46af907a 0xd061a0801e866b 0x7a1a2c345003d 0xe6400f43918722))) (q (q (w 0x1ace3eb801e8733 0x7a35ac833003d 0x212c00f46b7904e 0x1b66427801e8d7b) (w 0x7a36dc843003d 0x203400f46e79056 0x1bee41b801e8dd7 0x7a37fc82f003d)) (q (w 0x1d5c00f47058fe6 0x7600e839c803f 0xe72383c7a30739 0x641ce40138026) (w 0xe763df87068033 0x2a2254c1550951 0x51434740a982a6 0x1abe3de86ae8d1f)))) (q (q (q (w 0xd1219ac7a10669 0x534252434582aa 0x1ace3c986b2894b 0x1ada35ac7b30d69) (w 0x1f2c35e46b78f4e 0x1b663e786d88d7b 0x1b9a36dc7c30db5 0x1e6c37546e78f56)) (q (w 0x1bee3db86fa8dd7 0x1c1237fc7af0dfd 0x1d3400f47058f2e 0x93c126867e803f) (w 0x9bc134815b0cff 0x6400e88468e0f 0xa3a384c8a70026 0x135a38bc30d01ea))) (q (q (w 0x1c6e0cc87198af6 0x1ccc390c689051d 0x1d5e10485c28e57 0xc04140479f8a36) (w 0x1e8e2b0859f154a 0x1efe0b7825b0505 0x1c5a3ebc97112b5 0x5b414147f38496)) (q (w 0x1fea413c257101b 0x22d2415c80309d2 0x2072417c89309d2 0x22ca419c81509d2) (w 0x217241bc89109d2 0x226241ec85509d2 0x16fa421c4df09d2 0x260c2c0479f8f3e)))))) (q (q (q (q (q (w 0x213e0cc84d29097 0x24e24c1c4490935 0xe413f4a2d8b26 0x79e0f382590073) (w 0x27561f283e313a9 0x9fc1d782070a35 0x15542ad85c10b86 0x247c4ca8268955b)) (q (w 0x29f43614b1992ce 0x29f62cb85e08d87 0x2c6e12c81e70501 0xe3258ec0e314b1) (w 0x43258fc3cd07a2 0x8ec1994b218176 0x2c9631987009647 0x3e607c800b0c4d))) (q (q (w 0x262c313c9170935 0x94c1474b278896 0x223a595c0e31653 0x2cbe2778b2d89d6) (w 0x126a598c44b07f9 0x3840834b338896 0xebc28d4b35816a 0x23f446683fe966f)) (q (w 0x126c36f86dd123e 0x2cee2a8828e9673 0x18a448f88d907fe 0x2cf607481070c56) (w 0x1e2a59fc59b0b85 0x7643454b41862a 0x2c31142ef85de 0x188e227849a8017)))) (q (q (q (w 0x180a345c3af0b85 0x1a6c1994b438162 0x2d1e2a6828c968b 0x1b625a4c1830521) (w 0x2d2e45780130032 0x1e603c806f0125 0x173a5a6c3d1093d 0x39c08543198632)) (q (w 0x3b458e4b4f80c6 0x278605789e0963b 0x42a5a8c0e9051d 0x23f44784b53835e) (w 0x1ba436e868916ab 0x2d6622a849e96af 0x13cc27c85ab1151 0x2d762c58a4496b7))) (q (q (w 0x19a25afc4f90b51 0x163c2d64b6184a2 0x26f607e89bc96c7 0x2d9610882130b99) (w 0x2d9e19d833707f9 0x2da610882130ba1 0xa1c14282570571 0x83c5a38b6496d7)) (q (w 0x188435d4b478422 0x228442086bb87ae 0xd3430286a496db 0x2a0a5b7c337005a) (w 0xe3212ac2c304aa 0x83c14942c38ce2 0x13cc5af46718422 0x2dc60f885b096bf))))) (q (q (q (q (w 0x3325b1c2db16c5 0x30c086400b8016 0x18cc38a40cd80ca 0x2d4058846896e7) (w 0x2a243318a590dae 0xa142b085c296eb 0x13e427a85ca96ef 0xc242c985ce96f3)) (q (w 0x2df61b684d096f7 0x170c18182d50659 0x12741dc85ca96ff 0x2e0e184832c9703) (w 0xcb25c2c03d067d 0x2b9a5c3c2db060e 0x26c1ff4ae780c6 0x6435a4b89816a))) (q (q (w 0x2dc25c5c013003a 0x18c40834b7183ea 0xeb61d6835e971b 0xfae1f580d9081d) (w 0x2e125c7c3030b9d 0xc441984b85829e 0x2e4e2c985cc9723 0x10825cac4810e91)) (q (w 0x1c4a2f2c5e513da 0x11244f6c5810dca 0x2e0e16d8b82972f 0x2e6611682330cd5) (w 0x1b9a5cdc3130661 0x21b400e80130032 0x2e7e47e85ce973b 0x26d45c34ba18d22)))) (q (q (q (w 0x1a3418f4ba396c6 0x1a36212885e863f 0x1a6c1964ba588aa 0x2ea65d0832c974f) (w 0xff25d5cb7b1299 0x1a541964bad87c6 0x280c0864baf8e22 0x2bce57983309763)) (q (w 0x17125d9c6330199 0x2cbc4584bb58b36 0x2d525dccac7176f 0xcc43488b5591b2) (w 0x2ef628f85ca9777 0x231a5dfc63315cd 0x79c19346278c4e 0x29b44d1817a83cf))) (q (q (w 0x2ec41984bc18562 0x2cd40668a589763 0x162c4f34b4f969e 0x2f1600c8b849787) (w 0x26de22e82e9136d 0x2ce251dca3b0659 0x2cc25e3c457017e 0x745a54b3187c6)) (q (w 0x23f455b4b4b915e 0x2f261868782956f 0xcc25e5c51f0ba1 0x179c49a4bcd95b6) (w 0x2f46057896e979f 0x126a5e9c0bf1679 0xf4c24f4bd588aa 0x2f5e22e849a87a7))))))))) (q (q (q (q (q (q (q (q (w 0x2f660a9814f04fd 0x12725e9c45717a5 0x2f760868bdb8556 0x2f7e210856309ad) (w 0x1b6a5f0c4551041 0x2f8e451801d0032 0xa3a5f2cb1f093d 0x15345f3c69111b2)) (q (w 0x34c1a04be9865a 0x1424546833297d7 0x26d41994a8d85ce 0x2d561878b5497db) (w 0x8940d14bef8c52 0x2aaa5f8c4d709a2 0x13fc2544aab8e22 0x2eee1878bba8953))) (q (q (w 0xffa5f9c315178d 0xe414049219242 0x2fd610385c48073 0x2f3a5fbc2290a69) (w 0x10b45dc468b8d16 0x126c48b85ca9773 0x2fe62c585ca922f 0x2fee1588b051781)) (q (w 0x2ff606c8a8b0501 0x2aa25ffc4eb10dd 0x2c145fd85c1040e 0x2fee15885e70b2e) (w 0x1dfc600c31515e5 0x301622085689807 0x219a5e6c3031799 0x14da5dccbb917fe)))) (q (q (q (w 0x8bc5c84bff8786 0x3a4186828e9723 0x142c1a488ca980f 0x4fa1a4c8df123e) (w 0x712465c0e9061a 0x6241464c0980be 0x62c1484c0b8616 0x19ac5418603163a)) (q (w 0x64419182a4981b 0x304628185b0981f 0x247c46f8a8f0cf1 0x305638685809827) (w 0x3a435c4c17923e 0x6f60de84d28d73 0x30662b585c909a2 0x1c4a60dc0a707ed))) (q (q (w 0x15dc2d94c1d924e 0x30861fb8568983f 0x1052285c50b0b5d 0x245420a45af8a96) (w 0x307424e4c238936 0x1f7c27487e6983b 0x309e29085d0984b 0x152c6114c29862a)) (q (w 0x2afc25f4c2b93ce 0x2aec34f834e985b 0x238647085b0985f 0xef429285931299) (w 0x23f420985d10b9e 0x15b42c34c3191ae 0x134409b84d29867 0x30d646b8414826f))))) (q (q (q (q (w 0x140c61bc4a70975 0x2bb61148aec9873 0x30ee06d80d30d65 0x2a8a61ec1a111cd) (w 0x2c3612b8571161a 0x126a61fc0590349 0x129c09b49f993f2 0x148c2e54c418ada)) (q (w 0x31162b58a7c9887 0x275a623c1250275 0xf9c61149d785ee 0x2dc41994c49889a) (w 0x24342e64b7185ce 0x52c1464c4b8b16 0x3c420b4c4d8292 0x31465388580989f))) (q (q (w 0x314e19d8339189e 0xcdc19d80c5130d 0x315646c870a930f 0x31661478c578b02) (w 0x129c2b44c5b8496 0x317e125826898bb 0xff25c6cb8d0cf9 0x11545b34c61923e)) (q (w 0x318e05e810696cf 0x1de4632c30d0661 0x2fc22b840298cf 0x31ae18788f298d3) (w 0x313c07885e7109a 0x1de2636c3390676 0xcec19c841701ea 0x305e60b8b6698df)))) (q (q (q (w 0x1602638c0f51845 0x314c4144c738e16 0x1094627882898a7 0xcec19c870b11ae) (w 0x31ba63bc58118eb 0x314420b4c7991ae 0x14bc1b484d098f7 0x31fe2538c7d8ae6)) (q (w 0x2d82640c2e30659 0xb0619e833b0582 0x129c5b0c57916f9 0xcec19c841696fb) (w 0x1604630870c9907 0x3216064826898c3 0x103a643c20702f1 0x12042e244b98972))) (q (q (w 0x1c8639086d29913 0x130a645c4a7137d 0x7c41774c8d86aa 0x31dc41242c18582) (w 0x12742a085d098ef 0x1a6c36e87310662 0x150636988d7140a 0x126a647c0c515a5)) (q (w 0x324618680e916ae 0x31125a8c24b16a1 0x2f9c1964c458bce 0x324e216882897cf) (w 0x2d4264ac30f0b99 0x110c08f4b51863a 0x325e11d8c648887 0x1a1a64cc30d133d)))))) (q (q (q (q (q (w 0xc3409d86438c86 0x135a64dc0e9180e 0x145c0bc4c9d8336 0x32862758830993f) (w 0x328e125830f051d 0xcdc19d80c50801 0x17745fb85e0994b 0x2fde1aa84ba8bbb)) (q (w 0x1afa653c30f0ba1 0x10cc4128b6718f2 0xcb433882c096cf 0x1a6c41c879d0662) (w 0x153462c42c18d12 0x31e660b884898b3 0xdbc253819b1579 0x32a63448c06957b))) (q (q (w 0x314a655c24b0cd1 0x24e2629c80b0852 0x1602656c58b121a 0x212c1994caf8e26) (w 0x32c6105851c9097 0x319a659c4a7097d 0xc3c1954c678476 0x32de104851c996b)) (q (w 0x314e62984351089 0x1fc42198c8f1049 0x323e405833912fa 0x31bc5028731194d) (w 0x15ac42685211016 0x323e647856d106a 0x1b4c34d8c671015 0x323c3ea880b18de)))) (q (q (q (w 0xb8c2d84c679926 0x323e37e854898df 0x314c2e48c6d0bdd 0x99a636c80b18ce) (w 0x2d9c4054ca785c6 0x179c4248c53105a 0x324c6338c6d109a 0x319e48c85d096cf)) (q (w 0x160e2ad85830501 0x31da5b3cb671081 0x314c416880b182e 0xb02636cb67108a) (w 0x31a43bc80e9061a 0x31b419b8825130e 0x1604386891f0e2a 0x2d9c4228c53105a))) (q (q (w 0x202c2c08c751016 0x130a160cb67108a 0xc0c196480b82ae 0x314e0cd81c696cf) (w 0x12ea636c4e70fa9 0x158c63ac4bf190e 0x321e0cc81c698ef 0x2bca5a2c23b1689)) (q (w 0x12fa649c23b0a42 0x104a65cc4a702e2 0x23e265dc33b0672 0x6641544cbd8bd2) (w 0x3306095832c997f 0x330e181822b1625 0xa02662c20502f1 0x3ac63d4cc7855e))))) (q (q (q (q (w 0xcec19c88290ef2 0x27ba665c4251993 0x31b4666c2af02de 0x2bc16089870fe2) (w 0x1604386891f0802 0xcec6658825066e 0x95c17d828498db 0x137c4184ccf8582)) (q (w 0x25bc63c4c6d98da 0x1f5421482af105a 0x1fc466482c109da 0x2fc3aa80af130e) (w 0x1604386891f0802 0x332c412833b066e 0x166c08c82d298f3 0x5cc0bb81eb066a))) (q (q (w 0x2a2c3588ccf052e 0x305c0ce81a11092 0x10a41b6882d09ae 0x31e441884a7199a) (w 0x2fc3aa8c6d106a 0x95c48f8401015e 0x261c2c087f10e1a 0x33242be8ccb104a)) (q (w 0xcdc19d883b0f42 0x23d414841198582 0x4c00e86b69077 0x14da60bc85b0032) (w 0x96413f4c6d843e 0x15ec1524c7982de 0x31ee1f08c7a9993 0x27f2665c57309a1)))) (q (q (q (w 0xc6c4a649fd8af6 0x162c4714ccf862e 0xf40bc4cd188aa 0x334e253871a807b) (w 0x335622a858b122d 0x2ed60f582f51769 0x335e05c80cb0c09 0x307a66cc4551521)) (q (w 0x23d41474c1f92e2 0x336e46b88d901e2 0x16fc10482c703d5 0x4c5f14cdd8b86) (w 0x19fc1344be39146 0x22641b6883e8cff 0x130241fcac709ce 0x14420b44c18a2e))) (q (q (w 0x1c2c34488d70522 0xd9a66fc0f70e2a 0xc3c2234ce1876e 0x51c0a58ca699c7) (w 0x339e50288c899cb 0x339c2a94ce98d0e 0x5360a6814b07c2 0x258e11f8963149d)) (q (w 0x314420a890d1199 0x33343d84c51862a 0x339e27384df0f22 0x2b2c0838bd10e95) (w 0x235c36e86d30c66 0x5342c587c91192 0x10b43d4414d8562 0x33ae075876e97a3))))))) (q (q (q (q (q (q (w 0x2f4421987a5029a 0x117417489e6829b 0x152c4e6876e99db 0x33be46b88fd082a) (w 0x268c140809f0d1d 0x2c34152819113be 0x95c3dd81451546 0xcba678c2b10ae2)) (q (w 0x20408b8125010e 0x1dbc09f813b0103 0x1b4c31c861b0c8a 0xee420a8663071a) (w 0x1c2e888cd1316 0x1e740eb81d30012 0x1a4467883030f72 0x1b7424d849d073e))) (q (q (w 0x186c040408799de 0x10f4331838d0c72 0x127424d839f0776 0x75c0e98009000e) (w 0x4fc09d87b90f3a 0x1cc434d8645124e 0x17b43d680870e66 0x1e15885710b0e)) (q (w 0x1f3421a814d0f59 0x1c58d40098646 0x1dbc06f8303064e 0x27c34780fd0f52) (w 0x268c15882570502 0x5143dd800913be 0x59c5fd40078b92 0x244ef827f12e2)))) (q (q (q (w 0xac412b81450f76 0x12a41668b068103 0x65c0cc81eb0d1e 0x95c3dd814502ce) (w 0xaa40f380878ae2 0x9fc2b887cd000e 0x244ef82811346 0xac412b81450f76)) (q (w 0x14843da40078102 0x1a3c5178c3d1802 0x1f343b789a31422 0x1e440b9823b12e2) (w 0x244ef827f02de 0x1f0412b81450f76 0x2062b882b1000e 0x10cc62e80a101b9))) (q (q (w 0x204092c4e50f6a 0x1f040f58791059a 0x9fc003817302de 0x244ef89a30502) (w 0x15c412b87bb028a 0x8ec26740078562 0x27c34789a305aa 0x1e4406f8b0d015e)) (q (w 0x1c55187c119e2 0x2bd43b740098562 0xb540ce823b0f6a 0x1eec00482810d62) (w 0x1e4412b82a5161a 0x1c2b887c119e2 0x179c16740078562 0x1e00387cd0013))))) (q (q (q (q (w 0xffc22a84350f59 0x41c315891f0103 0x1a3c07e87a907c2 0x1f2406c80d50f4a) (w 0x27c05780df000e 0x75e5d7810683a7 0x1d2c17480af01be 0xc0c00387c903a6)) (q (w 0x18aa0f3c2b1161a 0x118c17481071826 0x1a3c06d87a5087b 0x27c0e9874b03ce) (w 0x37c00387c9015e 0x79e2548acc83a7 0x6440cc868f128e 0xa042b8814500b2))) (q (q (w 0x5b466682b104ae 0x150c2d8461b94ee 0x1a4c34c88df124e 0x186c3c8823b0666) (w 0x1f344b887c1054a 0x10cc3d28455029a 0x2a9416a84350f5a 0x1eec0a281d30502)) (q (w 0x1f24158857104ae 0x3ac5e8414d800e 0x1d2c3e4843d0ede 0x95c5458a0f015e) (w 0x2bc43dd80071546 0x5141588571029a 0x10f621987a483a7 0x5bc04341d383a6)))) (q (q (q (w 0x12844fd87ac810f 0x8e45d844a18796 0x4cc047454380ce 0x2e8419841338122) (w 0x15c25081330456 0x1cd4067868f00aa 0x21c3c885870a86 0x2bc4d1827f0552)) (q (w 0xc0c12b81d30502 0x1f2457e87cd0b16 0x2bc40a2876f000e 0x2a8c3dd82b10ae2) (w 0x249c5eb4007829a 0x1c09287c08267 0x5140b981eb059a 0xaa404387910f76))) (q (q (w 0x74c14089a304fe 0xac42b88af104ae 0x1ec2003c14d1546 0x1e4400387c109d6) (w 0x268c13f82a9010e 0x2bc412b81d30502 0x53455182b10ae2 0x21e06d880c800f)) (q (w 0x29ba092c0fd129d 0x59c0b781eb0952 0x9fa0a6c7bb028a 0x74e1578257058e) (w 0x12862c08b730219 0x7fc0e5854380be 0x5340e981eb04fe 0x2bc3dd81450142)))))) (q (q (q (q (q (w 0xaa40cc88c315e2 0x1c3e282af04ae 0x7ac0ff8038829b 0x5b401981cb03a6) (w 0x230c0cb814d0d1e 0x1eec0a282a915e2 0x71a0a6c2af04ae 0x32ba0e9c16d0066)) (q (w 0x18e6083861b8c62 0x1f140a686b181be 0x70a0a6c0af000e 0x3ac6284735843a) (w 0x1ea43d6c76f0f3b 0x5342bb857d0f9a 0x4020a6c0070f8a 0xa9402c819903ce))) (q (q (w 0x1a6c196830312b6 0xb544a385810e2a 0x33341578257028a 0x1f342bb8411029a) (w 0x1c3e2876f0f3a 0x53415782570502 0x1e743e68577181e 0x1c3e282570ede)) (q (w 0x209c3474059855e 0x4940a682a901f6 0x49612b857d055e 0x4940cc8ce70f69) (w 0x1c3e280590f52 0x23f44664059829a 0x5160ce8a40824b 0x2b020a6c7ad0f89)))) (q (q (q (w 0x19cc37c41e786da 0x1e4427787c08df3 0x1e00387c500b2 0x43202cc9310829) (w 0x4c34747ad80ce 0x1ee62b382828d1f 0x2322406c0f10521 0x1c3cc882781e2)) (q (w 0xa443438a05087a 0x1e640a5814901e2 0x2aba461cbd1000e 0xc343b7493182e6) (w 0x230c3e28c57189a 0x1272003c0070f32 0x2bc52a476f8796 0x52c0a4880c9187))) (q (q (w 0x203622a88fa8293 0x1c3ca896719c9 0x251e1aa840e91f7 0x1f124a7c36f09ad) (w 0x23ec38685810866 0x15c42c348fb8f4a 0x19f44bc80809347 0x1e5406283e115be)) (q (w 0x2b7a040c8fb000e 0x2043e289fb92ae 0x206003879511f6 0x82e1d8820b0a35) (w 0x161a47dc4531699 0x41a508c5710566 0x19f431880c519d6 0x2906003879515be))))) (q (q (q (q (w 0x295633a88d91439 0x99a21eca410879 0xc541964a6f92ae 0x2b361cf84689583) (w 0x104a0a6c43d0299 0x2b7e5c083b70a96 0x1f120a2c57b0289 0x1ec257ec43d12ae)) (q (w 0xda434747b189d2 0x334c1f683ef06de 0x1eec27187b5128e 0x1e443cc87b10a26) (w 0x1f0434484ef0292 0x322424085810e2a 0x2bc05e82d50e96 0x165c57e826b04ce))) (q (q (w 0x51c0a5814d0f9a 0x2043e48a410f4a 0x1c3ca843d0f8a 0x106452b80588103) (w 0x526100851a828f 0x1b0a0a5c08117a1 0x129c491414d88aa 0x1a3e2cd89fc887b)) (q (w 0x1ea421289fb0f49 0x1e540a587c50102 0xf7403c4007800e 0xcf425240798282) (w 0x52e1d88cb08103 0x4da19ec2b11619 0x15b462e41378ada 0x12962cb87a28763)))) (q (q (q (w 0x1a2a1a4c45f0691 0x13bc41f468b8b2e 0x17962ba85e48e97 0x13623c8c2371519) (w 0x1a2a26ac4d50aae 0x1cc3a244d98bce 0x1b4423468b8fd2 0x114c1c647958fd2)) (q (w 0x2ec5a147998896 0x157c25c40bb800e 0x12e62e185c716ee 0x1e8e06c82fb0902) (w 0x146a3d2c01d1789 0x157c103840f0756 0xbec4af8b770b8e 0x9aa3d4c48101b2))) (q (q (w 0x1c61747b182c6 0x1eee2f489d08f6b 0x257a3e0c96b04dd 0x15a23e2c59908e6) (w 0x235c41d47c98952 0x23b446447cd91b2 0x294c33c483f820e 0x23b62a685510b5a)) (q (w 0x2e2a491c0f10211 0x15dc2b449fb9116 0x25c5b74a418b2e 0x25e003810d0216) (w 0x2faa529c0e50829 0xde42074a8d81b6 0xfc42104afd951a 0x11441fe4b078aea)))))))) (q (q (q (q (q (q (q (w 0x1c30287b5071a 0x3cc1298290961b 0x2dbe29884d49687 0x310a5b9c45d0ed1) (w 0x246432d4b8b8a96 0x2e8612b8cc69233 0x172a4d2c9a50b01 0x3ac20a4baf8b22)) (q (w 0x2f1662c85cc9763 0x234a5e8c6ad06cd 0x14542df48d3849a 0x158c2074beb8f3e) (w 0x304e075810a981f 0x30be24e839f0935 0x14aa088c0070221 0x1c383452b800e))) (q (q (w 0x2aee0038aba8e0f 0x27522fcc0070bf1 0x1c30249d5800e 0x29660038a588c0b) (w 0x19aa301c0070c05 0x1c336466b800e 0x2a0e0038a828cdb 0x1832300c0070c01)) (q (w 0x1c0ec460d800e 0x3e600380f883b3 0x25325d5c0071755 0x1c12a494d800e) (w 0x2e660038b9884ab 0x2d3a177c00705dd 0x1c5ba4b4f800e 0x2e003800a96eb)))) (q (q (q (w 0x303258ec0071639 0x1c6184c0d800e 0x310e0038cce9863 0x335a33fc0070cfd) (w 0x14a444c4007800e 0x2ad449645298a46 0x195c0c64c4d862a 0x198c36b4c518c06)) (q (w 0x1812657cacd18af 0x2dc09d813d0096 0x4f205bc0c70246 0x1c08b813b0096) (w 0x1b5405b8acd0172 0xee41c686210c76 0x13d424d849d185e 0x1a6449386910c82))) (q (q (w 0x219c64588688097 0x1604422804a816f 0x174419686951302 0x173c2c9898b118e) (w 0x19aa063cc4d062a 0x8d44a641238c06 0x109c412413d8d76 0x247c65d8ca51052)) (q (w 0x1a44349804b11ae 0x164c62680c7065a 0x1744463898b0b9e 0x314496404b862a) (w 0x8d6253884e818f 0x12c310cba70e65 0x2aec30a404b862a 0x1ec40ae863b80d2))))) (q (q (q (q (w 0x180c326464184d6 0x6cc01386d582ca 0x6ce0628aa70c82 0x28442c3856b1045) (w 0x213e2258ae48c83 0x2e9e2b5856d113d 0x1bfa626c0f1107d 0x21f400e80130032)) (q (w 0x331e302838c9963 0xcb419983051731 0x335e0ae826a999f 0x33960e480350385) (w 0x1b52539c15114e5 0x1b5613382690056 0x29b2673c0eb107d 0xdd426b4ceb855e))) (q (q (w 0x284a677c5790336 0xa8c1538a138322 0x1f5a678c2b30ae2 0xa3a509c2a31426) (w 0x321264cc30d1932 0x15ec65f4c8585c2 0x21e1578086997f 0xa3a679c0db081d)) (q (w 0x8d267ac24b01e2 0x13ec5fb4cf78af6 0x1742684bf789fe 0x13fc27e8cf989a6) (w 0x2a24339836699f7 0x13ec28085c08ce7 0x33fe062810899fb 0x3406457856b0bbd)))) (q (q (q (w 0x30fe1528c3f054d 0x1352681c5730bbd 0x3c43e64d0586c2 0x2f463028bd09a0f) (w 0x2b5e156836115ad 0xf625e803d0975 0x2eea684c0f30829 0x31ac20c4bbb81e2)) (q (w 0x222c49b84bc9a17 0x13fc27d81e903ca 0x1c2c3448ab6926f 0x2cec6274ab78e2a) (w 0x235c38a868901e2 0x23f44ae4b3b8e16 0x95c152495d91ae 0x343e26e89369a1b))) (q (q (w 0x15c412b82230551 0x3446216886c8447 0x344e16b82df0cd9 0xab268ac2e71299) (w 0x258268bc30301be 0x192c5414d198456 0x163422885a89a37 0x347e2ad827e9a3b)) (q (w 0x2b920dcc1b90985 0x10cc42d4d21818a 0x13fc27d84bc9a47 0x349e27288969a4b) (w 0x10d443e4d298fca 0x13fc69481371a57 0x34a627e88a30566 0x7942b583250bbd)))))) (q (q (q (q (q (w 0x140469484fd03d2 0x134c67d81a283d3 0x309c44b41a38ada 0x13f445184ff026e) (w 0x23ac215886c99f7 0x11ec42d8765017e 0x1c4467d887d08ea 0xcb4348869511fa)) (q (w 0x13ec2df8cfd05aa 0x34a440d830f0a02 0x7a645581e9115e 0x13fc0f284fd0345) (w 0x1d964cf8cf48347 0x1404181830f1a01 0x109c436499f89fa 0x267c063876510b6))) (q (q (w 0x2004171881b0496 0x7a669481e9056a 0x7a43f281a31a4d 0x16aa0d1c8a31a52) (w 0x232469141e98b16 0x3c45fc872f138e 0x15bc457886d0a42 0x112451144278ad6)) (q (w 0x140467e85bf05aa 0x161a2b7c99f09f6 0x225c2b788ab084e 0x13f445184ff026e) (w 0x225a213cd2b0346 0x268c40d456f89ba 0x17420d1c1a3084e 0xc3c63588f50e56)))) (q (q (q (w 0x343c0d2442781e2 0x88c2b483f7002a 0xe6c0f2850104ae 0x21f409b88971146) (w 0x13fc27e81a30bda 0x153432d41a58ae2 0x1afc30888fd154e 0xd1c0ab84010d92)) (q (w 0x137444584bb1a4a 0xf840d28801018a 0x109c40d843310b6 0x225c29084fb0822) (w 0x228c27f84fd026e 0x17b443e85e7115e 0x1f920d2cd110346 0x16140d241e589ca))) (q (q (w 0x30642b741a58346 0x88e45184ff09fa 0x225c111893703c9 0x228c27f84fd1832) (w 0x20045408d2283cb 0x21f40d288ab03ca 0x68a0f2c1a30bd6 0x34ac0f281a515c6)) (q (w 0x23d426589d28347 0xc3c2138c6b1a16 0x280c60941a581e2 0x23d439541e58662) (w 0x3c450c88f30447 0x272c32d439b861e 0x15be0ae82668a03 0x3042f5c0b31819))))) (q (q (q (q (w 0x206e58e8a828e57 0x99a43ec0e3020d 0x180437948ab849a 0x267e3368b1e915f) (w 0x268e541818314b1 0x2c7a4e5c2e71095 0x274e24d849d089a 0x280e07280ef0c09)) (q (w 0x68c45384ef0fc9 0xb742d547e59146 0xf344a64a198b1e 0x33ee2c5865a95c7) (w 0x33f617382370655 0x13f42718b61112d 0x13f60d188a709fe 0x262244bcb1f0939))) (q (q (w 0x3144ac4d01868e 0x12402386ce9a17 0x194a687c0f10d9f 0x19aa688c18d0c1a) (w 0x2622691c3130612 0x21b442d80c513fe 0x24dc40084fd17ee 0x13fc27d84e91116)) (q (w 0x68c45388a30fca 0xdee1bd84c28347 0x253227dc17f0525 0x23d438b44fd8772) (w 0x11641e944ff81ea 0x1f961e6879887a7 0x6ae19581ab13ed 0x17de308891f0bed)))) (q (q (q (w 0x422400c0cb14b1 0x2ba242dc06301de 0x348c2e8486d85d2 0x198c36b84669117) (w 0x228e67084128cc7 0x3bc453c0630215 0x27fe28685aa926f 0x16aa574ca030f31)) (q (w 0xa43da4bf78b1e 0x349e014810c9a4b 0xaa42bd8577113d 0x13cc27c89a69a53) (w 0x34b606287749a57 0x1272697c0eb0ee9 0x280c4534d31876e 0xb7c0b0826e914f))) (q (q (w 0x27fe17389fe9a67 0x2fda5e5cbcb09a9 0x68c57b4bf785b6 0x34d60d084d695ef) (w 0x15542c48b8f054d 0x13e427b8702971f 0x56416f826e9a6f 0xc662c983189a73)) (q (w 0x164e2c982bf0b9d 0x144269dc5770559 0xb744554511874e 0xc1c1888a829157) (w 0x10041d187b49a7b 0x25c453e4d3f87fe 0x1f0c40e85150aee 0x35060d185970b7e))))))) (q (q (q (q (q (q (w 0x193201bc0371989 0x33161a7864d8d46 0x2ca26a1c55d0975 0x68c0f54b2981e6) (w 0x27a60d189e883d7 0xbd2303c1a30c0d 0x68c54542f58346 0x27660d189d89517)) (q (w 0x25c22f1c1a30bc5 0x68c4ef49718346 0x2c160d18b0493bf 0x4a3ebc1a30fad) (w 0x68c00c40138346 0x760d1801c8033 0x2fea5fec1a317f9 0x68c66e4bfb8346))) (q (q (w 0x307e0d18c1e99bb 0x1e925dac1a31769 0x68c67847a58346 0x29ce0d18a7299e3) (w 0x1c120d1c1a31425 0xc2c3354a138026 0x4c00e86ea9a8b 0x352600e86bc9a8f)) (q (w 0x1c66fc24b19bd 0x30b60b78c2c9a97 0x284e00e80191425 0x35360a9814f0505) (w 0x353e009801d0d65 0x352a6a8c0c50fdd 0x15341334d4b87c2 0x4c00c8d489aa7)))) (q (q (q (w 0x1b540f7832a9a93 0xb7c3354d5584ce 0x3143fc4d5785ae 0x356e6a985ac9ab3) (w 0x200a6aec193038d 0xda41c24d5f818a 0x5bc6594d6187b2 0x5441be82a89ac7)) (q (w 0x3596030810a86fb 0x318a6b3c0eb020d 0x5bc6754d6981d6 0x16cc1e484929ad7) (w 0x25c40d14d6d94fa 0x26164c28a208347 0x4c00e8019003d 0x35c64ef85c29adf))) (q (q (w 0x54c0a889910f35 0x35ce1d483849323 0x99a6bac02f1a7d 0x7026bbc2df02c2) (w 0x159469d4d7980a6 0x35f60f783329af7 0x351a6a7c0191a9d 0x25bc3b64d478032)) (q (w 0x32fa6bfc0af017e 0x159438d4d8184ae 0x8540c64d83997e 0x361e5a18b291b0b) (w 0x30bc50183b70719 0xce4061849d1666 0x362e38d86fa9b13 0x23aa6c6c1991991))))) (q (q (q (q (w 0x7aa6c7c7150c66 0x309c3fe4d9185a6 0x365610b818c9b27 0x365e05a80c30c09) (w 0x1d7a6c5c3451b15 0x8d26ccc89112de 0x8d62bd8cd312ca 0xcaa6cdc79d0ee9)) (q (w 0x292469185cd0a76 0x14ee2c582e30b56 0x5926cecb650655 0x9ac1348d9f83ee) (w 0x27dc6ca85d09b43 0x368e05f87689b2b 0xfa6d2c3470709 0x2fc3b6403f8296))) (q (q (w 0x36a605f875c9b4f 0x25926d5c0ef0c05 0x23a41518dad8452 0x360e0cc8d83197e) (w 0x249c4648d890825 0x2c026c4c3e1140a 0xe8c3314b0181d6 0x2b2c22b89208cc7)) (q (w 0x4026d7c3e11243 0x644152821d1af2 0x35e62b882571516 0x283a584c09f1611) (w 0x72a6d8c28113be 0x293a6d9c4c30706 0x244a48ac8c9122a 0x36b438d49138bce)))) (q (q (q (w 0xaa42b282a311d2 0xbec3e54dad8ae2 0x35e60b78d6b1af2 0xe12549ca93059d) (w 0x14741c783db06ee 0x6e44ef81ff048e 0xec0c881990396 0x37400881d300e2)) (q (w 0x35ac04f8d791612 0x6e65498ccd02de 0xc040ff82091b65 0x35ac16389df1516) (w 0xaa40a88a9302de 0x95c0dc8aa315e2 0x5ac55741b98ae2 0xdde236870883a7))) (q (q (w 0x442549cc6b1191 0x4ec2e88237077e 0x1914398832f027e 0x23243698a050d36) (w 0x4fe28a81ea8223 0x31e45598aaf03d5 0x71c0e5821b13be 0x2c262988c18877f)) (q (w 0x308a63cc2430391 0x1a6c3804d7981be 0x136428d8bce9b67 0x1d846d788789b6b) (w 0x5bc4bf83be9b6f 0x27964f286d2877f 0x314a6aec06d1ab9 0xd7c1c24c5380da)))))) (q (q (q (q (q (w 0x87c6368bff071e 0x66c4cb836f09aa 0x179c4be4bff80da 0xc4c4634db98ad6) (w 0x9640b381ea9b77 0x2a2c6dec281050e 0xc3c48087809b7f 0x370e687810a9b83)) (q (w 0x37161e683630ced 0x2a4a6e3c4551571 0x2ffc37f4dc981e2 0x1bfe17d88c512a2) (w 0x372e25e8353196d 0xcfa6e6c3830c0d 0x1efe6a68c2d0f7e 0x30b637580cf0ea5))) (q (q (w 0x2a4c36c80cf0ed9 0x726e7cc2d01e2 0x1dd26e8c46d08f2 0x37243f74dd3935a) (w 0xc3c480878a9bab 0x304a6ecc81f1baf 0xa42004ddb8c66 0x8c41984ddd8212)) (q (w 0x3786075878a9bbf 0x1eea6f1c0eb0f11 0xdda3ddc52f0ae6 0x1234384437788f2) (w 0x115c55c4de58912 0x36761898d9c9bcf 0x240618789010f19 0x36b26f4c51f09a9)))) (q (q (q (w 0xd5c2614deb8332 0x23d41344ded82e2 0xd5c01f8dec9bdf 0x2d9c153403f82e2) (w 0x2d9e0178b18854f 0x23a26f8c557097d 0x66465f82a30bae 0x37d658087809be7)) (q (w 0x32126fbca2f0681 0x25ae1258a2112d6 0x69a510cce70f19 0x310c2e641a78436) (w 0x310e291894c8b9b 0x114622f84511299 0x30e2457c8af0a1d 0xf5424f4c39868e))) (q (q (w 0x37e652c8d3c990b 0x37ba451c8a3092d 0x18ac314896711ae 0x37f60758dfb820e) (w 0x23726ffc0f10781 0xc842f148dd861a 0x53c0a881c29c03 0x1c6c1bf81c89c07)) (q (w 0x10d443b4e058332 0x382621a88129c0f 0x382e1b28363198d 0x22e26f4c3611bd1) (w 0x8a41514dd79bae 0x38360cc8cf7046a 0x9ac69f802f0801 0x1c5a707c967123e))))) (q (q (q (q (w 0x8fc1984e1199d2 0x385607a8e109c27 0x112c08a86250c8d 0x27416f82d702ca) (w 0x9ac1ff800301e6 0x259c48f8e0f04d2 0xe1f0896b0496 0x276122824303d5)) (q (w 0x3652079c7211191 0x23f451485d10996 0x225a08aca1d11ae 0xf8416f866d109e) (w 0x1c8668d81648c4b 0x2ba24b5c6031a45 0xf8420083ff0696 0x148c355888a95d3))) (q (q (w 0x2bca233c66308ce 0x34c451446638a4a 0x346e673878a9117 0x365607780e51a49) (w 0x35b26a2c3051a89 0x170c28a847312e2 0x35d41374e17926a 0x35d64b3891f1632)) (q (w 0x16fa70cc3330d26 0x350e28983531a86 0x313270dc02704dd 0x339c3c04e1d818a) (w 0x37ae1598dea9c3f 0x1892710c6891945 0xd1c6594e238626 0x10d443f4e2582ae)))) (q (q (q (w 0x38a667387769c4f 0x170a715ca111c11 0x30cc43c4e2d85ea 0x38c64bd876c9c5f) (w 0x204a5decbbd026d 0x28fc20a4e339422 0x30cc2b88816947f 0xf2453e4e358b0e)) (q (w 0x23221e4c5970bbe 0xb5413745df93ca 0x38de18e80f293cb 0x4da71cc43f1425) (w 0x18441374e3b8a3e 0x38fe1e68b749c7b 0x127447d8b3300c6 0x30c1f0810b1846))) (q (q (w 0x235c36e86d30c66 0x12bc2004e419192 0x391654e81089c87 0x38da723c4350ff1) (w 0x39261258e3781ea 0x392e1ab8177097d 0xffc45180070d59 0x2b1c612400787c2)) (q (w 0x1d3c27787669147 0x1fb427788b4984b 0x1e4c27787c29c9b 0x21fc27488769c9f) (w 0x394e29884d29ca3 0x395640184ef0fa1 0x395e3f084ef1131 0x34fa65cc3571971)))))))))) (q (q (q (q (q (w 0x246a72ccca5049e 0x232248dc339066e 0x3c4538c58114e2 0x1ed43198d269cb7) (w 0x349e2c089890e2a 0x367e53a8d9f11a9 0x39764ac84af1311 0x160272fccab0ffd)) (q (w 0x138c4434d8f9b1e 0x38944ac4e61911a 0x29cc7294e259312 0x27c2729c57303d6) (w 0x31468d49f186a6 0x399667387749cc7 0x9aa733cd670f15 0x10d443c4e69956a))) (q (q (w 0x39b64b98ab49cd7 0x12f2737c3e115c9 0x1712738c03d03fa 0x37a2739c59908e6) (w 0x339c3b94de982fe 0x14aa73bc0c51ceb 0x14ae2e785cb0612 0x21e273cc47b1279)) (q (w 0x13944434e7b89ca 0x307c29882f49cfb 0x3a0667387889cff 0x34fa741cd670f01) (w 0x1cb4319891f019a 0x16245de4d3f8e66 0x139444f4bbd8aba 0x3a1e14b84d49d0b)))) (q (q (q (w 0x39fa60fc531183d 0x13ac3af42fd85fa 0x14d42d94e898ece 0x3a2e26e87e08a6b) (w 0x1e3a746c4350fb9 0x13ac3c14e8f99ce 0x34ca748cce71d02 0x180c6ab4e938c22)) (q (w 0x3a5e2928c429d2b 0x348a748c0c51d21 0x127457986e91d26 0x180c3cc8b1f0a46) (w 0xf844278d211406 0x3a4e41f80e501de 0xcc419983091c45 0x1b2448f869b0dbe))) (q (q (w 0xf84749834b0802 0x39de7488e769c47 0x7ac1da820d1299 0x166c28a8b4b1d23) (w 0xb5c2e185c70b32 0x22b470c82d505be 0x3a4e25587cf109a 0xccc19b8b190d25)) (q (w 0x170c16a8e199c32 0x3bc0728e930b2e 0x350c41f84ab07c2 0x213c690844908a6) (w 0x166c09f4e9387c2 0x3a0411d8e92827f 0x170c16a8dee9d27 0x2ae44b388d70892))))) (q (q (q (q (w 0x359c075862b0c52 0xf142cb84350f02 0x37be73b8e9307c2 0x133c07780e51c31) (w 0x179c7474e1987c2 0x385a6f7cdef1d27 0x120c2df4e178b2e 0x3146f74e998a26)) (q (w 0xb546fe87729bdf 0x179c2cb84490b86 0x10d43ee8d21018a 0x37be1f08def0fda) (w 0x16245de852b1131 0x210416a82df0b86 0x2eac69884128a57 0x8b411986cd0dbe))) (q (q (w 0x34fc2958e191aea 0x112442788a11082 0x3bc1f08d2108a6 0x348a295c83f01ca) (w 0x172c2e785290cca 0x162469f8b79177a 0xce44878ca48a53 0x14a42e1490f87c2)) (q (w 0x8ec70c82d505be 0x112422980ef01ca 0x348441f852b109e 0x14a6255890f07c2) (w 0x166c28a8e911a9d 0xb5c2e185c70b32 0x1e4c3f182d505be 0x12741848ae28a57)))) (q (q (q (w 0x8dc34986df065a 0x14ac70c8d750462 0x114c07780e51a86 0x348441f884f0892) (w 0x1f8c48784ab07c2 0x25aa294c5290fce 0x1a6c11d8331019a 0x18c2ef452b8c66)) (q (w 0x10d470f45df81de 0x31473b8def0a52 0xf3427286728a53 0x1b4c3748413093a) (w 0xb7c69f8b790a56 0x20fc70c845301ca 0xf8469085df109e 0x323a295c23b121e))) (w 0x1bcc58f86e30a22 0x19b4312884f15ca 0x16941f083130c02 0x144616b82df121e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4649841502959057529392961247894549092823629830),(3,479174404017772996039425965158122784202758),(4,1148557009911996597),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,128450877253388956818538501),(27,98967322140813),(28,846777897163571333),(30,8707894651362471149736),(31,9298190430382947631237),(37,572010483016966175),(44,14094852773213029195798),(60,1013406683718885509),(64,224307217989731),(67,7859137233649826865285),(75,10330555025432120459270),(78,837766848812695697),(84,100067639189659),(86,7748447747163028619411),(91,7896165820435117408342),(93,1823994134915096582),(99,382840057213919282),(102,153937332477957),(121,3210116308882340331542),(124,212945636025492529259076435972),(130,3394583760612337287176),(136,11601929382711939546574317742283617538885206384662),(137,85837127803408787481796628),(138,562197983701569893672412267595315401785350),(140,991299),(141,9224371956933029240979),(145,262463237744553761983627837444),(146,227057674641470),(153,235853633560605),(155,1121527164602957921),(158,18611342099260499994968268333337944110),(159,9335183035111000359074),(162,1071983720276615343),(163,7748727293939270622022412823879702),(164,130307430383793),(165,16913375373),(166,4612122914324513988628),(178,10773348923201055662084),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(198,10847144907794660253702),(199,10847144912193109417990),(209,77075810226505036154028182),(210,572024229798273079),(211,1035927981732978822),(213,792375319181330021054232731685),(217,419242000432821672316582341865980309872646),(220,41376562329402881998628804389705318500),(222,75264709141078651300274302),(223,6936791021115222950025),(233,1139536614974136489),(235,34088887173140),(236,1806001728584532012),(242,391847255663173640),(243,127008962699430),(244,1711437685778645052),(245,102266259734690),(261,15906668685),(273,14131746239366994255894),(282,9371986446864738533545),(298,262462330902642123870004674578),(305,837769598330101906),(334,562996686222671901),(337,855785096552431766),(339,96723142196017547772608572),(341,2892057),(352,1491011),(353,11252991316006586122306),(359,140754199961781),(360,1108009767241474203),(375,307041168527758110209454997532),(378,1139514621251829917),(382,633902378470208070085325897885),(396,210015244214303),(399,120897230824728158263427102),(410,80273342496835),(414,1121500773102297223),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(420,1878069770868924493),(422,1459212463857246212),(423,1459221259950268420),(431,1026937276964839556),(435,1468229558850871302),(443,9150598491985956544632),(445,1062975419496824969),(446,9076761955752708817059),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,986377388634980484),(461,69827377684535),(462,119860593524899),(470,1026937276494618756),(472,9224493560170953719986),(479,9335083926778918805640),(480,100061397041175),(482,139654687866976),(484,9445881522749001294014),(489,1585335794821341201),(501,8117535783463230546077),(507,981902380739747986),(525,136904230830164),(526,819740899793092629),(531,69826371051575),(542,1040457422433869993),(545,122608030015634),(547,14094852773211485487126),(552,2535563671855448907461402672087084),(563,34894767857394245355081533299216062062219072208924),(588,1585320401255923739),(592,8120336392),(594,9408969982265559056532),(596,15436906723),(604,633901773121805020831254225044),(608,8449626711987856973988),(614,1531292598621872157),(615,32988570238996),(618,130857387475110),(620,1148557009912176828),(637,1396207697866973206),(638,2251609936497483573855380341899308),(639,1540401502701936671),(640,38387896287281850008354886),(645,114852565098902885036040252),(647,13429734148748914294828),(648,189328678022684000027070605956953467151004434585485332),(653,130307430383788),(654,138554371571884),(660,77380587629326236245467189),(661,2576145824339365190359357518585876),(662,13503521126143398363182),(666,633902378470275646621268557998),(667,139654017433774),(669,8195039380925048233427537897537589),(672,1544804498760540222),(673,9194905620),(681,1927607717301207090),(695,11363649245956354228265),(705,1121532109519233172),(713,210015244230715),(714,15053110685878018850874),(721,1144052860663316666),(727,188024743452694),(729,9445881522749001547966),(730,53332488142868),(731,14361747479),(742,519972560624353408205520308518363897192492),(745,123151745278007),(750,77380661420849021262217422),(751,391859899577040903),(753,105015844151461),(754,5172633490890096238072543470485671),(757,3456759802610970293228846919682433648594952196),(762,15790975927630359339028),(763,15976758422209103831069),(764,1769950938648330244),(765,1396146124611698710),(766,2810177),(767,15385147558008749203476),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,76171514145718916993065096),(772,27917795388),(773,18791604246),(774,1769972931565568044),(775,1535796199658586172),(776,3547445),(777,153935184723973),(779,3318025),(780,3318029),(781,2302073),(782,3481873),(783,3547409),(784,25703202876),(785,193520556793885),(787,572025878663102526),(790,1540347634148630612),(792,3514649),(793,3547417),(794,270245118055989268),(796,8120352788),(797,19948751844240868136501252),(798,3514653),(799,3547421),(800,9445854463212917866550),(801,2547999),(802,3547423),(804,3219749),(805,3252517),(806,2662693),(807,3350821),(808,3186983),(810,3252519),(812,3350823),(813,1720444884832100455),(814,3449129),(816,3547433),(817,572019279244165167),(818,14942340130748496445506),(819,1585329198691262513),(820,1878068121400131634),(821,1819512527466643500),(822,1842030525603495980),(824,1396146124343336982),(825,262474119257666047147430658054),(827,436896997980028950),(828,12544348966810663755796),(831,51177427936563469212387987540404125700),(832,279253416688271382),(834,3137847),(836,3547447),(837,1116968032187777040),(838,136353871233108),(839,9335092957069864034487),(845,3547457),(846,3285319),(848,262473514794756239832709087236),(849,3318085),(851,3318087),(852,3318097),(853,3318109),(855,80273342496875),(856,10134429716),(857,756685010740740136),(858,1026900988382969956),(859,954843394345042004),(860,170427993604127),(861,277330608654923736974124138512),(862,1134987379439861884),(864,2793793),(865,4612100396326377136148),(867,4686036011753104982076),(869,27918082128),(871,103374594950219899986845703),(872,1031448573777313925),(874,51177306242105847302383458256748167174),(876,1143994578694602878),(877,80273342496880),(882,28790497372),(883,963850593599782998),(885,819735405523927094),(886,3416421),(887,3481957),(892,3006791),(893,1035908187637710950),(894,3481969),(895,345768926312841363652387332054462131052640),(897,1860053722890649650),(898,810728206269186100),(899,51177427936563469212387987541813526534),(900,1117012568181407864),(903,3121529),(904,3449113),(907,1396163716932059167),(908,1040455772025577638),(909,1040455772025577641),(911,9224480046622218576019),(912,262473513614020486333089488900),(916,21542125576),(917,421967749342159459622661977500297076244501),(922,7047484994707095077028),(927,17047216301),(933,1108003716974190633),(936,32988570238984),(939,9445872513899875238061),(946,391847256468676661),(951,23624032353),(957,80273342496798),(968,68727060791341),(970,9150242661430939549736),(972,123314344747336099095494722),(974,69827109249055),(975,9445872513899271258316),(977,9445872502353392214173),(978,981897982156251301),(980,9445872501803636400285),(982,153934379515921),(984,11363649242107861958661),(986,30225949706249592599789572),(988,950360688592978068),(989,9408979015306290381007),(991,69217792390001096586739844),(992,1535760461839237140),(994,1153060607526084765),(996,9224480048822248685746),(998,1860034478551121942),(1003,77075810226508334890238102),(1010,1010193228122421061515146305602),(1017,1396163716932083743),(1024,119989023840511190087385094),(1029,129757741613093),(1030,12544348973408069525524),(1037,262463237744594295481530769412),(1043,188022327517239),(1045,125356406153268),(1047,139653278580857),(1049,125356540370998),(1051,138553766936697),(1053,12618969110134265266198),(1054,125358553636948),(1055,47834460241940),(1057,15436030053),(1059,1116972980930379896),(1061,8120664112),(1063,436899197338927124),(1069,1261055727171174407),(1078,1711436586065502237),(1086,153935319040019),(1093,12988048112296238161999),(1099,123323420617485105863802946),(1105,15302197369),(1107,123622995624126564679081988),(1109,1387177408666705956),(1111,277331515939669825596911108140),(1118,175925887426591),(1119,1540287703248683087),(1120,126456051998774),(1121,567044848352715553701045698645),(1122,6936804533563372576901),(1123,210015244755006),(1124,188022327517206),(1125,157233854013454),(1126,210015244410942),(1127,154487222747158),(1128,47833453608968),(1129,1387155418501308469),(1130,1387155418501275701),(1131,3383639),(1132,3383607),(1133,279253416017051668),(1134,382836208453279766),(1135,3416445),(1136,4612172460519632535612),(1137,563017030879158364),(1138,563017030409396301),(1139,1121523316177813670),(1140,130857387319462),(1141,153937466810388),(1142,37782326446705681365180436),(1143,154487222845462),(1144,14094708658021731852310),(1145,1544804495337644054),(1146,188022327238678),(1147,1396149973036736534),(1148,1153061709319864540),(1149,1585329197751640141),(1150,3383679),(1151,3137917),(1152,9297731038477850157111),(1153,1387141674136125469),(1154,169330361147421),(1155,188022327394335),(1156,136901277941812),(1157,98964100251700),(1158,3137657),(1159,47834460610613),(1160,176478126571600),(1161,1148557009912299708),(1162,4169401057656673845265),(1163,572024230268117084),(1164,4686022496006085288016),(1165,47834460610580),(1166,1031448573240713380),(1167,3416405),(1168,436895898602283028),(1169,1261055728110698504),(1170,1108012517094514854),(1171,3514721),(1172,2892097),(1173,21542740048),(1174,279256165802983444),(1175,3449173),(1176,1139536614974202029),(1177,572025878327296055),(1178,1153061709319864508),(1179,153937466695687),(1180,210015244730423),(1181,14362534021),(1182,1148557008301686972),(1183,1026943868463800416),(1184,125909249663140),(1185,1445689568937787430),(1186,414379000178327572),(1187,1031445275242807444),(1188,1387138925356941332),(1189,2891897),(1190,262470492037476332793191841836),(1191,1108012517094113415),(1192,846777897163399315),(1193,959370087072440467),(1194,3088693),(1195,2531449),(1196,544965795038658580),(1197,9408695262688423854230),(1198,1860056470931423294),(1199,9445872513898734067869),(1200,21476401200),(1201,62128917037073),(1202,139654017376430),(1203,3416373),(1204,1026937270857007145),(1206,1071983718196240553),(1207,9334881264245931221140),(1208,1148522920622260386),(1209,3137857),(1210,69827377365023),(1211,20737130544),(1212,3514709),(1213,140204713124024),(1214,1153058410314768553),(1215,101166412488840),(1216,3449209),(1217,23624130657),(1218,13909281927475604398109),(1219,66526158282805),(1220,544983389372448788),(1221,210015244476478),(1222,950360688727212182),(1223,9335052421375286984858),(1224,1148519070989205558),(1225,1878069772278399068),(1226,1531270607113969684),(1227,1040432680804884615),(1228,85838345315539249942134796),(1229,7932928714643804045462),(1230,141304157438079),(1231,2292174757820739162940200808988716),(1232,1860016886029533206),(1233,17613609726801645310645872814238875652),(1234,563017031751532604),(1235,1711436586065690677),(1236,116555011227689),(1237,3394583760615021871124),(1238,572004987136565279),(1239,210015244754975),(1240,1396185707164614694),(1241,571990141716283430),(1242,3121473),(1243,563017030140674077),(1244,175929444237329),(1245,1396146124611698719),(1246,9150553435095270719608),(1247,125909249728676),(1248,9076816018191502762162),(1249,436899747228860438),(1250,175930249445405),(1251,3449175),(1252,3137879),(1253,68727597301805),(1254,210015244730399),(1255,175930383663135),(1256,9445881522749001547998),(1257,123323420671532150286983234),(1258,262468981064678267941168398340),(1259,8449437548707872874653),(1260,1135033015347019972),(1261,9298226478423836270728),(1262,66497856896835771314626700),(1263,1139514621721690274),(1264,959382182504931349),(1265,116554071703575),(1266,1387212592636002324),(1267,563017030140919868),(1268,9298190461723391656069),(1269,1387141674270367780),(1270,8120967260),(1271,828762948898160788),(1272,139103590695117),(1273,175930383720496),(1274,9335160511064274591891),(1275,1396149973036736550),(1276,572024229395660862),(1277,1026940575633997924),(1278,9224412492627606724791),(1279,1711436586065633325),(1280,18858385500),(1281,1842020080779714564),(1282,3514711),(1283,1400667318371532822),(1284,27649646684),(1285,563003285574426694),(1286,227054990278726),(1287,76169374120719644240347284),(1288,140754199961769),(1289,981897982156111924),(1290,9334881264245931221125),(1291,4686035992510107975709),(1292,1711436585125765173),(1293,436899747228958790),(1294,1396185707164639270),(1295,9335160511064878760114),(1296,1134975281657454612),(1297,53332488470588),(1298,22884917340),(1299,1387177408264028180),(1300,188022327517254),(1301,25569271900),(1302,210015244214327),(1303,9076694401758298259591),(1304,175930249486384),(1305,123151745474583),(1306,1396163716931960863),(1307,16711024724),(1308,1148555905367113890),(1309,563017030878871612),(1310,563017030878797872),(1311,3210102794234831880214),(1312,9408979012556504359090),(1313,136901412159542),(1314,14020088513050473963580),(1315,136900472635432),(1316,14020088513050473570349),(1317,47833453682696),(1318,139654687866964),(1319,193521630584849),(1320,98966516178965),(1321,188022327492627),(1322,1391682107537268774),(1323,9076838540034976899143),(1324,1787965337157812228),(1325,34088081866772),(1326,9076626847213795401751),(1327,1108012517094113351),(1328,68725651447861),(1329,1108012517093335079),(1330,153934379532305),(1331,1067421839351619676),(1332,18791718932),(1333,8523251547150365376687),(1334,846777897297813668),(1335,544968543817842724),(1336,66526292647958),(1337,1040433780048076967),(1338,1387155418165714980),(1339,1121496924677243028),(1340,210562315886614),(1341,125909248548901),(1342,9445881522749001416894),(1343,9224480046622017282195),(1344,68725986992181),(1345,1783483730447679532),(1346,846777897163235461),(1347,1711436585126035539),(1348,14610298737421724516418),(1349,851279847053607069),(1350,7859209291242790887558),(1351,1711436584052219964),(1352,15385147558010427047996),(1353,572004987136565270),(1354,1157562001888608368),(1355,105015575691437),(1356,1108012517093662791),(1357,9335160511064610136211),(1358,2531609),(1359,20736802824),(1360,85769423855637),(1361,1121500773102297238),(1362,828761849185280148),(1363,1387155418031472676),(1364,1121499673590669476),(1365,18858098736),(1366,77380587620352029118365877),(1367,1139536614974136484),(1368,1035945576267300947),(1369,1022420481855627428),(1370,210015244238899),(1371,1697926882668240934),(1372,414377900465373204),(1373,1751936540138848260),(1374,1148544913941799047),(1375,1022418282630906004),(1376,175930383761439),(1377,841875394796749564087500447826),(1378,138546787115063),(1379,15301812265),(1380,2810165),(1381,193520556744733),(1382,105181121517887267174752284),(1383,138546787311639),(1384,1261146442451050516),(1385,391859901523484692),(1386,26297162157928486757777430),(1387,846825343151766333608108015703),(1388,76775866172376166591283348),(1389,21542740060),(1390,53332488454192),(1391,945892588104301574292467490895),(1392,9224480046622621188243),(1394,436899747094741012),(1395,153935319212039),(1396,56494340006370119272365526436832010260),(1397,8449437547608159715461),(1398,9076874545743393079471),(1399,77380661434325732129390767),(1400,9076626847213997645974),(1401,69826370846768),(1402,4685981958108994732063),(1403,626473526762809314453939830934),(1404,8523251547150365401238),(1405,9076626847213796245567),(1406,66498779337645340180627590),(1407,4686022481711024300054),(1408,572025877991931935),(1409,1711437685778513980),(1410,633902378470018916152197423266),(1411,9408839397120100843670),(1412,1148554809681133743),(1413,116558702747783),(1414,3791296842547965798877896812522907600360095748),(1415,1117019159479066665),(1416,1108016365720871110),(1417,8120680496),(1418,1135007172124975158),(1419,1135033560404377661),(1420,15384967400829514850324),(1421,8412562077158187901096),(1422,1787965339640979460),(1423,123314603042287727034376258),(1424,153933574111237),(1425,175929444237353),(1426,3023129),(1427,572010485097603134),(1428,1396163717401862163),(1429,170428463505427),(1430,1117018059967438889),(1431,136354743590953),(1432,1531277205727518788),(1433,193520556793941),(1434,153937332396051),(1435,130307430523052),(1436,4685909894469320687636),(1437,1697904892972613687),(1438,3394583749619435692052),(1439,1153060607593251003),(1440,136347965653055),(1441,1396163716931960851),(1442,238051851206697),(1443,14094708658021262041135),(1444,11437229051169969717255),(1445,1144034165945630846),(1446,1585329197751697485),(1447,14647975849154721423391),(1448,1396185707164639263),(1449,1261034836450402326),(1450,227057674412054),(1451,1589840491611349014),(1452,1585335794821406800),(1453,208924121587772),(1454,14020097521898996146236),(1455,208915598762076),(1456,130857387704535),(1457,208915598639163),(1458,1720444884831576111),(1459,126033652911562739270451205),(1460,210015244132399),(1461,9150431836806961201300),(1462,4132476041012858945552),(1463,1148544911861473446),(1464,1711543788650594349),(1465,9150287690829337993309),(1466,20605184100368234123130393486312914948),(1467,77380587498732848476881044),(1468,25636626539),(1469,25636626491),(1470,130857387729111),(1471,11807069267783719813311),(1472,14094897809210108289103),(1473,175930384293947),(1474,108312969494662),(1475,175930249535519),(1476,1531274456545288211),(1477,1720444884227874895),(1478,20736819220),(1479,115461676867485037076070527),(1480,175925014814737),(1481,1720444884026376251),(1482,1139532216054038556),(1483,14832050273),(1484,1819512527466668073),(1485,175930383663151),(1486,981902380337037398),(1487,227057674960958),(1488,846777347407683732),(1489,68725651234847),(1490,9150553403207352852573),(1491,136905774579814),(1492,69827176153148),(1493,7748194937404771573581172024131628),(1494,1531274456948449348),(1495,210015244632155),(1496,188022327492639),(1497,238049972002821),(1498,76473265944715673285705885),(1499,136354743648297),(1500,15301525545),(1501,69824827285552),(1503,238047958736903),(1504,75264044833085625088704680),(1505,572025878663102524),(1506,115457101791187840623108118),(1507,572010484694761501),(1508,125351036969015),(1509,14094352912690812280894),(1510,105009870766128),(1511,1148557009912430780),(1512,30830486412040401280090116),(1513,3579051190356531208221),(1514,193522435891285),(1515,193522435891229),(1516,103366442524835),(1517,18858385488),(1518,53331682820104),(1519,74357461301979076122427542),(1520,9297978721614351212598),(1521,119860593524848),(1522,1010265461698437987236408148034),(1523,279256165937201174),(1524,553976843054014486),(1525,9445872513898734256301),(1526,25568968752),(1527,154489906978838),(1528,74357461319984127709347974),(1529,572010484694507549),(1530,9335178522162772680869),(1531,208915598770235),(1532,210015244755054),(1533,631425893781140035533712720034),(1534,64382089111547529435299997),(1535,628943363835726086382564728964),(1536,69826370732063),(1537,963840146628329520),(1538,9224480046622755741874),(1539,170427993702431),(1540,792726454291169289),(1541,1396172513025081391),(1542,421967749342159459622661963987299036446724),(1543,1022438075987951764),(1544,1711498158918041660),(1545,153937466613768),(1546,3407993),(1547,981901280825409620),(1548,1148554810150936802),(1549,981902380739747991),(1550,25300836432),(1551,633902378470208066786254225570),(1552,619044376919506660841263349906),(1553,436899747228958742),(1554,92369446707228),(1555,1720444884228038718),(1556,1720444884228038687),(1557,4612122918174616682518),(1558,55012803184930330922893340),(1559,23623114829),(1560,562167573939998182885985502073618254250028),(1561,140754200355000),(1562,227054990278678),(1563,129757876101316),(1564,127008961830981),(1565,7859128219301800099880),(1566,9187519006128649724039),(1567,609136019573626447386241253544),(1568,1121527164602982497),(1569,21103786620225480697436294949256937516),(1570,1148557009912316094),(1571,86441627476100410050322454),(1572,563003285842878486),(1573,572025880273862718),(1574,47834460512276),(1575,1540278906820018231),(1576,252559716987521837668862312452),(1577,1040432680335081607),(1578,3088695),(1579,12876304794493026664514),(1580,554009278781251606),(1581,544969643463712790),(1582,9224480049372071608498),(1583,1387141674270367764),(1584,544986138151632964),(1585,153935184896022),(1586,175925551824927),(1587,572017632325795902),(1588,1531277205324726301),(1589,188574767439894),(1590,139654017433777),(1591,1711436585126035509),(1592,3579082729299630284831),(1593,3375225),(1594,8449626707038980866180),(1595,8449559153044570308740),(1596,6789190041979778637960),(1597,544983389372465174),(1598,140203236540623),(1599,140203236565199),(1600,175930249560117),(1601,188022327369750),(1602,1585329197751697425),(1603,8523224525001905701000),(1604,9335178530960543547549),(1605,127008962683044),(1606,129757741752484),(1607,15680241429891399680048),(1608,572010485164466207),(1609,572019281995743273),(1610,1720444884832075831),(1611,1441214006856851487),(1612,270246217567690774),(1613,30239925461018),(1614,9076838540037124857991),(1615,71637304344289428509073540),(1616,125351909417001),(1617,1396185707164639254),(1618,186922681524277),(1619,1387177408264028196),(1620,238047958810655),(1621,15385134050509878386741),(1622,69827377963063),(1623,20605184100368234344513846969725632540),(1624,1008926177124515936),(1625,127008962543780),(1626,1441221703773904944),(1627,138554371571901),(1628,127008962322565),(1629,22951944259),(1630,1148557009039925468),(1631,8523224525002509721750),(1632,1441203012210237461),(1633,12819243129),(1634,1319609671501783044),(1635,262470492037476332790507159556),(1636,8523251547150365376678),(1637,1148548762367180998),(1638,1031424932129874068),(1639,14906410421716219519017),(1640,572025879401341013),(1641,1040457421293019305),(1642,572025879535558741),(1643,11363649242107862130708),(1644,15385147560759206117436),(1645,227054990114871),(1646,77380587633858430155210914),(1647,13909236889828251312135),(1648,1468229559052197894),(1649,14094852773211485429782),(1650,828759099802173573),(1651,47834460315668),(1652,170979897286678),(1653,846777347407683748),(1654,68727664812061),(1655,1040455773166313607),(1656,75262642858011976906588310),(1657,8117526774614708363397),(1658,1396163717401862197),(1659,1071983720276615337),(1660,1108016365720846471),(1661,1720444885033427047),(1662,1441220607819104301),(1663,1261054628464869384),(1664,887275652884635668),(1665,9445881521099197178046),(1666,130857387212871),(1667,227054990057510),(1668,1540278906819895315),(1669,544982287847432228),(1670,9076653869361651949734),(1671,12618969110134265028615),(1672,262474118076930293647676858374),(1673,1842030525804879918),(1674,2535563670948496279326199804018734),(1675,9076622340864583655447),(1676,21476401329),(1677,1116958684124717076),(1678,1711436585126027349),(1679,1112492474403037348),(1680,436899747094741045),(1681,1819524075560099884),(1682,30225949706249592599814150),(1683,2454419176346982062773169310285830),(1684,55617340012335922936791142),(1685,208915598762037),(1686,98961750999061),(1687,98961885397015),(1688,193520556695623),(1689,1387164214124453908),(1690,9076838540037124972679),(1691,227056332455986),(1692,1387137825308483604),(1693,9408695262138332397718),(1694,1783483730783207455),(1696,633902378470199081030495633462),(1698,1819512527802261548),(1699,981897982156128310),(1700,1135026966690889852),(1701,1012748896604056054748563283989),(1702,101167217795220),(1703,981897982156013608),(1704,819754093932625941),(1705,1387176309222187044),(1706,435612606965043339685143058709363996901382),(1707,1819512527668027438),(1708,1008905279020638229),(1709,114859316620739711664037924),(1710,828758550046343303),(1711,98963563388949),(1712,1040445326530584712),(1713,1040457421158785193),(1714,153933104422919),(1715,153937466613780),(1716,1261055727976570909),(1717,1031427681043259561),(1718,633902378470275643323539177662),(1719,981897982155915292),(1720,77380587633858429484122274),(1721,1067465824917815432),(1722,69288037731723697135210547218877661190),(1723,1387164214124494893),(1724,680096876221620306),(1725,9408861899173171347606),(1726,175925887344677),(1727,628950011304289882315237793813),(1728,8523224525002711048342),(1729,9371986422125726867606),(1730,10847144917140509089798),(1731,767611684168205080125381959686),(1732,15827783850135449673749),(1733,59848580340443732211957862),(1734,8523251547150365376681),(1735,66526292402196),(1736,619027450555899340452879679642),(1737,115460902086188752077045812),(1738,30226355566146064090325001),(1739,1842018981268070406),(1740,564556275254159242178469855260),(1741,810717760035938356),(1742,14094753694022032130095),(1743,762659319474357768217977749508),(1744,762659319474213650280250245124),(1745,1116978477548609557),(1746,114362497957957),(1747,1144000075715485717),(1748,1008892084881104917),(1749,14942254549157745410052),(1750,628948804112468715316786282646),(1751,436896998315237396),(1752,472948712273240629038416101524),(1753,3023169),(1754,9408979025202096079020),(1755,69521499471803822226710548),(1756,1148557009911980201),(1757,210015244754991),(1758,56826302738953897734586516),(1759,55617266207346879662104724),(1760,8264713354956952477751),(1761,103374595819432222470094855),(1762,4169428084752130891798),(1763,4612122914325990129684),(1764,69824827531319),(1765,9298190461722317791396),(1766,76171514145718918066905257),(1767,5152182704211215236953524383948828),(1768,1013431426018943123),(1769,6641399871522575147060),(1770,6715425560588031008820),(1771,9372062948128576938039),(1772,9150404785519161172053),(1773,238050106138632),(1774,102769025226775806978719749),(1775,175929444253743),(1776,136347495620631),(1777,7516905495),(1778,9408956494009484279928),(1779,3579051201349902581780),(1780,127001042673703),(1781,9372067512757542789270),(1782,129757741392005),(1783,76473745325848015126831157),(1784,135805055565988),(1785,77682892790150197620842646),(1786,8264713370900475076690),(1787,609126650177158998776142250116),(1788,262463237929012188374643032068),(1789,391846156487016468),(1790,391846156487090196),(1791,12214525975),(1792,1148522920622301349),(1793,101166882300067),(1794,8523413676736950698153),(1795,136904499298400),(1796,136901412257846),(1797,2150190460839210870385628521054212),(1798,76775312972716488426594454),(1799,69288037731723697135179020372218626054),(1800,3210116305033713934358),(1801,175929444253713),(1802,391859900516810783),(1803,348491518001465396222413709370310792593565),(1804,30226355606673512062124052),(1805,11363464594521126412293),(1806,47834460512309),(1807,1008859098928291860),(1808,1950128461331210262),(1809,172882219891462712570773020569841686675476),(1810,571997513617522550261875646484),(1811,16711024736),(1812,819702966641934356),(1813,1153058405146689590),(1814,77380587633858429014261917),(1815,9445854485204156858464),(1816,9335173998769788141596),(1817,9445854485203150176310),(1818,1153058406153371702),(1819,4685864854622742921247),(1820,8228243265655498244148),(1821,1121523315975774305),(1822,1950091627557322772),(1823,1382800027552985467126440632970234090280239108),(1824,20605326109424016658509499590265454613),(1825,12544240880419606929428),(1826,169876023050248),(1827,136901278040116),(1828,4685864854622742945823),(1829,125909249466501),(1830,139649252049017),(1831,11275624569),(1832,125359358943328),(1833,77077544414110445611589794),(1834,98967321780276),(1835,126455112474726),(1836,6896266878942124191754822730432516),(1837,66526292647991),(1838,36573732677505322381123604),(1839,126037158072189611890327607),(1840,126459139006564),(1841,1116958684124717109),(1842,810695767387176980),(1843,1261144243159359508),(1844,115463779539537732361814036),(1845,136904633532512),(1846,176480139591731),(1847,436899747228983316),(1848,8707894651362471190696),(1849,1139540462795194525),(1850,756652571858632724),(1851,1026913079856373813),(1852,1148557008301424797),(1853,1035951067181613097),(1854,1035953266204901417),(1855,5192928284427944510138990426603677),(1856,61578490322964),(1857,1261131047409213460),(1858,1144040757645942825),(1859,8781690619464139612343),(1860,125354794885148),(1861,1035920280856076328),(1862,136900472733736),(1863,1143983580423823380),(1865,77682819084206803794960404),(1866,262463237855265752722788368388),(1867,2576145827664243249198766473297964),(1868,9445872513899338244253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ae255852b1d01 0x1afc0868d950801 0x189641f83e10c52 0x30c455a82df1259) (w 0x310c28846f391fa 0xc2448782df0652 0x19b444b43298626 0x35d411b86df0a23)) (q (w 0xc2418983291c32 0x3bc07286250de6 0x3484427883f08a6 0x1f9c194c90f07c2) (w 0x387c255852b0fc6 0x37bc29480c50bda 0x280c3f245299cee 0x41c066849b093a))) (q (q (w 0x1a5434c8711124e 0x136471c85c28a57 0xc0c16a8c450792 0x15ac2cb83310666) (w 0x1fc43ff852b0c4b 0x1f4440488030476 0x14ae2948e470a52 0xf3458f88a716e9)) (q (w 0x23ec24d849d0896 0x1a5434c8711124e 0x1ffc2d286250186 0x1f44401823b0fe2) (w 0x391c29585291012 0x13940c7452b8a52 0x195c69181f7036e 0xcc419986030626)))) (q (q (q (w 0x1a6432f80ef0206 0x2eec05a80c31c82 0x189611d85a51b12 0x200c3f887ff1cca) (w 0x1f442958e470cbf 0x197c3fc452b8a52 0x14ac2f388090bda 0x171a294c5290fa2)) (q (w 0x4fe17a85c3027e 0xbfa295c3c90a69 0x165c49e8beb058e 0x14d61188d5685ff) (w 0x18a232fc4ff0ee9 0x14c40a246f399b6 0x97408e82d28fcb 0x144c0f589710e12))) (q (q (w 0x1f9417a85c50a2a 0xeca453c5970f8e 0xd4c24183db00fa 0x2c3c45843b38a26) (w 0x2b8e27288b092d7 0x24b2495c92b0665 0x2fae1958bbd9cda 0x1fa2618c5291a35)) (q (w 0x3146184c4389ca 0xfda618c529100a 0xb4c222c0ab088a 0x1fa2690c25d13fa) (w 0x123c5834bb7976e 0x21e12b8086960f 0x358269fc2af1b01 0xcec4ea4d4380e6))))) (q (q (q (q (w 0x27561f38bb08677 0x2f7a3dac3370f69 0xce45e84bdf8af2 0x349619c8d2497a3) (w 0x37ca1bec15306f9 0x35346df4d618566 0xfe038803e9b03 0x23b26cacbd91b79)) (q (w 0xcdc35048ed88c6 0x19ce19c86728d43 0x237219cc3391c15 0xf9c42748dd81d2) (w 0x2e3e2b08b8e909f 0x361a6d8cd4d1b61 0xcec5864005800a 0x361e17d8950961b))) (q (q (w 0x34923d1c7a30f51 0x3ac61147a98092 0x76c193833c9a4b 0x2c6c5fd8bc10db2) (w 0xbec5ec8d87142a 0x28bc61e43278562 0x361c193897b0db2 0x95c158856d142a)) (q (w 0x10d44908884864f 0xc9c1f08bfb0eda 0x7ac050868e945f 0xf146208aed01ba) (w 0x28bc253817312f6 0xa0401c8a6d17b2 0x95c158856d07f2 0x25ec3e740dd864e)))) (q (q (q (w 0x277c5768144878b 0x95c2b680dd145e 0x37629482b1078a 0xf1644984eb1169) (w 0x2074347c0f11571 0x165c1f0895f0892 0x3c46f34a2f8bce 0xf8440e887f0ece)) (q (w 0x2512517c435145e 0x1124737881301e2 0x2c6e2f3859712be 0xc0c11d83e11355) (w 0x1124243843f14fa 0x165c1fc84d90b86 0x37fc26749ab8bce 0x2c6c4d58dbd85aa))) (q (q (w 0x28bc21a823b0ada 0x313441149ab878a 0x9646028be2945f 0x277c0f584d90b86) (w 0x179c2cb856d0f86 0x30161a08bf09637 0x6400e8013073a 0x36fe25387c51d32)) (q (w 0xec40a982cb03d5 0x121c21f844114fa 0x165c2b684d90b86 0x129c60c85310bce) (w 0x129c49883f91b7a 0x2c6c11d8dbf086a 0x179c60c852f0a62 0x129c4988a2f0b2e)))))) (q (q (q (q (q (w 0x37473a856d1356 0x1a644b040dd8a52 0x25c428a8bce8597 0x30fc1be8bfb160a) (w 0x15c415885e715de 0x1044747837d84ae 0x38a206ec0dd0a52 0x1dca06ec0dd189a)) (q (w 0xedc5e8448798e2 0x334514849d12c3 0x1cc431989c7124e 0x2f024d5c7330e5e) (w 0x2b94620844917ea 0x26ac2e88b8f0a3e 0xc0c0a889df14da 0x3945788af90552))) (q (q (w 0xf842ef883f01be 0x131412b85710562 0xb3c2f687808bbf 0x14a406e85df19ce) (w 0x1e1464987888bbf 0x20fc06f8aa30606 0x37429485df19ce 0x177c6e48e288bbf)) (q (w 0x38a206ece7501ba 0x3a4c32045df8566 0x137444f46418bbe 0x17b424a8e2a9357) (w 0x313432080dc945f 0x172c2a681b28c83 0x18cc30888fd021a 0x14fc24e86e90dba)))) (q (q (q (w 0x388c11f82370a8e 0x20fc07780e50652 0x2064160881d0367 0x339c0d987888653) (w 0x1cc6d241b3921e 0xd8448f87430802 0x140439683cb07aa 0x22545bc88a11232)) (q (w 0x360c0d983e109f2 0x1724194883f01be 0x2bea0d9cce70f02 0x14f40f585d104ba) (w 0x72424e82450486 0x281403986dd0e62 0x2454464873711ae 0x17240cc8d8301be))) (q (q (w 0x29e2194c8030f2e 0x1dd4280cc2901d6 0x15c440183290ffa 0x28bc0d987f90fde) (w 0x6ce32080dd0bbe 0x6cc6738e1d0ee9 0x361c5ff81008367 0x38c22efcd83142a)) (q (w 0x137444f85df1242 0x221445a81b90956 0x10441fc85a51046 0xad45178db907c2) (w 0xbec6b585de8373 0x37c61184570ece 0x10441fc881d1b06 0x177e15a8db907c2))))) (q (q (q (q (w 0x15a428d83931835 0x874224859b176a 0x7241548ae50bc6 0x178e0368197067a) (w 0x35ac36d81670952 0x285417d8d8719d6 0xad41f0841107f2 0x190612b85710f86)) (q (w 0x207432089210ecd 0x23222efc3e10bbe 0xa9406f83030a82 0x150612b81991b06) (w 0x1bac03683bf17fd 0x190617d8d87118a 0x15043208daf0ea5 0xad46dc83f90ada))) (q (q (w 0xfe42f186fa8e87 0x95c2b883e10822 0xad45ec8d87142a 0x35ac2548ceb02ce) (w 0x13743c145e385f6 0xbec6b585e30a02 0x2b9422b875e8a03 0x178e1f08db709ba)) (q (w 0x16ec3afc3830985 0x243e6b583bf02de 0xad450885010bc6 0x1c46e787be8a03) (w 0x205422b83bf00da 0x140440b84dd15ca 0x36e41f085df0e86 0x8340884501856a)))) (q (q (q (w 0x27c3228db1188e 0x251408086d308c2 0xa9418a8bff1192 0x1e0449d875d01be) (w 0x39ac37f8deb0332 0x389c487887709ba 0x38cc43d857104ae 0x6e42808813105a)) (q (w 0x28bc6dc841107f2 0x137440e4111856a 0x4440d941b9902a 0xe1206ecc4d01ba) (w 0x37468d411186d6 0x15542b082ac81bb 0x148c2908bd08367 0x118637c852c841b))) (q (q (w 0x14062538c7d114d 0x39a2296c9a10c51 0x1a4434988fd12ce 0x178e5de832c8bbf) (w 0x1d3a37cca990ba1 0x1d9c3aa87631c82 0x2bc4b785a5017e 0x2b644b780df1b52)) (q (w 0x37405785710562 0x37246a346ff8a52 0x37243b647439696 0x2072453c0bf0ea6) (w 0x208c40c87d30c4a 0x96461046258582 0x2fc40f580150b36 0x27c43a183690a66))))))) (q (q (q (q (q (q (w 0x10442538c411262 0x1f3c057858307f2 0x161427588930f8a 0x229c17d87ed116a) (w 0x3a1431280f11526 0x3c454988b50fda 0x38443c745838c4a 0x92431280f11526)) (q (w 0x229c17d85830502 0x37047044583815e 0x14a437f8583110a 0x1b7444b452981ba) (w 0x105461188d70896 0x2efc6cb458387c2 0xf8420a85830da6 0x164c177458381e2))) (q (q (w 0xcc4196822d0466 0x362434c87311682 0x3742d280c5017e 0x220445c87e9114a) (w 0x2fc3a645298a52 0xc9619283c88b27 0x7740ef8bfb1a8e 0x1f1426c8db503b6)) (q (w 0x18962f3856b05f6 0x189420e859317f5 0x4c00c8c048b27 0x3ca312c56b18fa) (w 0x15ac312852b0606 0x96c07882890bce 0x81c14282490aca 0x13646da81db03ba)))) (q (q (q (w 0x2bc17d87c5126a 0x3a22295c5930bce 0xf22295c52b017e 0x20746a3823b179a) (w 0x112474c87c50ad6 0x164e2f3859712be 0x164c2e4832706f9 0x30c406e841d0822)) (q (w 0xdf60788c22864f 0x257c224859387c2 0x1d9a312c5e70b2e 0x189405f87630b06) (w 0x14ac00482c1064e 0xc9e2948c3101ba 0x1d3c4af8449090d 0xf8400487d3017e))) (q (q (w 0x179c618859701ba 0x308a193c3270a52 0xc9c5db448787c2 0x34843f281ea8a57) (w 0x2c3c312c971094e 0x1f1c2cb83f90822 0x207a37fc8b105f6 0x5cc45886ff0b06)) (q (w 0x368c17d8b6b0a56 0x14a461880dd015e 0xc9c3f48845114a 0xf544888e12864f) (w 0x23d42fe83308a57 0x160e70a830d01ea 0x32c40ed81df0649 0xbec3e284d91b6a))))) (q (q (q (q (w 0x2fec2f3856b1b52 0xc9c44080dd0f5e 0x3062192c5291862 0x39ec2b5c4a70a5e) (w 0x36a43e28e991962 0xc9443f85e70b2e 0x22043ee80dd1862 0x5ea192c529064e)) (q (w 0x29dc56c8aa51276 0xc920bdc2b104ae 0x3ac57f4327886a 0x22e437fc78b0a53) (w 0xbec4af8e790b12 0x368c062847b100a 0xc9c19280dd07c2 0x17f62fe88c88e87))) (q (q (w 0x1e2c07583150662 0x1fa411d85e91172 0xc9c19287431162 0xc9e66d8690864b) (w 0x1c446e147438662 0x1a4434a88d911ae 0x1ebe0628dd48e9b 0xa940e4825d0139)) (q (w 0x3143d788088f9f 0x1a404284988f5f 0x2aec31b8615022e 0x232c09d804714b2) (w 0x1a243228c13146a 0x94436986290dba 0xc3470a841519b6 0xf842f38a111aa2)))) (q (q (q (w 0x356452881210352 0x34b407580b50186 0x37406283250fe2 0x357c3988d92810b) (w 0xacc6c483150652 0x2143d788090ae2 0x1ffc1928d591a5a 0x21621a80dd018a)) (q (w 0x2a8208bcd7f1045 0x4ee057881d12de 0x309c2a080730e81 0x1b7439881c9149e) (w 0x235c5028303043a 0x37c0c88415054a 0x25bc56c89df1b52 0xf842b88ba104ae))) (q (q (w 0x37405782b51a9a 0xca619280851b72 0x205c0b784dd1029 0x107417d8641050e) (w 0xfe408b813b0652 0x36e415a80dd015e 0x224a08bc325010a 0x1b640b78bff1356)) (q (w 0xbec6c388c5050e 0x2bc1fc8da7116a 0x2146dc82b501ba 0x10d408b8dc9064a) (w 0x3740628804810b 0x104421b4117810a 0x19b2194c08507f2 0x365224cc2370462)))))) (q (q (q (q (q (w 0x39e46eb454193be 0xabc6d1881f05f6 0xca4042832501ba 0x38dc3c54325822e) (w 0xa0440f88b90492 0x2bc17d896f1cf2 0x45c194808501ba 0x3740428da3064a)) (q (w 0x3762768782810b 0x45e27184e70fcd 0x393c3f289df0c49 0x129c4988e4d0b2e) (w 0xc9645181171cae 0xca63ee84ef10fd 0x1dca31bc0e51a4d 0x1e74320c78909de))) (q (q (w 0x104415d82b9064a 0xaee042857f07f2 0x104c38989271a61 0xf842c0870b11ae) (w 0x114c22586728e83 0xf8420a804f000e 0x247c1f084130e82 0x249c38588d70e1a)) (q (w 0x1742003c5810e26 0x235c2098ab71bd2 0x1e923a0c70b11fa 0x145455784bb1ce6) (w 0x165c25382f50c4a 0x26142c046258fca 0x11ac6a047af87c2 0x229e2f48be30912)))) (q (q (q (w 0x122423582ff14f9 0x17a445384ef1a9e 0x189461287af0652 0x393c1fc841118fa) (w 0xa2445184a713e2 0x395408b8e570af6 0x2de400342ff810a 0x1e2c0870b11fa)) (q (w 0xb844c48a7b04dd 0x160438a86110192 0x1ebe27788a08c4b 0x13bc40e48a78fc6) (w 0x28d2488c7d3121f 0xd8434484d702fe 0x3d42c08c7b0e2a 0x15cc48cc641122b))) (q (q (w 0x45c72b84a71c9a 0x1902490c9111146 0xc3c3a0496f935a 0x26163ce87828e83) (w 0x15cc45184a71231 0x244404281171cae 0x1a17fc08505fe 0x1be42094007930e)) (q (w 0xf842bd8641062a 0x1c2c47e88d70df3 0x129c17f8e4d0b02 0x21445181171cae) (w 0x244472486409233 0x395417f8e4d1232 0xc9449042ff810a 0x21420883f905fe))))) (q (q (q (q (w 0x395c25386f885ff 0x23f446b88a3022e 0x21417f85810e16 0xc944b78910864b) (w 0x41a17fc08505fe 0x137c44f4325818a 0x24fc43c46f99126 0xab418185d09233)) (q (w 0x135c26a85650a3e 0x104c20a836101be 0x24862bd88d711fa 0x355249fc7410fdd) (w 0x1a6c187824b19be 0x25be2c087150c22 0x12743d483b715d1 0x249c086841316f2))) (q (q (w 0x18cc48f88d711fa 0x1c2c38980e508a6 0x20fc57287150e1a 0x246c1f085811312) (w 0x277c59f81ea9237 0x1ed427487889343 0x43407780e50052 0x10041ff83a3020e)) (q (w 0x1c543198ce707c2 0x26ae2c0870d123e 0xabc09d84e91b31 0x31405f88331056) (w 0x16944d58e5b015e 0x398209dc08505fe 0x15742e149ab9086 0x1c3466f8002935b)))) (q (q (q (w 0xf842c08e151cba 0x97472940038496 0x25c46648a2f8aca 0x13a43d94a518332) (w 0x8a411a4a778f86 0x1604506870a846b 0x334c1b0808507c2 0x18da506c13b05fe)) (q (w 0x1c2c46b88c901de 0x247c1ff83a3066e 0x26241f085810e1a 0xcde042813b0956) (w 0x138c50680c50ff9 0x18de04283371abe 0x283640184e30ff9 0x21e453cc4e310fd))) (q (q (w 0x351c1fa86ea94f7 0x15cc63e8abd0ad2 0x92400388230b2e 0x1c54308894904d6) (w 0x5c40ab84c50b02 0x12ec28982ff1966 0x2142538989068e 0x197c3f749498276)) (q (w 0x235c38a86891292 0x21431b85810e16 0x1bac1fa8a7e8cbf 0x31f47298abd1a8e) (w 0x27c441185970ae6 0x13143cd80071972 0x4ec17f84a703a6 0xb5c36a4007810a)))))))) (q (q (q (q (q (q (q (w 0xd3c5d646d5839e 0x25262ca83890896 0x1a940408cab0daa 0x1d041258cdf1a96) (w 0x169405c80cb000e 0x12ac17f81a907c2 0x1c5430882c10276 0x18dc2c0870d123e)) (q (w 0x1e32f84c5010a 0x1c141308ae10039 0x32e44f88c7d157a 0x20242cb85731ca6) (w 0x16041f08797127e 0xbfc25381d30c6e 0x1e0232fc0850276 0x1c409824b0e2e))) (q (q (w 0x160438a86890cbe 0x32aa003c0850c6e 0xe2425f85950946 0x99c1a387b502ae) (w 0x1e646ab83fd12de 0x247c1f088bf1816 0x180c255824b0daa 0x165600180b90196)) (q (w 0x32ac4a4830f0229 0x1a9432985950102 0x32c6a586d50bf2 0x1a2425580030172) (w 0x1c3448f87150c22 0x92c69b8cdf11ae 0x29ec1f085810e16 0xb040038a0d1182)))) (q (q (q (w 0x6a404285a50c6e 0xd9a001c13b05fe 0x2ad40278d230d4e 0x119c1c588c90826) (w 0xb5416f893d1046 0x32cc0ab826f04d6 0x207440c84490746 0x262471283ff068e)) (q (w 0xc24a83e10b4a 0x247c38a86110582 0x1c2c47e88d70e1a 0x18dc31284c50b02) (w 0x314042813b094e 0x15cc48a87748007 0xc3f78dd31012 0x21431b813b094e))) (q (q (w 0xd3c3518d448007 0xbc16f83a31652 0x256462f83ff1c1e 0x1c5430886891312) (w 0x34dc66f870d123e 0xf842c0870b0496 0x4562718788800f 0x283446080c5000d)) (q (w 0xb0409d84ab0006 0x358a001c0850c6e 0x4ec00180851a02 0x1cd4152400785fe) (w 0x16ec2de89a10322 0x12fc2618df102aa 0xbe4157825702de 0x29cc4a744679ad6))))) (q (q (q (q (w 0x156c12c825b067e 0x107417d82851972 0x74c6b1816f0f36 0x396c0578ccd094e) (w 0x1c17f813b0006 0x235c4134007810a 0x333472d88c08b2b 0x4ec0018337015e)) (q (w 0xe042800705fe 0x1272003c4330eb1 0x345c083408599c2 0x10cc35b413b865a) (w 0x359c07588ee85ff 0xf22312c78b066f 0x305c29783691d0e 0x165c26c85c308e6))) (q (q (w 0x1f6231bcc330af6 0x197e00188551352 0x197e32f8433176d 0xcc2352c8ef020d) (w 0x2e3413545df8bbe 0x1d0612780e50e6b 0x348c6ab89771a71 0x1d042ef86030626)) (q (w 0x19aa2efc06500c6 0x1a92331cd230cc6 0x2faa352c3e901ca 0x180c691866305ae) (w 0x18c03285df02b2 0x41a2efc6a50476 0x58c33f4663919e 0x104a0b1cd3304de)))) (q (q (q (w 0x1a9c3328ce10876 0x23be0778414919f 0x10ee33288cf0876 0x2bcc348820d12b9) (w 0xf3421d420d8662 0x245621a8852919f 0x18dc3ac493f90be 0x18de2f382d505c2)) (q (w 0xc31b89e3099d 0x34e45d785108c6f 0x18cc4b388fd0dd2 0xc24189862b0c52) (w 0x14462ef8af3021a 0x217411d863710c6 0x10cc407882510b2 0x177e620851f0006))) (q (q (w 0x24fa288c23b0a21 0x197c00185df0866 0x27f41f687088bbf 0x7ac1b4859b0c6f) (w 0x15ec3e3814509a2 0x12ec4df820713e2 0x7aa49fc4a706aa 0x165c3f28c7d0c6e)) (q (w 0x24fc28f85111172 0x26fc25d82071162 0x229425389f106aa 0xc42f87c7108a) (w 0x10bc4404637903e 0xc42f8637127f 0x353a2efc65f0bbe 0x1fa231bc46f08fa)))))) (q (q (q (q (q (w 0x242c00185df148e 0xaac08345df8006 0x1df232fc0eb093a 0x3ac31c49498006) (w 0x23e24aec775129f 0x2c7a3abc5970eae 0x253c4a4496f8c0a 0x177c4a7864092ef)) (q (w 0x253e12482ac8bbf 0x1e2253ec3bd17a1 0xcc253fc0eb09de 0x348c29ac32d0a6a) (w 0x3ac53f87729527 0x2a662d789cc94ff 0x9a4292843b1aad 0x2e2c24d8c2f093a))) (q (q (w 0x248437488f500b2 0x18cc4b388d711fa 0x37c083862b0c52 0x25ec42e88631b06) (w 0x216442f88530566 0x66400184c5104a 0x9a4181894e8a4b 0x28443b482e11446)) (q (w 0x36b24a7c1990af6 0x2a860cc82b31ac2 0x37c075894f0f16 0x1e2a4a7c4810892) (w 0x253c2da4aaf8866 0xacc3c5494f8892 0x158406f80eb197e 0x235c47e8146956f)))) (q (q (q (w 0x284445c81070c52 0x26b42e18597156e 0xc7a0a3c1990af6 0xd440a441d983b2) (w 0x55c0398385038a 0xd84135874519a6 0x241c47a83cb07aa 0x1714458878b093a)) (q (w 0x235c37485f10b2e 0x378408386290c66 0x6644a781470866 0x1c220a3c5df0a4a) (w 0x18920a4c46f08fa 0x71218fc2690aa2 0x8740f5462598da 0xb54219831e929f))) (q (q (w 0x51e2ef8525028e 0x2a8255bca111ccd 0x18c455b8e6714d2 0x51e2ef81470cfa) (w 0x51c55bc4331101 0xc48585df0a4a 0x23f428f8058828f 0xd8436e84d511ae)) (q (w 0x290a292c677093a 0x51e0a3881f0006 0x3784570c5ed1421 0x18ac4b3831e95d3) (w 0x273445c431f820e 0x11d42e1893d0b12 0xc7a4e6c00310be 0x18a447e89cd05aa))))) (q (q (q (q (w 0x2014574878b1ace 0x494314431f95c2 0x1e2c18a8d67066e 0x2b8418f85e91172) (w 0x207c218880e824b 0x177c0018147024a 0x11bc23e8d6e824b 0x120424d875c828f)) (q (w 0x92409d431f8892 0x8ac604413b84d2 0x9bc0ab8333021a 0x8a453481b2866f) (w 0x26b4269871b12ca 0x6642bd831f0b86 0x1c4c49387150c66 0x165c5ca85c2863f))) (q (q (w 0x359c4bb82e1063e 0xcdc2c087150c66 0x18cc308869b0332 0xcda18fc5810e2a) (w 0x184418f897785aa 0x160438a869b0c66 0x8dc691431f8332 0xccc196843b135b)) (q (w 0x1c54385869b11ae 0x127461783cd0b02 0x10ee262894b0936 0x4ea18fc31f12b9) (w 0x32240a3413b85c2 0x55c0e282010b8a 0x23a41358e530a5e 0x9240a9856504ba)))) (q (q (q (w 0x7120a3c5970332 0x32240a9c2070402 0xab43a4877112e2 0x165c0cc857b028e) (w 0x37c02f877d12ee 0x66409d8107021a 0x18cc3088d670af6 0xc2c087150d36)) (q (w 0x25de0b886d0828f 0x51c4ae49cd894e 0x49418f857f0be2 0x23a456b41478bbe) (w 0x172c181851f09aa 0x15ec490854b119a 0x1d6218fc8fd11ae 0x189223dc47508f6))) (q (q (w 0x9ac38d8157078e 0x664124856511d2 0x55c734878e8c4b 0xc0c198822b038a) (w 0x37c02f8625055a 0x1c2c47e8107021a 0x184434d86331ace 0x15ec0cc85810e2a)) (q (w 0xd141a0871a8c4b 0x8d611a8cf691d3 0x1d243b882091cfd 0x24f42cb85e90b7e) (w 0x359c09d847b0c4a 0x1c5434d86330c22 0x6642bd80030b02 0x51c2ef812512ba))))))) (q (q (q (q (q (q (w 0x51e6ab81628277 0x58e16c82e50cd5 0xb6619689ad0665 0x2a4c16c81cd1aad) (w 0xcc216cc603039b 0x359c3bb42e5845e 0x4ec2c087150c66 0x66418f4125824a)) (q (w 0x11ee12682688277 0xc0c26d85651991 0x16446683610a3e 0x235c47e84150832) (w 0x388438a45bf8af6 0x2cea2efc0f10b02 0x2f142c0851f1a0a 0x236427d80f111fa))) (q (q (w 0x49227dcc7301e2 0x34dc30646259b1e 0x634628865307d2 0x9c68781f7057e) (w 0xa444918c5f042a 0x18cc30888d719ea 0x160438a870b0d12 0xa24160824b12b2)) (q (w 0x23ac09242bf81e2 0x1e2c218877c9243 0x24f60018d671247 0x18a446c87171245) (w 0x248e1258003127a 0x24f616f8d7d04dd 0x11a4670869d0dad 0x12741f3890500a2)))) (q (q (q (w 0x105420c849b185e 0xa4438b89230f02 0x259c46c88d70dd2 0x248431586290c66) (w 0x3c426280030b4a 0x496092824b0c4a 0x242a34ec30d0ec9 0x4960018625024a)) (q (w 0x2a0c30186550009 0x18962408e2c800b 0x220432ac79d0f01 0x7419f46d7885e) (w 0xd741ac839d0032 0x30403182d8920b 0x1e743be49218166 0x1b5e00186d710be))) (q (q (w 0x30bc467c8cf0399 0xb0440e849b093a 0x23f44938b790276 0x1c2c389869b11ae) (w 0x248e26285810e2a 0x19941f385910dfd 0x30bc24e81cd079a 0x22c409d86910dba)) (q (w 0x248c40f88a5108a 0x1a6c467413b8dae 0x23f45bc88d70e2a 0x1c4c4938c2f0e16) (w 0x126c24e87890ef2 0x1c4c49384c50f3a 0x36ac08548cf8b02 0x1a443148921039a))))) (q (q (q (q (w 0x2a62490c0b30182 0x235c47e878b01d6 0x211445887e91242 0x49409d88cf114a) (w 0x3bc16c413b8dae 0x1ba216cc0b30182 0x29f236bc08d0c3e 0x42c20c805900c6)) (q (w 0x248e6cd8804919f 0xfb4509413b8276 0x281454c878a92bb 0x328c34487330d0e) (w 0x2eea2efc5df01e2 0x13ea29fc4270a7e 0x177c40284fb861e 0x2a84508413b8276))) (q (q (w 0x26b6219813a8bbf 0x1cec0e48d190f9d 0x1b740858a4f00be 0xc7c06f86910c52) (w 0x6642ef885d10a6 0x203c3d382b315c2 0x4ec2b68003135a 0x158c52f84168f9f)) (q (w 0xc48a4a5f87be 0x16429e8bda94d3 0x235c05980c1119e 0x5640db453d91fa) (w 0x83434a8d230cba 0x3bc08182d90c06 0x248418f817f0a7a 0x304262823b14d2)))) (q (q (q (w 0x2164412880f0166 0x26b4001885d0fb2 0x40e3e781250276 0x328c6358685088d) (w 0x40c0acc0f1061e 0x83600189088207 0xccc19683091731 0x40c106813a85b3)) (q (w 0x4ee21787808207 0x12043ab8c1f0c49 0x355c425420d8b2e 0x180c31d823f1722) (w 0xc7e2c087150d36 0x106229ec11b0039 0x6a418f86258092 0x19762c0870b11ae))) (q (q (w 0x2964342c2df1a79 0x8ec031884b1626 0x42c09d865d0fba 0x21ec41680b30182) (w 0x22042c087150c66 0x10bc5198125085e 0x4ec217887e8277 0x212c3428b128277)) (q (w 0x189452c831f0476 0x216441280eb1826 0x1c2c46b87150c66 0x21743be885f0b02) (w 0x2cc06080030276 0x393445c413b824a 0x241c024831e8cbb 0x6a43c7831f9826)))))) (q (q (q (q (q (w 0x22b405980c10cba 0x1c2c46b87150c66 0x22e442688b50b02 0x2f4232ec103024a) (w 0x2f46124685879a 0x1c54319831e8f9f 0xc7e2c0870b11ae 0x1d22467cd0f18a1)) (q (w 0x3043e781a9063e 0x1d9c3aa87630166 0x146a3aac0bd0ed2 0x2dbc17a8c8902a6) (w 0x103c4a3837906a2 0x297c0a9c4810b2e 0x18cc2b9810b00be 0x160438588d70e2a))) (q (q (w 0x1a16024868486a3 0x1204207838302a5 0x34ec2eb84d282a7 0x37c0a985670ac6) (w 0xd4410681990ae6 0xc7c3e143518332 0xd443d087bd0ee2 0x1a14483431f8352)) (q (w 0x249c38588d7093a 0x42c32083518e26 0x1c5431980b30182 0x2db2320ca7f0b02) (w 0x241c5328c2f076e 0x1e24075849d13aa 0x131418f86410fce 0x18cc05980c1015e)))) (q (q (q (w 0x249c38588d70e2a 0x4ec3aa85810e26 0x228a18fc65d024a 0x120420a83df128e) (w 0x19062c0870b11ae 0xa4440e83510eed 0x15441ef815302fe 0x42c02f841512fe)) (q (w 0x1c543198689098a 0x37fc2c0870b11ae 0xc7c15b8dff0c82 0x1d5405980c1015e) (w 0xc7e32e81250276 0xd042eb893b1a75 0xfbc38d84d306de 0x6640a985670ac6))) (q (q (w 0x54e3e3820d0ae6 0x54c3f48501165d 0x22c424080af0822 0x19740928755063e) (w 0x18ec024890682a7 0x18a411d8a050216 0x258c66d87430d0e 0x92c3c5830d180e)) (q (w 0x22c40a9881f01e2 0x2cc060831f108a 0x38fa0a9c13b024a 0x42c24e8c2f0092) (w 0x3ac48389d50936 0x18cc46b89270efa 0x160438a870b0e26 0x209442c885f10ba))))) (q (q (q (q (w 0x30400185a502a6 0x10cc09dc13b024a 0xe3c1c9849282a7 0x385c4d48854841b) (w 0x1f6448a849505fa 0x1e9c2b684111422 0x49405e87590bce 0xc09d810310c6)) (q (w 0xb5434e413b82a6 0x1c5c3be42fd9cf2 0x258218fc24b0006 0x42c483849d0092) (w 0x1a1c3188a05124e 0x203c17e8853063e 0x1d643be80eb0276 0x1314001815310c6))) (q (q (w 0x2cc06080bd0206 0x31f44ae413b824a 0x20ac253894713e2 0xc3fa8125015e) (w 0x4ec40281031012 0x284c63f882a82a7 0x1fd40a9846f08fa 0x201408188090006)) (q (w 0xc3fa84330276 0xf9c20a41038276 0xbf61f48d0882a7 0xc6e18d818113ed) (w 0x23342e88a570825 0xd4607b8b48863f 0x15ba249cac10f01 0x14b408345018496)))) (q (q (q (w 0x41c54e8c5e8adf 0x197605e86348c83 0x2992342c24b01e2 0x235c27f469d81e2) (w 0xfb42b444ff91b2 0x94c04c8c9a8e2f 0x1d560ed8a9684a7 0x197612582e10cb9)) (q (w 0x136a320c0f10c81 0x67e299819f06e6 0x359a1b9c39d0685 0x1eea26dc30d0de6) (w 0x116c24f46f3891a 0x1e86116833088b7 0x3d44798223088d 0x1c5c6b640f5863a))) (q (q (w 0x88e2cb857704ae 0x85c1de846106cd 0x2ad414684130996 0xc3c07b88cd0ba2) (w 0x13fc50440f799c6 0x235c47e80f6851b 0x1e8207bcc7311b2 0x2bc4a344478626)) (q (w 0x2bc09287e088c3 0x157c2c489470cb6 0x249c24d84490b86 0x1604385871311fa) (w 0x45c44c412584ca 0x2d4c19944cb8206 0x1c2c34d86330f9a 0x196e2c080f10e2a))))))))) (q (q (q (q (q (q (q (q (w 0x88c1f684b5081d 0x25c45828d6d04f2 0x132c32d881d0aee 0x1f0c208875711f2) (w 0x228c16a88b50fce 0x15dc32d881c8447 0x288c5f183030792 0x88c224846f08fa)) (q (w 0x88e16a88b50fce 0x348c56f86a907ad 0x249c196849d185e 0x8e434d88d711fa) (w 0x1c5438587130466 0x228416a85811096 0x1f82111c2230fce 0x134a11cc103022e))) (q (q (w 0x15cc2988d030442 0x277c08b8e57094e 0x1fb42cb87930472 0x10ec72b42219146) (w 0x1f543f18221022e 0x88611182d509de 0x2f8c08b8c7f1cad 0x24d42e1851308de)) (q (w 0x2f8a111c8b50b2e 0x26842cc81450a66 0x40c5cb87c30b86 0x81c4f880f7103a) (w 0xd5425384bb1916 0x228c11181171cae 0x31f431b40f78442 0x165c72b85c3094e)))) (q (q (q (w 0x228c2778e4d022e 0x353a111c0f70442 0x15542cc8c3b033e 0x1e4c2e184b91342) (w 0x4943e88b97094e 0x12ec645820713e2 0x45c72b8355094e 0x88407b822309de)) (q (w 0x351207bc3291146 0x496199832d046e 0x11a2110c3d108b5 0x194501422398ae) (w 0x9e60328b208473 0x12721e4c0650c25 0xf5e47e88d715be 0x104c20a804f0ce5))) (q (q (w 0x15a413a8946809f 0xfb400c83428877 0x392c2dc843b07de 0x40c4f884bb18fa) (w 0x165c25385731916 0x45c2f88e5706aa 0x228c24a80f70afe 0x113c58f40f79c9e)) (q (w 0x377a21dc49d0936 0x199409281630616 0x318a0b1c221024b 0x2cc302422181e2) (w 0x113c5ba445b8182 0x126c6178419076e 0x58a227c025093a 0xd541c241638c46))))) (q (q (q (q (w 0x113c1f4800a88d3 0x105420c80250092 0x113e65d810b020e 0x235c14888cf0215) (w 0x1c2c18586890c66 0x316c06080b30e2a 0x3c412582bf0b02 0xb0440b87fd057f)) (q (w 0x251c1ef8c4e896b 0x41c24084c7015e 0x18cc46b87670522 0x1c54385865d0d12) (w 0x22342c080f10496 0x138c26f8803103a 0x3dc0d48103096a 0x8ac1868742896b))) (q (q (w 0x235c493844e8973 0x1c5438587130c66 0x113e45080f10b02 0x19642c08b1f1839) (w 0xc2c028818d07ce 0x336c3e68419082a 0x1d0a0c6c0f111ae 0x1b7424e85471792)) (q (w 0x131407b81a9031a 0x26ac22784e91112 0x113e13280030b4a 0x235c3e684c70831) (w 0x41c4f0849a898f 0x131c265c6290dba 0x26fc2b1835501e2 0x132a263c0f702de)))) (q (q (q (w 0x225444c80f1031a 0xd544df8563098e 0x3dc227816f0352 0x3dc227816f1916) (w 0x20cc1aa8d62831b 0x3dc25a818d1182 0x138c3b3418d8582 0x2bc4f2444f8ec2)) (q (w 0x12d62ae8c0f0b8a 0x131e0a78155137d 0x191c55d88390c01 0x93412780ef02ca) (w 0x41c49e826f0422 0x2f4425832d04d2 0x1844319869b05c2 0x303a265c5810e2a))) (q (q (w 0x132c227848101ae 0x6a40108171137e 0xd542338a0d1086 0x14ce07b818d1356) (w 0x2f42658e1b0219 0x1c54308863305c2 0x118413544cb8b02 0x1052230c2490ace)) (q (w 0x15a469d83df01be 0x16e62cb857712e2 0x15642af8b7f0559 0xc0c2e7878e8c47) (w 0xb542a685c30366 0x2bc19b8d6704d6 0x6ce2308623128e 0x2bc4a383df0829)))))) (q (q (q (q (q (w 0x6cc19bc0df020e 0x6ec23085b90be2 0x12542bf89bf02ae 0x1c5430886330d36) (w 0x160438588fd11ae 0x132c2278481098e 0x6341aa8467141a 0x145407b81a91086)) (q (w 0x330c0e244619356 0x37c02f8197055a 0x344083810d068a 0x159425b8c0f015e) (w 0x160438a86330aae 0x4fc0c881b28b73 0x12542bf81a30be2 0x1c5430886330d36))) (q (q (w 0x131c2c0870b11fa 0x26fc0ab84610a2a 0x132c22784810b72 0x283429981a91086) (w 0x26ac0c6835508ce 0x1c54319833701ee 0x12042c0870b11ae 0x119c50684cb089e)) (q (w 0x210c0c689ab06aa 0x12d20d1c0f70352 0x68c25d84c302ae 0x1844265844f0902) (w 0x119c50685810e2a 0x6a44d5884306aa 0x277a0d1c18d01ee 0xabc67581c3043a)))) (q (q (q (w 0x2c4c2a387888367 0x294441785250f3a 0x37c18181b302ce 0xabc12b8d3f1992) (w 0x68c0cc8a770206 0x40a0c6c0f7031a 0x6340d9cc8b02de 0x1a9207bc0f70346)) (q (w 0xd9420c418d8166 0xfa452941a381de 0x118607b8a78866f 0x1182233c24d0da9) (w 0x10bc43c4461885e 0x3942230c46101ee 0x2e7c38544b581ee 0xabc2bd8d0c8a4b))) (q (q (w 0x10bc25a45338332 0x6cc07b8328896b 0x3de21784b508c2 0x3c40d28c6b0b5d) (w 0x6ce1818cc8834b 0x229c274843d1111 0x176c26a43299142 0x10b4435446197be)) (q (w 0x12d419488a4896b 0xca640c886b112a 0xca619484e31141 0x269a2d7c0db15d5) (w 0x22922dcc70d11be 0xca64358329085a 0x33422e7c3150ba1 0x6044d145db8a0a))))) (q (q (q (q (w 0x188e28189a68303 0x15220f2c30d03c9 0x13a443746379b66 0x13a4433465990ce) (w 0x15441278d748cb7 0x1fd400187f68cbb 0x3dc00186b68ce7 0x12f4102803c8d53)) (q (w 0x2e740018c16840b 0x43401484028dab 0x247c37486330186 0xdc466547438dbe) (w 0x9408347578a5e 0x2cac30287a18216 0x1a4434a88d90e22 0x232c3218a348f77))) (q (q (w 0x1272021c043008e 0x18a436e810b0112 0x190e19880f119b6 0x190a3dec047198d) (w 0x2d8c5414327864e 0x165c2f8464396e2 0x2c423e3c5c70b8a 0xa419d47cd8ada)) (q (w 0x43420183ff008a 0x8c435d47cf820e 0x315433847d5845e 0x48a338cb130b02) (w 0x1e840858251008e 0x18cc338828f0526 0x160438a86891656 0x1ff64868b468247)))) (q (q (q (w 0x117435b83eb003d 0x203a00fc44908aa 0x12a1f5c8110006 0x17bc2c3483985c2) (w 0x229e4bd88609087 0x321a080c09f0201 0x188c26148cd8566 0x9bc13481570a9a)) (q (w 0x118c4a2462385c6 0xc07b8852919f 0x24261718a6e91f3 0x135a486cbb90fb5) (w 0xdb4490c15102aa 0x19ca49ac7ab0af2 0xe724a2c7f701ee 0x1dea1cec47908da))) (q (q (w 0x1aa449a495d862a 0x25fe182832c92c3 0x250205cc0b91001 0x12f428e8155029e) (w 0x5560aa814f03ba 0x1eda18bc3171725 0x4400d84e312c2 0x6c0088847002e)) (q (w 0x13a44234801802e 0x1ecc40081549283 0x6c008884709d2 0x1cc1234801802e) (w 0xbfa4b0c1c71c06 0x5c00d80110006 0x7744b042ff9002 0x53e0f08151029e))))))) (q (q (q (q (q (q (w 0x20020eec2ff1269 0x23743b841e18866 0x1bac38281e10f4e 0x6c0a782b3056a) (w 0x53e40080170022 0x1edc3d981dd02a9 0x53c35984e509d6 0x4600b80110036)) (q (w 0x23ba00bcac9189d 0x2cc232860307ce 0x1aac06080c5017a 0x5561738d44829f) (w 0x12fc38281571a15 0x362c4fd86eb1ac6 0xd1427184e90df6 0xe541a0833f0732))) (q (q (w 0x1dea0eec0110722 0x112437580c5167a 0x25f42e18a110e0a 0x1adc0ee87090bce) (w 0xb5411d86b3084a 0xe542ba832d0662 0x165c00883990722 0x10b42c0884683bb)) (q (w 0x77434a898103c3 0xbfe4ec89fa83bb 0xb8c382801f0935 0x1c4c34d8927065a) (w 0x4419f85810e2a 0xe441ca84291962 0x77435e80110732 0x1dc6216870883bb)))) (q (q (q (w 0xe441cc839503ba 0xc343bd41dd8022 0x2ccc5f247a783ba 0xc1c188866d1296) (w 0x1abc00f87910ef6 0x32c40ee833f066a 0x10a41cc8391072a 0x211c21286b70022)) (q (w 0x1ece12b8a40803f 0x1ecc35e842d003d 0xd141a187a70dd6 0x13a417f401f8022) (w 0x1274599899e85ff 0x1a6c3088927127a 0x3142c087150e26 0xcd435784250d6e))) (q (q (w 0xe441ca84291962 0xc1c00f87050732 0x774008877b0622 0xe641c883950ee2) (w 0x3a43bd401f8022 0x1a6c19882370246 0x1abc18781e10e2a 0x211c00f86d9066a)) (q (w 0x138c6c541dd885a 0xd04589823b0d66 0x7c36c895d0022 0x774375842d108e) (w 0x2d40618602803f 0x1344112853683bb 0x39431d41e189ae 0x1abe2198940866b))))) (q (q (q (q (w 0x211c4fd86a913b1 0xcfc1a284330d5e 0xe541cc801f173a 0x211a357c0110722) (w 0x1b5419f834505fe 0xe541c88399003e 0x2a0465846d98022 0x1af435b86d9086a)) (q (w 0xe6400f86af0daa 0x1abe00883950722 0x2bc05f8d811add 0x135c07881951572) (w 0x1bec6c5856d0dd6 0x276422a86b509ba 0x1b5465883e10d7a 0xad421984350d6e))) (q (q (w 0x2e741a0833f068a 0xe441ca8399003e 0x1ad635787050022 0x1ad442386a905fd) (w 0x7c5ce833f068a 0x441c883950732 0x1aa62b68bf085ff 0x15b45f887b303c1)) (q (w 0x1c244fd86fb13b2 0x1acc27784eb09ca 0xd14357870505fe 0xe541a0833f0732) (w 0xbfe00883430722 0x1c5a1a1c54d1349 0xd41c243918b3a 0x12ec10383a902f2)))) (q (q (q (w 0x3514198439993b2 0x2cc2fc46af9732 0x2f8c00982fe8bf3 0xf8400b88d48d67) (w 0x1ad60628dfc802f 0xba42d889b51645 0x1b6646f8d5a8d7b 0x1bee37486df0c22)) (q (w 0x1d0236cc9670db1 0x22ea384c0b302ba 0x58a38bc00308aa 0x18c431986990dd2) (w 0x17ba0b1cdc5020e 0x109443145418a82 0x7ec0fa884a8ee3 0x1dee253871883f7))) (q (q (w 0xe123d3c2dd0301 0x24223d9c36f00d6 0xc2c33847b78496 0x3bc6b282408ce3) (w 0x19ac30686030cde 0x2006199832d0422 0x1c3430888df0c45 0x17dc36f46238e2a)) (q (w 0xe943da45f78dd2 0x4c42018b8900c6 0x25e40838279021a 0xe9605f86310c7a) (w 0x23be0f881ef04dd 0x129c5d381bd0f99 0x1f362768890837b 0x121a49acd3d0661)))))) (q (q (q (q (q (w 0x10b43fb848781d6 0xfe421b877508aa 0x2a6c5394437892a 0x15e40e989250e0a) (w 0x28342538cb919de 0x1062492c82b1caa 0x3c446b8d0714c6 0x25065f48a3a8833)) (q (w 0x19ca4aeccdb1411 0x25864038433085a 0x39ba28dc38f0a35 0x60c296499f88aa) (w 0x60e2a88ae701da 0x2512296c61b0215 0x162c4d2461b924a 0x268e0fe8a50924b))) (q (q (w 0x26e24d2c8bf1299 0x1492494cc851252 0xc74074858118b2 0x258430d88048a4b) (w 0xb4350461b8b4a 0x159c14f8420805b 0x26a64a58aca8843 0x15f412f80fb0551)) (q (w 0xfbc068840e935b 0x115424340d186aa 0x121e2c7894c881f 0x48a2eec59d0bb9) (w 0xc4468a49b583e2 0x27865c383310666 0x178466e822913a1 0x8a429b45e18b2e)))) (q (q (q (w 0x74e25381d293a3 0x1ada2fcc0c10bf1 0x279604f803300a6 0x253e16381ff129d) (w 0x9c4ac49fb8382 0x37e2309c6130182 0x2962504c0e101ce 0x1802509c0e101ce)) (q (w 0x1ed2519c311060e 0xe8e20083ff0746 0x28ee42480f71049 0x294e2bd836f1a69) (w 0x134a4e0c3f51381 0xa0414b897113a2 0x295e12b857b1a42 0x95c140829b0159))) (q (q (w 0x51411482ac815b 0x295a0a2c57b033a 0x1c6415683c7058e 0x6c12b84a70af6) (w 0xfcc1f7855f03be 0xa02114c0a70142 0xa5e12b82c7052e 0x12fc25e83ab0a39)) (q (w 0x2be417982770537 0x157c0ef84a71a42 0xb1e05383f307de 0xb1c14b822909a5) (w 0x8a6253857b0142 0x28e438c896509a5 0x129c12b82290ad2 0x77c0f1801b0af6))))) (q (q (q (q (w 0x2be413d829a852f 0xb3414b80ad013e 0x15a4168859b0592 0x129c2bd81df0452) (w 0x31f42d140ad84ae 0xba43ac4229872e 0x16741bc81e0852f 0x2842b48229003a)) (q (w 0x12f41d58209050a 0x7ac0b98931097e 0x95c253857b033a 0x2742114c0ad0036) (w 0x28415685690bb2 0x1c641e38257013e 0x15ec253822909a6 0x12f410482848537))) (q (q (w 0x166400e42c782e6 0xde44ec42cd93e2 0xb342d1839305a3 0x1f940a280a70ad2) (w 0xf1c14d82c703d6 0x2b4114871909a6 0x95c253857b0036 0x7840d083948037)) (q (w 0x15ec7258df709ae 0x2b600d8257094e 0x1b9a114c4a714a5 0x6c11486b70576) (w 0xa6e2538e4b055e 0x2b2008c0110f85 0xd02056c0110536 0x5440d0829b9c96)))) (q (q (q (w 0x129c2bd84d309a2 0x277c6c841518036 0x165c2988971088a 0x129c49880ad1482) (w 0x2e12056c15104ae 0x14744ec84bd14a6 0x28e42b483f70726 0x6c12b84a70af6)) (q (w 0x294c19f40ad815a 0x5cc16384bf0076 0x54600d8257094e 0x8a41a0839503c1) (w 0x2b400d84a70af6 0x2b62538e4b02a2 0x51438c805b0535 0x95c25380ad033a))) (q (q (w 0xcfa056c0110036 0x5dc114c4bf0da2 0x134c26881a10682 0x2b4263801b094e) (w 0xbfc36d429b8af6 0x8a611481770577 0x5cc1638409097d 0x25942ec89710ad2)) (q (w 0x1c6402d8145055a 0x95c25382290342 0x15ec05684c70036 0xdd469a40ad8536) (w 0xbcc28e41458af6 0x2e141ad8285097a 0xee253833f0076 0x12fc0bb801f0db5)))))))) (q (q (q (q (q (q (w 0x6740a881eb0076 0x95c2bd84d71242 0x129c05681450036 0x287a00dc0ad06da) (w 0x1ca4591403b87e2 0x168c1cb8536815b 0x8c411b81d8828b 0x6860b984c082a3)) (q (w 0xa6e29783910031 0x95c55287d715b1 0x33c06a82ba858f 0x1f6400187da819f) (w 0xb3602d84d681ab 0x32614e80c911d9 0x21c214ec9050975 0x32ca19fc85f0006))) (q (q (w 0x129c482829d193e 0x25940f185a2853b 0x1c5434486ce83c7 0x394a1adc70b11ae) (w 0xa421bac55d0b3e 0x16aa1c8c28f1b0a 0xcae173832b03ea 0xa4a1d5c7c10801)) (q (w 0x10261f080f1140e 0x6f208bc1171cad 0xbb406441bd898a 0xb1e6a682c68193) (w 0x32ba260c0b30e81 0x7543ea439f873e 0x134605f88ce83ab 0x190a09ec1d50279)))) (q (q (q (w 0x13bc45941d596be 0x138c44e455f8fd6 0x45608a87848b33 0x13e427b8e5f1031) (w 0x167e062880689ef 0x294c1a080a51991 0x334c7068199046a 0x188a052c011094e)) (q (w 0x16ae2c080c51a02 0x395400d8e5b1221 0x45c001855f0b56 0x140c40541179146) (w 0xd1c1fd8c6f0db2 0x22ca1fdc2e311be 0x209c410455f8b32 0x157c38588d70036))) (q (q (w 0x2b422ccc003106e 0x1c5431985990b3e 0x29c22ccc0030b02 0x2624257865d01de) (w 0xb8c062826f04d2 0x1c3438a8611130e 0x20ca257c5990b02 0x26ac06f80f11a7e)) (q (w 0x1c2c46b882b1192 0x16ae25781170b02 0x33345458d5d019d 0x23040b78d6b055e) (w 0x1766008844f141a 0x3c42ec801b1bfd 0x1c3448f8599099a 0x16ac08b84af0b02))))) (q (q (q (q (w 0x97c65c82ba822f 0x3ac08b87748b33 0xb208bc4af14e2 0xb61fe83ff16be) (w 0x1c32257c2e70245 0x444b845ab9522 0x188e00188548bb3 0x25cc560464390ce)) (q (w 0x148448b46b7935e 0x42c0768d968d9f 0x8dc09146d9821a 0x1b9e17689028db7) (w 0x325238cc357097d 0x1052310c30f0c42 0x2d3c544472981e2 0x333c0aa83308e83))) (q (q (w 0x24dc47581dd1732 0x215a0aac6330d36 0x226a3e0c00301ee 0xc42b87c10862) (w 0x12fa3e1c42910d2 0xd760b8835d181e 0x1f563f580f70fb1 0x2242405c9011175)) (q (w 0xe4c1fb482789d6 0x158c63b89d9001e 0x1a2434d81aa91d7 0x18cc37483d68357) (w 0x1ba444548ed8c52 0x335c403488b8da6 0x22dc1d1863b1546 0xc0c20085810052)))) (q (q (q (w 0x1cc45c085d10a9a 0x1afc3858a29140a 0xf5c1db83b9079e 0x18441f08849093a) (w 0x335c3f543cf9116 0x22dc55185df100e 0x153420085810f52 0x227463385cb0606)) (q (w 0x28a445f83b7077a 0x247c46b88fd1302 0xf3c36f86dd0dc2 0xef61f0888b0c22) (w 0x10d41e7c117116d 0x33407287b487af 0x1c442008325126e 0xf843498695123e))) (q (q (w 0x2c7c48f86ca8b97 0x3340728a030746 0x213c1f08325126e 0x30dc28b89d881cb) (w 0x18ac48f8401068e 0xb5469081eb01ca 0x2b9422985cb1646 0x12ac1f083f90822)) (q (w 0xd4c61b40e5894e 0x28e42ce8d490a2e 0xb2a365c56b0f96 0x167c19280e50c62) (w 0x160c410801b100e 0x212445480eb0476 0x14c436588b30f96 0xf5c44183cf1882)))))) (q (q (q (q (w 0x22ca072c7eb0f1a 0x1fac072889109d6 0x3c4674829281cb 0xf3c1678821030a) (w 0xf3c1678821158a 0xa4c2cf8a208527 0x39444e84e5152a 0x3963f583cf0b92)) (q (w 0x1b3406683391451 0x23b406642938c56 0x34e41d182d7129a 0xa4c4b3891f1aea) (w 0x114c07785cb088e 0x2b94427883f0d4a 0x22a4403859f07c2 0xa4e1eb88831092))) (q (q (w 0x1a6416a8ac10f19 0x20fc0578d890502 0xa4c1588257159e 0x22ec3f588a909c2) (w 0xf3c1eb888301ca 0x280c5d986c88527 0x1bc42cf883f0802 0x15fc1f0884909e2)) (q (w 0x2274448801b079e 0x1ed40108c748597 0x114c07782cb068e 0x1444572883f0d4a) (w 0x6c28f88070b3e 0x22a44488c41094e 0x1fac1e783e11092 0x22ec4108293113a)))) (w 0xb2e1eb888301ca 0x1a9447683bd0219 0x220c41f80ef01be 0x3a387ae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,36997716954740925359774937684648262051865944965124),(3,136899667329052),(4,1148557009911996597),(5,207993875794555023565875363844),(8,163),(9,119860593524869),(11,3210116313280722427957),(12,119860593524871),(13,127008962437301),(14,119860593524883),(15,968354193227153521),(22,63145226128563981892316692146670911564),(24,128450877253388956818538501),(27,98967322140813),(28,846777897163571333),(29,9335160511064878801074),(30,8707894651362471149736),(31,1135033011521355909),(33,391843406231445511),(37,572010483016966175),(39,846783027168961058541601931340),(44,14094852773213029195798),(60,1013406683718885509),(64,224307217989731),(66,12987976057451650277382),(67,959367338091946117),(75,10330555025432120459270),(78,837766848812695697),(82,76775312972716488426594436),(84,100067639189659),(86,508939745993342984),(91,7896165820435117408342),(92,14647097636781151133702),(93,1823994134915096582),(99,382840057213919282),(100,68725181423645),(102,153937332477957),(103,99516339626118),(104,1031445275242373267),(106,1139528367697362984),(110,125352446074910),(114,9408974477065267634261),(121,3210116308882340331542),(122,69824827285535),(123,139102516093015),(124,212945636025492529259076435972),(128,117657878831238),(129,139103724535895),(130,3394583760612337287176),(136,936862535100989575),(137,85837127803408787481796628),(138,15436029982),(139,8120885333),(140,991299),(141,9224371956933029240979),(145,36573917050357822918066198),(146,6490650879657268016648745268994077),(153,235853633560605),(155,1121527164602957921),(157,1139537711398051893),(158,2271892346101135253292024943034417),(159,77380587539282836839481501),(162,9372081034555299414190),(163,8194856082979735404881305390972934),(164,9335169515514951745656),(165,16913375373),(166,4612122914324513988628),(167,8215222669483448878810431394062357),(168,311995045965313444841175523358),(169,188022595969046),(170,8782592875430738974736639282569257),(172,69824827285557),(177,18777495630924891535775941161186934804),(178,10773348923201055662084),(188,810742502202318980),(189,5152348607824438992527745109786772),(190,1026919682631049348),(192,2150098843603716459575852614696964),(193,45633423876103),(198,5838905363),(199,10847144912193109417990),(207,9076838540037728886919),(208,8449626711987857039533),(209,188023401275399),(210,69825901289527),(211,1035927981732978822),(213,130868507639794965915443237),(217,8523224525002509697087),(220,125356540223542),(222,1121527164602982526),(223,6936791021115222950025),(230,14906410433264648798261),(233,1139537714687090857),(234,14611532850166615474222),(235,34088887173140),(236,311992928758686608703401328670),(238,1824004582758588422),(240,9372054001961546662086),(241,9372081034555299676359),(242,391843407372476424),(243,127008962699430),(244,1711437685778645052),(245,102266259734690),(253,8121065517),(258,8707894651362471116941),(261,15906668685),(262,123160269340877),(272,1261055728110968861),(273,2515281262251981731506388558430236),(276,69219342060625074274320518),(282,9371986446865275478185),(284,15089828501748629823497),(297,30238650310675),(298,262462330902642123870004674578),(305,837769598330101906),(316,153934379589637),(326,436899747228737567),(329,76169078900725529734471765),(331,954848891298807869),(333,5172623587672345500868573914349703),(334,4685803660875844981924644397580420),(337,855785096552431766),(339,96723142196017547772608572),(341,2892057),(349,9798992004),(351,36573769570983024439762984),(352,1491011),(353,11252991316006586122306),(355,9076626847213997441172),(357,76168525300231739630329910),(358,9076838540034977226887),(359,140754199961781),(360,1135033015347019975),(364,14906410433264178659369),(370,175926021578769),(375,307041168527758110209454997532),(378,1139514621251829917),(382,188022327271443),(383,80273342496881),(395,1720444884026351671),(396,210015244214303),(397,11437553313092724973609),(399,7748727293939270622022412823879742),(402,153937332576278),(403,436896996771946513),(404,7181353014),(405,14020966716627682312237),(410,215421515587522926698720968708),(411,22951944211),(412,262474421489161483201370275844),(413,32039670540121858879045636),(414,1121500773102297223),(415,1139547059529613432),(416,896305396087570564),(417,563016480049299507),(418,124804368744580),(420,1878069770868924493),(422,1459212463857246212),(423,1459221259950268420),(424,11437373169107428777991),(429,13909236874982629384199),(430,8449599694786327117957),(431,1026937276964839556),(435,1468229558850871302),(441,65894242622850078675615876),(442,9408970008103478436002),(443,9150598491985956544632),(445,1062975419496824969),(446,436899747228958775),(454,15053020595190753755202),(456,767611684168060962188527058950),(458,932334193106534532),(460,623990999141824737876567720101),(461,69827377684535),(462,1013431426018992285),(463,2515281262251981731508037960089628),(465,5111620344562569353169978796900372),(466,129660983916861619886694429),(469,25692699239116721896062996),(470,1026937276494618756),(472,9224493560170953719986),(473,1139536613564719249),(479,9335083926778918805640),(480,100061397041175),(482,139653278580777),(484,153935184994309),(487,1135043453861421141),(489,1585335794821341201),(491,1135030809477701717),(501,1139528367697477686),(507,981902380739747986),(509,126038965866607537734197269),(516,3210116313280856645670),(519,563003285574426655),(524,15238118617401183100983),(525,136904230830164),(526,819740899793092629),(528,74357129229051205103542439),(531,69826371051575),(539,7896017180206601773108),(541,123323420617485105863606301),(542,1040457422433869993),(545,122608030015634),(546,117661972979867),(547,175930383654953),(551,126454307168284),(552,2535563671855448907461402672087084),(557,1842008535035191302),(560,77077544364577448055324822),(563,762601289780520574314646487046),(564,1031441426616467592),(573,1387141674538803220),(579,2535605765745977991584529250631724),(585,1441275034584481852),(588,1842034377115516977),(592,8120336392),(594,9408969982265559056532),(596,15436906723),(599,309521583738395426548101865494),(602,16710983766),(604,97312617979935),(608,47832312872979),(611,15369674915),(613,4464562473632761446429),(614,1531292598621872157),(615,32988570238996),(616,562997787881611286),(618,130857387475110),(620,1148557009912176828),(621,47832447049748),(635,1878101112252096594),(637,1040401341031833655),(638,2251609936497483573855380341899308),(639,227054990057503),(640,11363649245956488470569),(645,114852565098902885036040252),(647,13429734148748914294828),(653,130307430408364),(654,138554371571884),(658,69827108986911),(660,572024228724490271),(661,508960090381336593),(662,8120352776),(665,1040435979809628329),(666,14906410425567597281333),(667,139654017433774),(669,8195039380925048233427537897537589),(670,75566055071188231870718099),(671,69826572378167),(672,5213208209385071387619652642554004),(673,9194905620),(681,1927607717301207090),(687,138553901154425),(693,1148554809681158351),(695,247725469846388756),(705,391859900516794399),(713,436899747228983351),(714,227054990303287),(716,8523427186985808502918),(719,1135006070466060309),(721,1144052860663316666),(725,13909408032113662918716),(727,8449568153646822473861),(729,9445881522749001547966),(730,53332488142868),(731,14361747479),(732,1697925787183579189),(735,1022608294705032921026428330006),(742,519972560624353408205520308518363897192492),(743,210015244632095),(745,123151745278007),(748,140200551833772),(749,4686036006804833181781),(750,77380661402825826122817742),(751,1121523313090568342),(752,77380661434359819607441570),(753,571991241563480084),(754,5172633490890096238072543470485671),(757,3456759802610970293228846919682433648594952196),(762,15790975927630359339028),(763,1589824000480419869),(764,1769950940997263366),(765,1396146124611698710),(766,176477455425558),(767,15385147558008749203476),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,76171514145718916993065096),(772,27917795388),(773,18791604246),(774,1769972931565568044),(775,1535796199658586172),(776,3547445),(777,1261074419808641029),(779,3318025),(780,3318029),(781,16980017204),(782,3481873),(783,3547409),(784,572024230267813943),(785,1139536064278200407),(786,1540278902792986631),(787,572025878663102526),(790,1540347634148630612),(792,3514649),(793,3547417),(794,270245118055989268),(795,11843318662559812943920),(796,8120352788),(797,19948751844240868136501252),(798,3514653),(799,3547421),(800,391846156621488148),(801,1139536064413335652),(802,3547423),(804,3219749),(805,3252517),(806,2662693),(807,3350821),(808,3186983),(810,1008876143640313943),(812,125358687854678),(813,1026938370905743446),(814,8458012418422712550114701357514758),(815,436896997979709460),(816,3547433),(817,47833453608980),(818,14942340130748496445506),(819,1585329198691262513),(820,1878068121400131634),(821,1819512527466643500),(822,1842030525603495980),(824,66524144853014),(825,1139528367697461300),(827,436896997980028950),(828,12544348966810663755796),(831,51177427936563469212387987540404125700),(832,279253416688271382),(834,391846156621488157),(836,3547447),(837,1116968032187777040),(838,136353871233108),(839,3394592769464886288404),(845,3547457),(846,1261055728110870545),(848,32040223973969267557703684),(849,3318085),(851,3318087),(852,75264155684695099590377606),(853,3318109),(855,122113314174698170788184105),(856,10134429716),(857,981897982155833478),(858,391859900852379679),(859,69827377463327),(860,170427993604127),(861,277330608654923736974124138512),(862,4612194984565083021341),(864,2793793),(865,4612100396326377136148),(867,4686036011753104982076),(871,4686022496006085288028),(872,1031448573777313925),(874,9335034403677772824780),(875,13023761630398553096200),(876,15090697706923750776840),(877,299615645572473155090156757014),(882,28790497372),(883,1387177408264028189),(885,819735405523927094),(886,3416421),(887,3481957),(889,1148557008704381135),(892,1144040764491153529),(893,13023964316573926596644),(894,3481969),(895,9150157084790876725330),(897,1860053722890649650),(898,810728206269186100),(899,51177427936563469212387987541813526534),(900,454911394677334035),(903,3121529),(904,3449113),(907,9371513496330056687701),(908,125909249327237),(909,1040455772025577641),(911,9224480046622218576019),(912,262473513614020486333089488900),(916,188022327492663),(917,421967749342159459622661977500297076244501),(922,238718270457430036),(927,17047216301),(928,5679337159514763458467752835358751),(929,194069977014277),(933,1108003716974190633),(934,1445703312832905223),(936,32988570238984),(938,12819284141),(939,1148544913740849359),(943,129757741351049),(946,391847256468676661),(951,23624032353),(952,139652406165588),(957,1040457421293019302),(968,68727060791341),(970,9150242661430939549736),(972,123314344747336099095494722),(974,69827109249055),(975,9445872513899271258316),(976,18790662149),(977,1153060607123431581),(978,981897982156251301),(979,170158797070203461017491916287379673071620),(982,153934379515921),(983,8121049129),(984,11363649242107861958661),(985,1040445876286398599),(986,3689691126247949647876),(987,563016477566214180),(988,950360688592978068),(989,123624508162562818603925510),(990,2150158270771006118231380328521732),(991,69217792390001096586739844),(992,1139537157682937943),(993,139103657795686),(994,1153060607526084765),(995,9335169523762027266236),(996,9224480048822248685746),(998,1135032458745421865),(999,841883855432555732500256227348),(1002,6198664521646495924264),(1003,77075810226508334890238102),(1010,1148544913941913775),(1017,1396163716932083743),(1022,11437553349376742924335),(1024,3568500366627193245553119526452629703219101700),(1029,9372080964726109675575),(1030,12544348973408069525524),(1037,262463237744594295481530769412),(1043,1135032458745356329),(1045,125356406153268),(1047,139653278580857),(1049,125356540370998),(1051,138553766936697),(1052,572010482547023901),(1053,12618969110134265266198),(1054,125358553636948),(1055,47834460241940),(1057,9372081033456257859768),(1059,1116972980930379896),(1061,8120664112),(1063,436899197473169428),(1069,1261055727171174407),(1078,1711436586065502237),(1086,153935319040019),(1099,123323420617485105863802946),(1105,15302197369),(1107,9408960990459668168788),(1109,1387177408666705956),(1111,277331515939669825596911108140),(1118,175925887426591),(1120,126456051998774),(1121,567044848352715553701045698645),(1122,6936804533563372576901),(1123,210015244755006),(1124,188022327517206),(1125,157233854013454),(1126,9187518980837935972488),(1127,4612077878326159654932),(1128,47833453608968),(1129,1387155418501308469),(1130,1387155418501275701),(1131,3383639),(1132,3383607),(1133,279253416017051668),(1134,46732935602207),(1135,3416445),(1136,4612172460519632535612),(1137,563017030879158364),(1138,563017030409396301),(1139,1121523316177813670),(1140,69822218352273219801628804),(1141,623990998699165938749732716712),(1143,1387137825576951828),(1144,14094708658021731852310),(1145,1544804495337644054),(1146,188022327238678),(1147,1396149973036736534),(1148,1139533859148005463),(1149,1585329197751640141),(1150,3383679),(1151,3137917),(1155,188022327394335),(1156,563016477431971876),(1157,98964100251700),(1158,125358688239702),(1159,100063678742569),(1160,100066833408054),(1161,1148557009912299708),(1162,136903425523796),(1164,1035953273654157408),(1165,4686017983609291055124),(1166,1031448573240713380),(1167,3416405),(1169,1116991672157921332),(1170,572025880273715260),(1171,3514721),(1172,508960090381320209),(1173,53331683147824),(1174,279256165802983444),(1175,3449173),(1176,1139536614974202029),(1177,572025878327296055),(1178,14611262516536061296671),(1179,153937466695687),(1180,210015244730423),(1181,14362534021),(1182,1441321209106374676),(1183,136353737015392),(1184,4612172441276031361046),(1185,1445689568937787430),(1186,1139528365549494324),(1187,1031445275242807444),(1188,139102448705566),(1189,2891897),(1190,262470492037476332793191841836),(1191,105016045478050),(1192,846777897163399315),(1193,959370087072440467),(1194,3088693),(1195,2531449),(1196,544965795038658580),(1197,9408695262688423854230),(1198,436899747228794935),(1199,9445872513898734067869),(1200,136901278269492),(1201,62128917037073),(1202,139654017376430),(1203,3416373),(1204,1026937270857007145),(1205,136354877866025),(1206,1071983718196240553),(1207,2292174757820739162940198124306436),(1208,1148522920622260386),(1209,3137857),(1210,69827377365023),(1211,1031448573777354885),(1212,3514709),(1213,140204713124024),(1214,1153058410314768553),(1215,175925887459383),(1217,23624130657),(1218,1026890542149828695),(1221,210015244476478),(1222,950360688727212182),(1223,9335052421375286984858),(1224,1148519070989205558),(1225,1878069772278399068),(1226,1531270607113969684),(1227,1040432680804884615),(1228,85838345315539249942134796),(1229,7932928714643804045462),(1230,141304157438079),(1231,563003285574426644),(1232,77380587498728999716487330),(1233,631419242290852760208438239394),(1234,465523892308099012833568045482388725547052),(1235,1711436586065690677),(1236,66526963736605),(1237,15436906617),(1238,968375087236694163),(1239,210015244754975),(1240,1396185707164614694),(1241,571990141716283430),(1242,299613528476531288644071596054),(1243,563017030140674077),(1244,175929444237329),(1245,1396146124611698719),(1246,9150553435095270719608),(1247,125909249728676),(1248,9076816018189959184531),(1249,436899747228860438),(1250,175930249445405),(1251,3449175),(1252,3137879),(1253,68727597301805),(1254,1040457422299537541),(1255,175930383663135),(1257,123323420671532150286983234),(1258,188022595969055),(1259,8449437548707872874653),(1260,1135033015347019972),(1261,9298226478423836270728),(1262,66497856896835771314626700),(1263,1139514621721690274),(1264,6490680590218210865775342847918111),(1265,116554071703575),(1266,954846144130785364),(1267,563017030140919868),(1268,9298190461723391656069),(1269,1387141674270367780),(1270,8120967260),(1271,828762948898160788),(1272,139103590695117),(1273,175930383720496),(1274,9335160511064274591891),(1275,1396149973036736550),(1276,572024229395660862),(1277,472950223541155074972583215240),(1278,9224412492627606724791),(1279,1711436586065633325),(1280,18858385500),(1281,1842020080779714564),(1282,3514711),(1284,32038969473756370651242500),(1285,563003285574426694),(1286,126455917781044),(1287,76169374120719644240347284),(1288,140754199961769),(1289,1787965338030366724),(1290,9334881264245931221125),(1291,4686035992510107975709),(1292,1711436585125765173),(1293,436899747228958790),(1294,1396185707164639270),(1296,1134975281657454612),(1297,53332488470588),(1298,22884917340),(1299,1387177408264028180),(1301,25569271900),(1302,210015244214327),(1303,77077544220451813343961250),(1304,175930249486384),(1305,1751958533391613983),(1306,1396163716931960863),(1307,16711024724),(1308,1148555905367113890),(1309,558512880086581315),(1310,563017030878797872),(1311,3210102794234831880214),(1313,136901412159542),(1314,14020088513050473963580),(1315,136900472635432),(1316,14020088513050473570349),(1317,47833453682696),(1318,139654687866964),(1319,193521630584849),(1320,77077544224957611994587298),(1321,127008761110663),(1322,1391682107537268774),(1324,1787965337157812228),(1325,34088081866772),(1326,9076626847213795401751),(1328,68725651447861),(1330,153934379532305),(1331,1067421839351619676),(1333,8523251547150365376687),(1334,846777897297813668),(1338,1387155418165714980),(1341,126458870571104),(1344,68725986992181),(1345,1783483730447679532),(1346,846777897163235461),(1347,1711436585126035539),(1348,14610298737421724516418),(1349,851279847053607069),(1350,7859209291242790887558),(1351,1711436584052219964),(1352,15385147558010427047996),(1354,1157562001888608368),(1359,20736802824),(1361,1121500773102297238),(1362,828761849185280148),(1363,1387155418031472676),(1364,1121499673590669476),(1365,18858098736),(1366,77380587620352029118365877),(1367,14295171102),(1368,1035945576267300947),(1369,1022420481855627428),(1371,123159597482080),(1372,414377900465373204),(1373,1751936540138848260),(1374,1148544913941799047),(1375,1022418282630906004),(1376,175930383761439),(1377,841875394796749564087500447826),(1379,15301812265),(1381,193520556744733),(1382,105181121517887267174752284),(1383,138546787311639),(1385,391859901523484692),(1386,26297162157928486757777430),(1388,76775866172376166591283348),(1389,21542740060),(1390,53332488454192),(1393,136347495751721),(1394,436899747094741012),(1395,153935319212039),(1398,9076874545743393079471),(1400,9076626847213997645974),(1401,69826370846768),(1402,4685981958108994732063),(1403,626473526762809314453939830934),(1406,66498779337645340180627590),(1408,572025877991931935),(1409,1711437685778513980),(1411,1148538315932745878),(1412,1148554809681133743),(1413,116558702747783),(1414,462804790350093481308189430282135533568004),(1415,1117019159479066665),(1417,8120680496),(1418,1135007172124975158),(1419,1135033560404377661),(1420,15384967400829514850324),(1422,1787965339640979460),(1423,123314603042287727034376258),(1425,175929444237353),(1426,3023129),(1427,572010485097603134),(1428,1396163717401862163),(1429,170428463505427),(1430,1117018059967438889),(1431,136354743590953),(1432,1531277205727518788),(1433,193520556793941),(1434,153937332396051),(1435,130307430523052),(1436,4685909894469320687636),(1438,3394583749619435692052),(1440,136347965653055),(1441,1396163716931960851),(1442,238051851206697),(1443,14094708658021262041135),(1446,1585329197751697485),(1447,14647975849154721423391),(1448,1396185707164639263),(1450,227057674412054),(1451,1589840491611349014),(1452,1585335794821406800),(1453,208924121587772),(1454,14020097521898996146236),(1455,208915598762076),(1456,130857387704535),(1457,208915598639163),(1458,1720444884831576111),(1459,126033652911562739270451205),(1460,210015244132399),(1463,1148544911861473446),(1464,1711543788650594349),(1465,9150287690829337993309),(1466,20605184100368234123130393486312914948),(1467,77380587498732848476881044),(1469,25636626491),(1470,130857387729111),(1472,14094897809210108289103),(1473,175930384293947),(1475,175930249535519),(1480,175925014814737),(1484,1819512527466668073),(1485,175930383663151),(1486,981902380337037398),(1489,68725651234847),(1490,9150553403207352852573),(1492,69827176153148),(1493,7748194937404771573581172024131628),(1495,210015244632155),(1496,188022327492639),(1497,238049972002821),(1500,15301525545),(1501,69824827285552),(1505,572025878663102524),(1507,572010484694761501),(1509,14094352912690812280894),(1512,3763487110841554223108),(1513,3579051190356531208221),(1514,193522435891285),(1515,193522435891229),(1518,53331682820104),(1520,9297978721614351212598),(1523,279256165937201174),(1526,25568968752),(1527,154489906978838),(1528,74357461319984127709347974),(1529,572010484694507549),(1531,208915598770235),(1532,210015244755054),(1533,631425893781140035533712720034),(1534,64382089111547529435299997),(1536,69826370732063),(1537,963840146628329520),(1539,170427993702431),(1541,1396172513025081391),(1542,421967749342159459622661963987299036446724),(1543,1022438075987951764),(1544,1711498158918041660),(1545,153937466613768),(1546,3407993),(1548,1148554810150936802),(1553,436899747228958742),(1557,4612122918174616682518),(1558,55012803184930330922893340),(1559,23623114829),(1561,140754200355000),(1562,227054990278678),(1563,129757876101316),(1564,127008961830981),(1566,9187519006128649724039),(1568,1121527164602982497),(1569,1116985074618605671),(1570,1148557009912316094),(1572,563003285842878486),(1573,572025880273862718),(1575,1540278906820018231),(1576,252559716987521837668862312452),(1577,1040432680335081607),(1582,9224480049372071608498),(1583,1387141674270367764),(1584,544986138151632964),(1586,175925551824927),(1587,572017632325795902),(1588,1531277205324726301),(1589,188574767439894),(1590,139654017433777),(1591,1711436585126035509),(1593,3375225),(1596,6789190041979778637960),(1597,544983389372465174),(1598,140203236540623),(1600,175930249560117),(1601,188022327369750),(1602,1585329197751697425),(1603,8523224525001905701000),(1605,127008962683044),(1606,129757741752484),(1607,15680241429891399680048),(1608,572010485164466207),(1610,1720444884832075831),(1611,1441214006856851487),(1612,270246217567690774),(1614,9076838540037124857991),(1616,125351909417001),(1617,1396185707164639254),(1618,186922681524277),(1619,1387177408264028196),(1620,238047958810655),(1622,69827377963063),(1625,127008962543780),(1626,1441221703773904944),(1627,138554371571901),(1628,127008962322565),(1629,22951944259),(1630,1148557009039925468),(1632,1441203012210237461),(1634,1319609671501783044),(1636,8523251547150365376678),(1637,1148548762367180998),(1638,1031424932129874068),(1640,572025879401341013),(1641,1040457421293019305),(1642,572025879535558741),(1643,11363649242107862130708),(1644,15385147560759206117436),(1645,227054990114871),(1650,828759099802173573),(1652,170979897286678),(1654,68727664812061),(1656,75262642858011976906588310),(1657,8117526774614708363397),(1658,1396163717401862197),(1660,1108016365720846471),(1661,1720444885033427047),(1662,1441220607819104301),(1663,1261054628464869384),(1671,12618969110134265028615),(1672,262474118076930293647676858374),(1673,1842030525804879918),(1678,1711436585126027349),(1679,1112492474403037348),(1680,5071174397523272421231499501068471),(1681,1819524075560099884),(1682,436899747228958751),(1684,55617340012335922936791142),(1685,208915598762037),(1687,98961885397015),(1689,1387164214124453908),(1692,1387137825308483604),(1693,9408695262138332397718),(1694,1783483730783207455),(1697,1040445326530781329),(1698,1819512527802261548),(1703,981897982156013608),(1705,1387176309222187044),(1707,1819512527668027438),(1713,1040457421158785193),(1715,153937466613780),(1716,1261055727976570909),(1717,1031427681043259561),(1720,77380587633858429484122274),(1721,1067465824917815432),(1723,1387164214124494893),(1724,680096876221620306),(1725,9408861899173171347606),(1728,6789217066326523355284),(1731,1139511872942481555),(1732,15827783850135449673749),(1734,8523251547150365376681),(1738,6936804533563708219540),(1739,1842018981268070406),(1742,14094753694022032130095),(1743,762659319474357768217977749508),(1744,762659319474213650280250245124),(1745,1116978477548609557),(1748,1008892084881104917),(1754,9408979025202096079020),(1756,1148557009911980201),(1757,210015244754991),(1762,4169428084752130891798),(1763,4612122914325990129684),(1764,69824827531319),(1765,9298190461722317791396),(1766,76171514145718918066905257),(1768,1013431426018943123),(1772,9150404785519161172053),(1773,238050106138632),(1774,102769025226775806978719749),(1776,136347495620631),(1777,7516905495),(1778,9408956494009484279928),(1782,129757741392005),(1784,135805055565988),(1786,8264713370900475076690),(1787,609126650177158998776142250116),(1789,391846156487016468),(1791,12214525975),(1792,1148522920622301349),(1794,8523413676736950698153),(1795,136904499298400),(1796,136901412257846),(1801,175929444253713),(1811,16711024736),(1815,9445854485204156858464),(1818,1153058406153371702),(1821,1121523315975774305),(1822,1950091627557322772),(1825,12544240880419606929428),(1826,169876023050248),(1829,125909249466501),(1832,125359358943328),(1833,77077544414110445611589794),(1834,98967321780276),(1836,6896266878942124191754822730432516),(1837,66526292647991),(1841,1116958684124717109),(1845,136904633532512),(1848,8707894651362471190696),(1853,1035951067181613097),(1854,1035953266204901417),(1857,1261131047409213460),(1861,1035920280856076328),(1862,136900472733736),(1866,262463237855265752722788368388),(1867,2576145827664243249198766473297964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c5018bb30da5 0x20fc22983a3071a 0x21244548ae5109e 0xe8e1eb888307c2) (w 0xe8c057817b0b3d 0x39445d87eb0822 0x12ac14983cf0ae2 0x202a0bdc8210596)) (q (w 0x29d2072c17b01ca 0x18cc3088109035a 0x3144648a3f0da6 0x5ee12583e101e2) (w 0x28820d6c5830f19 0x36043b54293818a 0x3c441f80af017e 0x7240cc81951042))) (q (q (w 0xa4c1e78961056a 0x8ac0d642cb81ca 0x14cc7008c86835b 0x17bc16581ad1042) (w 0x3944b082b51866 0x6b61eb83cf0526 0xb2e29985d712d9 0x6fc4a8891f1585)) (q (w 0x1d4430582d50c56 0x8fc165882101e2 0x1cc17f874704b6 0x17c038806d06fe) (w 0x17bc45983e1035a 0xa4c4b082b51866 0xf5c44183cf01ca 0x115c692878c835b)))) (q (q (q (w 0x181c5598a8b0ed6 0xf5c44183e10f96 0xad40e581c70436 0x227426e889102de) (w 0xf3c4b088b3035a 0x24a2165c0e50526 0x1dac13f845705aa 0x1efc067874704b6)) (q (w 0x1c4036807305fe 0x1374448816f0596 0x220c45981ad113a 0xa4c4b082b507ae) (w 0xd6a072c3cf01ca 0x35cc25d41ad808a 0x181421d429386a6 0x95c4cd42cb8016))) (q (q (w 0x19cc21b80e486b7 0x4321d1c7f50fee 0x1fd211cc1070472 0x13fc3ba43bd884a) (w 0xf5e07580ac879f 0x24d21d1c3f90745 0x2d3c69e4437969e 0x242c1d187f889e3)) (q (w 0xe8e2bf842d086a 0x144616d825117cd 0x61c49387bb13a5 0x8c419886810d32) (w 0x3c43a6418781e2 0x160e0ee866a8a67 0x238c374854d1951 0x27e22cfc45517aa))))) (q (q (q (q (w 0x181e2c585cb862a 0xb9c1198bed13fd 0x111c4b98dba8c17 0x111405485688ce7) (w 0x1a960fd81e8888b 0x1b2e40483a31245 0x201a370c36d12d9 0x201418a8c4b0c36)) (q (w 0x1bc628f87750746 0x202436587f70dc2 0xe8c72a88048dc3 0x2df437888088e8f) (w 0x13b436587f70ff6 0xe8c40286e10fa2 0x180618986008d97 0x70c643820106f5))) (q (q (w 0x6646698a5102d6 0xe8c415880486f7 0x17c370c1c502d6 0x1bc61d188050a5a) (w 0x1cdc69e806114b1 0x1bc411582450662 0x1c5434d86330f42 0x37c3ba852d0b02)) (q (w 0x20140cc87f10ffe 0x18604a81ed0746 0x2c4c02f822b0dc1 0x20143fb8d2f0a5a) (w 0x11820f6c3030746 0x34ec0f6846186da 0x664365825f00c2 0x1b2c55e882a80c3)))) (q (q (q (w 0x20aa0f6c3a3100a 0x1c40e282011bda 0x1840f6870502d2 0x1861d188050332) (w 0xd843fb8c7b0fe9 0x2014669843d139a 0x28bc69d80df0746 0x1e5c03089710332)) (q (w 0x29c62e41ed8d96 0x15ec55e81ed0e0a 0x6645178d3b06ea 0x1b2c3cb806112e2) (w 0x1861d188051056 0x7b60f58a3913f9 0x1d1a1bac3af13b1 0x252c5ea406180c2))) (q (q (w 0x201430d8807087b 0x184506461b8746 0xce2030c3a3100a 0xe842d446cb8f42) (w 0x1b2a1d0c459092e 0x125e48380eb066e 0x1b2e1d18c731009 0x1b2c03083cf0fdd)) (q (w 0x1fe430d83bc879f 0x79a1dec3cf0fee 0x3a425743cf82fe 0x33f409144af917a) (w 0x160438a869b061a 0x251440380f10eea 0x1843f788030fee 0x1ffc3f883a3100a)))))) (q (q (q (q (q (w 0x3fe07f8b0680c3 0x18603084290779 0x13f2091c3970bb9 0xc64617849d03e2) (w 0x2b042e78b691316 0x1c4c34d88fd124e 0xc5458987150e16 0x11ac23b8b9c8747)) (q (w 0x1c5434d84ae877b 0x12345ce44af8b02 0x137443344898912 0x13f60718c0c891b) (w 0x188a2e7c45710c1 0x255c46a45dd81ee 0xb2616481ea8c37 0x188e63588f517cd))) (q (q (w 0x27aa365ca8100c1 0x8d20d5c6110356 0x8d60cc8cc906f6 0x21821bdc4a500c1) (w 0x48a252c87301ca 0x11541ff46e1891e 0x1b1e2c586c68de3 0x21720a6c0c50299)) (q (w 0xd0a382c0f70006 0xd0e37382ed08ba 0xedc024849717a1 0x3124483849d185e) (w 0x1c4c493870b11ae 0x1c5431987a10216 0x1d1e38288b28e6f 0xd0e2c089550685)))) (q (q (q (w 0x1d3607e80fb0575 0x1dd643a811710c5 0x1e5e3ad81170eb1 0x1ea602a80530545) (w 0x1eee434811710ad 0x1d623dfc1f904dd 0x88a3e8c45508ba 0x1f0443447ef985e)) (q (w 0x1fc647c88648f83 0x14722eec5dd10cd 0x129c65984bd06b2 0xe9434c47f582f2) (w 0x115411d8adc874b 0x274c6cb82388fef 0x10cc21683ea8ff3 0x129c6e68d628ff7))) (q (q (w 0x382454088208fff 0x1fec40787ff00c2 0x18de31b83329007 0x1fe2401c4331005) (w 0x247c02086330dbe 0xde41fe86a90d92 0x1aa61f082c1068e 0x20743548a67186d)) (q (w 0x20443e98819094e 0x1fec410880f085a 0x1aa62198e091006 0x152c3fccd250eed) (w 0x382421688110d52 0x200e22a8a428d53 0x38243fd88210d52 0x201616b88d28d53))))) (q (q (q (q (w 0xb662238d5705b1 0x72403c42d0949 0xa7400e48099382 0x1c7c0a2859d0ad6) (w 0x77c0ed84a70ada 0xec214ec01b0fea 0x33c21fac59d07ea 0x25c40f68179014e)) (q (w 0xd4c61b8cb30a2e 0x15ac3f283f5003a 0x29e12f801b094e 0x31ba1fac51d0079) (w 0x4d43e885179456 0x1fd6281814b0412 0x4d43e886fb0935 0x12f410281570406))) (q (q (w 0xd4c24283f50fea 0x129c05588eb0142 0x284421984a505c6 0x6c03084950bde) (w 0x7841c783f48143 0x15a42d181e303be 0x4dc00d856d0142 0x17bc508825f094e)) (q (w 0xb440f040a1892a 0x29c05083970726 0x129c2b68a530576 0x2172050c42d0022) (w 0x81645980ab9502 0x2a0451e858b10c5 0xb463f281ec84bf 0x1b2c3ec823b04be)))) (q (q (q (w 0x129461b81750a06 0xd5c38c820511d6 0x2842198cb9085a 0x6c03084a70022) (w 0x1eb459285488143 0x1dfa12fc23b07aa 0x1a6c319833109e2 0x18dc2a482df0e02)) (q (w 0x1dfa1cbc23b1052 0x13c64148633169e 0xcec5538063153d 0x13c436484010aa2) (w 0xf441e686a11512 0xda40098439072e 0x214406288290042 0xb5469043978a3e))) (q (q (w 0x14dc31b859b0642 0x6741e583d903d6 0x1cf41cb84d7070a 0x214411d80c504be) (w 0xd4281842d01aa 0x1c6461b815702ea 0x147c255856d06ae 0x27c40818011026e)) (q (w 0x6c03084a70142 0x21d411d8c0282eb 0x6c081851f01aa 0x5d415d80a7085a) (w 0x294c0508011026e 0x25ec05240a7894e 0x28405382b31972 0x29e216886e814b))))))) (q (q (q (q (q (q (w 0x6c0818329014a 0x28621986a90142 0x140c052c54d134d 0x184439284bd04d2) (w 0xeac364897902ae 0xb8c06283e10802 0x8ec4ba8780826f 0x6f421a87dd10fe)) (q (w 0x6f621a888282eb 0x76c01e85031479 0x8ec03084a712ca 0x22142c5887f0fba) (w 0x10142b4403d837a 0x77c09b814510a6 0xe3c4ec83f5068e 0x135c0f0819d052a))) (q (q (w 0x10d42f78e2f007a 0x129c2b684c502ea 0xf600d8061037a 0xd644f4829d0575) (w 0x129c1a3813710a6 0x4de0de801b00c2 0x30f409b83991965 0xfda09bc01b094e)) (q (w 0xe4c0f6800f0866 0x32cc4ec820702f2 0x4400d84a7186e 0x306409b83790fca) (w 0x10b421a84a7007a 0x2192007c6a90142 0x10b4007803d886a 0xc432400f8142)))) (q (q (q (w 0x3c081803c826f 0x1aa4050801b085a 0xb8c35b8780801f 0x51622083b08143) (w 0x294c2cc41758b42 0x3c1598011046a 0x2332007c4a70d52 0xf1c1bf8c6d1346)) (q (w 0x15b438d84d31c0a 0x6760cc82b30022 0x76e2b2873f1b19 0x91c49d835f1a85) (w 0x175c29b838f03b6 0x76e2b28aed1b1a 0x5f6008854102f9 0x265c1a2809f0e7e))) (q (q (w 0x175c0ed8ce50386 0x15b4219819915da 0x10b42ef8a11086a 0xacc0ce85651b1a) (w 0x874528817c83b7 0x23340e4809f03fa 0xdbc1bf893b11d2 0x15946c681db12da)) (q (w 0x10d421685df033a 0x66415980111422 0x5f61f08b00813f 0x270a04fc00f013d) (w 0xd8421688111006 0x67604f88131042 0x1fe20edc19516dd 0x2ff440783e108aa))))) (q (q (q (q (w 0x7f640888130022 0x231461685651939 0x4845458d8103fa 0x20320fec1db0022) (w 0x10cc497880f017e 0x1d4c22e85b10e46 0x141420881fd162a 0x204c410800f102a)) (q (w 0x27c2b682b5103a 0x7f4216881083fb 0x25f40ce85ef013e 0x1b2c521419d8ada) (w 0x27c4098821033a 0x10b41e08810833b 0x27c3fd809f033a 0x67424a8e08833b))) (q (q (w 0x13ac40a409f813e 0x3c40e809f0fa6 0x7f62c688e2833b 0x9a211ac2e70cd9) (w 0xc3ad40a5814a 0xc8c53542478eb2 0xba45fe876684bf 0x2bc20781d710ba)) (q (w 0xc0c4b88aa50f12 0xa5612b8de30022 0xa7645984d1146d 0x1d9c0678a8b0501) (w 0x22cc14a833d053a 0x378c008887f04be 0x2fec5dc82b104ae 0x1f9a12fc7e70022)))) (q (q (q (w 0x17bc16742959772 0xc51b429d8b4a 0xc8414e88b28643 0x81212fc25f052a) (w 0x97c030887f0866 0x27c190819d086a 0x291a12fc0a7001e 0x1f6c09d87eb1502)) (q (w 0x6741588061013e 0xa7630289d2852b 0x1a643888927126e 0x22441718b230d2a) (w 0x13ac44488670276 0xac403080b30182 0x18409d88268643 0x8e44e943458562))) (q (q (w 0x1a5434c8711124e 0x13ac17188891646 0xac46508061068a 0xd5e2758866868b) (w 0x3c6508321068a 0x10b414a819d04be 0x12e025877e852b 0xc44882e30fed)) (q (w 0x13ac433843310aa 0xc86007825f085a 0x145a081c1030fb5 0x141421987d908aa) (w 0xc843ef81030fd6 0x97c04f800f04ca 0x176c3f54103885a 0x1fb421980d50fb2)))))) (q (q (q (q (q (w 0x103c3b940d58fbe 0x2fec3f58321948e 0x35600887db01aa 0xb3c2f7800312d1) (w 0x18406a84331772 0xf846bc82c6868b 0x267c057856d08aa 0x117435e435981ca)) (q (w 0xd64219896886bf 0xd5c06a801117f6 0x40c03080d5068a 0x27c0078295085a) (w 0x35612f8435033a 0x35443b84eb0fb9 0x3c04f843504be 0x11e42368012801f))) (q (q (w 0x3563fd8820813f 0x40e0018a8101c9 0xdf20cec8d70e51 0xf8421a88850e2e) (w 0x289a12fc00f10ea 0x203407242958496 0x10b412f43458006 0x34c142425f949a)) (q (w 0xb543a8435784b6 0x274c400435981e2 0x2d6c19981ef0cda 0x18c4493869104ce) (w 0x1a1c46c896711be 0xb8c06080b30d06 0x11c02888d0871f 0xc141c7829118a2)))) (q (q (q (w 0xb0417187650616 0x2cc12580f10512 0x10cc252438f8182 0x13140d4838f072f) (w 0x3c20882650276 0x99409d878c871f 0x3c4083862909fe 0x18ac4b38295001e)) (q (w 0x3c078838f020e 0x216433689d2871f 0xc2c182843310ba 0x1a6414482c1065a) (w 0xd1431986e90c62 0x3c4083862b123e 0xc2c0c34399801e 0xa2416089d30cda))) (q (q (w 0xa042b28b08830f 0xeae15a80d91b02 0xeac3b38763030d 0xb5417482db0efa) (w 0x1ba431484ff0732 0x18ac48f83450c66 0xd1600780f1020e 0xb9c26782370f11)) (q (w 0x41c31484ff068a 0x1e221a2c00f01e2 0xe66219885d081e 0x249c4e982fd0c09) (w 0x1a64299802511ae 0x8dc19987510d22 0xb040e882e70732 0x74600780f10512))))) (q (q (q (q (w 0x18ea17ec3050a21 0xa2416083271652 0x18cc0858d0f0f42 0x1b7446b86e90d12) (w 0xc9e07882fd030e 0xc9c18580051a89 0x235c08587a11a1e 0x1ba436e86890c66)) (q (w 0xbf414482c1030e 0x103c3c3400581e2 0x1314002843310b2 0xe640e8800f0352) (w 0x36e41cb8061068a 0x97c208838f00c2 0xc9e11f892a83a3 0x1dfa1a2c50711c1))) (q (q (w 0x1dfa1cbc58b0b96 0xb7c74b43998006 0x4de09b88528757 0x237c5488c390b61) (w 0x7400f86d48763 0x11dc23a80130032 0xb0417587a6803f 0x99e13383c18512)) (q (w 0x39c21e3c4a31c75 0x247465943f78402 0x110622a8606880b 0x1a42236cb570ccd) (w 0x181459183e9033a 0xb040c389d305ce 0x19407882fd0512 0x6c45a1419d80c6)))) (q (q (q (w 0x18cc4e281070016 0x674374869b0d12 0xa24160806500c6 0x61a0cec23b01e2) (w 0x18cc17381878dd2 0xbf40ce810b015a 0x27c6e88340815b 0x6761748a16813f)) (q (w 0x3c40f281b10d01 0x7963c0830d0476 0x1faa009c01306e5 0x1f8c3ed87e7000a) (w 0xd06174875a800b 0x61a1b9c0190d65 0x741b9415582aa 0x61e2918c66803b))) (q (q (w 0x10121b9c0e90215 0x7943ee4405894e 0x79621a887f001e 0x79423ac7ff00c1) (w 0x10b421a8865026e 0x1f74275887e83cb 0x136c3c0447790ee 0xb541248281015e)) (q (w 0x1c743448a45051e 0x1844648cdb0da6 0x3ca23cc87f01e2 0x174c07884790a9a) (w 0x21dc0728477056a 0x1840078865026e 0x245421a842d03ca 0x7962b6897c81e7)))))))) (q (q (q (q (q (q (q (w 0x4a079c43301e5 0x10b448640138032 0x28dc00180a68033 0x3c22a859288ef) (w 0x28dc1fc8477100e 0x1c72053c0a701e6 0x2d7c0aa44778b2a 0xbf43c8800508ee)) (q (w 0xa2416084c508aa 0x104407980a70b4a 0x2b2002c00f01e2 0x29c00287d910b2) (w 0x10cc00780f101e6 0x25f44ce81d0800b 0x1254030856d000a 0x25f2002c0f30b4a))) (q (q (w 0x12542b68061133a 0x1cf2056c5a501e6 0x76c1ea837f18f2 0xb5454588e1032a) (w 0xc3459e41558022 0x87c6ca877f015e 0x66c4cb836f09aa 0x55446289510576)) (q (w 0x214443384550a0a 0xad4079800f085a 0x169423a80050866 0x184056825f014e) (w 0x18cc49787ce815b 0x1c9c39183d1079a 0x2fc28285b111c2 0x21ac433875b0682)))) (q (q (q (w 0x2b421687d110a2 0x3cc05385a508ea 0x2712056c0050866 0x1f6c11d82e9074a) (w 0x1f4421688510eb6 0x642558433014e 0x5560798005015a 0xb457380cd0675)) (q (w 0x1a4c34a88df0e22 0xb043328d450662 0x323c371402d8512 0x33647d83d10a0e) (w 0xb20edca2501e5 0x76c11d8791019a 0x3c053842d0fb6 0x64620851f0956))) (q (q (w 0x1425a80f3015a 0x33621687da805b 0x2b40668ae7001d 0x2c320edc62b000a) (w 0x87e37880b50186 0xb04357887d0c05 0x14c412f433b8512 0x3c15e831703d6)) (q (w 0x19401843178a3e 0x1abc30c80770676 0x7740ab8389190a 0xd1c0b983170d5e) (w 0x140c2848c37097a 0x1b144bc87251a3a 0x1b7c39681db043e 0xa2416086930c56))))) (q (q (q (q (w 0x3c053801100c2 0x6462084a70956 0x12d40aa812101e6 0xe2400280ad019a) (w 0x3472018c02d07c6 0x247c46f8b311872 0x64079802d0062 0x250a016c005015a)) (q (w 0x60433586af0616 0x239a018c2890582 0xaf40f5822506f2 0x30c0c181dd0062) (w 0xff4201855107ca 0x30dc25e834702e6 0xa2416085030a12 0x129c007801100c2))) (q (q (w 0x247c06684b51882 0x29c00280ad0032 0x277417f403181e6 0x1040bb814b075e) (w 0x30dc4ec81a103d6 0xd1c29887b51966 0x97c05780b50186 0x152c2c586f107fa)) (q (w 0xec416a80310b52 0x44030891f11be 0x129c25580a70b4a 0x1405680191882) (w 0xb41c3815501e6 0xc436f8b588063 0x3cc053802d079a 0x10cc2168850805b)))) (q (q (q (w 0xc422a802c8063 0x2bca002c0f3000a 0x334620823b0a3e 0xc016c30f0032) (w 0x29c00283f9100e 0x31e203bc00f01e6 0x2bc59c40ad832a 0x1cc05689df1b2a)) (q (w 0xc3c295873d00ee 0x442c285e704be 0xc030800f014e 0x10b400283f9100e) (w 0x9640ba40ad81e6 0x14c44d081eb003a 0x97c49889f10ad6 0x6403b84a71882))) (q (q (w 0x201c00180ad03ca 0x44079806107f2 0x10cc3be4077800a 0x1dc01880f3051a) (w 0x14fc0164077801e 0xb607980a7001e 0x2b61df83831ac5 0x1574636851b0b89)) (q (w 0xdbc0b384d709aa 0xaec0cd8c53132e 0x91c17d8d87118a 0x115c224856d085a) (w 0x2b403b80f30062 0x172403082b50866 0x29c007853f005a 0x29e2198806805b)))))) (q (q (q (q (q (w 0x643cf84110419 0x17846b885311882 0x97c2f3859703ca 0x1dc22480a7005a) (w 0x3cc24a8011000a 0x72002c56d00c2 0xb8426c824708e6 0x178418180c705aa)) (q (w 0x14125856d188a 0x662f38011001e 0x13642e1843f0039 0x126a016c5970bce) (w 0xbd412384570bee 0x14c42978019005a 0x36d200cc011000a 0xc0c06382d50eaa))) (q (q (w 0x15b400c8c410b66 0x14007824b0512 0xc4219842d0bce 0x97c00282650276) (w 0x99409d803c8033 0x64216802d800a 0xf65a8877e8033 0x55c53a867511b2)) (q (w 0x15b40f083791966 0x172409d8031001e 0x99421684a70032 0x152c2e64077800a) (w 0x2cc4201840108a6 0x1a0c344891f0e66 0x55c6598347007a 0x295446a8aa703ee)))) (q (q (q (w 0xed41b488e702fe 0xb04620851f00ee 0x31425a824b0512 0x4ec00780190062) (w 0x14132842d005a 0x18ec1178a82805b 0x43407180ed163a 0x7dc08389f305ae)) (q (w 0x23545538cd70f62 0x23644b386310d22 0xa2416086830d0e 0x219c062800f0496) (w 0xf600282650276 0x3144107821715e5 0x328c4d88b2b01da 0x131466b87b1061e))) (q (q (w 0x31412582890582 0x99409d8867001e 0x6bc6884077800a 0x27cc08682df168e) (w 0xc3c4d8832d05ae 0x31426280ed0496 0x18c433a88fd001e 0x1dc4b386930cfa)) (q (w 0x64216802d007a 0x99409d84b50062 0xb401e8ca3000a 0x12d40188019085a) (w 0x14132813b001e 0x11cc241801c8033 0xf67228cd6805b 0x7203bc2d71259))))) (q (q (q (q (w 0x1272056c46f08fa 0x3ce074831d16ae 0x21420aac2611011 0x12941c781759502) (w 0x34420bbc019000a 0x42466b8215008e 0x1a24319861111ee 0x2b5417582dd0da6)) (q (w 0x3141f08017082e 0x21ec43b885301e2 0x219200bc24b10ca 0xe6c0e8410982ea) (w 0x235420c867482eb 0x3c0bd8bb88303 0xa420c1c0050956 0xf433a88d90362))) (q (q (w 0x142a0d0c24b19ae 0x14346a241af88b2 0x1a7c0d7834d0966 0xa443018abb0782) (w 0x1bbc3938cf506a2 0x19d433d861111b2 0x57412582890582 0x10cc42c843510a6)) (q (w 0xfa40d080c10a96 0x60c01880f10a9e 0x140078019014e 0x64053824b194e) (w 0x686007800502ba 0x3c4002824b147d 0x68400781830062 0x140461a8674835f)))) (q (q (q (w 0x19401e41b18782 0x1c240d8403d8182 0x3c40d081af007a 0x92c0c1803110b2) (w 0x640538433001e 0x1ca4007403d800a 0x58416e8d108307 0x194c2fc826b18be)) (q (w 0x184467a8391042a 0x13140c186d30d12 0x29c12582890582 0x3c401e80050032) (w 0xf1c3344161801e 0x1cc40e8858b17f2 0x2a043668a050fb2 0x92c2628017189e))) (q (q (w 0x29c2168433086a 0xf425580050032 0x13dc3664017801e 0x5c028818302c2) (w 0x14132800f0512 0x10cc21a8108802f 0x1400c80a7085a 0x3c400b8a3e80a3)) (q (w 0x3c002824b00a2 0x214c0ba87d8802f 0xf400b805107c2 0x29c2198435001e) (w 0x5dc3ec40178032 0x10b4219843510a6 0x129c1718180807b 0x15b401e8a8110ee))))))) (q (q (q (q (q (q (w 0x640538435001e 0xf60288017000a 0xf4007817b0009 0x5fc2b7416180a2) (w 0x14125837911ce 0x2154007805101e2 0x5d600b843302c2 0x5d465981570e69)) (q (w 0x14407880050496 0x10cc0b08855001e 0x99c1484175802e 0x5de12586890c22) (w 0x5e4006862d17e1 0x6a413282890ada 0x1b4c00b8855094e 0x2cc060815702ee))) (q (q (w 0x10cc0b0885902ea 0x29c01e805101e2 0x5ee00780050032 0x111413181450269) (w 0x1e945f8859d002a 0x30dc2b5835306f2 0x77c103820304be 0x5dc399817b17f2)) (q (w 0xa242b68157006e 0x64053842d04ca 0x144078803d0352 0x129c3ac8859001e) (w 0x10d44298c410a3e 0x5c219816110aa 0x5d406080b3015e 0xfdc0474037800a)))) (q (q (q (w 0x1a7439d83f50296 0x15c14886870c62 0xe0c4738bf102fe 0x101425e838106f2) (w 0x215425380371966 0x6a402880f102c2 0x994144856d007a 0x10cc00780050496)) (q (w 0x88200bc0170032 0x5c373867d0c62 0x1400c80a70496 0x3212002c051001e) (w 0x205a007c7ad0556 0xad403040178372 0x33ec47f8b5c8033 0xf626e8854806f))) (q (q (w 0x1462c584550d9d 0x15e2c080eb0e6d 0x160438588d7066e 0xe601c8060814f) (w 0x5160c4818b0b05 0x348a0b0c1170fb1 0x5843f441758d4a 0x12ba0b0c435085e)) (q (w 0x3640304177861a 0x17fc36f8bd681b3 0x26920bdc45d017a 0xccc2a8824d0422) (w 0x9a449e844d1902 0x259c2ff88d70d32 0xb8c31586290c62 0x60e17186c28303))))) (q (q (q (q (w 0x17fa0d0caa300c1 0x606315818108b2 0x1820d7c3d10689 0x11344f341b184b6) (w 0xc843ed41b98b1a 0x24b20e8c7eb085a 0x76e17089b70a9a 0x77e45480f710b1)) (q (w 0x13ec00181a510ad 0x79605e893c83c3 0xccc4d381ef1aa5 0x1820fdc2df03f6) (w 0x59c030420385ee 0x83613f806082cf 0x182107c28300c1 0xac403042158502))) (q (q (w 0x87e1428060842f 0x182110c28700c1 0x36c03040d381a6 0x8be13d806081b7) (w 0x1820b6c16d00c1 0xabc03041bf837e 0x95e12b806084b7 0x18212fc27100c1)) (q (w 0x9cc030426184ea 0x96612c806084c7 0x182133c2f100c1 0x5bc030427185e6) (w 0x5ce0b9806082df 0x5e2139c265056d 0x9dc030417984ca 0x9de13e806084eb)))) (q (q (q (w 0x18213dc2fb00c1 0x257c030427d85f2 0xa064be806084ff 0x182141ca6d00c1) (w 0x285403042859552 0xabe5458060850f 0x182054c2650151 0x2a1403042b1859e)) (q (w 0xade5528060856b 0x182167ca0f00c1 0x2b6403042f193be 0xbde578806085e7) (w 0x18217ccab300c1 0x2ab403042fb957e 0xc5e5bb806085ff 0x18218ecbfd00c1))) (q (q (w 0x275c0304321867a 0xcf666680608677 0x1821a0c9ef00c1 0x1f14030434595fa) (w 0xd463d18060869b 0x1821bcca8d00c1 0x33cc0304087810e 0xe1e68f80608703)) (q (w 0x1821c4caf700c1 0x2544030438f9ad6 0xec61df8060874b 0x1821dfcdb900c1) (w 0x392c03043c19b0e 0x4ee132813a878f 0x182132c9a100c1 0x254c03040098012)))))) (q (q (q (q (q (w 0xb1e163806087c7 0x182114c22900c1 0x16bc03040cf819e 0x6e00d806087cb) (w 0x1821adc35b00c1 0xd5c03043f58f72 0xd2c4ca87b080c3 0x10042a88aa68697)) (q (w 0x215a1abc029004e 0x22e21fbc85f000a 0x129c38c43fd9bb2 0x32c5b3826e8807) (w 0x101638a86110e1a 0x1066238847f0039 0x47e08f84430245 0x15742b185e509a9))) (q (q (w 0x12443ab852f12da 0x3dc4a4412386e2 0xe661cc877c86e3 0x10fe1fb800310d1) (w 0x1e2a221c4eb1cf9 0x99c10f44458622 0xbec25f446f84b2 0x8d616d823488e3)) (q (w 0x226a239c459035d 0x29223ac4e50036 0x22c223bc96711be 0x12bc3be447989ba) (w 0x2184187882510b2 0x3920f0c85103c2 0x156c10740e58006 0x120e3cb876888fb)))) (q (q (q (w 0x2bc248cbef020d 0x12be1d3850e8947 0x12d617185ad134e 0x130a268cb811299) (w 0x139443744d982de 0x214422a839689e3 0x12e0258864872f 0x123223ec0af08f9)) (q (w 0xfec66c44f782de 0x60e22a818305c6 0x21ba1fdc3a30b01 0x574257450189de) (w 0x18440e788ab1432 0x57638688df0e2a 0x73e176845d0bfd 0x2042257c9591041))) (q (q (w 0x4a284cdff0b6e 0x1e02009c3ef07da 0x1b4088450b82ee 0x5dc3bf4111872a) (w 0x237c60884c2872b 0x144605387768a1f 0xcf404380d3108d 0xcf651585b0810f)) (q (w 0x16228bc2ed0d09 0x1e5202cc8d711fa 0x146e458801509ca 0xf5e17183d70f15) (w 0xb8c1eb89290d15 0x17c2248481116e 0x35c28d884687af 0x22041eb80d1181e))))) (q (q (q (q (w 0xd54212842f10e2 0xf5e253889b1162 0x34423f848113b1 0x81c0bc81a90f2a) (w 0xf5c4df84bb006a 0x32dc0df403586aa 0x226c621835509b2 0x12044ec8179894e)) (q (w 0xd5406881b108fe 0x6fe01a80d91162 0x12044ec856502f1 0x364458835508fe) (w 0x135c5874179806a 0xf1c2ac80550f2a 0x5e460789470452 0xd54263837f037e))) (q (q (w 0xd601a80d91162 0xb8459189b90d15 0x2f408686310d32 0x22c401a876900be) (w 0x1841ac881e80ab 0x5bc043823f0f2a 0x1fa4345806d00e2 0x3212030c05f1162)) (q (w 0x249c3d6808d0252 0x1a5c34c87110c3a 0x21e1ea823b0d2a 0x4ac09386d71909) (w 0x1874046412787aa 0x434007862f025a 0xf5404389b9024e 0x11d415c40878476)))) (q (q (q (w 0xb2a046c1a907c6 0x249c13c810d126e 0x2c8c34a86990e22 0x211c04a808d05aa) (w 0x21c3a2806f00d6 0x229442283f900c2 0x22c401a876900be 0x1094438403580aa)) (q (w 0xd649f803500ab 0x1b4c16a8b450fd1 0xfd4627821502de 0x1862b383df080e) (w 0x1844a380af0cc5 0x109443888b101e2 0x1da41af88b680c3 0x36428187e90b86))) (q (q (w 0x12ec2f8816f04ee 0x155c2bb8df1128e 0x95c6fb898d0aaa 0x16c02e8061103e) (w 0xd542638015001a 0xd8421788811162 0x303c1f78228802b 0x131c00a8379068a)) (q (w 0x67c587401586aa 0xa4c4ec801d05e2 0x22c401a8355098e 0x8540b788470fd2) (w 0xfb420383f507ca 0x15642b3856307de 0xea44ed405b802a 0x1761aa84d90762))))))))) (q (q (q (q (q (q (q (q (w 0x22e42b9829b1995 0xa4c130881f1776 0x226c2538c8b0036 0x1743f4823b15c6) (w 0x251c0698847070a 0x22c41aa805b0702 0x542128871006a 0x85416a8adc802b)) (q (w 0x2b41ba405b84ae 0x22e42538c7d0976 0x207c2728bbb1136 0x54224835500b6) (w 0x10bc44088b10476 0x16e02a80150816 0x13641d883af13b5 0xd5400a805b0fd2))) (q (q (w 0x102c10f4015806a 0x1761d78cb700b7 0x17402dc5bd00b5 0x5bc26c89bf0aca) (w 0x1af43b4405d86aa 0x22dc65b821f01b2 0x1fa422488b100b6 0x16e1d7850300ba)) (q (w 0x152410c8657031d 0x139405d869d036e 0x198430f86fd0116 0x19c11e800f0c66) (w 0x127c3a286e90dc6 0xdac1c283cb07b2 0x1fa2007c8450082 0x8a4458805d011a)))) (q (q (q (w 0x12044388769001e 0x12dc28e84250292 0x16c0ab817304ea 0xd44588355098e) (w 0x10bc4408449002a 0xebc281805d0fd2 0x159412f89be801f 0x12ec2538b0e80b7)) (q (w 0x22c41aa805b001e 0x3e02e87e9002a 0x211440f80f102c5 0x96c621405b914a) (w 0x1da4645889b00b6 0x5405780d9045e 0x56458842510e2 0x4a02dc96b0fd1))) (q (q (w 0x33e41c282930786 0xd54263822906de 0x26fa009c3ef0ab2 0x303c009805b02de) (w 0xd41aa8015128e 0x5ec007c93f001e 0x121a009c8b7127e 0x2b744f381b90462)) (q (w 0x6bc45288450f22 0xed449f88b1116e 0x112400987690832 0x8e449b845a8027) (w 0x16e4ea8496802b 0x3c45b82e30025 0x238c2a58a1a8027 0x25ba02ec361116e))))) (q (q (q (q (w 0x3ac525867700c6 0x18e00a89d280c3 0x1fa426080610f15 0xaec01080d706ba) (w 0x1174226876901a2 0x140c1b0836f00ba 0x276425d81570526 0x21141aa84a71916)) (q (w 0x22dc4588035114a 0x4c2128871001e 0x1e8414e405d927e 0x1fa2033c631124e) (w 0x211c03080d7007e 0x2114020800106ca 0x3ac624889b114a 0x24fc45888b70f16))) (q (q (w 0x344212887100ba 0x944b740018026 0x3ac52586630cee 0x141c5438d248027) (w 0x68c033403f88b2 0x2dcc4e14061940a 0x226c45b83650002 0x24fc3c580eb00ba)) (q (w 0x11a2000c42510e2 0xd84060865f0796 0x2a24000801314b2 0x21140308725007e) (w 0x31240078035114a 0x22dc3c580eb1b8a 0x24fc21288711162 0x3c0c6805d1136)))) (q (q (q (w 0x11a2000c42510e2 0x18cc1b086e90ede 0xd46f087a10cc6 0x15449f800f0182) (w 0x1da405e85b48027 0x24fc00084490902 0x2ebc1114035801e 0x1b745028c2f0e62)) (q (w 0x148402c84151846 0x25dc088403f9b8a 0x746218355098e 0x12743a283cb0766) (w 0x226c458893f149e 0x3c21288710276 0x303c21c86dd0002 0x12746e280af073e))) (q (q (w 0x1e2c0758d670936 0xfe4090848101a2 0x1694452884506aa 0x4ec44d88b1127e) (w 0x18a421288710002 0xcd202ec00f0dba 0x43459189b901de 0x1da405e82e1020e)) (q (w 0x4c007884500ba 0x1a44458842510e2 0x148402c405d8c52 0x251c057865e80b3) (w 0x105419c83df07a2 0x54c3c58907066e 0x24fc00988a5006a 0x409d889b1162)))))) (q (q (q (q (q (w 0x17446b842510e2 0x10944388de1001e 0x4e21987e88003 0x5d201ac0e50fa9) (w 0x1a6c196870d11be 0x1dca02ec5810e2a 0xd43f1833700ae 0x1f742c0870b11ae)) (q (w 0x5cc10f4035885e 0x7d45c184d080af 0x36744258459089a 0x162c1718b03134e) (w 0x1c2c47e87150d36 0x19e2c08713124e 0x1f6a035c44d0935 0x1fa201ac035084a))) (q (q (w 0xd4009406f885a 0x1fa40e88e8c8027 0x11ea01ac5a509c6 0x138c037408785ae) (w 0x1f6401a80e50fb6 0x1fa201ac7e70026 0x1f6422a800513da 0x60c60a406f8026)) (q (w 0x2360f789ea8117 0x143f481170fb5 0x263a04ac0130fb2 0x353c0f583f1023a) (w 0x1f1c63e85d50a2a 0x129c4f880050be2 0x8943c982f5027e 0x1f8404a81e716fa)))) (q (q (q (w 0x1f74565874f006a 0x1fac4a580130fb2 0x1f7400287e900de 0xd43f080950852) (w 0x1be09e89e0806b 0x1364fb804d11ed 0x1c4c49389830069 0xc06640358b02)) (q (w 0x1f6401a87e903a2 0x5843ee40138026 0x10a43ed40358026 0x4e00987dd006a) (w 0x228c3f480051d15 0x4e3f380130fbe 0x1a3a01ac0cb0695 0x39423183e1017e))) (q (q (w 0x7e235801e812b 0x1dfa056c0f50f15 0x13468840bb91ba 0x33627083f68197) (w 0x35e2e08b370b85 0x3d61e4860305b1 0xa92088ca311165 0xe3c009411d93f6)) (q (w 0x4a620f8d3a824f 0x4ae07180ed1575 0x17ec67f80470721 0x367c32386510256) (w 0x4b65f0880e808f 0x4f63e885cf0ed5 0x526431800310e9 0x1a243198611008d))))) (q (q (q (q (w 0x1c32023c5810e2a 0x31842c0854b1326 0x58e04a875c82c3 0x5ce40781171021) (w 0x1cf2023c24b008d 0x2ae20bac73b0006 0xefc43a41798aa2 0xa3c0c2830f0026)) (q (w 0x18a446c81790522 0x5e622b80bf020e 0x274437852b02e9 0xa2c009816f0386) (w 0x9c43d5817f030a 0x9ec123817908ae 0x21442bf8005087e 0x142788868813b))) (q (q (w 0x2ee05d881082eb 0x2fe05f830f1671 0x21420bac1750025 0x10cc1df8a110176) (w 0x204205dc5e702ea 0x21945088457017e 0x2ec43a8851086a 0xa040ba40bf82ea)) (q (w 0xbfc0b7838682f3 0x9ec05f875a82f7 0x5d400c817902f6 0x4040d040bf8866) (w 0xe3c24641798642 0x14434886f1022 0x128c27b822082f7 0x64002886910de)))) (q (q (q (w 0x5d405d817b10ea 0x5d40bd82890a12 0x1427b886882f7 0xbec25e848c8307) (w 0x61600c800510d2 0xbdc08e80530201 0x98c00c85710322 0x27420684c2823b)) (q (w 0x13742a688671366 0x1443485210c42 0x16ec0c181850032 0x17b4432817b05aa) (w 0x5d405d8875017e 0x474408409d90de 0xbc40c18185013a 0x1eac05f817b0b76))) (q (q (w 0x12a04ec17510de 0x2ec43a809d086a 0x8c46898b1e8097 0xc546008c67164e) (w 0x21d4414886b0efe 0x219401885210096 0x2ec43a809d086a 0x12e002886910de)) (q (w 0x1cca04ec5ab0b01 0x2b043bf40bb8c8a 0x2e6a05fc7150d36 0xe3402e823516ca) (w 0x162c1e9806b0cca 0x1c2c47e87150d36 0x1762c08713124e 0x4a08ec1cb0025))))))) (q (q (q (q (q (q (w 0x964169416f82de 0x5ee2b0821482eb 0x4a0c1c001111d 0xc1440d4185838e) (w 0x8cc336418d8616 0x344c19683330612 0x84433f418f888e 0x1a6c308832d03ca)) (q (w 0x18e44258715008a 0x2f417085810942 0x6860028868833f 0x13a43c2801b0f05) (w 0x13943c241a989c6 0x6a4216878a835f 0xe641b88aae8353 0x1e243c681a90efe))) (q (q (w 0x6de5a78a828353 0x31f472981550dd5 0x129c0e98abd13e2 0x230441989110ae6) (w 0x20cc4888cb90f36 0x3dc1f541559182 0x344c44b41b99022 0x2e040358baa837f)) (q (w 0x72e0728a3a838f 0x12220e8c0e503bd 0x133407241d38916 0x7963e0843e83bf) (w 0x10820faca0b01c9 0x15d437042198ab6 0x8a64cf80e48447 0x39204fc39d013d)))) (q (q (q (w 0x674072422f881e 0x8d627988ae833b 0x11da11cc30f0c45 0x11340fe423d85c6) (w 0x91e2c58d9c83fb 0xd5a12fc3d5064d 0x26443eb42618186 0x5ea131c2570512)) (q (w 0x5ee2b082b70592 0x4a122c2450025 0x59c009416982d2 0x9c6159801282cf) (w 0x4a121c2430025 0x1b4009407380e6 0x5b60b6801280db 0x4a12dc25b0025))) (q (q (w 0x64c00941918322 0x6560ca80128327 0x4a0cdc19b0025 0x5ac00941998332) (w 0x5c60b8801282d7 0x4a038c0710025 0x65c00941bb8376 0x6600c8012832f)) (q (w 0x4a0e1c1c30025 0x72400941c18382 0x4e0e280128393 0xfa0c0c2e30301) (w 0x26d4560403f81ca 0x71618780e9139e 0x9d658989b50659 0x16e213bc19909ad))))) (q (q (q (q (w 0xa0648485810a9a 0x19a13bc57b04ed 0x752033c5810e1e 0x180c52c8b9902ba) (w 0xf2437b87070166 0x1a6c1718015126e 0x237c38a86110c66 0xc3c47840158e1a)) (q (w 0x6641b7877a82bb 0x22cc2af883709de 0xa2e2a88e5883ab 0x1c7c1f782d103c5) (w 0x5ac4ec82bb0726 0x1294645835502e2 0x1dec25381e709a6 0x22cc2af84ef0af6))) (q (q (w 0x6120f1c8370f96 0x11842ec829902d2 0x9c71e416980e2 0x16040cf84a10e2a) (w 0x78a0cfc0bd05c2 0x1b620eac19903aa 0x44a148c30b1556 0x722089c7691b46)) (q (w 0x2bd43c541c98332 0x7042bb822b1172 0xa4e0cb87a9054a 0xa6643883fd10bd) (w 0x104409d80f703c9 0xc0c2b2831e8537 0x16fc06f82a30552 0x23f446b857b0332)))) (q (q (q (w 0x6e44d788208567 0xae60158164856f 0xb7412688ab04d2 0x9aa134c6490c1a) (w 0x1352135c0b3049e 0x1b42164c36f0336 0x572165c4a702e2 0x1c54385868911fa)) (q (w 0x4740d3818482bb 0xa8c0c881ea834f 0x9763eb897104ba 0x11ea151c16f0681) (w 0x6643bd42d185ba 0xaec4b8832085a7 0x4da16ec16d02ce 0x70a09bc4110866))) (q (q (w 0x1ad217ac2a5129e 0x5ac25e42ff85c6 0x81c08e416b8a2a 0x59c14142078402) (w 0x65c07e835a8613 0x9f418440fd84b6 0x12641c6427d84b6 0xc3407482748613)) (q (w 0x1b6a13ac2890582 0xb04632830d01d2 0x9d43c0431f8512 0x59432586f48643) (w 0xcd649e84fc864f 0x1e321a0c2750ef9 0xd1638a869b04ea 0x3f412d80cf0545)))))) (q (q (q (q (q (w 0xc9e19384b48697 0xd5e44a82750f09 0x12721acc2750efd 0xc24199435d879a) (w 0x14d41888307037e 0x1a6c47d835d0cca 0x1c3448f8ca50e2a 0x6fe38989271666)) (q (w 0x284c31d8b911505 0x9841afcb3501ce 0xbc6628da086c3 0xdae1ff840108a6) (w 0xd821b7c1bf0b01 0x1a6c319891f127a 0x128431c87150e1a 0x3141b788410b02))) (q (q (w 0xdbe08a8957100a 0x24f44028ca506c1 0x18cc48f8361818a 0x18e438a870d0d36) (w 0xdc606285810942 0xdbe208832906dd 0x160438a861106e1 0x1044194836f0f02)) (q (w 0x2c4c44a8d4486df 0x4746d0822b09be 0x38c02f86470c06 0x1284095815701da) (w 0x184c53a8325127a 0x9cc160824b018a 0x18cc34d857f0512 0xdbc2c087150c22)))) (q (q (q (w 0x19340b2412b8852 0x117c0fc84b1069e 0x8f4202826f1632 0x184438682e314c2) (w 0x21720fcc0c50e2a 0x4ac1b7c85709c6 0xb4411a823c8257 0x192c0b28280847b)) (q (w 0x7ec5c38d3d046a 0x1a6c38688df0c22 0x22aa0b2c5810e2a 0x5940ec858f064e) (w 0x9041e9823d0182 0xcb410882690cde 0x7ec38989271096 0x1a6c38688df0c22))) (q (q (w 0x59617185810e2a 0x6fe43581bf0efd 0x21fc437808b01c9 0x1fc40fc8882846b) (w 0x7e60fc8580847b 0x138c4374269894a 0x4ac3dd81170503 0x1a243f9877c8257)) (q (w 0xdba193c5810e2a 0x644178412b8256 0x17643a682a50072 0x95c12d827d0fae) (w 0x9d43c443718aea 0xbd40c882ae86eb 0x96c12b816f024e 0x1c5434d835686f3))))) (q (q (q (q (w 0x26ac1a588c10b02 0x26a4227435789c6 0x4ac271887906ae 0x230413a811486af) (w 0x1a6c4d588a10696 0x113a08ac5810e2a 0x1c4c49381151596 0x160208ac87f0b02)) (q (w 0x17c08e4345868a 0x4ac1ab81148697 0x237c54786f0822b 0x4521abc455123e) (w 0xa043e041158852 0x396c434437f8006 0x138c72d886e8703 0xde21c0c8c10702))) (q (q (w 0x26ac00883810aee 0x1c341a3850e86f3 0x118c1748581013a 0xdfc2528379089e) (w 0x45409589ab02de 0x253c0e0409d86de 0x1a6c1a041158542 0x20c00e412b8e2a)) (q (w 0x20e008859d1472 0x4720e0c4e310f1 0x30bc02d42a180e6 0xdbe07483248683) (w 0x4a20dfc0e5037d 0x5ac2ec81ed0ace 0x6643bd87e5094e 0x5c60b884028253)))) (q (q (q (w 0x7ac1f889f50576 0x129c4f8816b003a 0x6560f381950336 0x12bc02380270941) (w 0x7e406282c11042 0x12ac2538c7d032a 0x3512013c573098a 0x11c4fb84e91142)) (q (w 0x3b4130817f0c06 0x1a24308891f01c6 0x55c31c84a1030a 0x150c38a870d03ee) (w 0x20cc2c0861b12b2 0xb040138273018a 0xab2013c4c50afe 0xdaa023c57308c2))) (q (q (w 0x1ac402341ed9c86 0x66413b8565018a 0x274008836d004e 0x22c0df8234804f) (w 0x11e0138581047a 0x394454080e50cb1 0x1782013c027008e 0x17a400f89f103a6)) (q (w 0x15cc2538c7d04d2 0x4404e8429022e 0x45c214886f0cb6 0x31f40ca401f804e) (w 0x552013c573094e 0x11e00f801106e2 0x20840cc80fd03c5 0x11e00f809d008e)))))))) (q (q (q (q (q (q (w 0x12fc281834702c1 0x20cc253816f097a 0x22e2d28813025a 0x3f466481690575) (w 0x95c12d8199135a 0x7c04e80470116 0x22e12c820c808f 0x1a6c444831f0f05)) (q (w 0xaea0aac5810e2a 0x552038c06d00e2 0x4404e802709d2 0x22841ba4155808e) (w 0x160438a869b02aa 0x66c15d4155808e 0x5a60f3840302c3 0x11c0aa88a90689))) (q (q (w 0x142a0cac43d02ab 0xb040aa819510f6 0x3322023c0470512 0x96c0cc827d0bb2) (w 0x1a6c1ac415584ae 0x5540dc85810e2a 0x27407284a510d6 0x4020aac047003e)) (q (w 0xbd40c2822100da 0xaa4664897102ce 0x15cc12b825b0332 0x1c5434d8274832b) (w 0x5520dfc3990b02 0x396c4094155887a 0x11c0aa8865032a 0x11e00f809d0022)))) (q (q (q (w 0x144c32d41558852 0xef465e85e103a6 0x15cc00885e90de6 0x11c08b886f013a) (w 0x2740088194808f 0x20a41ca401f803e 0x129400f817310d6 0x7e0aa8117008e)) (q (w 0x218404e8011004d 0x11e00f883d003e 0x2740cc81e71079 0xa8439d4155803e) (w 0x9cc42589b90456 0x1edc38a81570d36 0xb8c0aa880f0b02 0x7c42e857f008e))) (q (q (w 0xb4428282b8808f 0x193c3368bf71156 0x212c4e981fb0462 0x237c38a86110d36) (w 0x160438989270e1a 0x4a441e415585c6 0x1314008829b10a2 0x2422094c01f013a)) (q (w 0x4c20b81570aa2 0x17c31d822b0092 0x304c3d080b30666 0x18cc41280eb1ace) (w 0xb8c4dc870b11ae 0x1df42c087150d36 0x218404e819910ba 0x7c02388510252))))) (q (q (q (q (w 0x11c19388508253 0x11e00f8129101e 0x7c04e801b1079 0x4ac2c04047808e) (w 0x11c407809d90b2 0x139c44c401f803e 0x4a600f804789de 0x10da095c4ef003d)) (q (w 0xea0cac23b1a72 0x27c400e848f0432 0x1d2c5638123094e 0x1e22091c57306da) (w 0x160438a863306de 0x7c4598123103a 0x21fc055812b0252 0x27c2055c4290256))) (q (q (w 0x45c4374123894e 0x1d02055c0ab0256 0x74e47d835d1666 0x2b1a02bc20300ad) (w 0x2ac40e81290036 0xdd2055c01f0256 0x2ac2c087150d36 0x2172055c12b1142)) (q (w 0x7e055801f09de 0x1002055c4591699 0xb7c4254129869e 0x21e400d88768257) (w 0x21f20f1c4e709da 0xa24160860303ba 0x7e611989ca83bb 0x41a00ac22d0029)))) (q (q (q (w 0x80e1258c0b066a 0x7a10cc0af0c71 0xc844094235884a 0x4ce0998712847b) (w 0x184c62f82d70405 0x8f643d823c8407 0x8f2134ca4508cd 0x2c742fd423d8d36)) (q (w 0xab611e87148543 0x8ec055835d13c1 0x325419440ab80d6 0xcc215cc4f909ea) (w 0x13474a42d1968e 0x1a2418d830f0356 0x1de1268076809b 0x184448f83610649))) (q (q (w 0x1ba436f869b0c66 0x6ae062849d17ba 0x247c38882610219 0x1a4c34a8a1312ce) (w 0x2a24184853514b6 0xc6e06280770cca 0x51c32e815f04d9 0x1a4c0738a1312ce)) (q (w 0x25346898333099e 0x2c7c3328a890612 0x6ac073c0c5079a 0x2bcc1e68308828f) (w 0x1dc2f183ab18ce 0x259c48f826082bf 0x296c1488693163a 0x2a24184894d0a6a)))))) (q (q (q (q (q (w 0x114c22587990cca 0x31c16f80c500ee 0x6ac3c540c78496 0x2e4496426d879a) (w 0x26ec605818b1a26 0x2a2429a869111b2 0x114c22587990cca 0x1a8205cc30d0496)) (q (w 0x2c641378d33005e 0x2534689860912ce 0x1dc229844b0f32 0x2e41e681aa805f) (w 0x1e2c4588845114a 0x314136802e80ef 0xbe4588845114a 0x114c2258307028d))) (q (q (w 0x2114452802f0f16 0x149c2a4402f9162 0x29d406384ad079a 0x9c4b386fd111e) (w 0xcc444d86930d2e 0x2114452830b00ee 0x44458802f0462 0x1e2c0708aba804f)) (q (w 0x21141458da10c8e 0x11846bd4077818a 0x226c1b6819904ee 0x984022807709ba) (w 0x259c48f8711021a 0x296c349869501be 0x207c22280c50662 0x22c40178231004e)))) (q (q (q (w 0x114c225815e804f 0x9c45c80c51682 0x10b44588845114a 0xc2017c68d004f) (w 0x9e01780270822 0xbe44d84dd0305 0x22da03bc0e91931 0x17aa013c027174a)) (q (w 0xa5418282370056 0x32041998c0b13d6 0xb8c34d86890c22 0x92c03b402b8496) (w 0x9e216802680ef 0x1a3203bc0770ef9 0x2a205cc455085a 0x263c583803b053e))) (q (q (w 0x79c3ab801d07e2 0xdb42bc84a70246 0x89409f85f10baa 0x22c45978b7d03ce) (w 0x226c22b8769092a 0x2e445b842510be 0x2b8c0088449004e 0x39a013c42d004e)) (q (w 0xf3418d8311060e 0x2a63e188788077 0x214a05cc0051cf5 0x10a444040c78852) (w 0x215a013c027085a 0x74a070c89d08aa 0x2ccc01d40e7924e 0x43201dc8fb093e))))) (q (q (q (w 0x247c091c32506c2 0x1b7c34d86330c22 0x3143c5803b0dd2 0x9c458842510be) (w 0x4fe4408845114a 0x1e2a0a3ca090659 0x4596415f9922 0x6520c1c13f1162)) (q (w 0x1ba434d86330c22 0x217c062878b0076 0x229401388b10306 0x9e09f8881108a) (w 0xaba01dc01103d5 0x44178413f8022 0x656008831c8307 0x9920d5c0110711))) (q (q (w 0x444a741d38022 0x5ee008817a83cf 0x4520f5c01105b9 0x4417a41158022) (w 0x46008825c844b 0x22c2013c429004d 0x2804086402f805e 0x9e216802684bb)) (q (w 0x215a132c0050885 0x1a6c249426d89ca 0xa46062877c84ef 0xa5642b8a811139) (w 0xf845d889c919f5 0xabe35b878a853f 0x19dc37480491bb5 0x49893a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811519096),(1,16979255381),(2,2040039),(3,136899667329052),(4,1148557009911996468),(5,207993875794555023565875363844),(7,1117018615964434484),(8,9408668240540165390376),(9,792724804889280552),(10,62642404879895225513570605913870794793),(11,126459139506230),(12,136901613223976),(13,127008962437172),(14,14631420108),(15,17114497145),(19,14429388853),(21,1072093857122443874072489549877),(22,139103053660317),(23,136354878627960),(24,16710811732),(26,12545173134338767101957),(27,4686036006804967432252),(28,846777896961876020),(29,12483674284),(30,1026937270857162836),(31,172884047721946165269810483394343495499798),(33,391843406231445511),(35,15436029993),(36,3579060207449779912711),(37,139104932773974),(38,8782597827190121217891506290049028),(39,846783027168961058541601931340),(40,4686036006804967399509),(42,136353737015382),(43,8449410521610939695156),(44,15237582624166085582870),(45,103373488231170262975479839),(46,314474553374939047715848863761),(48,71282386854973059356451552995483762706),(49,58491711198744486762382038505127059497),(51,38388007003776739223027765),(53,193522435891291),(54,9195020328),(55,435582201118127718644768872790005134082079),(56,9799016488),(57,9731907624),(59,954809304517894197),(60,1013406683718885509),(64,224307217989731),(65,9408969993260071264399),(66,12987976057451650277382),(67,169328750534676),(69,846779546632224820),(70,11363464595622852960301),(74,47834460512285),(75,10330555025432120459270),(78,116556353404983),(79,8302030241950000717958),(80,1008876143908749365),(82,114859316620748507757060116),(83,4612231012262926278687),(84,139103656788064),(85,7140200499893631937158079205154847),(86,1116962534630023223),(91,7896165820435117408342),(92,1121519460101652521),(93,3137823),(95,1697974715786379324),(99,118211727851604),(100,68725181423645),(101,421967749321867146498696024031951474458663),(102,954829098478895145),(103,86321663098932),(104,1031445275242373267),(105,117107988783156),(106,136901412487222),(107,9445872513899270996140),(108,117108525670452),(109,117107988668468),(110,125352446074910),(112,9298194957618987671645),(114,8322211925),(115,8701847000544631975580112450297887),(121,572010484359159839),(122,6491064357977840128391881859153926),(123,139102516093015),(124,212945636025492529259076435972),(126,968374534258720808),(127,77077101642719678421942406),(128,117657878831238),(129,53332153114677),(130,3394583760612337287176),(132,8265105231898758266933),(136,1441290426740285488),(137,5760818392849094546946796638666783),(138,472950223541218124266982146088),(139,8120885333),(140,991299),(141,9224371956933029240979),(142,828759099466383400),(143,77380661402825823706374290),(145,56498680954587786051207315296910303252),(146,6490650879657268016648745268994077),(147,1031427681042202664),(148,841897153395179037689869664260),(149,66524010643501),(150,9298113876332685008950),(153,207266331238429),(155,1139547609955565655),(157,139103723774005),(158,1135023664799686749),(159,103915527053364),(162,2150190459327278751542655389589525),(163,792313664112103621507208634372),(164,1144053407936053374),(165,16913375373),(166,563003285440004149),(167,8215222669483448878810431394062357),(168,311995045965313444841175523358),(169,188022595969046),(170,309521583996830006806919421992),(172,69824827285557),(174,207266465112086),(175,9150157083689821634615),(176,1040423332942479400),(177,8264843959346146222135),(178,20937876534428224798209347667406266408),(179,95118829191208),(180,8523427204576987725864),(181,1139536614974136360),(182,90718635196456),(183,125905154768936),(184,127008962027560),(185,963886880704634934),(186,9224227824150619832372),(187,4612231012260845641759),(188,9187442423493500772404),(189,1130504673217904692),(190,572025877991956511),(192,5699666615676275420161756730138644),(193,139100905914420),(194,828753601908244520),(195,4685981954811802279998),(198,32038969473762418837610500),(199,15090877874001274118185),(200,100617059360808),(201,96218475716648),(202,7859141735599918260276),(203,100616522227752),(204,127005875298344),(205,127004801294376),(206,69824827531293),(207,544993833457721373),(208,136903559790678),(209,188023401275399),(210,69825901289527),(211,69520023849405603923410984),(212,100613635866654),(213,76473819184913245789143092),(214,1697904891965546503),(215,126451420831774),(216,12013690932),(217,8523224525002509697087),(219,5679337158002905117586178705793055),(220,1139528365683712054),(221,101716034101288),(222,138555176222816),(223,9335016388173643989047),(224,1035951067718623328),(225,828759099600830504),(226,96718751587158889660342303),(227,520009945263184050020176301457185836482604),(228,8523224525002375233576),(229,68177841807427),(230,14906410433264648798261),(231,15385147560757058314260),(232,68177841971287),(233,9445872497402972569652),(234,9298199445277173030952),(235,34088887173140),(236,311992928758686608703401328670),(237,4612122901679660310548),(238,14943123754333335764996),(239,186922815889437),(240,7896161296495799861303),(241,8264965570280584282153),(242,1139537163924963430),(243,12819341489),(244,1711437685778645052),(245,77078208303230768560635944),(246,56498437043202909633437706374795796500),(250,53332153114694),(252,68727597277225),(253,114859760166774358537576493),(254,68726725288027),(257,435612943491313339643826040559154233778196),(258,1135023661846896693),(259,1067454278367510568),(261,15906668685),(262,846777896962129972),(263,828760198978109492),(266,846777896961998900),(267,136901614297140),(268,10000211990),(271,846774597487591476),(272,846777896022474804),(273,1153061707776221399),(274,609123627862609962203474067496),(276,53332153114644),(279,53332153114655),(282,17114521721),(284,572004985458843670),(286,1950181796168540256),(289,97318524297256),(290,97318390079528),(291,14094753694022233456687),(297,30238650310675),(298,262462330902642123870004674578),(299,12282388532),(300,12550823988),(301,101717106917416),(302,53332488126472),(303,62128917020689),(304,12545173125540526235653),(305,9408668240540165390388),(306,136904499404841),(307,103916399468596),(308,4237560836368527160984127735627865377598488582),(309,169328347742227),(310,1035944470111748137),(312,136901614297128),(313,136351858475061),(314,1441218408326029343),(315,1950181792477347900),(316,153934379589637),(317,139100905775156),(318,1139511322648936488),(319,9445872513898733871156),(320,117655865188438),(321,846777897297674292),(322,1121499673590530100),(323,9334881264244320411700),(325,841829452995734164010535272452),(326,436899747228737567),(328,116551789559829),(329,2765551049792613207549419488346161350449791016),(330,9298194957618987671605),(331,954848891298807869),(332,9372062999814012846200),(333,1139477233024032821),(334,7139717699651274885040506790789124),(335,38388006967746292265689119),(336,119997324875345461044887556),(337,8449437548705657290792),(339,96723142196017547772608572),(341,2892057),(342,1697980217035792480),(343,1116962534965837884),(344,140754199961652),(345,124830114099735461374910504),(346,846777894210412596),(347,115460311799385593162940447),(348,210015244607574),(349,9798992004),(351,36573769570983024439762984),(352,1491011),(353,11252991316006586122306),(355,9076626847211917049908),(356,130857386958888),(357,1040457422299242536),(358,9076838540034977226887),(359,76169374120717993496444980),(360,115464223085589967931891759),(361,1040457421293019176),(364,14906410433264178602025),(370,175926021578769),(375,307041168527758110209454997532),(377,76775866172376164510892084),(379,9076626847213594787892),(380,1022420481855488052),(381,1022418281489924148),(382,68723436609558),(383,562997787881807903),(395,77380587498732847335899188),(396,210015244214303),(402,153937332576278),(404,7181353014),(405,14020966716627682312237),(411,22951944211),(412,262474421489161483201370275844),(413,8449437548707335872564),(414,563009333559525436),(415,1139547059529613432),(416,871613161145138883792630112287),(417,563016480384786461),(420,1878069770868924493),(421,828759099465596937),(422,1153060607525888052),(424,1153060607123234868),(427,15385147560759206051860),(429,7932928714642998607924),(430,193521630584911),(431,3568500365629846266116855844693788411654381572),(432,462837194379983143331490326912289204264969),(435,1468229558850871302),(441,153935319130120),(443,9150598491985956544632),(445,9408969982263881269300),(446,436899747228958775),(454,15053020595190753755202),(459,7896161296496068403286),(460,139102583947294),(461,69827377684535),(464,14021110831815758454861),(465,113945944516667357480370207),(466,846777895552704564),(470,1026937276494618756),(480,1139511871331786804),(482,139653278580777),(483,125909249073204),(484,153935184994309),(487,127008962699303),(497,959370087072161844),(498,8449568153646620778548),(501,1139528367697477686),(507,116556286443604),(509,4686017988557764313119),(514,1697903792789823493),(516,3210116313280856645670),(524,121510330744989),(525,136904230830164),(526,819740899793092629),(531,69826371051575),(539,6491064351630204812161234313224223),(541,123323420617485105863606301),(544,572025878663045151),(547,175930383654953),(552,2535563671855448907461402672087084),(557,1842008535035191302),(566,314470926228504770714490249238),(567,842263300809064500),(568,8449491592452016078900),(569,563012082338471996),(572,136347495751781),(574,1112490274036547605),(577,1117010369560412188),(582,1026938370368790614),(584,69822679531540),(592,8120336392),(594,138552828133500),(596,15436906723),(604,97312617979935),(613,4464562473632761446429),(615,32988570238996),(618,130857387475110),(621,47832447049748),(637,1040401341031833655),(638,421967749342159459622661963987299036487684),(639,227054990057503),(640,117655865049129),(648,55010737023477890375409718),(651,562997785868541981),(654,138554371571884),(658,69827108986911),(660,572024228724490271),(661,508960090381336593),(662,8120352776),(669,8195039380925048233427537897537589),(670,75566055071188231870718099),(681,1927607717301207090),(687,138553901154425),(719,4612172460519162568735),(741,572024229395660831),(748,140200551833772),(750,1139536064412590180),(762,15790975927630359339028),(766,176477455425558),(768,14352138904777051815980),(770,1842008532686258180),(773,563017030408970281),(775,1535796199658586172),(776,3547445),(777,1261074419808641029),(779,3318025),(786,1540278902792986631),(787,572025878663102526),(792,3514649),(793,3547417),(794,270245118055989268),(796,8120352788),(797,19948751844240868136501252),(798,3514653),(799,3547421),(800,391846156621488148),(801,1139536064413335652),(802,3547423),(810,1008876143640313943),(824,66524144853014),(825,69827377356841),(828,12544348966810663755796),(832,279253416688271382),(834,391846156621488157),(836,3547447),(837,1116968032187777040),(845,3547457),(849,3318085),(851,3318087),(853,3318109),(855,122113314174698170788184105),(859,69827377463327),(860,170427993604127),(861,277330608654923736974124138512),(864,2793793),(867,572025879401054268),(882,28790497372),(886,3416421),(892,1144040764491153529),(895,9150157084790876725330),(897,1860053722890649650),(898,139096342003799),(899,51177427936563469212387987541813526534),(904,3449113),(911,9224480046622218576019),(912,262473513614020486333089488900),(917,421967749342159459622661977500297076244501),(929,194069977014277),(931,68177842012247),(934,118209782145156),(943,129757741351049),(952,139652406165588),(954,1144031967324389497),(968,68727060791341),(974,69827109249055),(976,18790662149),(980,855785096552194183),(983,8121049129),(985,1040445876286398599),(987,563016477566214180),(990,2150158270771006118231380328521732),(991,11363685274753373151252),(992,1139537163924217958),(996,9224480048822248685746),(998,1135032458745421865),(1000,954848891298914397),(1015,58488547095799759426026121008758931484),(1022,11437553349376742924335),(1024,3568500366627193245553119526452629703219101700),(1026,169330495414325),(1047,139653278580857),(1052,572010482547023901),(1053,12618969110134265266198),(1057,9372081033456257859768),(1061,8120664112),(1069,1261055727171174407),(1078,1711436586065502237),(1107,9408960990459668168788),(1121,567044848352715553701045698645),(1123,210015244755006),(1124,188022327517206),(1125,157233854013454),(1127,4612077878326159654932),(1129,1387155418501308469),(1131,3383639),(1132,3383607),(1133,279253416017051668),(1135,3416445),(1138,563017030409396301),(1143,1387137825576951828),(1145,1544804495337644054),(1148,1139533859148005463),(1149,1585329197751640141),(1150,3383679),(1155,188022327394335),(1159,100063678742569),(1161,1148557009912299708),(1162,136903425523796),(1164,1035953273654157408),(1165,4686017983609291055124),(1167,3416405),(1170,572025880273715260),(1171,3514721),(1172,508960090381320209),(1177,572025878327296055),(1179,153937466695687),(1180,210015244730423),(1183,136353737015392),(1184,4612172441276031361046),(1190,262470492037476332793191841836),(1196,544965795038658580),(1197,9408695262688423854230),(1198,436899747228794935),(1201,62128917037073),(1203,3416373),(1212,3514709),(1213,140204713124024),(1215,175925887459383),(1218,1026890542149828695),(1228,85838345315539249942134796),(1235,1711436586065690677),(1236,66526963736605),(1238,968375087236694163),(1242,299613528476531288644071596054),(1244,175929444237329),(1246,9150553435095270719608),(1247,125909249728676),(1250,175930249445405),(1251,3449175),(1255,175930383663135),(1257,123323420671532150286983234),(1258,188022595969055),(1265,116554071703575),(1266,954846144130785364),(1269,1387141674270367780),(1270,8120967260),(1273,175930383720496),(1280,18858385500),(1281,1842020080779714564),(1282,3514711),(1294,1396185707164639270),(1297,53332488470588),(1302,210015244214327),(1305,1751958533391613983),(1306,1396163716931960863),(1307,16711024724),(1310,563017030878797872),(1313,136901412159542),(1316,14020088513050473570349),(1319,193521630584849),(1321,127008761110663),(1324,1787965337157812228),(1325,34088081866772),(1326,9076626847213795401751),(1330,153934379532305),(1341,126458870571104),(1344,68725986992181),(1345,1783483730447679532),(1354,1157562001888608368),(1368,1035945576267300947),(1371,123159597482080),(1372,414377900465373204),(1376,175930383761439),(1381,193520556744733),(1382,105181121517887267174752284),(1383,138546787311639),(1385,391859901523484692),(1389,21542740060),(1395,153935319212039),(1409,1711437685778513980),(1413,116558702747783),(1415,1117019159479066665),(1417,8120680496),(1418,1135007172124975158),(1419,1135033560404377661),(1425,175929444237353),(1427,572010485097603134),(1429,170428463505427),(1431,136354743590953),(1433,193520556793941),(1434,153937332396051),(1438,3394583749619435692052),(1440,136347965653055),(1443,14094708658021262041135),(1447,14647975849154721423391),(1450,227057674412054),(1451,1589840491611349014),(1454,14020097521898996146236),(1456,130857387704535),(1457,208915598639163),(1460,210015244132399),(1464,1711543788650594349),(1466,20605184100368234123130393486312914948),(1469,25636626491),(1472,14094897809210108289103),(1473,175930384293947),(1475,175930249535519),(1489,68725651234847),(1492,69827176153148),(1500,15301525545),(1501,69824827285552),(1505,572025878663102524),(1507,572010484694761501),(1509,14094352912690812280894),(1513,3579051190356531208221),(1514,193522435891285),(1529,572010484694507549),(1532,210015244755054),(1539,170427993702431),(1541,1396172513025081391),(1543,1022438075987951764),(1545,153937466613768),(1553,436899747228958742),(1557,4612122918174616682518),(1559,23623114829),(1562,227054990278678),(1572,563003285842878486),(1576,252559716987521837668862312452),(1583,1387141674270367764),(1586,175925551824927),(1588,1531277205324726301),(1598,140203236540623),(1600,175930249560117),(1601,188022327369750),(1602,1585329197751697425),(1605,127008962683044),(1606,129757741752484),(1610,1720444884832075831),(1611,1441214006856851487),(1617,1396185707164639254),(1618,186922681524277),(1622,69827377963063),(1626,1441221703773904944),(1629,22951944259),(1632,1441203012210237461),(1636,8523251547150365376678),(1640,572025879401341013),(1642,572025879535558741),(1643,11363649242107862130708),(1645,227054990114871),(1652,170979897286678),(1654,68727664812061),(1671,12618969110134265028615),(1672,262474118076930293647676858374),(1682,436899747228958751),(1684,55617340012335922936791142),(1685,208915598762037),(1715,153937466613780),(1716,1261055727976570909),(1723,1387164214124494893),(1732,15827783850135449673749),(1744,762659319474213650280250245124),(1745,1116978477548609557),(1748,1008892084881104917),(1757,210015244754991),(1762,4169428084752130891798),(1763,4612122914325990129684),(1764,69824827531319),(1765,9298190461722317791396),(1773,238050106138632),(1774,102769025226775806978719749),(1776,136347495620631),(1778,9408956494009484279928),(1786,8264713370900475076690),(1789,391846156487016468),(1791,12214525975),(1795,136904499298400),(1796,136901412257846),(1801,175929444253713),(1811,16711024736),(1818,1153058406153371702),(1825,12544240880419606929428),(1837,66526292647991),(1841,1116958684124717109),(1845,136904633532512),(1853,1035951067181613097),(1857,1261131047409213460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a442a588d7009d 0x1242a38333147a 0x37ec0fe838d08b6 0x18ec6ed404f85c6) (w 0xf341ae80490dd2 0x304059878b009e 0x13ac45288451bf6 0x217c000888f0a0a)) (q (w 0x22dc171825f1502 0x3784458802710e2 0x21c409d88b708b2 0x141419e889b004e) (w 0x2a0442f8001111e 0x226c09d88b705c6 0x601388711162 0xba024c181020d))) (q (q (w 0x40c42f402f898a 0x9c4388001005e 0x133c12681508003 0x24fa017c63503ae) (w 0x398c42f40018002 0x601388710002 0x13e05e845d04b9 0xc20a8c42f067d)) (q (w 0x12c43982ed029a 0x290a0a6c001004e 0x39400082e10d0a 0x20e41cc4181829a) (w 0x9c219886310c2 0x10ea0ebc00101ca 0x6d408641fd9406 0x1a544b3871104de)))) (q (q (q (w 0xb8405e8b230d26 0x9c421988a6836b 0x9760728a36849b 0x3940eb824d036a) (w 0x6060a681810002 0xbb428b8bc31045 0x8c0fe41b588ba 0x206440e802f1332)) (q (w 0x13c6b386df0c7a 0x73c2fa85171402 0xb0422e82ed017a 0x5340c081b50b92) (w 0x76421988588047 0x4bc10881f3058a 0x18f44e28d691332 0x17d40ed86930c56))) (q (q (w 0x2f45e18a81039e 0x4144845d05da 0x8e0118181029a 0x18a003c103000d) (w 0x1a5434c8711124e 0x1c000402f9646 0x1e01180270eb6 0x9c43281370379)) (q (w 0x32420d40238002 0x4003875d0046 0x1c21a8000800f 0x8e2468868800f) (w 0x72025c04b10e5 0x10cc000404f87b2 0x244c16a807680c7 0x1124146877c80ef))))) (q (q (q (q (w 0x7940d2814900ee 0x12c0728861000a 0x126a03bc0270002 0x1b741f380bd8fde) (w 0x9340a48059007e 0x4846e2807707d6 0x7944128859000e 0x12c0728861000a)) (q (w 0x214c4f180270002 0x402580e500c6 0x140f284e5004e 0x12c072806310c2) (w 0x12a003c0270002 0x4003802704ba 0xa72003c001086a 0x1ba406080b30346))) (q (q (w 0xb8c01586410da6 0x7642c782688057 0x16c19b8211046e 0x235c64083330346) (w 0x1a6c319861111be 0x11cc37486df0dba 0x21e201fc02b05c6 0x278c0244059852a)) (q (w 0x18c540882510b2 0x17244214049800e 0x151c199405b8b4a 0x127450180610d32) (w 0xb8c02d803f13a6 0x12405980c10ae2 0x2094015880f04e2 0x142d2805910b2)))) (q (q (q (w 0x2a0403180270212 0x20940178001000e 0x4241718a8110b2 0xae013800700c6) (w 0xac42982ff0f01 0x1c03180270212 0x1694102887e804f 0x10d40138063000e)) (q (w 0x297408340018002 0x1e349862b065a 0xa82013c2470e0d 0xa241608a831a22) (w 0x27cc5a380ca8057 0x5641878a1d0572 0x23f438a86890d36 0xbe00085810e16))) (q (q (w 0x22b201fc7c11139 0x13e427a8329192a 0x328c071804c8093 0x3294412404d8d12) (w 0x234c390826e80b3 0x1860c882a480b7 0x2172031c19f0001 0x1dda03bc0c50846)) (q (w 0x8d441140c987f6 0xfec3bf41039022 0x227c11a8868826f 0x56627a8bf8829b) (w 0x6063bf82350f1d 0x67e43282351109 0x13f20d1c24b0e55 0x22b20dac24b1816)))))) (q (q (q (q (q (w 0x21320e7c86b046a 0x220a0ebc829046a 0x6e441041d991f2 0xbac3df80a48373) (w 0xb7c0468cb4814b 0x2a6054889c811b 0x28720edc77110e9 0x602065c30f0196)) (q (w 0x1c5434d818184ea 0x224c11a886683e7 0xb2c06882ba83fb 0x8161d1878481a3) (w 0x22d2065c2d10195 0x2108c86f046a 0x26c0f641198232 0x98407c824f04d6))) (q (q (w 0x81405441ed808a 0x2a600085810232 0xba102c2d3101d 0x160438588fd145a) (w 0x81442a402f8002 0xc940f6810c840b 0x8de3be81ed818a 0x4641d1802f084a)) (q (w 0x247c38a86110c66 0xbe00085810e1a 0xc3c50e817f1795 0x1c2c47e87150d12) (w 0x191c3008330849b 0x1a41458da1047e 0x43430b804504c2 0x18cc34d81cd020e)))) (q (q (q (w 0x2014062870d123e 0x42c087150c22 0x13a42128205039b 0x42c0836d049a) (w 0x21fc03b8122840b 0x390a03bc78910ba 0xd7c07c826b0136 0x314083810d008a)) (q (w 0x1da01ac035100a 0x2a40178205084a 0x1c5430886330d36 0x42c0870d123e) (w 0x160438588fd0092 0x18ea017c001046a 0xac086830b05ca 0x31440280ed01c6))) (q (q (w 0x184443183250c26 0x109434d86890c66 0x73c08c85810e2a 0x20ba015c001046a) (w 0xdb4015810305a6 0x4017814d046a 0x129c52980d08057 0x21ac08c8136805f)) (q (w 0x32a024c0010056 0x1de402886b061e 0x21ac25581cd10dd 0x2a401a88668153) (w 0x23f4217885100ee 0x1a243198611123e 0x1c54386870b0d36 0x443581190b02))))) (q (q (q (q (w 0xd6015804910ca 0x21ac024c1f30b01 0x1c7c15d40778002 0x7f425382cb14a6) (w 0x165c2b9886f09d2 0x40a054c875003e 0x21cc01a80a900ee 0xae000802b10d2)) (q (w 0xd600081cb057d 0x129c0178c7d0831 0x27541ae80bc805f 0x235c07288b30f1a) (w 0x160438989270e16 0x40e881cb00c6 0x1dc21781d880ef 0xac208829b094a))) (q (q (w 0x7dc62f402b8002 0x215a03bc00112b2 0x4aa05ec0c5084a 0x160438a861111de) (w 0x2b0414880010197 0x1c5434d842505be 0x346000802b0b02 0x109443180c50195)) (q (w 0xac000823501a2 0x27ac0ab80b68197 0x31442882df1aee 0x160438a861100ee) (w 0x32c01f813b0056 0x160203bc0010496 0x4ec16f8001017e 0x4ec03b88110152)))) (q (q (q (w 0x4065803f0056 0xd601a88728057 0xac01a81d50371 0xae00080cb007e) (w 0x256438a815b0099 0x22540a680bd0b02 0xa2416080010822 0x16041b6824c806b)) (q (w 0xd601580350002 0xd4024c1cf0091 0x13a01ac0010822 0x4a4566404d87b6) (w 0x164424e8c2f0936 0x26c66b80810e06 0x128402280f5049e 0x247c308870b0c72))) (q (q (w 0x18c38989270e1a 0x1a8c0c786330792 0x1c5434d82d90d56 0xe8c14880010b02) (w 0x109402c84110652 0x1c3448f80350056 0x2022c0010b02 0x111c0db404f89de)) (q (w 0x18c214878080c7 0x184434d8087018e 0x247c02c84110652 0x1c5431984250e1a) (w 0x31a03bc0010b02 0x10940228077018a 0x84201ac0350056 0xd40008411009e))))))) (q (q (q (q (q (q (w 0x8cc42540358056 0xd4015800105be 0x4ec027886e806b 0x401a803f0056) (w 0x4277802a806b 0xca2015c0351166 0xb5c0da403583a2 0xc3c651808d065a)) (q (w 0x11614482c10572 0x73c10180c503b5 0xa2430982c1008a 0x184431986890d36) (w 0x160438588fd0e2a 0x1de00082350822 0x109402c83fb046d 0x247c38a86110c66))) (q (q (w 0xd420885810e1a 0x206000802b00ee 0xc94086836103d9 0x75c2128863018a) (w 0x8d403b80350102 0x1844319869b0822 0x1604386891f0e2a 0x11203bc0010056)) (q (w 0x1a2434d81a50c26 0x23f438a86110c66 0x11600085810e16 0x407b8829026d) (w 0x1641fd83988103 0x2042c0870d123e 0x11401a80770002 0x68a01ac02b0002)))) (q (q (q (w 0xa2416082df05ae 0x68a022c24b1816 0xcb44f581ef060a 0x1a6c10180451096) (w 0xa2416086110c66 0x1c54344824b1816 0xa02022c0010b02 0x206000805981ee)) (q (w 0xd4040801f0291 0xd6015800100ee 0x401a84e70055 0x13142148a7a806b) (w 0xd60158001006a 0x138c01a870510dd 0x1e3201ac02b0002 0x157a03bc8a90682))) (q (q (w 0xac01a8081898a 0x464033402b8002 0x1c3446f80359a56 0x21e000802b0b02) (w 0x2363b682350eb5 0x3204309818d0215 0x47434d863300be 0x55c38a822b03de)) (q (w 0x1edc2c082731096 0xb8c000857f0512 0x8d43b8409b8056 0x21bc27481fc8153) (w 0x2a40848875005e 0x234540809b0206 0x125408c814d039e 0x21c000802b0686))))) (q (q (q (q (w 0x21e00f8862805f 0x29c3bc81550f11 0x160438688df1a56 0xbe000802b005e) (w 0x201ac0350001 0x137c0b2408d89c6 0x34ac0228035011a 0x160438688df0056)) (q (w 0x19a017c001005e 0x23f446b8cbb02b2 0x11600085810e16 0x237c38a86110149) (w 0x189403440678e1a 0x7ec1968a330c2a 0x304c6b380eb004a 0x1c2c46b86110c66))) (q (q (w 0x26e438688df1a56 0x42c087150d36 0x3bc1b3402585c6 0xe2c1f381530826) (w 0x314202805a80d3 0x1a9c355806908ca 0x14ec52484cb0a0e 0x91c4928b5d03d2)) (q (w 0x184434d82e30b16 0x1c2c47e88d70e2a 0x160438688df1a56 0x10bc043405b8002) (w 0x236000811700d3 0x138c012805b0f02 0x10bc3be40258002 0x408b82e30d6e)))) (q (q (q (w 0x320c400405b8142 0xb8c5c380eb03f6 0x1c5430886330d36 0x237c695870b11ae) (w 0x30400085810e1a 0x16c04687810166 0x3a0c015802f004a 0x1c54319805b011a)) (q (w 0xac01780010b02 0x16e214877e804b 0x162c17183151751 0x402d8069011b) (w 0x1a606280250056 0x403480a1033d 0x1a6012802f0056 0x9402dc08d00b5))) (q (q (w 0x9dc38a408d8056 0xbc000808d0b02 0x51a046c02b05c6 0x1c5403384050d36) (w 0xb8c00085810c72 0x10bc00f88630f1e 0x2340e781d7033e 0x4017802500d2)) (q (w 0x16c01540258056 0x2b0401a8780805f 0x237c38a869b05c6 0xac00085810e1a) (w 0xb8c013402f805e 0x18cc34d885b00ce 0x1c2c47e87150c22 0xb62013c0010b02)))))) (q (q (q (q (q (w 0x2c0c4d383a7029e 0x1c5434d858b05c6 0x1c2c46b870d11be 0x9a01ac0010b02) (w 0x160438588fd02b2 0x11401a40278002 0x1c2c47e8159004e 0x235c65d80010b02)) (q (w 0xbc00085810e16 0x410880250056 0x9e000802509de 0x210408882330029) (w 0x1a6c012802b0b4a 0x401385810e2a 0x1c3446f802b1a56 0x9402780010b02))) (q (q (w 0x5604f853c8003 0x21ca012c19b0599 0x26d411c4027884a 0xae0788bbb061e) (w 0x5bc0408c8b007d 0x13bc00080270822 0x16405b40279166 0x3dc212816f0956)) (q (w 0x10942808001004e 0x4007802701ee 0x642c340278866 0xbe425e402f8002) (w 0x116212886e806b 0x12ac2718425016d 0x13e000804502de 0x1660d880d3041d)))) (q (q (q (w 0x160438a82890479 0x343c19b800a80b7 0x4cc083852d0f42 0x1a2414482c107f2) (w 0x1c2c46b87150c66 0x13c07880270b02 0xfa420a404f8002 0x303c23f851c80cf)) (q (w 0x9c2d280d900ae 0x16a02bc0010aca 0x4007842f009e 0x1660008058809f) (w 0x11602784ef0089 0xa24160806714b1 0x1ebc541405b81e2 0x1e8449b81f900b6))) (q (q (w 0x18cc078867105fa 0x160438588d70e2a 0x3c0278045004e 0x4cc3a940458002) (w 0xd5464689bf00ae 0x1604000816f004e 0x11448780451026 0x79c3d44027885e)) (q (w 0x65c12d81c3030a 0x1641f282bb0002 0x95c0b7825b024e 0x9c00d80470002) (w 0x10cc000800f0002 0x9e2e5878a801f 0x40a022c4e70299 0x582023c8190192))))) (q (q (q (q (w 0x81c01a404f82e2 0x40b7811d03fe 0x218c42c802a806b 0x1c4a02bce5b003e) (w 0x208c48d85811b12 0xb0402b880f1032 0x14943be4057803e 0x1a6007809c80b3)) (q (w 0xbba040c8ad0301 0x40f88455145a 0xcb44d487fd13da 0x1a6c18782b913e6) (w 0x1c2c47e87150d12 0x7c040808d8b02 0x1a42c087150d36 0xb0402b8047001e))) (q (q (w 0xbe44614047801e 0x1aba02bc0010442 0x2b9c0ee8b6316e2 0x1d0c34d863311be) (w 0x22c2034c6e90dbe 0x3a4248409b808e 0x9ec18b878b015e 0x17c42248455116e)) (q (w 0x3c42f84950b92 0x40b7815f0002 0x31a43608124813b 0x18ec3a1802911f6) (w 0x41c08680e301da 0x23ec092402988ae 0x18c431986990dd2 0xf340c340298052)))) (q (q (q (w 0x368c22b852b0052 0xc3c593809d0ed2 0xa6452800f10be 0x8fc0bf868b0025) (w 0xc3452d88db0456 0xd745ba409d81d2 0x1a1c15d89270082 0x15940d88c07078e)) (q (w 0x2bc061821f0492 0x22dc13d878b013a 0x217c22a844b08a6 0x40b788a5001e) (w 0x27604e878a8083 0x4a04fc00102de 0xaec01d82430326 0xf1c0b580710e8a))) (q (q (w 0xc342b281b10a56 0x22dc13d878b043e 0x286000816f08de 0x88c08f84850269) (w 0x12f40b483530296 0x87c2b281b1097e 0x15d40b7846f001e 0xb5451140a58002)) (q (w 0xa341868871014a 0x169445c84950f16 0x2bc05085a50be6 0xa424a8041013e) (w 0x11c160881f0136 0xa46d1809c8053 0x207c007885f02de 0xa6000809b008e)))))))) (q (q (q (q (q (q (q (w 0x139434083cf1135 0x8ec43880e9061a 0x217c072878b0083 0xa404d881f001e) (w 0xa34020409d808e 0x27e31880e68083 0xa404d8041103d 0x11c42f809d08aa)) (q (w 0xa6023878b001e 0x106072842d0095 0x11e00082670115 0x1a622a806917a9) (w 0x154a02bc2d500ad 0xb9c264831304aa 0x189c66a80b51b12 0x162c1148bc303ea))) (q (q (w 0x24ca045c00107c2 0x217202bc58b00ae 0x11c204dc00f0082 0x2bc11082fb1b96) (w 0x21bc07883e11572 0x21740b78019085a 0x11540348001001e 0x2174450809b0b4a)) (q (w 0x1a6014881d001e 0x1b41c180cf08e1 0xc02036c00102de 0x96425e8383040e) (w 0x83c11082fb08e2 0x47204dc00102de 0x3c036877d0972 0x69a04ec00102de)))) (q (q (q (w 0x24a4585873b00e6 0x2743e882970136 0x694431897b10c2 0x10b4002800f10a2) (w 0xa400c816f00d2 0x115402b409d8002 0x371a02bcdc90096 0x3c41f0802f08fa)) (q (w 0x52443a84a50bde 0x640b78495001e 0x86c01d402f8002 0x1b408e8035030a) (w 0x11e000816f008e 0x18ac10682d506ad 0x17c038810d0362 0x26c0578b0b034e))) (q (q (w 0xbc4bd84a5008e 0x5bc00c809d00ae 0xa42168005001e 0x394025402f8002) (w 0x1a4272802e80af 0x400c8046805f 0x2ac4070837c80db 0x10b401781e510d2)) (q (w 0xbe0148005001e 0x69c64280730e71 0x26c1ab8b0b0dbe 0x4b4036841d162a) (w 0x6421683eb00ae 0x203c002806902de 0x4014800f005e 0xa401780d480e7))))) (q (q (q (q (w 0x2ac15584368053 0x1e4411d809f0d32 0xa43bb809b88aa 0x3c407881900e6) (w 0xa601782c100d2 0x852017c001041d 0x410f40698002 0x276000822080e7)) (q (w 0x34a04fc00101b1 0x406d40a18002 0x29e0008256814b 0x9fa054c00104f5) (w 0x414140ab8002 0x2d600082848167 0x4fa05bc001050d 0x415840bd8002))) (q (q (w 0x30600082b4817f 0x60a061c001059d 0x417b40c58002 0x32600082f8818f) (w 0xbba065c00106f5 0x400540d18002 0x34e00081948017 0xcea01cc0010071)) (q (w 0x41a640d58002 0x36e000835081b3 0xbca070c0010355 0x41d240e38002) (w 0x3b600083c081cf 0x22077c00103a5 0x41f140098002 0x3e600082c681eb)))) (q (q (q (w 0xd6a00dc0010035 0x410b41038002 0x33e00080ce8213 0x5ba00cc0010031) (w 0x40bc41118002 0x47600081a88233 0x5d208fc00102f5 0x40b641238002)) (q (w 0x4a60008262824b 0x59a095c00104b5 0x409341358002 0x4ee00082a2824f) (w 0x7aa09fc00104f9 0x407e41478002 0x600081e281fb 0x22020a5c4e71171))) (q (q (w 0xa443f414d885a 0xaea0aac429029f 0x172414c4015802a 0x5146ee8a5882b7) (w 0x1534128832b1506 0x1b4c3448b2b051e 0x1a4438e86290d7e 0xf840788cdb1192)) (q (w 0x2ae20b0c18b0312 0x5960c4814508a2 0x22c20b0c30d02c1 0x5544378117086a) (w 0x53e007814f10ba 0x55601484291025 0xc541958b8700c5 0x237c38a86330d36)))))) (q (q (q (q (q (w 0x59e2c585810e1a 0x16020b4ce09103d 0xa40a68029055a 0x2e605c8880829b) (w 0x53443284fb0381 0x1d720b5c029029e 0xa4429819d008e 0x5ac4408019001e)) (q (w 0x11e0a6802910ca 0xa402384ef0171 0x2e62148047829e 0x7820a6c1bd116d) (w 0x7143bf416b801e 0x21ac2c087150d36 0x2e4160816b022e 0x3c21a885e82d7))) (q (q (w 0x129402b833e82db 0x3c05c815a82df 0x11e023843502d6 0x217a05cc1a110e1) (w 0x67c4404087810e 0x1c5434d808082b7 0x10a40ad40818b02 0x5c6023802902d7)) (q (w 0x5d6438801f10e9 0x5c6023800f02e2 0x3940b08ce90d71 0xb043c588a501e2) (w 0x3c0238087022e 0x13c009416182e2 0x167408d820100e2 0xd4c6f2801d0a3a)))) (q (q (q (w 0x31f425f84bd06ee 0x13e45c8111094e 0x5140b2836315a5 0x1c607883e101ca) (w 0x120c02781611135 0x104408b8881012a 0x21c01481710006 0x2192001c00f008e)) (q (w 0x214c216806d02c6 0x10d40018029001e 0x7c3ba40038006 0x221400f8880809f) (w 0x3c01480470852 0x325c61a869080db 0x21c43c583e101e2 0xc0a7806d009e))) (q (q (w 0x11e0078047010e 0x11c00280291cf5 0x11c21a8003029e 0x5a2023c1550007) (w 0xa4007804702e6 0x64411240038006 0x11e007885c8053 0x29c45b80290189)) (q (w 0xc093812b0222 0x37c34d82a68053 0x29c2c086390e2a 0x4ec057812705aa) (w 0x1b6001804f8256 0x220c3b58bf30239 0x2a540c880c5017a 0xa421580bf044a))))) (q (q (q (q (w 0x444053857d00da 0x11c00181270256 0xa602380e510de 0x13e001857d009d) (w 0x8ac319834b0219 0x4442c0884b0e2a 0x4ec057812705aa 0x2f52086c0030256)) (q (w 0x220408bc3570dbe 0x4ec05782d50237 0x4ac0868029008e 0xa62168003024e) (w 0x434014842b1161 0x21fc114886e8053 0xc095813b015e 0x22c2014c029008e))) (q (q (w 0xa60148435021a 0xc00d84e310ad 0x217a0a7c029001e 0x1044007814f0062) (w 0x26f401981148063 0x3140c880c7054a 0x444053804f116e 0x15f4095813b024e)) (q (w 0x1b408d40338006 0x2bc09382d50066 0xc2be812b0276 0x152c43640318062) (w 0xce48f88df0cf2 0x452018c42d0061 0x64406382a513ca 0x49c08880a7001e)))) (q (q (q (w 0x13e001812b0276 0x217a018c4290061 0x13c2b8806d89c6 0x215c0148127018a) (w 0x13e00780030036 0x44401a82090ebd 0xd600181270256 0x17bc01a85d90231)) (q (w 0x4ec03680bf006b 0x215c01880290256 0x3c02780030036 0x6c0368856809f) (w 0x1b600780290006 0x13c036857f02d9 0x5bc2718868809f 0xa400d800f01ca))) (q (q (w 0x1b602780310006 0x13c014829f0f15 0xc00d889b00da 0x31e086803110e2) (w 0x35406785d90525 0x4ac09d8111014e 0x226c014812705aa 0x31c45c80030036)) (q (w 0x151419740d5821a 0x16c4080895b0606 0xcc4bc86930e4a 0x120c58581df08c6) (w 0x21c406388b901aa 0xb54053800f021a 0x4ac09d80af024e 0x1b401480310006))))))) (q (q (q (q (q (q (w 0xd409d4029809e 0x2fc03685a50062 0x10d400180290256 0xc627280298052) (w 0x215c01484e710bd 0x10b4001801b001e 0xc6456580d0806b 0x20b45bd8062809f)) (q (w 0x2b044e78233009e 0x18cc14484110652 0x1c4c493870b11fa 0x160438a869b088e) (w 0x4740148003006a 0x2f1c3b440638006 0x18e03188b080db 0xa4022c01b0089))) (q (q (w 0x22c420880630006 0x11400140638852 0xa2022c0290822 0xc00d8b0f09de) (w 0x1e12031c02900c6 0x18cc2738835169e 0x6c0fc84471506 0x160438a869b1706)) (q (w 0x10441948029006a 0x18c02280030512 0x2a0c5008b4e808b 0x2e8c119822d08aa) (w 0xca4014878b08aa 0xd400182890822 0x2204022884500c6 0x280421b40c7808a)))) (q (q (q (w 0x2b6c22a833305ce 0x2204063878b08aa 0xa2420883290052 0x211401a80630006) (w 0xd62168429008a 0x12940f284e7067d 0xc014801b001e 0x52c44f4045806a)) (q (w 0x18e01480030036 0xa24194816710e1 0x31e01480350006 0x356428879d10bd) (w 0xd406a8829018d 0x11406a817d001e 0x22c2022c035001e 0x3c0228063003e))) (q (q (w 0x1142778b0e808b 0x11601480030036 0xd4437822f1c4d 0x9b2023c045008e) (w 0x11c001801b001e 0xc4023400f8052 0x225404d8e6a8063 0x3c02b8031106a)) (q (w 0xa400d8045008e 0x22a007c0350006 0x3c3c4403188aa 0x3c00d81ae806b) (w 0xe01a80290006 0x204443885250efd 0x217c02c880e801f 0xfea007c00f084a))))) (q (q (q (q (w 0xca4212877d104a 0x29415d401b8512 0x49401740298142 0x28407c402f814a) (w 0x3f401789bd0576 0x6c42f8bb90256 0xc00780a70afa 0x20a409b88708037)) (q (w 0x3c14483290036 0x28407d80f8801f 0x4ac07e802f0576 0x219200dc57d014e) (w 0x3e0078853084a 0xea01ac13710c9 0x91412180d70b36 0x2343bb40458006))) (q (q (w 0x23f415c82c10746 0x1c5411e85810e16 0x232a023c00f0b02 0x22408540598176) (w 0x1a44314849d0662 0x18e1878b5516ae 0xee41dd80590ba1 0x3a407980630d76)) (q (w 0x114c452878b061e 0x207c1878b270582 0x16640f888102be 0x23c3c5807f1195) (w 0x1ccc022804d0c8a 0x258c49c87450d16 0x162406c80a9061e 0x2a42e380ab0416)))) (q (q (q (w 0xc2248455116e 0x220402c85f102be 0x2ee4036881f0b92 0x11c40f8881061e) (w 0x13a022c003001e 0x273c5608b6903e2 0x1c5434d8bd5023a 0x1c4c493870b11fa)) (q (w 0x3c14483290b02 0x2da40684047808a 0x1360f88b7b118e 0x13e07680b70575) (w 0xc544e7804d1581 0x1c5434d81210f02 0x1362c0870b11fa 0x37c08181991231))) (q (q (w 0x4ac0268da90c72 0x400182890652 0x11e0078045008e 0x13c3c58441116d) (w 0x2f1a026c0fd0256 0x2ee402687691682 0x3c02280471102 0x21ac01a400f8006)) (q (w 0x3e007882910e2 0xaec05281250139 0x37c071403581ea 0x10b40074045815e) (w 0x12c2198396808f 0x2192023c00f008e 0x3e023800f085a 0xa2416081d10055)))))) (q (q (q (q (q (w 0x54c1dc82c28057 0x23cc24e8241185e 0x18c0f8821316ae 0x2eec213830f0472) (w 0x3c414482c1114a 0x11c1cd802a808f 0x1e7408e402b801e 0xd2023c4110372)) (q (w 0x4ac0c88197018a 0xac02388b0806b 0x113435d402b801e 0x2e0424d849d00ba) (w 0x249c1d08cbb02b2 0x1c4c46f88d711fa 0x3c2c0870d0e16 0xae458802b0b16))) (q (q (w 0x15c42e80478866 0x12e015800f0822 0x12c026c39b001d 0x1662f780be809f) (w 0x203c40b812d0115 0x215202ec5a51032 0xc44488870062 0x8a40228c2280c7)) (q (w 0x1162e483e108aa 0x228444c803110b9 0x14025804f008e 0x22da015c00f0056) (w 0x22c2018c0030f9a 0xac007803101ee 0x129427686428063 0xc442f802b0822)))) (q (q (q (w 0xc6001800f01ca 0x23f46dd81f9038d 0x1c4c49383a10e16 0x160438688df0b16) (w 0x235c47e8cbb02b2 0x11e00785810e16 0x1942a780970965 0xedc0ab8a590826)) (q (w 0x2a0c49b8337093a 0x271c493894d00e6 0xb6c2d386330dda 0x1cbc398844d05aa) (w 0x189c5d487330e5a 0x182c47283f9118e 0x22944228b410b16 0x27c1cd881f014e))) (q (q (w 0x162c4478ced0ed2 0x3c02386730006 0x9a025c0310056 0x162c023885f08aa) (w 0x9e01580310096 0x15c42e40318866 0x11406640478822 0x17403185710212)) (q (w 0x15fc002800f0736 0xac0078047008b 0x22da013c031004e 0x6e440f402b8b02) (w 0x11e3a388b08063 0x3c45dd846d084d 0x12e1878027001e 0xc44785dd1121))))) (q (q (q (q (w 0x1c2c159803e809f 0x104445b802b09c6 0x1a2c048402b8256 0xf2c077821d044e) (w 0x12740a187450892 0x332436e8a4f0936 0x4fc26e889b0566 0xac07b80db006a)) (q (w 0x172401385f10256 0x12c018804f014e 0x2cba015c00f0822 0xae013802b0006) (w 0x13c01584e910bd 0x9c007841101ca 0x223a01ac04d0057 0x226a01fc003130a))) (q (q (w 0xb5401b86c70366 0x34c04f819100d2 0x33b4053812b0ed2 0xfc28284e9103e) (w 0x162c013800f006a 0xc0138b2f0056 0xde668885e806b 0x215466a853919a1)) (q (w 0x13a401b403f8006 0xac01a803f0a0a 0xd6219802b804e 0x15c42a84dd07ed) (w 0x15fc013800f0822 0xde00180350056 0x38d405f8051101d 0xd401580190096)))) (q (q (q (w 0x9c01b85a50bde 0xd401b80450b92 0x3c32a80278056 0x16a015c027156e) (w 0xd60788ae70f42 0x214c07283e11be9 0x3e013800f0056 0xc43380278852)) (q (w 0x13c21886428057 0x3c448802b0822 0x5dc3c140378006 0xc4c2802a807f) (w 0xf842948782808b 0x3c2c5843110aa 0xdc0158045111e 0x6643e4402b8006))) (q (q (w 0xfcc07d89ad01c2 0x3f409f80390576 0xc053857d0256 0x21cc21781be806f) (w 0x32b4013886b001e 0x17c11581c88073 0xaa406f852d1626 0x15ec0cc82a50606)) (q (w 0x21a4022c0a70256 0x204401584df09da 0x21c201cc0270072 0xe40078027086a) (w 0x104415b8776804f 0x160438588fd02ba 0x1e1201cc0271bfe 0x1e7401c804509be))))))))) (q (q (q (q (q (q (q (w 0x9a01cc02b004e 0x4ac40f804b815a 0x5440a6404d8072 0x146208800f092a) (w 0x1da2025c0390095 0xb541748069013e 0x12c40f80a7055e 0x9c01c804d00a2)) (q (w 0x217c1f086fe8097 0xe4028858b0096 0xae01584ed004e 0x39201cc42f001d) (w 0x1e2c01c885f02fa 0x3c21a802b004e 0x9e00183ac801f 0x13c0018889007d))) (q (q (w 0x223c40a8893046a 0xae00780030582 0x11e4015403989be 0x1a44660402b8072) (w 0xc344ae84ff09b6 0x94c3d0800a8073 0xe427f84db0c52 0x1b94343403981e2)) (q (w 0xb9c4a0403f88aa 0x1ae40a2804b8a1a 0xc3459e82fd007e 0x25fa01fc45501d2) (w 0x8bc3c5404d85b6 0x2cd44ea833880a3 0xd243188a050f42 0x28d420486830d0e)))) (q (q (q (w 0x3c417e804b00e2 0x32c38f404b861a 0x7c37c405b8576 0x6c26f804e80bb) (w 0xc8c030401b8056 0x13e2bb812b014e 0x1be2014c02900b5 0xa202dc003001e)) (q (w 0x86406140298aee 0x65c15482a501be 0x15dc02780d30052 0xbc00d85a500b6) (w 0x4ac05384c50952 0x131402e80030056 0x2ca00dc003001e 0x14c2ec8135022a))) (q (q (w 0x14e0cb82a9054a 0x29c01780d30052 0xa602785770256 0x42017c0c5006d) (w 0x4ac09a8125137a 0x272008c00f1172 0x45a01bc0cf017a 0x368c007816b05d2)) (q (w 0x3f400880370ed2 0x5d401788b70256 0x22e40148087009e 0x1314254802b0036) (w 0xda008c003001e 0x4a41548135032e 0x13c2bb812b014e 0x4ac0538052805f))))) (q (q (q (q (w 0x6c01588b90aee 0x48c01d4053801e 0x47c05181350bb2 0x14c08082bb006e) (w 0x104402780bd005e 0x6c015812b1172 0x233a017c00f0022 0x3ac01787691b46)) (q (w 0xa404380e50f16 0x12a4015801b1172 0xc0078011098a 0xd9403a863a805f) (w 0x43c08284170672 0x211445280eb0226 0x4bc35f88d707c2 0x77c364863f0262))) (q (q (w 0x368c072876908c6 0x39417480210f16 0x3409280370ed2 0x21c095804f005e) (w 0xac00d88b90052 0x3c00884c50952 0x3c040400d8006 0x1e3a008c00f1046)) (q (w 0x21c07b88bb02ee 0x208c45680111cb6 0x122008c00f0582 0x4411a8811001e) (w 0x6b4033800a8037 0x18cc083810b0f42 0x3c438588d70e2a 0x7c2c083f90582)))) (q (q (q (w 0x6b4628883a8043 0x42c33887a10162 0xb040788021020e 0x235c38a86330d12) (w 0x204a010c5810e16 0x206400f842f0a22 0x8d400680210062 0x154008c0110036)) (q (w 0x1a40dd80728037 0xb2426a8565019e 0x3fa010c36d16c2 0x4c29e801d0336) (w 0xaf401d81350a32 0x8ac118868b01a2 0xcb46328e1303e2 0xdb44588121114a))) (q (q (w 0x2ac2ea85c50a62 0x22e42cb852f005a 0x21c445b80a90042 0x1e2c186800d1136) (w 0x4e0078011103e 0x2ccc1ae88fb0f79 0x1ae41b98b350f42 0x1a6446c8711124e)) (q (w 0x3a400986910d2a 0x207c45282c10f16 0x44458800d07ee 0x14142cf40138036) (w 0x207c44780130f16 0x44458800d07ee 0x21c40b580030036 0x2f4a009c00f0022)))))) (q (q (q (q (q (w 0xfdc0ad878b061a 0x3440f84250852 0x44009876910e2 0x10c1b94013801e) (w 0x6e01c84ff0c52 0x4c1fc801d8f16 0x8600882c1103e 0x34010805107ed)) (q (w 0x24fc010c0110026 0x3c42fe402b8022 0x1ecc1b48014805b 0x9c0418de5070a) (w 0x244049807b00fa 0x1a2c1ee814100f2 0x3194115823f0e8a 0x220444d88b9005a))) (q (q (w 0xfdc04a87690042 0x22c4009800d0056 0x3c008881f0f16 0x227c014801e8023) (w 0x4e001800f0952 0x4940c282250181 0x6642bd812b014e 0x340228012802b)) (q (w 0x543a640138022 0x29c44d81991a52 0x40200ac00f0256 0x15dc04e80c9004a) (w 0x22e42ec8135002a 0x226c0cc8d291992 0x4c008812b014e 0x4d4112800f001a)))) (q (q (q (w 0x15dc0cc8cc90bb2 0x4ac00988b91136 0x3c0068011014e 0x218c008c433001b) (w 0x6c3be4013801e 0x10d4216885310a2 0x341608011101e 0x5600680410023)) (q (w 0x2264450803f0f11 0x541608005111a 0x6e001800d0022 0x1e0a010c42d0019) (w 0x9e4338025845e 0x8426e80030022 0xdf405c401b8036 0x15fc002801b1562))) (q (q (w 0x8422a83f9001a 0x1400b8011002a 0x381a00bc003001a 0x12c3c0401b8006) (w 0x10d443c887b10ca 0xb04002842d0036 0x5400680170022 0x4600b800d1c12)) (q (w 0x12a4009802910b9 0xc008800d000a 0x21bc1178788802b 0x560068015085a) (w 0x2f405a80e7028d 0x44027800d0032 0xa401e8856802f 0x4400284a90026))))) (q (q (q (q (w 0x6e0018015001a 0x34216814900b1 0x8a010c00f0022 0x340028015085a) (w 0xc01240238006 0x2c5c30781de804b 0x9428284dd0ec2 0x1421680570046)) (q (w 0x840048017027a 0x340088495002a 0x245200ac01b07f2 0x1425480130052) (w 0xc00a8011001a 0x221421a800c8027 0x1a00dc00f002a 0x1d746d482e90066))) (q (q (w 0x15c40538019086a 0x240a680170026 0x342bf80110036 0x13b445c4007802a) (w 0xd40fc8a82801b 0x2ee4078804d0ce2 0x18cc46b8003000e 0xf1400340118d36)) (q (w 0x241a009c00f0006 0x1c49b8077010a 0x1c54008870a802b 0x20741088581008e) (w 0x46007857f1142 0x5e00380031771 0x5c21982c10039 0x2adc0088433103e)))) (q (q (q (w 0xcdc00540118022 0x24dc0758d670f42 0x48406e8019800e 0x1c54319870b11ae) (w 0xc0038bb90b02 0x160438588d71976 0x6e00180071772 0xc0038acf1771)) (q (w 0x1ab400a811c803b 0x7431c80b10c0a 0x1c2c46b876b04f2 0x18cc49b8713124e) (w 0x2ee407b85810e2a 0xc00380110036 0x235c00c8748802b 0x6c38a86330e16))) (q (q (w 0x1c5dc85810266 0x20c200ac0150006 0xc003801509da 0x600380110002) (w 0x2645880091165 0x4e424e83bb0d75 0x235c22c86450dba 0x312420a8d250da6)) (q (w 0xc0038bb901d6 0x1e8400583e90132 0x2449b8a651ace 0x4c2198845114a) (w 0xc0038bb901d6 0x30bc1db806e8017 0x241c5c3849d00d6 0x18cc46b86990dd2))))))) (q (q (q (w 0x2ee400586290c62 0x10cc42288a50012 0x1e2c00180070026 0x30aa005c4330242) (w 0x1174174878b01d6 0x2ee4219800b0ed2 0xc00380130012 0x455b80110002)) (q (w 0x2cba000c85d085e 0x26001800704ca 0x2e1fc80018002 0x3c003800d1125) (w 0x2445840078006 0x1e003800b003e 0x2443f400b885a 0x2c0138876801b))) (q (w 0x1e22001c0010006 0x400b822f09ba 0x2262000c003001a 0x400380050012) (w 0x421a80068003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h12 h16 h28 h32 h44 h47 h52 h58 h59 h64 h79 h100 h108 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨⟨(R Z323 u5 5),Z4138,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1337 u122 122),Z2374,Z3572⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1550 u96 96),(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨Z941,(R u108 (R u100 Z1855 100) 108),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u85 Z1166 85),Z2222,Z3403⟩,⟨⟨(R u65 Z441 65),(R Z4154 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1384,(R u108 Z2478 108),Z3635⟩,⟨Z671,Z1592,Z2811,Z3875⟩,⟨Z982,(R u37 Z1908 37),(R u121 Z3150 121),Z3991⟩⟩,⟨⟨⟨Z88,(R Z4095 u120 120),Z88,Z88⟩,Z1205,(R u101 Z2307 101),Z3460⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),(R Z2592 u122 122),Z3708⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2869,Z3911⟩,⟨Z1036,(R Z1983 u47 47),(R Z3206 u122 122),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u121 Z1280 121),Z2347,Z3515⟩,⟨(R u12 Z513 12),(R u32 Z1512 32),(R u52 Z2651 52),Z3760⟩,⟨Z901,Z1765,(R u121 Z2941 121),Z3954⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),Z3260,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4049,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1111 85),Z2152,Z3331⟩,⟨⟨Z372,Z4142,Z372,Z372⟩,Z1341,Z2411,Z3579⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1557 32),Z2768,Z3854⟩,⟨Z954,(R u37 Z1875 37),Z3105,(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R u108 (R u100 Z2254 100) 108),Z3432⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1391,Z2537,Z3647⟩,⟨Z689,(R u32 Z1608 32),Z2823,Z3880⟩,⟨Z989,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2329,Z3489⟩,⟨Z478,(R u85 Z1482 85),Z2606,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R Z2883 u64 64),(R Z3940 u79 79)⟩,⟨(R Z1040 u116 116),(R u101 Z1998 101),Z3211,Z4013⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4126,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1311 u28 28) u58 58),Z2354,Z3522⟩,⟨(R u12 Z518 12),(R u32 Z1516 32),(R u52 Z2658 52),Z3764⟩,⟨Z921,(R u100 Z1797 100),(R (R u121 Z2945 121) u122 122),Z3958⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),Z3293,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2170,Z3339⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,(R (R Z1365 u28 28) u59 59),Z2425,Z3614⟩,⟨Z621,(R u32 Z1561 32),Z2778,Z3861⟩,⟨Z967,(R u101 Z1890 101),(R u57 Z3117 57),Z3981⟩⟩,⟨⟨⟨Z61,Z4087,Z61,Z61⟩,(R u32 Z1191 32),(R u108 Z2261 108),Z3437⟩,⟨⟨(R u12 Z460 12),(R Z4162 u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,Z1424,Z2560,Z3665⟩,⟨(R Z697 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2850,Z3885⟩,⟨(R u52 Z999 52),(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),Z2335,Z3498⟩,⟨Z492,(R u85 Z1493 85),(R Z2641 u116 116),Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1749 100),(R u57 Z2928 57),Z3944⟩,⟨(R u21 Z1048 21),Z2025,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4130,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1316,Z2362,Z3551⟩,⟨(R u12 Z522 12),Z1532,(R u52 (R Z2668 u36 36) 52),Z3800⟩,⟨Z925,Z1808,(R u121 Z3029 121),(R Z3962 u79 79)⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),(R (R Z3315 u96 96) u120 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1145 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3378⟩,⟨⟨(R u1 Z411 1),(R Z4150 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1373,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3618⟩,⟨Z650,Z1569,Z2799,Z3868⟩,⟨Z971,(R u101 Z1898 101),(R u121 Z3137 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),Z2276,Z3446⟩,⟨⟨Z469,Z4166,Z469,Z469⟩,(R (R Z1445 u76 76) u96 96),Z2586,Z3680⟩,⟨(R (R Z746 u16 16) u47 47),(R u37 (R u1 Z1672 1) 37),(R u52 Z2860 52),Z3902⟩,⟨Z1016,(R u37 Z1961 37),Z3198,Z4005⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1268 121),Z2343,Z3506⟩,⟨Z504,(R u32 Z1503 32),(R Z2645 u116 116),Z3747⟩,⟨Z894,Z1755,(R u121 Z2937 121),Z3950⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),Z3252,Z4023⟩⟩,⟨⟨⟨Z284,Z4134,Z284,Z284⟩,Z1326,Z2370,Z3566⟩,⟨Z538,Z1544,(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨Z930,(R u108 (R u100 Z1846 100) 108),(R u121 Z3039 121),(R Z3967 u79 79)⟩,⟨(R u21 Z1083 21),Z2117,Z3319,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨⟨Z336,Z4139,Z336,Z336⟩,(R Z1338 u122 122),Z2375,Z3574⟩,⟨(R u12 Z567 12),Z1553,Z2753,Z3833⟩,⟨Z944,(R u108 (R u100 Z1859 100) 108),(R u108 Z3088 108),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1167 85),(R u108 Z2250 108),Z3417⟩,⟨⟨(R u65 Z443 65),(R Z4155 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1388,Z2488,Z3639⟩,⟨Z678,Z1597,Z2814,Z3876⟩,⟨Z983,(R u37 Z1910 37),Z3155,Z3992⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4096 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1214,(R u101 Z2317 101),Z3465⟩,⟨(R u12 Z474 12),(R u21 Z1458 21),(R (R Z2593 u116 116) u122 122),Z3710⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u101 (R u65 Z1703 65) 101),(R u52 Z2871 52),Z3912⟩,⟨(R Z1037 u116 116),(R u101 Z1987 101),(R Z3207 u122 122),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4123,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1282,Z2348,Z3517⟩,⟨(R u12 Z515 12),(R u32 Z1513 32),(R u52 Z2652 52),Z3761⟩,⟨Z903,Z1782,(R u121 Z2942 121),Z3955⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3262,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R u108 Z2156 108),Z3333⟩,⟨⟨(R Z378 u16 16),Z4143,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1358,Z2414,Z3602⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1558 32),Z2770,Z3858⟩,⟨Z956,(R u37 Z1879 37),(R u57 Z3106 57),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u108 Z2255 108),Z3433⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1392,Z2541,Z3649⟩,⟨Z690,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2824,Z3881⟩,⟨Z990,(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4100,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1239 57),Z2330,Z3491⟩,⟨Z479,(R u85 Z1484 85),Z2613,Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R u57 Z2924 57),Z3941⟩,⟨(R Z1041 u116 116),Z2011,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4127,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1312 u28 28) u58 58),Z2358,Z3524⟩,⟨(R u12 Z519 12),Z1518,(R u52 Z2660 52),Z3774⟩,⟨Z922,(R u100 Z1798 100),(R u121 Z3026 121),Z3959⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3296,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3341⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R (R Z1366 u28 28) u59 59),(R Z2430 u79 79),Z3615⟩,⟨Z622,(R u32 Z1562 32),Z2796,Z3863⟩,⟨Z968,(R u101 Z1891 101),(R u57 Z3118 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1193 32),(R u108 (R u100 Z2263 100) 108),Z3439⟩,⟨⟨(R u12 Z462 12),(R Z4163 u120 120),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1429,(R Z2566 u58 58),Z3666⟩,⟨Z708,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2851,Z3886⟩,⟨Z1001,Z1957,Z3186,Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1251 57),Z2340,Z3500⟩,⟨Z495,Z1496,(R Z2642 u116 116),Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1750 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩,⟨(R u21 Z1049 21),Z2026,Z3241,Z4018⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4131,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1320,Z2365,Z3557⟩,⟨Z528,Z1533,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z927,Z1810,(R u121 Z3036 121),(R Z3963 u79 79)⟩,⟨(R u21 Z1079 21),(R u121 Z2106 121),(R (R Z3316 u96 96) u120 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u108 Z2198 108),Z3390⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3619⟩,⟨Z651,Z1571,(R Z2802 u120 120),Z3872⟩,⟨Z972,(R u101 Z1901 101),(R u121 Z3138 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1200 32),(R u37 Z2281 37),Z3449⟩,⟨⟨(R u12 Z470 12),Z4167,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R Z1446 u76 76) u96 96),(R (R Z2588 u116 116) u122 122),Z3689⟩,⟨(R (R Z747 u16 16) u47 47),(R u37 (R u1 Z1677 1) 37),Z2863,Z3907⟩,⟨Z1017,(R u37 Z1962 37),Z3199,Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1271 121),Z2344,Z3508⟩,⟨Z505,(R u32 Z1504 32),Z2646,Z3756⟩,⟨Z897,Z1757,(R u121 Z2938 121),Z3951⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),Z3257,Z4024⟩⟩,⟨⟨⟨Z287,Z4135,Z287,Z287⟩,Z1328,Z2371,Z3568⟩,⟨Z554,Z1545,(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨Z932,(R u100 Z1848 100),(R u121 Z3040 121),(R Z3968 u79 79)⟩,⟨(R u21 Z1085 21),Z2135,Z3320,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u108 Z2145 108),Z3327⟩,⟨⟨Z360,Z4140,Z360,Z360⟩,(R Z1339 u122 122),Z2376,Z3575⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u32 Z1554 32),Z2764,Z3835⟩,⟨Z945,(R (R u100 Z1867 100) u116 116),(R u108 Z3097 108),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u108 (R u100 Z2251 100) 108),Z3424⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1389,Z2511,Z3641⟩,⟨Z681,(R (R Z1600 u79 79) u96 96),Z2815,Z3878⟩,⟨Z985,(R u37 Z1912 37),Z3158,Z3995⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4097,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1220,(R u101 Z2320 101),Z3467⟩,⟨(R u12 Z475 12),(R u21 Z1461 21),Z2594,Z3712⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R u52 Z2872 52),Z3915⟩,⟨(R Z1038 u116 116),(R u101 Z1995 101),(R Z3209 u122 122),Z4011⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4124,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1288,Z2351,Z3519⟩,⟨(R u12 Z516 12),(R u32 Z1514 32),(R u52 Z2654 52),Z3762⟩,⟨Z906,Z1785,(R u121 Z2943 121),Z3956⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3263,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u108 Z2158 108),Z3334⟩,⟨⟨(R Z379 u16 16),(R Z4144 u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1363 u28 28) u59 59),Z2416,Z3610⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1559 32),Z2771,Z3859⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4085,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1187 32),(R u108 (R u100 Z2257 100) 108),Z3434⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1393,(R u52 Z2554 52),Z3651⟩,⟨Z691,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2829,Z3882⟩,⟨Z992,(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),Z2332,Z3495⟩,⟨Z484,(R u85 Z1488 85),Z2636,Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1734 u36 36),(R u57 Z2925 57),Z3942⟩,⟨(R u21 Z1044 21),Z2019,(R (R Z3233 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4128,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1313 u58 58),Z2359,Z3525⟩,⟨(R u12 Z520 12),Z1519,(R u52 Z2662 52),Z3776⟩,⟨Z923,(R u100 Z1799 100),(R u121 Z3027 121),Z3960⟩,⟨Z1076,(R u121 Z2096 121),Z3302,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3351⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1369,Z2435,Z3616⟩,⟨(R Z642 u5 5),(R u32 Z1563 32),Z2797,Z3864⟩,⟨Z969,(R u101 Z1894 101),Z3129,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4089,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1196 32),(R u108 (R u100 Z2266 100) 108),Z3441⟩,⟨⟨(R u12 Z463 12),(R Z4164 u120 120),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1435,Z2573,Z3668⟩,⟨Z722,Z1659,(R Z2855 u120 120),Z3898⟩,⟨(R u52 Z1005 52),Z1958,Z3187,Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1256,Z2341,Z3501⟩,⟨Z502,Z1500,(R Z2643 u116 116),Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1752 100),(R u121 Z2935 121),Z3947⟩,⟨(R u21 Z1052 21),Z2031,Z3245,Z4020⟩⟩,⟨⟨⟨Z262,Z4132,Z262,Z262⟩,Z1322,Z2367,Z3563⟩,⟨Z531,Z1536,(R u37 (R u21 Z2716 21) 37),Z3813⟩,⟨Z928,Z1811,(R u121 Z3037 121),(R Z3964 u79 79)⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),Z3317,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4061 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u108 Z2201 108),Z3395⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,Z1378,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3620⟩,⟨Z654,Z1572,(R Z2803 u120 120),Z3873⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,(R u37 Z2285 37),Z3456⟩,⟨(R u12 Z471 12),Z1447,(R (R Z2589 u116 116) u122 122),Z3694⟩,⟨(R (R Z748 u16 16) u47 47),(R u37 (R u1 Z1678 1) 37),(R u52 Z2865 52),Z3908⟩,⟨Z1020,(R u37 Z1970 37),Z3204,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1274 121),Z2345,Z3510⟩,⟨(R Z507 u76 76),Z1507,(R u52 Z2648 52),Z3758⟩,⟨Z898,Z1758,(R u121 Z2939 121),Z3952⟩,⟨(R u85 Z1061 85),(R u100 Z2055 100),Z3258,Z4025⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,Z1331,Z2372,Z3569⟩,⟨Z558,Z1546,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z934,(R u108 (R u100 Z1849 100) 108),(R u121 Z3041 121),(R Z3970 u79 79)⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),Z3321,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4048,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),(R u108 Z2147 108),Z3328⟩,⟨⟨Z363,Z4141,Z363,Z363⟩,(R Z1340 u122 122),Z2377,Z3578⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u32 Z1556 32),Z2767,Z3840⟩,⟨Z953,(R u37 Z1873 37),(R (R Z3100 u116 116) u122 122),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1169 85),(R u108 Z2252 108),Z3427⟩,⟨⟨(R u65 Z447 65),Z4157,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1390,(R u121 Z2516 121),Z3645⟩,⟨Z688,(R (R Z1603 u79 79) u96 96),Z2816,Z3879⟩,⟨Z988,(R u37 Z1913 37),Z3178,Z3996⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1232 u96 96) u120 120),Z2325,Z3488⟩,⟨Z476,(R u85 Z1475 85),(R u52 Z2604 52),Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u52 Z2878 52),Z3916⟩,⟨(R Z1039 u116 116),(R u101 Z1996 101),(R Z3210 u122 122),Z4012⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4125,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1310 u28 28) u58 58),Z2353,Z3521⟩,⟨(R u12 Z517 12),(R u32 Z1515 32),(R u52 Z2656 52),Z3763⟩,⟨Z920,(R Z1788 u36 36),(R u121 Z2944 121),(R Z3957 u120 120)⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),Z3291,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R Z2168 u122 122),Z3337⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R (R Z1364 u28 28) u59 59),Z2420,Z3613⟩,⟨Z619,(R u32 Z1560 32),Z2776,Z3860⟩,⟨Z962,(R u101 Z1889 101),(R u57 Z3112 57),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1190 32),(R u108 (R u100 Z2260 100) 108),Z3436⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1422,(R u52 Z2557 52),Z3661⟩,⟨(R Z694 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2849,Z3883⟩,⟨Z995,(R u101 Z1939 101),(R Z3183 u58 58),Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),Z2333,Z3496⟩,⟨Z491,(R u85 Z1490 85),Z2639,Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1735 u36 36),(R u57 Z2926 57),Z3943⟩,⟨(R u21 Z1046 21),Z2020,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4129 u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1314 u28 28) u58 58),Z2361,Z3546⟩,⟨(R u12 Z521 12),Z1525,(R u52 Z2665 52),Z3780⟩,⟨Z924,(R u100 Z1801 100),(R u121 Z3028 121),(R Z3961 u79 79)⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),(R (R Z3314 u96 96) u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3357⟩,⟨⟨(R u1 Z408 1),Z4149,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1372,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3617⟩,⟨(R Z643 u5 5),Z1566,Z2798,Z3866⟩,⟨Z970,(R u101 Z1895 101),(R u121 Z3132 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1197 32),(R u108 (R Z2272 u76 76) 108),Z3445⟩,⟨⟨Z465,Z4165,Z465,Z465⟩,(R (R Z1443 u76 76) u96 96),Z2574,Z3670⟩,⟨Z741,(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z3901⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),Z3188,Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4117,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1265 121),Z2342,Z3505⟩,⟨Z503,(R u32 Z1501 32),(R Z2644 u116 116),Z3746⟩,⟨Z883,(R u100 Z1754 100),(R u121 Z2936 121),Z3948⟩,⟨(R u21 Z1053 21),(R Z2034 u36 36),Z3246,Z4021⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4133,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1325,Z2369,Z3564⟩,⟨Z532,Z1543,(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z929,Z1817,(R u121 Z3038 121),(R Z3965 u79 79)⟩,⟨(R u21 Z1081 21),Z2112,Z3318,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),Z2211,Z3399⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1381,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3632⟩,⟨(R (R Z670 u69 69) u79 79),Z1579,Z2806,Z3874⟩,⟨Z981,(R u37 Z1907 37),(R u121 Z3144 121),Z3990⟩⟩,⟨⟨⟨Z87,Z4094,Z87,Z87⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3458⟩,⟨(R u12 Z472 12),(R u21 Z1449 21),(R (R Z2591 u116 116) u122 122),Z3707⟩,⟨(R (R Z749 u16 16) u47 47),(R u101 (R u65 Z1692 65) 101),(R u52 Z2866 52),Z3909⟩,⟨Z1029,(R u37 Z1974 37),(R Z3205 u122 122),Z4008⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R u121 Z1277 121),Z2346,Z3514⟩,⟨Z512,(R u32 Z1511 32),(R u52 Z2649 52),Z3759⟩,⟨Z900,Z1763,(R u121 Z2940 121),Z3953⟩,⟨(R u85 Z1062 85),Z2064,Z3259,Z4026⟩⟩,⟨⟨⟨Z300,(R Z4137 u120 120),Z300,Z300⟩,(R Z1336 u122 122),Z2373,Z3570⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1547 u96 96),(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨Z936,(R u108 (R u100 Z1853 100) 108),Z3052,(R Z3971 u79 79)⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3322,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
