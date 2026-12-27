import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2752569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 30239724199943) (lf 56630151012359) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 16040714383) (lf 208915598884972)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 136354475983060) (lf 3277079)) (node (lf 12819062927) (lf 8389107757) (lf 15504023779) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1712325) (lf 140203773255855)) (node (node (lf 13892968591) (lf 123156577386536) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 14027432081) (lf 1720444884832075870)) (node (node (lf 47832446984199) (lf 16644751446) (lf 47832446984199) (lf 47832446984199)) (lf 34638307581975) (lf 121510733455517) (lf 3178789)) (node (lf 6509830161) (lf 4228341815) (lf 129757741859012) (lf 3211601))) (node (node (node (lf 2617319431) (lf 16644177936) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 1925339) (lf 140753327751344)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 14698569875) (lf 141304358969569)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 69825498701915) (lf 3309867)) (node (lf 1859747) (lf 4228358193) (lf 13208364209366475784230) (lf 3391835))) (node (node (node (lf 1140924423) (lf 138548935098396) (lf 1140924423) (lf 1140924423)) (lf 876603) (lf 14832738445) (lf 17181909176)) (node (node (lf 14161240211) (lf 14227767363) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 1761367) (lf 3416479)) (node (lf 103914386186389) (lf 16845873339) (lf 140202699579599) (lf 3408183)) (node (lf 125906229469349) (lf 1613893) (lf 1958123) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 14430101703) (lf 69826438291503)) (node (node (lf 112711552966797) (lf 2031651) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 53331750395921) (lf 208915598770236)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 8255135771) (lf 3473689)) (node (lf 855771900466610318) (lf 95509714816837451367415836) (lf 59930430971973) (lf 3342661))) (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 647245) (lf 17248936145)) (node (node (lf 44531361882121) (lf 16644374568) (lf 44531361882121) (lf 44531361882121)) (lf 3154436111) (lf 15101206673) (lf 141304358887647)) (node (node (lf 12282159239) (lf 126458870415456) (lf 12282159239) (lf 12282159239)) (lf 1396149973036613654) (lf 139103322218701) (lf 3211559)) (node (lf 15100813469) (lf 8523341871) (lf 129757741613220) (lf 3391829))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 7315529805) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719401) (lf 1531270608053633044) (lf 17249050849)) (node (node (lf 10537361555) (lf 139653412798566) (lf 10537361555) (lf 10537361555)) (lf 101717040857256) (lf 69825364451415) (lf 3178801)) (node (lf 29139809902597) (lf 175926021685280) (lf 130857387704486) (lf 3342687))) (node (node (node (lf 2751602697) (lf 12080930868) (lf 2751602697) (lf 2751602697)) (lf 1925293) (lf 5436465223) (lf 8389615675)) (node (node (lf 3556941843) (lf 15033172035) (lf 3556941843) (lf 3556941843)) (lf 3959857203) (lf 1540278906820018198) (lf 3547567)) (node (lf 6936696433977169445004) (lf 16845856923) (lf 9371954918371161194702) (lf 3522871)) (node (lf 125906229436549) (lf 11953940561512599404548) (lf 68726792429645) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 14430036103) (lf 17114718439)) (node (node (lf 25839664226311) (lf 17046683683) (lf 25839664226311) (lf 25839664226311)) (lf 15906250925) (lf 14027448465) (lf 141304224653533)) (node (node (lf 954862087519248530) (lf 16644735060) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 16846135515) (lf 3244315)) (node (lf 999903581619536014) (lf 103915996946589) (lf 13134568226422340206660) (lf 3342663))) (node (node (node (lf 11074117765) (lf 10939924496) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 1695949) (lf 17248919729)) (node (node (lf 82208726765350394861289480) (lf 12080144436) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 91277957943850287122137102) (lf 5704933395) (lf 1153061709118554302)) (node (node (lf 963870385950048390) (lf 138553498501216) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015777091751) (lf 121510330736797) (lf 3424553)) (node (lf 1335331) (lf 12819325111) (lf 61029942616103) (lf 3539285))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 7315496973) (lf 2056419)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 3288670225) (lf 186922681532436) (lf 3187075)) (node (node (lf 981886983818403986) (lf 16913358972) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 15101321435) (lf 3277107)) (node (lf 55528894275589) (lf 1597507) (lf 57731273498665) (lf 3490145))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 7449731143) (lf 17114833147)) (node (node (lf 5704491029) (lf 15436636262) (lf 5704491029) (lf 5704491029)) (lf 92484965266054652776169490) (lf 16711868629) (lf 3326217)) (node (lf 8117414155484147122316) (lf 4094124061) (lf 1585320401457250336) (lf 3277119)) (node (lf 8412526040113556504708) (lf 15369674949) (lf 16980484325) (lf 3228009)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 8486466157489704943750) (lf 17114718383)) (node (node (lf 11745239183) (lf 11274838056) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 1712333) (lf 1153060609606779068)) (node (node (lf 3691175943) (lf 125358687682646) (lf 3691175943) (lf 3691175943)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3391773)) (node (lf 6509830173) (lf 851282596235411612) (lf 13134568226422339960868) (lf 3260747))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 1695939) (lf 140753462198448)) (node (node (lf 97316510998665) (lf 123157382692916) (lf 97316510998665) (lf 97316510998665)) (lf 12819226791) (lf 14698586323) (lf 141304359002361)) (node (node (lf 153933775552532) (lf 15772450916) (lf 153933775552532) (lf 153933775552532)) (lf 855785096552530070) (lf 8265136760400524181660) (lf 3162411)) (node (lf 811043) (lf 140200551833775) (lf 13208364209916567371846) (lf 3473751))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 828759099802173576) (lf 14832738501) (lf 1859763)) (node (node (lf 14161191059) (lf 15772074038) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 14832804037) (lf 3260675)) (node (node (lf 10478020867438799962124) (lf 17047683198) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8254873627) (lf 17114603743) (lf 3473717)) (node (lf 99517413531813) (lf 1614019) (lf 909419) (lf 3391845))) (node (node (node (lf 15944059559941) (lf 14362632278) (lf 15944059559941) (lf 15944059559941)) (lf 3288703013) (lf 14966972615) (lf 17114816699)) (node (node (lf 46731190509573) (lf 2031683) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 1843413) (lf 3440913)) (node (lf 14966595739) (lf 4094074925) (lf 15101321437) (lf 3440961)) (node (lf 56628003282983) (lf 125908377182341) (lf 16980484269) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 56630687883271) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 3020201997) (lf 8781650092566125265038) (lf 1711436586065690684)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 1794139) (lf 3375385)) (node (lf 14966546575) (lf 8389107741) (lf 8634112179769926238370) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 8486322021408760414342) (lf 1613961) (lf 9372022478413690945710)) (node (node (lf 927837190414786694) (lf 125355600674856) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 1843409) (lf 1720444884832075838)) (node (node (lf 10256777044238822162438) (lf 138552827412566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396149973036711974) (lf 139103053766813) (lf 3227941)) (node (lf 794657) (lf 8523341883) (lf 129757741858980) (lf 3244369))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 16644472884) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 8043744303020015894674) (lf 17249067233)) (node (node (lf 1270046982634954770) (lf 15772467302) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136901614297269) (lf 53332690001999) (lf 3326251)) (node (lf 1351717) (lf 4228358177) (lf 127008828350631) (lf 3211615))) (node (node (node (lf 2751537159) (lf 139648446742556) (lf 2751537159) (lf 2751537159)) (lf 10994736881380318609442) (lf 15906480269) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 797232803100295312) (lf 52232641372183) (lf 3449251)) (node (lf 103914386186381) (lf 12819325083) (lf 14967038159) (lf 3424567)) (node (lf 125905424130181) (lf 55531042086981) (lf 1925347) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 15503843527) (lf 13503584176538450182222)) (node (node (lf 918828891648401540) (lf 2031779) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234829) (lf 1513254010252525584) (lf 141304224768221)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 12765696389844703002650) (lf 3490073)) (node (lf 999887088542466190) (lf 103916399665309) (lf 59930430971941) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 745549) (lf 17248936113)) (node (node (lf 44533509398541) (lf 138549740404776) (lf 44533509398541) (lf 44533509398541)) (lf 7449468967) (lf 1728595) (lf 141304358887615)) (node (node (lf 14429642887) (lf 15033262176) (lf 14429642887) (lf 14429642887)) (lf 11437260579116744491030) (lf 123709890863261) (lf 3309863)) (node (lf 15100813457) (lf 69823216705591) (lf 1892455) (lf 3424597))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 101716168335497) (lf 5436448781) (lf 811059)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 3288719377) (lf 186922681647124) (lf 17249018081)) (node (node (lf 12550643867) (lf 2031723) (lf 12550643867) (lf 12550643867)) (lf 136351858475188) (lf 69825364418639) (lf 3211569)) (node (lf 55528894308389) (lf 1441185969645944864) (lf 127008761233574) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 12214255651) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433763) (lf 6376005711) (lf 8523833435)) (node (node (lf 5704425491) (lf 15033983072) (lf 5704425491) (lf 5704425491)) (lf 3557187603) (lf 1540282755446259734) (lf 3358983)) (node (lf 8117288054694580748428) (lf 9224227824150620029082) (lf 1843297) (lf 3391803)) (node (lf 6641602578041397330052) (lf 14295867589) (lf 68726792429613) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 15503777927) (lf 16040911055)) (node (node (lf 1216014783430647814) (lf 17046986878) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992677) (lf 15101206735) (lf 139104127525053)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 14967070931) (lf 3277083)) (node (lf 999903581216882830) (lf 139100905971885) (lf 13134568226422340206628) (lf 3162443))) (node (node (node (lf 13221601413) (lf 92368640737296) (lf 13221601413) (lf 13221601413)) (lf 57727112241161) (lf 1679555) (lf 15906513073)) (node (node (lf 82209907429036952849072140) (lf 13087703092) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702695) (lf 6107619411) (lf 1153061709118423230)) (node (node (lf 2214780949) (lf 139653010145376) (lf 2214780949) (lf 2214780949)) (lf 101717107859607) (lf 139103053717661) (lf 3457321)) (node (lf 303139) (lf 140200551866551) (lf 57731273252903) (lf 3359063))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 828759099802173604) (lf 14027432133) (lf 2056403)) (node (node (lf 5570224147) (lf 125356540198966) (lf 5570224147) (lf 5570224147)) (lf 11215841098488869093392) (lf 14832804051) (lf 3195139)) (node (node (lf 1286173) (lf 17046683755) (lf 1286173) (lf 1286173)) (lf 4094124059) (lf 140202833862871) (lf 3375413)) (node (lf 88253503491431971867082756) (lf 565315) (lf 197919140266084) (lf 3514795))) (node (node (node (lf 11342520453) (lf 14227767331) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 7449862223) (lf 16980599003)) (node (node (lf 3556941829) (lf 1925187) (lf 3556941829) (lf 3556941829)) (lf 12282405043) (lf 1843415) (lf 3244301)) (node (lf 8117414157133615890572) (lf 8389107771) (lf 193520556818464) (lf 3350935)) (node (lf 1368103) (lf 14295801989) (lf 15906676941) (lf 3309929)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 127005875298439) (lf 1630405) (lf 16040714415)) (node (node (lf 13892722831) (lf 13087604776) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 14027432081) (lf 1139548160517701820)) (node (node (lf 5838659591) (lf 126458199326806) (lf 5838659591) (lf 5838659591)) (lf 846777897163456660) (lf 139103322218715) (lf 3440925)) (node (lf 2214830097) (lf 1135011022429913260) (lf 130307497681061) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 117657408552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1794255) (lf 130857723101360)) (node (node (lf 97317584773261) (lf 125356405981236) (lf 97317584773261) (lf 97317584773261)) (lf 11745419407) (lf 14295916691) (lf 17249067261)) (node (node (lf 153933104447496) (lf 16644866148) (lf 153933104447496) (lf 153933104447496)) (lf 828762948696850582) (lf 9298167940976811278492) (lf 3195179)) (node (lf 1351843) (lf 17114325175) (lf 13208364209916567371814) (lf 3490135))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 828759099802157192) (lf 15906480325) (lf 1728691)) (node (node (lf 10403111059) (lf 16644489270) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 14832803989) (lf 3293443)) (node (node (lf 10478020867438799912972) (lf 139654889193596) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 94905178124558541550665754) (lf 140202699612375) (lf 3506485)) (node (lf 95119098552453) (lf 1630403) (lf 876643) (lf 3424613))) (node (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 16040714439) (lf 16846119099)) (node (node (lf 46732801187861) (lf 2031811) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 16711950549) (lf 3522833)) (node (lf 12819112087) (lf 4094074909) (lf 9445746397716005126304) (lf 3473729)) (node (lf 30239321546759) (lf 8412670172895966150788) (lf 15906480301) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 12027664488512300269574) (lf 1957999)) (node (node (lf 112710479126669) (lf 1335403) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 1712209) (lf 208915598884924)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125476) (lf 8255168603) (lf 3408153)) (node (lf 14966841499) (lf 68723570810925) (lf 1876069) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 1712265) (lf 17248936173)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 15101206673) (lf 1720444884831944766)) (node (node (lf 12282159251) (lf 139652339056726) (lf 12282159251) (lf 12282159251)) (lf 1396149973036711958) (lf 139103322218709) (lf 3309861)) (node (lf 6509830161) (lf 4228309039) (lf 125909249589412) (lf 3342673))) (node (node (node (lf 1543626759) (lf 139647641436176) (lf 1543626759) (lf 1543626759)) (lf 101716168335525) (lf 1679437) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 1744981) (lf 17249050873)) (node (node (lf 1270064574820999186) (lf 16644882534) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614297257) (lf 69825498701911) (lf 3359023)) (node (lf 29140078370853) (lf 1441185969645944864) (lf 131407143297191) (lf 3293535))) (node (node (node (lf 1140924421) (lf 11275624488) (lf 1140924421) (lf 1140924421)) (lf 1433773) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 1540282755446358086) (lf 3457285)) (node (lf 121508719730843) (lf 16845889723) (lf 17114587351) (lf 3473719)) (node (lf 99517413499013) (lf 55531042021381) (lf 2056427) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 13893165191) (lf 13503516619794991923246)) (node (node (lf 918828892453732493) (lf 16912449571) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 15101206735) (lf 139105067180253)) (node (node (lf 117110136283269) (lf 14227955796) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 14967087323) (lf 3522841)) (node (lf 999903581619568790) (lf 139100906021045) (lf 57731139018789) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 57727112241189) (lf 745551) (lf 16040730801)) (node (node (lf 44532435656713) (lf 139649252048936) (lf 44532435656713) (lf 44532435656713)) (lf 4228243471) (lf 5839167571) (lf 140203773386943)) (node (node (lf 14429905047) (lf 15772418144) (lf 14429905047) (lf 14429905047)) (lf 105015777091763) (lf 139103322218653) (lf 3375401)) (node (lf 123705863938193) (lf 69823216672815) (lf 57731273482279) (lf 3473749))) (node (node (node (lf 79187223900077411688054791) (lf 98966515908636) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 101716705222821) (lf 7315497029) (lf 679987)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 1531270608053633044) (lf 1157564759124410592)) (node (node (lf 14698127515) (lf 2031851) (lf 14698127515) (lf 14698127515)) (lf 136351858475176) (lf 12913288357382577635406) (lf 3309873)) (node (lf 55528088969221) (lf 175926021586976) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 9731907719) (lf 12215148598) (lf 9731907719) (lf 9731907719)) (lf 1532079) (lf 7449747535) (lf 8523833403)) (node (node (lf 1946329093) (lf 15301640259) (lf 1946329093) (lf 1946329093)) (lf 3959873587) (lf 999917328870719638) (lf 3383707)) (node (lf 8117414157133615939732) (lf 1548349) (lf 53332689952801) (lf 3522875)) (node (lf 8412526040113757855906) (lf 15369609413) (lf 13429720636300764741676) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 127008023109831) (lf 16040911023)) (node (node (lf 9731956871) (lf 98967321215016) (lf 9731956871) (lf 9731956871)) (lf 11611185293) (lf 123709085573265) (lf 1153060609606910172)) (node (node (lf 3691175955) (lf 139652204838996) (lf 3691175955) (lf 3691175955)) (lf 846777897163571348) (lf 16846151899) (lf 3293467)) (node (lf 1318945) (lf 139100905971869) (lf 13134550210374361710628) (lf 3195211))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 57727112224777) (lf 1794253) (lf 17248690353)) (node (node (lf 82209907429036952849072136) (lf 116560312827956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 5839151123) (lf 1153061708313116862)) (node (node (lf 1543675913) (lf 126459138850916) (lf 1543675913) (lf 1543675913)) (lf 105015642742935) (lf 139103053652125) (lf 3506473)) (node (lf 319523) (lf 17114325179) (lf 61029808365639) (lf 3408215))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 14832771277) (lf 2056371)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 14295916741) (lf 3227907)) (node (node (lf 10477894764999764770828) (lf 17047576702) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 4228341811) (lf 140202833862863) (lf 3391797)) (node (lf 88255274378863047984037892) (lf 581699) (lf 197919140266024) (lf 3539297))) (node (node (node (lf 11342585993) (lf 14228414548) (lf 11342585993) (lf 11342585993)) (lf 1053944579064430754) (lf 14027448519) (lf 16980598971)) (node (node (lf 5704425477) (lf 1597547) (lf 5704425477) (lf 5704425477)) (lf 12550840499) (lf 16711950551) (lf 3326221)) (node (lf 10805797007) (lf 68723570860085) (lf 1585320401457250336) (lf 3375425)) (node (lf 30239724216359) (lf 15369543813) (lf 15906676909) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1712327) (lf 140203773452495)) (node (node (lf 11745222791) (lf 116559507521576) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 15101206733) (lf 1153060608667254972)) (node (node (lf 5838921751) (lf 14362173526) (lf 5838921751) (lf 5838921751)) (lf 1499191) (lf 123709890977949) (lf 3490077)) (node (lf 6509830173) (lf 1135011022429847708) (lf 125909316706469) (lf 3342667))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 1925327) (lf 1153052362329948336)) (node (node (lf 97317584773257) (lf 126455917625396) (lf 97317584773257) (lf 97317584773257)) (lf 16040452263) (lf 14698602707) (lf 141304359002337)) (node (node (lf 153933775552520) (lf 138553766936676) (lf 153933775552520) (lf 153933775552520)) (lf 855785096552431766) (lf 1826911) (lf 3244331)) (node (lf 1368227) (lf 17114325167) (lf 13208337187768711561254) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 15771861020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 13758931085) (lf 137454121795762)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 11879686313) (lf 14295802005) (lf 3326211)) (node (lf 88521223397525) (lf 12819341499) (lf 14967070935) (lf 3522869)) (node (lf 125905692598437) (lf 1728707) (lf 1007723) (lf 3457381))) (node (node (node (lf 42333143965709) (lf 15033720928) (lf 42333143965709) (lf 42333143965709)) (lf 3288702989) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 46732801122309) (lf 16912449603) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 2040021) (lf 3277077)) (node (lf 14966595727) (lf 8389107765) (lf 1859683) (lf 3506497)) (node (lf 56628540153895) (lf 1630279) (lf 139104127590605) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 12027736546106338197510) (lf 69826438291535)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 4094009357) (lf 53331750412305) (lf 1711436586065690684)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125460) (lf 6376087579) (lf 3424537)) (node (lf 12819030159) (lf 68723570810909) (lf 59930162520133) (lf 3293509))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 114362498449544) (lf 16040960209)) (node (node (lf 26939175837705) (lf 11275165736) (lf 26939175837705) (lf 26939175837705)) (lf 4228243495) (lf 1712273) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 1396146124410372118) (lf 123709890928797) (lf 3326245)) (node (lf 10805813393) (lf 8523341879) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 92919941079177) (lf 5436448837) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 186922681647172) (lf 141304224751841)) (node (node (lf 1270064576834265106) (lf 138553901154406) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136901614280873) (lf 69825498701903) (lf 3457327)) (node (lf 55528357437477) (lf 175926021685296) (lf 130857387704518) (lf 3318163))) (node (node (node (lf 2751537157) (lf 12080021539) (lf 2751537157) (lf 2751537157)) (lf 1532077) (lf 1695823) (lf 8389615707)) (node (node (lf 1946329107) (lf 14362894422) (lf 1946329107) (lf 1946329107)) (lf 3691421747) (lf 1540282755446358038) (lf 3514795)) (node (lf 103914654638229) (lf 12550824091) (lf 17114587343) (lf 3506487)) (node (lf 125906229502117) (lf 11953868503918561476612) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 15503909063) (lf 13503584176538449985582)) (node (node (lf 918828892453707908) (lf 16912769148) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 1712335) (lf 139105067049149)) (node (node (lf 954848892909928580) (lf 15772319828) (lf 954848892909928580) (lf 954848892909928580)) (lf 101716973625493) (lf 14832853203) (lf 3195163)) (node (lf 999903581619568782) (lf 139100906021021) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 11074084997) (lf 85771570872336) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 12175328519692063703106) (lf 17248919761)) (node (node (lf 44533509398537) (lf 100067638165556) (lf 44533509398537) (lf 44533509398537)) (lf 7449600047) (lf 6107603027) (lf 1153061709118554334)) (node (node (lf 118209782145159) (lf 16644833376) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 139103053717709) (lf 3408169)) (node (lf 123156108116112) (lf 11732696719070832541742) (lf 61029942616135) (lf 3490133))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 5167947789) (lf 1666398938913718322)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 3288702993) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 120407060603027) (lf 16912449643) (lf 120407060603027) (lf 120407060603027)) (lf 136351858458792) (lf 140202833862875) (lf 3227955)) (node (lf 55528894341157) (lf 175925887369248) (lf 1071983720075411622) (lf 3440993))) (node (node (node (lf 11342520455) (lf 1335363) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 6375989319) (lf 8255135803)) (node (node (lf 3557007381) (lf 15302418532) (lf 3557007381) (lf 3557007381)) (lf 3691405331) (lf 1761493) (lf 3178761)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 193520556818512) (lf 3277117)) (node (lf 8412490009117514285188) (lf 13758931077) (lf 13429788191944845393964) (lf 3211625)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360903) (lf 127008023044231) (lf 17114718415)) (node (node (lf 113809185431687) (lf 100066832859176) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 14027448465) (lf 1153060609606910140)) (node (node (lf 5838659603) (lf 123159664394326) (lf 5838659603) (lf 5838659603)) (lf 828761849185206420) (lf 14698569883) (lf 3326235)) (node (lf 270365) (lf 139100905906333) (lf 13134568224772871192612) (lf 3244363))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 1925325) (lf 140753462198480)) (node (node (lf 82209907429036952849055752) (lf 117659824472116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 6107586579) (lf 1148555359906676926)) (node (node (lf 1261025489326342152) (lf 15301697636) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 855785096552530086) (lf 9298167940976811344076) (lf 3522857)) (node (lf 417827) (lf 12819292335) (lf 61029808136231) (lf 3424599))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 828755251310133384) (lf 15906513101) (lf 1859795)) (node (node (lf 10403094675) (lf 12214689846) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 14295916693) (lf 3252619)) (node (node (lf 10478020867438799962132) (lf 16913465468) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228341787) (lf 15101321423) (lf 3424565)) (node (lf 88255274414894044026257412) (lf 680003) (lf 893035) (lf 3375461))) (node (node (node (lf 756683911430455428) (lf 14362001443) (lf 756683911430455428) (lf 756683911430455428)) (lf 1417261) (lf 16040730831) (lf 17114816731)) (node (node (lf 5704687637) (lf 1925315) (lf 5704687637) (lf 5704687637)) (lf 12148170899) (lf 2040023) (lf 3293455)) (node (lf 12819112091) (lf 68723570860061) (lf 193520556703776) (lf 3408193)) (node (lf 25841275035655) (lf 125908377247941) (lf 16980484301) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 1630345) (lf 140203773452463)) (node (node (lf 13892706439) (lf 117659019165736) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 123709085556881) (lf 2089087)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 139103053766869) (lf 3522845)) (node (lf 270353) (lf 1564735) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 1794243) (lf 140753461969072)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 14430134419) (lf 17249067257)) (node (node (lf 153933775536136) (lf 139653278580836) (lf 153933775536136) (lf 153933775536136)) (lf 855784546461073558) (lf 53332690034775) (lf 3260715)) (node (lf 1466531) (lf 1144019321196298414) (lf 13208364209916567142438) (lf 3359067))) (node (node (node (lf 1122313) (lf 16644276252) (lf 1122313) (lf 1122313)) (lf 876591) (lf 15906611405) (lf 17249018041)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 990909030104334484) (lf 3350935)) (node (lf 103914654638235) (lf 12685107355) (lf 17114587355) (lf 3359031)) (node (lf 99517145063557) (lf 1859779) (lf 1941739) (lf 3506533))) (node (node (node (lf 9887797121270329483268) (lf 15302156388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 16040845519) (lf 2072701)) (node (node (lf 83418980840616371454885892) (lf 16913031292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 6863008549520194945170) (lf 2040033) (lf 3227927)) (node (lf 10403111055) (lf 4094009373) (lf 6913040483) (lf 3522881)) (node (lf 56627600613383) (lf 56630687948871) (lf 139104127590573) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25761ff854309c9 0xdec34d853310bd 0x203c3e7495f86da 0xe4418d49618e0e) (w 0xce20f2c10703ca 0x77c18d496385e6 0x19943524965820e 0x25a625684e692cf)) (q (w 0x25ae3408645098d 0x1f624b6c6450d49 0x1ecc275496f9032 0x4f44b8c7030dda) (w 0x25d607b830692e7 0x20943d9497785ce 0x25ee412875e92f3 0x4e4192897d8e06))) (q (q (w 0x260607b897f85ce 0x1f344c1c819102d 0x261e2b98681130b 0x19c00149898bd2) (w 0xb0c051498b80c6 0x263632c85c88587 0x30a4c7c11d0271 0x25e221808f012e)) (q (w 0x139c4c8c9790e05 0x1a9432383249327 0x1b9c4148767132b 0x265e3db87bb0dc6) (w 0xc924ccc64d09cd 0x19c434a499b85ce 0x267e25684ca933b 0x20544d0c8251045)))) (q (q (q (w 0x52408081689347 0x269e0778306934b 0x26724d4c64d06f6 0x15fc2dc49ab8d72) (w 0x230c27e88b4935b 0x1c6640c8718935f 0x20943d349b18f9a 0x139426489b38f66)) (q (w 0x203c38d49b5895a 0xc0e181815b0eae 0x1e524dbc8190eed 0x19c434c49b99026) (w 0x26f641287ca9377 0x201432749bf9046 0xef413a48058dda 0x270e40787569383))) (q (q (w 0x1ee24e2c41100b9 0x1d4a4e3c7e91006 0xeec19e49c992f6 0x27361dd83389397) (w 0x1f344e7c8190f51 0x12b42b884c913a3 0xfc42f885a08993 0x26f64de87b293a7)) (q (w 0x1f4c3e849d589ca 0x1d524ebc77d0fa3 0xd640a349d9936e 0x203c3d543598a12) (w 0x56c267871b0a13 0x277632286a093b7 0x1a5a4efc9d10ae1 0xe9c35249e18ce2))))) (q (q (q (q (w 0x2796412877493c7 0x1c3a4f3c6bd1375 0x25ec3ba470f9026 0x27ae1e6832313d3) (w 0xc8a4f6c1d904e9 0xc8a154c2ad0552 0xb9c18449ef8ebe 0x27ce2f8869c93e3)) (q (w 0x1c724fac6550d2d 0x1f1c3cd471d8dce 0x27de131842f0e82 0x17844fcc61904e9) (w 0x27f617b831493f7 0x104400b49ff820a 0x280e0ec831a9403 0x1c6c37187ab09a1))) (q (q (w 0x1b7c3a1471b82aa 0x25b4272474384c6 0x281e3258594940b 0x9d2504c3950d31) (w 0x203437f4a0b8cea 0x283614682748dff 0x5a507c8190ea9 0x1a7247dc88b11f6)) (q (w 0x1d6a508c5350bee 0x28563d78a138fa6 0x28662668a178612 0x286e3ee88030f59) (w 0x173250ec595099a 0xe5418a4a1f8426 0x288e105833c9443 0x208a1d9c3b304e9)))) (q (q (q (w 0x289e1e68a2593ca 0x1982514c7d30f5d 0xd1c3304a2b8d72 0x28061ed8a00945b) (w 0x28be0dd81bd04ad 0x1f8a518c5e70d39 0x19ac3524a33904a 0x28de32d833a946b)) (q (w 0x133251cc5230885 0x1d041314a3b8c9a 0x28f610a82588e83 0x188a51fc52d1411) (w 0x116c31b4a4188f6 0x13040a785189487 0x1bb43f185b8829f 0x291e16e825a948b))) (q (q (w 0x29262fc82dd0c81 0x2882525c96d09cd 0xe9c1944a2185e6 0x293e4f483c8949b) (w 0x206a4e1c9c31035 0x1afc4924a51901e 0x29561e483a714a7 0x1a14529c66514a5)) (q (w 0x29662d1890894af 0xc8a4d1c9a30d05 0x293c1914a5b874e 0x26dc40b4a5d874e) (w 0x2452530c3c914bf 0x203c3bc4a638d7e 0xfc42d24a658e62 0x29a633d865c94cf)))))) (q (q (q (q (q (w 0x29ae34286e91041 0x1fea536c64d060d 0x29be306842f1372 0x1b9c41487bb1409) (w 0xc8c3b187670dc6 0x1eda502c3a70a8a 0x13944148a71901e 0x191c32689e314e7)) (q (w 0x1aba502c545140a 0x203c3b14a758ce2 0x1a9419187639052 0x29e640686d494ef) (w 0x9d253dc0030e7a 0x203c3984a7d8726 0x29f61c68a7c8e63 0x10bc0018a790f2d))) (q (q (w 0x29fe4c2868494f3 0x27b418b4a818aee 0x2a0e173830493db 0x1e5a542c8170d05) (w 0xbcc18b4a87901a 0x2a2e2a284e49513 0x27aa4f7c6ed13dd 0x148c28c4a8d874e)) (q (w 0xe9c1e64a8f829a 0x2a4e17383229523 0x2a561c7839704e9 0x1a9251cc5351471) (w 0xd8c1df4a97937e 0x1b7254cc1910316 0xbdc07146dd8dbe 0x2a6e318825a8dbf)))) (q (q (q (w 0x2a761a381e10b46 0x2a7e263864d0645 0x2a8626386490b21 0x1f6637087a90fb2) (w 0xc541d8829304e9 0x2a8e1798963062e 0x1972552c101002d 0x1f4c3dd4aa785f2)) (q (w 0x1392555c7671553 0x27f2556c6ed0f66 0x72c11d49fd8202 0x2ac617c8274955f) (w 0x15cc34283c312cd 0x1b8c3e588151052 0x13943d987b70dda 0x50a3dbc665095a))) (q (q (w 0x19cc32e40cf819e 0x144e2b485131567 0x9d22b4c0fb0995 0x19cc33a84430c02) (w 0x28e454a869d0d32 0x28e60e183088c03 0x18fa4c2c9850aed 0x8741598ab5883a)) (q (w 0x15cc4eb83c8956f 0x27564ea85729573 0x18fa55dc37d060d 0x29843424abd8566) (w 0x27664ec83c8957f 0x17ec2214ac1860e 0xf6c31f863908ea 0x29fe53f857288eb))))) (q (q (q (q (w 0x2b0e31f82910c6d 0x180a562c9bd0ae5 0x872563c6371586 0x2ad4564c2b30492) (w 0x2b2e02d81bd0cc2 0x2ad4148841d0c6d 0x1ac42f2867904ea 0x2b341988660959b)) (q (w 0x17140de8acb0432 0x2b3633c82749597 0x1a0a567c4fd1209 0xdf41e78ad194be) (w 0x2b56555832695a7 0x2b5e08e82e709d6 0x2b5a56cc4fd1199 0x281456c4adb8a8a))) (q (q (w 0x2a1256ec1f307fa 0x18dc3bb85e70dc2 0x107455a82c7079e 0x68c2e289af06fa) (w 0x2b3c3328add0686 0x2b7e4c18704950b 0x2a14570c4fd1229 0x70c0e58a58950b)) (q (w 0x1ddc3708755060a 0xdf456983cf0bce 0x1c36374870c94b3 0x2a16565840f1509) (w 0x4f2569c2c71569 0x2a143304ae38226 0x12b420788ce950b 0x179c31c4ae58996)))) (q (q (q (w 0x2ba6078884c95cf 0x1f34575c4850aed 0x1a0440b86e10c7e 0x231c57386650346) (w 0x171433083470492 0x2bb6284881a95cf 0x179c1f0868109a2 0x132a577c5a30b4a)) (q (w 0x1ebc578c6850c8a 0x1d6c37186e71036 0xdf44bb87578eae 0x2b923d7cae701ee) (w 0xdf4342881f1452 0x84c3d788df0cca 0xa3d7cae701ee 0x24fa572c6d70daa))) (q (q (w 0x191c0e181cb15de 0xdf43ab83070616 0x1b8c3d584ca95cf 0x1a14183881b0c9a) (w 0x2b9c4564af38eae 0x3dc56587af0b86 0x26cc5454ae7950a 0x132a57ac4ad0996)) (q (w 0x1ea41848af78c9a 0xdf45794af98eaa 0x19945428afb81ee 0x121431b4ae795ce) (w 0x18fc22b860295fb 0x52c0c64aff8c72 0x2c0e1b686849603 0x22dc3dbc5450f6d))))))) (q (q (q (q (q (q (w 0xc9a582c3fd081e 0x4f2583c6810c8e 0xd0c55b4b0980d2 0x16c0de88c7156f) (w 0x2a7a585c6610b8a 0x2adc58247ab8f56 0x1ebc57386611616 0x16c0de8acb150a)) (q (w 0x1d7c3d547af8b8a 0x205440d86ed0dc6 0x2a1625e8a688f57 0x18ea54fc7431001) (w 0x2b9e2428ab78bce 0x1f2c40a85770d02 0x2c2e2268680960b 0x1dd458282c70799))) (q (q (w 0x8645588338960b 0x3942684b0d837a 0x2c461798312961f 0x1da239bc6e90e6d) (w 0xbdc00b47698dd2 0x9d2589c31512ca 0x3dc4f84b15841e 0x2c5e0a5827493e3)) (q (w 0x98a374c6e90eb9 0x179c340475d94f6 0x2c660f38b1094f7 0x2be258dc3431511) (w 0xf842d24b1d81ee 0x1ea458e84d10386 0x1d5c1834b1d81ee 0x3dc58fc6470eaf)))) (q (q (q (w 0x225457dcafb06fa 0x2c8e39e82629643 0x1a04592caed0995 0x1642593c6470c9a) (w 0x1e5c2174b298c86 0xe441c582748f2f 0x2c4e1a38b131657 0x2552596ca5f0d11)) (q (w 0xd844f64b2f8d7e 0x1a124f6c5e50caa 0x1ea440b84c70c8a 0x1b144ad4b318dc2) (w 0x19d45534b338d7e 0xacc1248275043a 0x2cd60de863f1586 0x157c28cc14d0a31))) (q (q (w 0x20643824b378cee 0x69c0644b398eaa 0x2cf64b7872e9677 0xc5259fc0350629) (w 0x3dc1844b418526 0x2ba607b8ae89687 0xa7206fc0df05fd 0x191c4f14b458106)) (q (w 0x1bb43af882314b6 0x2d261a18b10968f 0xdaa5a5c7790799 0x25842bb4b4d8296) (w 0x2d461a18962969f 0x1a925a9c5ff0b45 0x25f409e4b558c8e 0x273c3824b578652))))) (q (q (q (q (w 0xa5adc4cd16b3 0x132a367c6d10d9e 0x1c14368c6e10f52 0x2d7e0d1813c96bb) (w 0x13a43d986ed0e06 0xe9c5994b61823a 0x31a5b1c8dd0cc2 0x21840d38b65894e)) (q (w 0xacc09c884301e2 0x8740d180690576 0xca45b183471156 0x1bb437387030ece) (w 0x47427487b30f76 0x7cc0de83fd11ba 0x2d8e02f84ad00b6 0x3c418a8b2b10c1))) (q (q (w 0x2a925b3c95101ca 0x2cac5a48315006a 0x2cca552c2f30686 0xbcc3308b6715ea) (w 0x6f41fe82190686 0x2d8257ac40f1246 0xff457a88dd16c6 0x2bd62078923095a)) (q (w 0x1cca5b0c9790ea5 0x2d8e38487339006 0x1ad25b3c13f0472 0x2a2c29e895b1666) (w 0x2da62e283fd09ca 0x2dae3da86e115f1 0x4744c7899109d1 0x169449e4b6d895a)))) (q (q (q (w 0x2da25b7c1c30396 0x12b4545895b0776 0x3dc0d18b6d11ba 0x22ac5b78b6b07fa) (w 0x68c5b688dd0426 0x2bd446280f70836 0x103c49185c307fa 0x2da60cc857295eb)) (q (w 0x13aa5b5cad509d1 0xeec35b4b6f8226 0x175c14489f696e3 0xbb41d286810d0a) (w 0x14fc22381b70c8e 0xc9c19483d30a86 0x1d9c26385730aee 0x1b9c3d387cb102a))) (q (q (w 0x13a43d987bb0dda 0x1b9e0d184ad023a 0x2dce089839f16a1 0x1c143bb81390792) (w 0x2dd626587a90dc2 0x2dde17983431399 0x2dd2566c5e51599 0x2a9443180f10706)) (q (w 0x255446388df0432 0xf6c0d186e70d7e 0x16c0f981bd07fa 0x2d6409c46e7895a) (w 0x1edc3734b758996 0x6dc5a146e787fa 0x157c35b4b798366 0x1b9a5bec67716f7)))))) (q (q (q (q (q (w 0x25ec58246e795f6 0x1afc49283a714b6 0x1ddc5484b058346 0x1afc37082c7124a) (w 0x132c2f387a90c76 0x294c582864d164e 0x17140f9841d0346 0x103c57a87af0dce)) (q (w 0x2bd43d786e7119e 0xe0c1e44a53881e 0x4e40898b51073e 0x1a12582c7050eee) (w 0x205c26586450706 0x66458286e10f52 0x294c10c8aa510aa 0x247c02d81bd07b6))) (q (q (w 0x1ebc3738afb116e 0x2a92529c40f15ea 0x872552c1bd0432 0x295a582c1bd1626) (w 0x2b9c5834a57902e 0x1b8c3af87cf0aee 0x4f438187070dda 0x1b544c580030232)) (q (w 0xdcc131873d0dae 0x239440b8a570702 0x295e0d1891d10ee 0xc583c1190279) (w 0x1cf436b86d51316 0x29541c0837304c6 0x295c37087050eee 0xacc107889f0346)))) (q (q (q (w 0x2a944678b05053e 0x3ac07a80f110aa 0x2bec45b8a5301ca 0x239443b891d123e) (w 0x16c0f983db0dce 0x2bd43d7840f0b8a 0x2be40e589188dcf 0x1c1a529c0f7163a)) (q (w 0x295e3bc8a55901e 0x2b145454aa58272 0x12b45ba4af58a8a 0x2c1636286e695f3) (w 0x2b22589c6710d61 0x2c7631f8ac9837a 0x1984593c5c500b6 0x2a2a5bfcb05083a))) (q (q (w 0x26dc3d44b81895a 0xec05d818c936f 0x145c26080170222 0x180459a844303da) (w 0xb8c2ef85f70be2 0x144c31f8ac30c6e 0xd0c198832f1626 0x44c5bf82130432)) (q (w 0x171402d81bd07b6 0x107c20e86610b86 0x1b9c582840b0836 0x2ee2b584c5081e) (w 0x4e4382881914a5 0x227c30088b715d2 0x6f410982190686 0x233a088c91f0cc2))))) (q (q (q (q (w 0xf6c5c08111149a 0x68c2e181f307fa 0x144e1cf832883db 0x24940888b13119e) (w 0x12b4274411183e6 0x1ecc05d81ed0222 0x17141fe83db0ebe 0x1b9c582840b0b86)) (q (w 0x218a05dc1a3081e 0x231c25686010ad2 0xcc4589892512aa 0x4460de82190686) (w 0x29d40f6c53d0ae5 0x446330811111be 0x247c3afc4ad15e9 0x1d7e3af8854949b))) (q (q (w 0x151445b89a90ad1 0x2934300875f0ae6 0x44459382190686 0x17140de83fd07b6) (w 0x2c14205841d0cc2 0x1d4c0d1840f0dce 0x2ec37687cb0f4e 0x16c18e8b1c8177)) (q (w 0x198405d85c5083a 0x103c56740bb960a 0x2452373c0bb0223 0x2c4c37384fd15ba) (w 0x2ec2e282b90432 0x18341d18a9e8dcf 0x1d7e35086a5055e 0xc22526c5c51569)))) (q (q (q (w 0x1eca529c13f1672 0xdec54583cf13ca 0x180459a88530956 0x10744d7890f122a) (w 0xf6c0d1840b09fa 0xd0c05d85c307fa 0x1b9c10e83311626 0x1714330805b037a)) (q (w 0x2452300ca4d058e 0x2b5c502853d14ea 0xd1c27e89af119a 0x7cc1fe86010426) (w 0x44433080bb0b8a 0x103c48241118176 0x44636281108c03 0x2a2c2758b7312d9))) (q (q (w 0x20942a287b31046 0x1f2c2b946e78f96 0x293632684e893cb 0x151446686e70ae5) (w 0x68c35f8915140a 0x2816535877e8dcf 0x1802535c3a7157d 0x1ebc0f983fd0dce)) (q (w 0x44405d84fd1226 0x29ae3328a6a8dcf 0x1a0a531cadb14c5 0x3cc09f4a9f86fa) (w 0xc4c5870715b7 0x1b5c3e786d50dc6 0x98c236873d0aea 0xea452c82cd0ebe)))))))) (q (q (q (q (q (q (q (w 0x16ac4b386a10746 0x68c48688e110e6 0x1b5635f89150cca 0x15d434182c715cd) (w 0x1dd43e58815079e 0x12d408d86d48daf 0x208c27284eb0c9a 0x151436b86ed0f66)) (q (w 0x24540d1837d0cca 0x2334109889d0d7e 0x17140f983fd14c6 0x1ebc37388b50b86) (w 0x180408880bb1226 0x5240b640bb8176 0x2ee27e80ba8223 0x170e18386470d09))) (q (q (w 0x18063708755102e 0x1afc46f46d58f9a 0x1b861638ab68daf 0x4e43858a13060d) (w 0x13ac4de85748dc7 0x1bb616f80c48dcf 0x1c1e44f85451159 0x1cf625d82fb0cb9)) (q (w 0x1d56081814901c5 0x170a3d7c3b50d6d 0x15da2e1c81f0eb6 0x1cb23d9c3cd13ae) (w 0x1b1431f47cf904a 0x208e0a6816c902f 0x1d5e1c380fb0ead 0x19724c5c9d90609)))) (q (q (q (w 0x1f0a4ecc36906ce 0x26e62a6842f1372 0x28a3d7c6790f5d 0xb441e740a38576) (w 0x296655584e89427 0xa4c1ce432b8656 0x2aae06e84c294c7 0x1a0256ec66513c5)) (q (w 0x26dc1e64ae78f56 0x27264e48306936f 0x27a61e689e90651 0x24ca582c5590d5d) (w 0x2ec5658b1d89fe 0x2c9e1a186609597 0x2b2c05d86cb1265 0x2a9655283ce966b))) (q (q (w 0x2b2e56586bf1669 0x2cd61c18197079d 0x2dce184864b0b25 0x115e31f84570c71) (w 0x178c47b8aab0cb9 0x16e2555c5e50882 0x213a5bfc4e90c92 0x3c44cf4b8181e2)) (q (w 0x2e1604c80c69707 0x19825c3c80f1051 0x16042e54b898d96 0x294652887da9717) (w 0x2cfe1798b3f1691 0x2e364b489b30995 0x4da5c7c5590d65 0x2c943424b9196ba))))) (q (q (q (q (w 0x2e4e4e384e8964b 0x7bc18945bf8b7e 0x1f925cac26705ea 0x16c19d4b979032) (w 0xd447d4b9980b2 0xbcc18a8b1101aa 0x181c30489f69737 0x2e7e32485bc973b)) (q (w 0x16f25d0c5810b91 0x1eec32587d30fd6 0x1a1a195c4e90656 0xf8c2f484cf15da) (w 0x1eee40787da899f 0x71c3438a510b25 0x286c2c847db8bd6 0x1f9e5c387e6901f))) (q (q (w 0x1ea23f4c8030fd1 0x1f3c3f147a9972e 0x18141fe85ce8f9f 0x1f7640187dc8fc7) (w 0xc5c18a835d14c5 0xe7c08983389437 0x2e1e10c833694c7 0x13a25cbc4ab09d1)) (q (w 0xff42de4b9f973e 0xb4017831a9747 0xcd402b821c974b 0x17c434b4ba78572) (w 0x242c256891a9753 0x283615a8a0c9757 0x131c576caed0d01 0x2ebe32886b0975b)))) (q (q (q (w 0xc5a5d8c6590625 0x128c31f4bb38cb2 0x1b7636e8002976b 0x6425dbc21b0675) (w 0x2540634bb98132 0xece1dc83b29777 0xcda5dec1e9062d 0xae419d4bbf857a)) (q (w 0x1a9a5e0c2f312c6 0x2f0413a4bc3944a 0x15fc2dd4bc58cea 0x2d065a08316978f) (w 0x258a3bfc7810efd 0x12a40644bc98766 0x2f3601881729797 0x2102551cbc11545))) (q (q (w 0x19943424bcf85a2 0x2f4e04d848297a3 0x2f560288053017d 0x43a5ebc0d90cb9) (w 0xcda5ecc00d000a 0xfb42d04bdb80ae 0x16042e34bdd8be6 0x2e362568b8c97bf)) (q (w 0x1a8a4d1c9a312cd 0xe0c4274be18cca 0x18645664be391ba 0x1aca5f2c6b50d66) (w 0x198c1928be7873e 0x2a1c3c24be98c8e 0x2f92543c3e9085e 0x270630887af1382)))))) (q (q (q (q (q (w 0x2b3413a83b50d65 0xc414a81ee97d7 0xb0e24082c297db 0x2e9a051c0530145) (w 0x6ec5f64ba7837a 0x88e0de822297db 0xbfa10fc1bd043d 0x179433e42ff837e)) (q (w 0x188e2f086228cfb 0x160a20cc3db0831 0xf74261458387be 0xfee1ec83fa8987) (w 0x89210ec1bd0439 0x6f41104225837a 0x180e2ef86028443 0x7aa0f7c1bb03dd))) (q (q (w 0x6ec0f841eb8376 0x29062f08a4083e3 0x283206fc36701bd 0x175c2f743678376) (w 0x17b62eb85ec8bdf 0x822103c1b5040d 0x6dc1784209836a 0xfa61e983e885e3)) (q (w 0x101a202c3d50809 0x6cc0e9440787aa 0x183e2ec860e83a7 0x182a1f3c3d307cd) (w 0x1764306460b8bb2 0x7560d981d48c1b 0x28f20ebc1b303ad 0xd0c59f4a0d80de)))) (q (q (q (w 0x11d61348474947b 0x2e72138c2711729 0x4404b4b3f8bb2 0x1b6e36d8002812f) (w 0xa369c6d30005 0x1b9401440038db2 0x136375804c8053 0x98a36cc73904c5)) (q (w 0x1cfc13146e58e76 0x1bae3a282b084c7 0xbc2158c7470561 0x1d4417847398e9e) (w 0x1cee3b5835a85e3 0x10ba1adc76d06b5 0x1e54217473f8f26 0x1d1e3cc842e8e8b))) (q (q (w 0x10ba3a7c79b085d 0x1efc285442f8f3a 0x142e3e0850a8ea3 0x193a3b5c8070c9d) (w 0x2024327476d9016 0x136412804c8c9f 0x1d42375c8250dd5 0x206439d4751904a)) (q (w 0x142e40c850a8e77 0xa23b5c8190ed5 0x200c15840299006 0x1c2e3e9870a8563) (w 0x1bea38fc7810e3d 0x1e041ad46fb8f02 0x1b6640886d886b7 0x1b4a39fc8110e7d))))) (q (q (q (q (w 0x204c37246d39026 0x1d1640987448dcb 0x1e12391c80d0e45 0x20343c64781901a) (w 0x1e3640687f08f0b 0xa39cc80d0e71 0x1ff413140038ffa 0x1d1e3fe874684c7)) (q (w 0x1c5237bc7c70ded 0x1f1c3c347158f8e 0x1e3e3e3878e8f0f 0x1b6a3c9c7c70f89) (w 0x1f1c3a746db8f8e 0x1c9e3b987268e9f 0x1bc238bc7730e2d 0x1dcc37a46f18ee6))) (q (q (w 0x1dce47b80168deb 0x5a21cc439002d 0xf6400b43dd87ba 0x1e5647a801687b3) (w 0x5a1e8c3d1002d 0xf7c00b43db87b6 0x10ce219801687bf 0x5a21fc43f002d)) (q (w 0x23bc00b47999136 0x1e7647180168f37 0x5a3dfc8ff002d 0x239c00b47c19206) (w 0x1f1e46580168f8b 0x5a3e9c8f1002d 0x22cc00b47f191d6 0x200e41b80168ffb)))) (q (q (q (w 0x110a00bc851002d 0x21c42214015802a 0x2e0058442900f 0x201a008c0110885) (w 0x221c3b94443910e 0x160e0e085828ee7 0x1e5206fc1bf01bd 0x21bc1e84795910a)) (q (w 0xf7e0e083de87a3 0x1e6a3ccc8650f31 0x21d43ce479b90fe 0x1efe44787be8f3b) (w 0x1f123e0c8930f81 0x21b43e347c590f2 0x1f4e44087d28f8f 0x1ff23f8c87d0fe1))) (q (q (w 0x20c440147fd90d2 0x5e42480169007 0x25a403cb0d0679 0x72c5b94097800a) (w 0x72c50383049013 0xbac174875c9017 0xc2c18381c9101b 0x283c4b7880a9023)) (q (w 0x4400a88fa9017 0x172a409c94d0016 0x1da419248198426 0xe62418c82d104b) (w 0x1a54320867505ba 0xc5241bc5f10d3a 0x195433c8b41073a 0x78417b831690a3))))))) (q (q (q (q (q (q (w 0x21c61d9833890df 0x175c13f844d13ed 0xc5a442c5930b2a 0x226e179888783be) (w 0x22ce51b821107b9 0x232e1f2807913b5 0x1722471c99712d1 0x23ae30888e78426)) (q (w 0xc4a477c2e50649 0x9c417a88f1806a 0x23d63c183e684e3 0x260c2c986430d01) (w 0x12bc53c48f792de 0x2d6426848ff8962 0x3c4503c13f1207 0xa9c1a889f6946f))) (q (q (w 0xf3c1e684af038e 0x1de42658241047e 0x1c2452a89cf0e66 0x23fa586c13f0e0a) (w 0x28ec1834b7380c6 0x2bca5caca0f139e 0x7fc3ae4af3963e 0x19c435941f983f2)) (q (w 0xbd41388314963f 0x2e7608a8ae484e3 0x1e7251ac5411469 0x3440a24bef8202) (w 0x2fce076813e97e3 0x48a5fac1fd178d 0x2d32380c0030e02 0xc8411f4bf785ea)))) (q (q (q (w 0xbb43ae4321827a 0x6d40d9823a97f3 0xbdc339836a8367 0x23ec40982750292) (w 0x20c04a809b0132 0x3240638081010a 0x2a3a5fdc94d1116 0x2a3e339855d097a)) (q (w 0x2fec248849b1025 0x49c0714bfb80be 0x4040a482f7097e 0x1cdc386832081c7) (w 0x3ac02387008643 0x4fc09e823f01ea 0x2ff639b81b30e1a 0x4fc265806716e5))) (q (q (w 0x46436e4b7381e2 0x4f407a80eb17ff 0x3ac09c4c01827e 0x18c36e4c03822a) (w 0x300c6008c0580ce 0x301e4df85729803 0xc9251ac541146a 0x1d0c36e82ed022a)) (q (w 0x7340e381fb03ea 0xc92604c241047e 0x303608a8c0b85de 0x30166068c051811) (w 0x132a604c5410ae5 0x1f2c4e789a112da 0x204a607c5730f9a 0x2c4c58f847f0ab6))))) (q (q (q (q (w 0x304e32683249823 0x305607281c30631 0xe261c482630edd 0x295409f8c150481) (w 0xc37e476f8e62 0x23e22e808e982f 0x306608a80e70271 0x304422fc45f0d31)) (q (w 0x204a608c67113c2 0xc8a2aec5630aba 0x7ec1934c1b8c8e 0x2c00887c0983b) (w 0x1c40644c1f92aa 0x1b45dd4c218102 0x2e7608c8b9c9777 0x306409e80ed17fd))) (q (q (w 0x26844ca4bff827e 0x1f543e58769132b 0x1774341894e9847 0x17743404c258bae) (w 0x1a1433389b8984f 0x30ae33486849853 0x2eec47d437786ee 0x4ac47d4c2d9842)) (q (w 0x13bc4884127824e 0xa8c15286a2985f 0xf5c1e984c69863 0xc64179834c9867) (w 0x11c11e4c358636 0x1cdc3868063027a 0x1cfc3fa85ee986f 0x306c6184c398bae)))) (q (q (q (w 0x166260dc2a30542 0x1cfc3cf4599804a 0x9fc2f7479f8916 0xf9c36e87889877) (w 0x29d23c4c3d3004a 0xeec58f4c3d8d76 0xd5439c8b22987f 0xa8c15083288e73)) (q (w 0x309e2eb8c269883 0x1f62621c27b0d11 0x30aa622c5e907c6 0x184431d4c2b86e6) (w 0x111c5948680988f 0x305c07f4b298bd2 0x12602485bc982f 0x312615282a1178d))) (q (q (w 0x19c625c0f5027d 0x13441f188fe989b 0x1c0a627cc330996 0x11cc2dc404d809a) (w 0x122628c46f08e7 0x192c1924049808e 0x31562bf859098a7 0x122a2ccc1cd0b31)) (q (w 0x1a62216c42d0856 0x1a8262bc3190caa 0x171a62cc5dd0bb2 0x1a8262dc611081e) (w 0x31762a3857508da 0x305a62fc3a30791 0xe41ec4c61819a 0x31962bf880498c7)))))) (q (q (q (q (q (w 0x4fa633c0e50631 0x1c340318c37182a 0x2c1e0318b06982b 0x34e07580d30995) (w 0x2c00a80110f35 0x310e13f8c42986f 0x902634c6110d6d 0x1a62635c1cd00ce)) (q (w 0x4e2636c6710d76 0x1ccc11f4c6f8e16 0x31ce5b1824098e3 0x18442e64c75827e) (w 0x109c22e83fa98ef 0x31ee1cf86a498f3 0xcfa631c1bb18c5 0x2b943d14c7d825a))) (q (q (w 0x1a4627848b01d6 0x1f623d1cc3300c6 0x1a023ecc4470892 0x1e5c26385050b1e) (w 0x34c0238ae511fe 0x1e8c09e8241047e 0x11ac6198c4d184e 0x32062a386a498ff)) (q (w 0x48a641c547189d 0xc841538b230dfe 0x6cc3bf83cd1856 0x1cdc11f8047184e) (w 0x1c3409e813f019a 0x122c37a87a48247 0x1a8a0d9c44b00fe 0x185c53a46f58cda)))) (q (q (q (w 0xe4c2fc89e08dff 0x321e61083fa990b 0x312644c27104e9 0x120a645c09b092e) (w 0x26c24b8613082a 0x541ed44158ac6 0x111c224896a991b 0x1d3c3fb85ec991f)) (q (w 0x324e400860c9923 0x27da64ac3810eb9 0x317434085770892 0x325e60486650702) (w 0x172264cc6751699 0x186453e4c9b8c22 0x317e1b98c5e993b 0x327e16482cd0e81))) (q (q (w 0xf341c083a913ed 0x185410c85c89943 0x329635d8c849947 0x5400580110f89) (w 0x26843524ca7923e 0x69c6164ca98eea 0x129c656c0e31957 0x32be1688841058e)) (q (w 0xe0c658c3af0791 0x98c3b88caf10be 0x1f343bf89831856 0x252c44485770faa) (w 0x2482659c2cd0592 0x2dcc4884cb5995e 0x206c386850909de 0x26e433386851042))))) (q (q (q (q (w 0x248447c894b1112 0x1e4c64f4b738706 0xf240ac83570a9a 0x1a24410877f0e3e) (w 0x11ac21585e90896 0x217c5b987938706 0x2224659846b196a 0x2dce49d89211296)) (q (w 0x63416f82d9162d 0x210425381a7185a 0x48c071812d00d2 0x260c490894d1116) (w 0xf341cf83810f9a 0x1dfc1e7838310be 0x15dc29e8cb38faa 0x206c61586e4996b))) (q (q (w 0x1e8c24585090f42 0xeba3d1c06700d2 0x98c1e683af8ee2 0x20843998c2b0ef6) (w 0x1dee3d18bfd047e 0x30b40c682df162d 0x2c5e4a6888b034e 0x184427686570b8d)) (q (w 0x1c0409e4cb7881e 0x1cd407a80eb0e16 0xf4034823f161a 0x89c58b82211082) (w 0x4b447c894b1112 0x32e60f988db1242 0xa7c3bd83810fb5 0x32dc4a2857f1972)))) (q (q (q (w 0x4b41dd833f03e6 0x22244dc866701c6 0x14f417988f91296 0x236c65a846b090a) (w 0x24844ac84ef1222 0x2c5c14f86e48ef7 0x1534071812d0f86 0x14f4490894b1112)) (q (w 0xe041cf846b090a 0x1ddc1e783cd06e6 0x10ac2448c451082 0x248427789110ef6) (w 0x30ba3bdc8db196a 0x29543988b2918fe 0x1de44e7896f1306 0x217c1c183cf0eee))) (q (q (w 0x32d449088890ef6 0x1dee49d8b7311b6 0x1dc43ea877f1961 0x260c61582c904c6) (w 0x22244a585730f9a 0x32bc42f4771859a 0x24843b883830f87 0x159465947718ef6)) (q (w 0x1dec3b885731242 0x27da3b8c8db12b2 0x1f343bf8c4518be 0x1eec550477b8faa) (w 0x111c340881b0a12 0x1dec2bb879f0bd2 0x252c44484ef1222 0x317a3bdc66511f2))))))))) (q (q (q (q (q (q (q (q (w 0x1dea3edcc2b14be 0x151c16882c9059a 0x299411f4aa18a82 0xea40fb8b73879a) (w 0x2f44572838113ee 0x2c3441080eb01ea 0x1e5c3cf806917fa 0xea43bd41f78fb6)) (q (w 0x1ddc1e783cd0702 0x24440fb8489188a 0x222465984ef0aee 0x151c29e88f91296) (w 0x248446d8aa10a82 0x1dee1b68bd083ef 0x259a550cca1079d 0x41c0b44bfd8782))) (q (q (w 0x30404a818311f6 0x129c0d3855d010a 0x17c03488411966 0x217c5fe812301c6) (w 0xe0c1c089831342 0x1f543e687cb06da 0x19940fb857314fe 0x24ec49088db0ee2)) (q (w 0x51c07681568247 0x327c33387150db6 0x2c1c60c8c2b0d0a 0x1f34386871f1306) (w 0xd6a076c3830faa 0x1b9441083a105da 0x199c28387a10d0a 0x11ac3c989b90916)))) (q (q (q (w 0x217c1c180ed0aee 0x23e44a58889195e 0xb3416482d11242 0x32bc076885e8307) (w 0x24ec0c1812283ef 0x244460186da8307 0xe941c084ef0e82 0xf3c5838c6b1856)) (q (w 0x1c3439b8983079a 0x22243ea87cd0efe 0x30a21adc8f91296 0x1ddc4b789831652) (w 0x15323b8c46b079e 0x31143828c010f92 0x15362bb846b1372 0x2b940e18c73160d))) (q (q (w 0x39407580f50636 0x1f2659187a3161a 0x260c52a873118fd 0xf343bb8779139e) (w 0x153421587c9074a 0xdcc1c084ef1222 0x15dc235877106da 0x23e44a5888906b6)) (q (w 0xd3449d81831242 0x60e1138123063a 0x23e44a5888903ed 0x60c2b9835b0ae6) (w 0x60e09189211276 0x73403385990051 0x15dc57284470896 0x1eec3e88c0d160e))))) (q (q (q (q (w 0x207440f87690e1a 0x17a434088211036 0xb241668b2313ee 0x30142f4842e8053) (w 0x25ec4c187310d02 0xf343ba87770ef2 0x19942a385410052 0x278a014c7db074e)) (q (w 0x199401481f7980e 0x2224091818306b7 0x48e49d88f91296 0x2e9c0c1c6510d6d) (w 0x184463b8cb70b8e 0x260c5e8454d881e 0x30d43bb836d0b33 0x327c017802d1542))) (q (q (w 0x12641f7874f084e 0x86c40988fb088a 0x12f42e385cb0c26 0x4b42768657097e) (w 0x25643ed85470a82 0x2224113853d0a9a 0x1dc620788f91296 0x25642a6c5650a99)) (q (w 0x129c42047c9844e 0x207616382d10c82 0x109c2ae845902e5 0x129c0408b17034e) (w 0x17c03481071082 0x86410d823911f6 0x4b4071833f03e6 0x217c40e83cd073e)))) (q (q (q (w 0xdb41c185e70b16 0x19945e886cd0d02 0x1cdc4c187c90d3e 0x15cc3ea87cd0efe) (w 0x15ac46d82f30ee2 0x17444a2840f0cfe 0xf8c57347719276 0x13bc4fb85e71222)) (q (w 0x8c416482cd103a 0x199447c894b1112 0x15042a387db074e 0x17444a2854d12b2) (w 0x179c57e47c9844e 0x1a8c34085770c0a 0x1df44d089830fa2 0x207633287750eee))) (q (q (w 0x20741e687c903ed 0x25643668665074e 0x17444a287710a9a 0x2484113856b0246) (w 0x1d02091c93b0cfe 0xf3c1d183a906fe 0x327460841f7879a 0x1aec64283b31626)) (q (w 0x15364ab894d1116 0xdc43b8cca90791 0x207625784c68f93 0x1a52573ca7d1911) (w 0x204c2fb863d08aa 0x1ac42ad8561056a 0x3214573861914ea 0x253444586710d76)))))) (q (q (q (q (q (w 0x1de41e44ae792ae 0x2ffc1b88afd94aa 0x2b9a5d3c42f13ee 0x9d22a6c54d069a) (w 0xb7c16c8b170762 0x222c25381a7185a 0x2b9e09680e3129a 0x3440aac44b02a9)) (q (w 0x4e42bb87010f3e 0x273c386871f0f9a 0x217c0788c4f0f62 0x18c034884115ce) (w 0x23e44a5888900ce 0x2d258bc8db1242 0x114573884105a2 0x34c078870110be))) (q (q (w 0x273c09e813f189a 0x1f543e6870d0df6 0x248447c88890aee 0x28dc42f40b591b6) (w 0x21043cf8ae707c6 0x4f25fec8f91296 0x1cd4058870b008a 0x70c1c48241050e)) (q (w 0xc6457283a30752 0x3ac07a83cd079e 0x2c343bc86f901ca 0x11616883010ede) (w 0xfbc043853508c9 0x86c40988fb0bee 0x195c2e385cb0c26 0x17444a2840f09da)))) (q (q (q (w 0xe540718a8f008a 0x23e44a5888910be 0x13bc488812d05e6 0x295c09f404592ae) (w 0x11407881f70163 0xb4424487970e9e 0x2c5c05a848517fa 0x151c2a084ef1222)) (q (w 0x23e44a588890a7a 0x1a6a022c8db1242 0x1a9a05ac2d91416 0x2f0c1e641f79342) (w 0x17dc16f80b4850f 0x2a3c0d3855d17f6 0x2534445839f15ce 0x2d61ca80691082))) (q (q (w 0x132c09c84b10e01 0x1f344e787d50e1a 0x148c40946f98ae6 0xb1c59d476f8a6a) (w 0x15745734a0b9082 0x282c1e680b50a6a 0x217c1ca831917da 0x1dfc37c80e501e2)) (q (w 0x210425385730faa 0x17c033806300d2 0xbcc4ab88f91112 0x89c2a68959008a) (w 0x236c27789110246 0x313205ac93b1242 0x71c11c4a0b8e1a 0x44c19f838903e6))))) (q (q (q (q (w 0x4f41cf83a30752 0x1c3439b83cd079e 0x19d434d4ae78efe 0x3c43e18ae6961b) (w 0x15cc3ea870d027e 0x1142778911016a 0x222418088db05e6 0x15344ac893b1296)) (q (w 0x11611389210246 0x30341b886db193d 0x1ec43bf87690792 0x3c40338063189e) (w 0x28dc1f18ba6816b 0x129c656885f016a 0xb4416482cd1082 0x23e44a58889058e))) (q (q (w 0x2a3c20a88128f87 0x21042e8885f128a 0x111424487d901e2 0x31342bb842f189e) (w 0x29543e88b071802 0x1ddc3bc877d139e 0x13bc48887c3079a 0x252c44485470a82)) (q (w 0xe2220ac3a711f2 0x278c16482cd0cda 0x1dfc4d083cd0792 0x303c3ea87cb01e2) (w 0x105427789110ae6 0x22241808045074e 0x25644ab893b1296 0x89c49081230a9a)))) (q (q (q (w 0x48e4bd8994808b 0x8fa20ac3cd0eea 0x29442c8454d8f9e 0x281a3e1c4470d02) (w 0x17a43e147cf81ea 0x2fd423885bc8f87 0x26560fe857f0ba2 0x1a8222bc61108ad)) (q (w 0x1e4420249e38c0a 0x28cc60089950b7a 0x15fc3ea87cb0e1a 0x1f942de4ae783fa) (w 0x15fc3cf84050fb2 0x2c5e3d2842d0f22 0x3ac38289cf189d 0x2c5e58b86dd1802))) (q (q (w 0x172c2e382bd04e9 0x1a642fc86510cea 0x184c4094b3b8d3a 0x2b9c3868b06974f) (w 0x12644094bc38faa 0x28444094bfb891e 0x1160d1804497fb 0x1a5a530ca6117a1)) (q (w 0x17a43404bff8cea 0x131c2c48680980b 0x1ddc32689cf1306 0x8dc11983cd151a) (w 0x259a608c665074e 0x30440148c19980e 0x174458b4029874e 0x11ac2b94b1783fa))))))) (q (q (q (q (q (q (w 0x2b9c2bb8b171823 0xb045f54ae78ba2 0x2c5e6428b1f14ea 0x3004614c97d1819) (w 0x30063cb842f15ca 0x3c405a89b7189d 0x173205ac06300ce 0x2bf409e49b78c2a)) (q (w 0x2c605883cc985b 0x9d453e85f90d2d 0x31ce3328a7e98d7 0x172263fc01118c5) (w 0x18443578c858ca2 0x19442e34c898d7e 0x184405d8c9d8d5e 0x1fb2644c6bf1912))) (q (q (w 0x2f1c1918ca18ed2 0x1abc32e860505ca 0x32b61de8be49953 0x2afa657c3911656) (w 0x2b441e44abf8706 0x151c2a0874e9963 0x25f64be83289967 0x32d62a385410f2d)) (q (w 0x2e745728c290279 0x19b41768a769853 0xf8c6148cb51646 0x30a65ab811907ca) (w 0x32de1f283e31801 0x1a0407a85e91801 0x32dc3328a070f56 0x1eae51a8b570232)))) (q (q (q (w 0x3006309840b0b99 0x1cb265cc0f1181d 0x2cf42ca4cbb93de 0x255400a8c1e967b) (w 0x7de0fb87ca983f 0x15ca65ec8050f4d 0x32fe1e689d793ae 0x330636283951421)) (q (w 0x2782661c12d1399 0xbcc6614cc58d72 0x8fc5b1813c9987 0x331e0728a2096c7) (w 0x302664c3210799 0x15da0bdc18702f6 0x6ec18941878912 0x195418b4ccb837e))) (q (q (w 0x13b432b85ca999b 0x42c0868016999f 0x10242088c8c802f 0x334616c80c4991b) (w 0x334e3ba897b0649 0xe0c55f83c90c8e 0x335e08283da99ab 0xf3a66cc6630d01)) (q (w 0x2d7409f4cdb965a 0x1e4c3cf87a3095e 0x3b42b9857708d6 0x3b607882c9059a) (w 0x5a3c9ca5f079d 0xe9c0914017820a 0x171c15e821c8247 0x29545a547a38b96))))) (q (q (q (q (w 0x2d5c09e823114bf 0x2d2e1d3802906b6 0x10522c1c5e30b05 0x25ec1944415874e) (w 0x337e1b6868899bb 0x15cc4e8c9d10995 0x23c6478831499c3 0x3312671c0f10da1)) (q (w 0x18145e34ce588be 0x33a627b804499cf 0x26fe2b989bf0d41 0x1ac2675c6650d41) (w 0xb645668275076a 0x185c5634ced85be 0x2f9e5f38ca899df 0x26762fb852f1339))) (q (q (w 0x2f9e32a865b17cd 0x32a616c80990189 0x33c630c83bd0d61 0xc52679c3b7170d) (w 0x2b8a67ac10b1656 0xe7c4108b510e1a 0x68c1c18abf17a2 0x1afc5934ae38cca)) (q (w 0xf3c2bf888499ef 0x1dfc3dd891b053e 0x151c2a080bb0442 0x109c19b88211036) (w 0x318c0bd868514fe 0x4940e18bed06da 0x2a8c58d83150252 0x239443b8879123e)))) (q (q (q (w 0xd0c3ed866505e6 0x2ca43cf417b9232 0x1f743e6881b0aee 0x313c3d689cf0a12) (w 0x39437c85470a82 0x13f448284a702f6 0x24744728877044e 0x248c67b89250346)) (q (w 0x17c0228919119e 0x1a441d806300ce 0x3c442a417b99d2 0x44c1b68b2b154a) (w 0x21e448f8aa3062a 0x30145504b2985e6 0x1ec4284877f1036 0x1be42a38541189e))) (q (q (w 0x1f6c6798b2901ca 0x174427e891b120a 0x19c031817b046e 0x68c48e88e510ee) (w 0x2494332834305e6 0x11448c88cf19ee 0x1a120bdcce91246 0x44c1b6813d15be)) (q (w 0x2a861798aa3062a 0xf437c89cf1905 0x4fc3e283e50e0a 0x3940838101140e) (w 0x21dc43c891f1542 0x233c0d1891d11ca 0x2b8c42a8acf0cca 0x248c67b892502f6)))))) (q (q (q (q (q (w 0x33a446783431232 0x1b14593417b808a 0x33a4467817b0df3 0x33b431f417b808a) (w 0x1844573891a9543 0x1a441d84a71542 0x21e448f806700c6 0x2b7e48e88e510ee)) (q (w 0x115c3bf82c71991 0x157c2b98ca70faa 0x68c644853d0ace 0x31345734ae38d7e) (w 0x2fd43f6870d182a 0x18fc42a8605195e 0x247c16382d101da 0x14f434f891d10f2))) (q (q (w 0x2f0c2bb84850ae6 0x3b60d1887711ca 0xc8435a87ed19cd 0xc860fe8b73073e) (w 0x14f41908be701d9 0x160c0fe8bc30ae6 0x239443b8ae31236 0x1afc27e890515be)) (q (w 0x24640d1817b008a 0xe9464a40ed99d2 0x31346018b071856 0x260c16383cd079e) (w 0x1f3422b877f0e1a 0x157c2b98ca70faa 0x246c644853d0ace 0x13f448280ed0ba2)))) (q (q (q (w 0x247447288770d7e 0x33a448c817b0346 0x3b66748923008a 0x1b6a190c4fd0089) (w 0x8c464f8c290f9e 0xe9c0d182c9059a 0x325c0fa87aa8463 0x260c3e88c8117a2)) (q (w 0x1dd43bb877d1342 0x45408c8231079a 0x2d2c01487db06b6 0xa61d386650346) (w 0x249401483211209 0x2474472887701da 0x33a448c892302f6 0x31b4287865c8053))) (q (q (w 0x29f4653858305ea 0x186430b861118d6 0x129c32088170bee 0x247c16382d11076) (w 0x3b633886c510f2 0x29d41cf853d197d 0x143c65342319626 0xbd46368ce50cba)) (q (w 0x18446358a7d0b06 0x3b411886190c2e 0x1b1443c891f0ce2 0x329c30d8c6a81db) (w 0xc64346852305ea 0x17dc43c891f18ae 0x2eec3e24231872a 0x30840f782310202))))) (q (q (q (q (w 0x8c62fc84a7034e 0x28dc61481fb196d 0x215465c8547016a 0x129c32088170462) (w 0xb4416482cd1076 0x239443b8227058e 0x28d448c86c5123a 0x249427e8905074e)) (q (w 0x5ec022802901da 0x165a05acce90346 0x19343248a8d045a 0x32dc3ec8449098e) (w 0x15dc5728547196a 0x30346268b070ae6 0x273c4b78a550fa2 0x1ddc3bc877d12f6))) (q (q (w 0x28d405a83cd0eea 0x24140768925074e 0x239443b804509fa 0x33a40d18919123a) (w 0x132a014c02902f6 0xdb4633404581e2 0xf3205ac3c90272 0xb5c13a40ed9892)) (q (w 0x5ee31d87af05ba 0x5ea116cc510ae9 0x12c202417b8c22 0xfa43c387f68463) (w 0x28a426343218bda 0x1644322835b8fbe 0x101622385e90f86 0x273c2f483e312d5)))) (q (q (q (w 0x30442bb44579306 0x1eae0328c4a8b23 0x1f3e1d282030645 0x1b6c5ce8205064d) (w 0x16e23ecc7411646 0x8b6116846d08d2 0xae063802b0189 0x2eb2062c2cf079d)) (q (w 0x82c19b47df8bd2 0x100410285bc8fef 0xf9407a84d08803 0x2b7e30285ba92d7) (w 0x1a1433186430d6e 0x2b2e56585c895c7 0x19f2573c69f0b8e 0x374261467d86ca))) (q (q (w 0x2d2e3b588269653 0x1a525b9c4790831 0x17a43434bad8be2 0x2eee2f986408d0f) (w 0x139a5e1c64509cd 0x8825f3c573137a 0x171602d82bd0b8a 0x29fc601c64517cd)) (q (w 0x30565d985a49823 0xfa2614c485084d 0x1a221f4c6cf0f06 0x20c0644985930a) (w 0x314625c84de9897 0x319e2fa81e70b45 0x32062e380bb0b91 0x1982641c5810b45)))))))) (q (q (q (q (q (q (q (w 0x16042d04c978d7e 0x26415980be996f 0x2efe1608bbe997f 0x332608681050f31) (w 0x2d42673c21b1715 0x19825edc2f317b6 0x15c1104ce98d8a 0x2a5e54b857299db)) (q (w 0x16f267bc5811901 0x2efc56649c7938e 0x33e61d986b50d66 0x2dfa67dc14102ad) (w 0x8825bfc9791466 0x128c3204cfd8566 0x1f9e3f386a299ff 0x2ef258cc3911631))) (q (q (w 0x12cc5f34d01820e 0x310c1e74d038a7e 0x2fe2682c3811887 0xca41928c0d0406) (w 0x341e08e84e897f3 0xc1a684c5810cb9 0x31bc3ad4d0b85ce 0x28de0cc8a3698df)) (q (w 0x3c40cc89030271 0x34360cc85769207 0x4e2687c0ef0271 0x3c42684d118346) (w 0x15141d389969a27 0xf5c1ea8d069a2b 0x34662a28b689a2f 0x1ad268dca15060d)))) (q (q (q (w 0x2c0c18c4d1d8c32 0x347e254857a9607 0x171a690c38314c1 0x349630e8d238816) (w 0x1ad2693c6110d5d 0xc1a694c6170aaa 0xa5c0f54d2b81f6 0x167e2cf84de9a5b)) (q (w 0x1ad2697c5590d69 0x1a6a698c6170ace 0x20943de4d338a66 0x34de3388cf09a6b) (w 0x2c7a69cc0f116d9 0x273c6894d3b8d72 0x334c1e44d3d8eee 0xf326a0c37d1a7f))) (q (q (w 0xd8c3594d4385a2 0x20ac56e436386d2 0xe9c35143699552 0x351e17082549a8b) (w 0x168a095c12b09d9 0xe9c1924d498be2 0x2b9a6a6c2e71a97 0xc342d14d4f8ca2)) (q (w 0x1daa6a9c6971aa3 0x128c2bd4d5585ce 0x2ffe2f88bfe9aaf 0x16926acc2b50c79) (w 0x65c09c4d5b8b02 0x346e68d84cc9abb 0x17326afc76b0ec1 0x4746a6440f881e))))) (q (q (q (q (w 0x358e1be86889ac3 0x345a6b2c37d0609 0x26ce4708c331366 0x26ca619c39f0319) (w 0x13dc47288c909fa 0x128404280c89193 0x345e1ca89f29367 0x359e33883951751)) (q (w 0x18e26b4c48f0c7d 0x34da6b5c64108ee 0x1aec58b4d378d76 0x232646488f8962f) (w 0x18e26b6c1c30b51 0x6741e44d6f8c36 0x35ce1cf833e9ae3 0x34b62d28d2d0b41))) (q (q (w 0xcfa6bac37b0791 0x1b244f94d778776 0x17c435d86949af3 0x84c19d4d7b8ce2) (w 0x1bfe2aa86fe9afb 0xc526bfc29503d5 0x7845444d818682 0x13742d24d838682)) (q (w 0x3616039825689bb 0x263a6c3c37d0791 0x124c6774d8981ee 0xc9a677c6c30862) (w 0x543ce4d8b9332 0x363648780110016 0x2cac5fbc3b517ed 0xb7c16c8275159a)))) (q (q (q (w 0x14ac042816a9b1f 0x78417a831282d7 0x185416b86389b23 0x9626c9c69d152a) (w 0x261a6cac20f05ae 0xe40f549878cca 0x36662d082931b2f 0x27cc34a86510b46)) (q (w 0x81a6cdc6c50be2 0x81e2dc85bd0556 0x26fa248c49117a5 0x2a545864bd38cca) (w 0x41436f4b0d84ea 0xecc5894d9d8976 0x4744cc83249b3f 0x9d26d0c97912f6))) (q (q (w 0x1a6434a829906ba 0xd401682509b47 0x203640683069b4b 0x369e33283870d09) (w 0x292a6d4c469080d 0x22426d5c3a70a8a 0x2aa44b448918d7e 0x6dc25685450c9e)) (q (w 0x331c42341b98372 0x1c340d18d190272 0x25a44bc87cb0f7a 0x6e4332888d0a8a) (w 0x13dc43b41b98686 0x3940d18c0e908f 0x44c5a8839f1546 0x220c0d888730372)))))) (q (q (q (q (q (w 0x211c27e85450686 0x6e61c18a7e8363 0x4e2441c36517ad 0xa3c6d2488d95fa) (w 0x2e4e5c985bc95fb 0x22425ebc3431711 0x2f5c43d8b270362 0x1a416880b08363)) (q (w 0x221e08688868163 0x95a0d8c1b11111 0xcf2448c1df005a 0x8645d04bd7876e) (w 0x27764ee84e69743 0x4fa663c58118b5 0x4741934da580d2 0x36be0f38b529b5b))) (q (q (w 0x2c4a6d8c2270699 0x35c1b54db38c22 0xe9c3b186a29b6b 0x36e632984ec9b6f) (w 0x3945774dbb8d6e 0x6dc0da8dac9b7b 0x19942a286a09b5b 0xf8402f8c289b7f)) (q (w 0xff4263813d0aee 0x2dac4e7870b0fa2 0x36b40d187610ece 0x12b40db81b5023a) (w 0x6c443584fd10e6 0x13fc43d84f710ee 0x83c4db41b19112 0x6de1f884de836b)))) (q (q (q (w 0x4fa435c6171ad1 0x222243bc3cf046e 0x2b9a439c87309fa 0x28a4265487b8c22) (w 0x3dc2568b790eb6 0x6c643981b110ce 0x1982433c36d1461 0x194c26f4873868a)) (q (w 0x2de61fe8a8a9463 0x15ca614c2d51709 0x19145454d698a8a 0x2d326d6cc5d08d2) (w 0x6c44234dc185f2 0x190423b86228363 0x127432044778c72 0x129461048478bee))) (q (q (w 0x6c44444dc3835a 0x22261a18bda8363 0x226a5edc6bb1b65 0x1aec6b3489b8682) (w 0x5ae0d6816a9acf 0x3392428c67110a1 0x10f46774ce58ce2 0x2afe0ce8abe887b)) (q (w 0x232a058c19f0161 0x66465c48cb81f2 0x2fd62e88bf49973 0x2102672c6b919c9) (w 0x23ea677c8a900ea 0x5ba6d9c8a900de 0x345a22ec45908ba 0x194c2cf4d178a5a))))) (q (q (q (q (w 0x14cc34c869d18ae 0x31fa2cfc10b072a 0x18fc30d8c7f802a 0x116c0f7824d0842) (w 0x137c18a82750072 0x19d433981bb052e 0x1a742f286530caa 0x42c1ca8a0918ae)) (q (w 0x1243ae4dc58a66 0xc141518351019a 0x2a4c193823b0612 0xb9c3b487370dd2) (w 0xc123aec1b103fa 0x1ba43ae823b04f6 0x9ee0fe82e70e6e 0x31241578cbb0475))) (q (q (w 0x1d765fa81fd0ba2 0x9402480cd0db5 0x25ec1848595064e 0x1cbc3968a0f12de) (w 0x15fc18e88c905ce 0x6c40fe85d10396 0x9ec00e83089893 0xc7446482e70dd2)) (q (w 0x199c258876c84f7 0x113461d86db07ce 0x16542c988850042 0x8ec021827b0fc2) (w 0x1e1c3fa8c49047a 0xc7446487410db2 0x7f42e885bd132a 0x72c173875d0afe)))) (q (q (q (w 0x1d760d88bf50bb2 0x12de33784b70ed9 0x19a41f388ff0ed9 0x11343cb8c390f02) (w 0x12bc47a47818362 0x19bc25b876d0d9e 0x113413f875d0f02 0x9ec3f085950b26)) (q (w 0x17644ca831d1192 0x8f4021823b17ea 0x15fc0fe85d10b7a 0x744184427b8362) (w 0x7fc031823c896f 0xfa60d883e883ff 0x347a337c6bd14e9 0xb7c320475d8d86))) (q (q (w 0xc2a3c0c5f90edb 0x22162658787942a 0x5ca4cac69706da 0x28225f6cbed0352) (w 0x362a61cc6730a46 0x13a2624c97b12f2 0x1aca65dc4b5022e 0x26444b44d8b8776)) (q (w 0x2c926e3c1391323 0x30da6e4c6470c9a 0x146c2948c379272 0xa646d18be49b97) (w 0x30dc2a78a750c32 0x372c4f386950bee 0x19c443f89390dfe 0x372e08b84e68dff))))))) (q (q (q (q (q (q (w 0x139408b83ff14f1 0x335a53cc1b112d2 0x106c26f4cd7821a 0x13b266bccd71b9b) (w 0xfa42634dcf897a 0x47c17783269ba3 0x273c58584c69ba7 0x9464a4b0b9306)) (q (w 0x273c26584c70d0a 0x75a64ac1b11306 0x11840464dd584f2 0x1ada046c4d90076) (w 0x1ae453a4dd78c3e 0x15bc4de89689bb3 0x1274295857a937b 0x12342aa857a9bb7))) (q (q (w 0x36061798d80891b 0x3126eec3810d09 0x334c1e340c5833e 0x62a669c3a705ce) (w 0x1e442034ddf8356 0x15242a589f68f23 0xba44ba4de18362 0x127c24a800a92eb)) (q (w 0x127e35e8c3e892b 0x1d7a6f1c65709bd 0x6c459f475f8362 0x20460d88810967f) (w 0x1b3a0fcc1b103f1 0x6c400146cf8362 0x1b4e0d886d28007 0x1b7247fc1b111fd)))) (q (q (q (w 0x6c457246dd8362 0x1b6e0d886da95cb 0x1d0a3a0c1b10e81 0x6c459147438362) (w 0x1b660d886d89647 0x98a372c1b10dc9 0x6c462742638362 0x1c060d88700989f)) (q (w 0x1ce24fbc1b113ed 0x6c464f47398362 0xe260d88388993f 0x318260bc1b1182d) (w 0x6c43c44c618362 0x2e760d88b9c8f13 0x2fe23ecc1b10fb1 0x6c44064bf98362))) (q (q (w 0x203636289128363 0x8226f2c6c510e5 0x16c46f3c6db0e56 0x37ae36d87409bd3) (w 0x37b63cf82cf13ed 0x227a473c58111cd 0x30a6f7c9190396 0x17e414a863b0902)) (q (w 0x37ce311863a9be3 0x37d614b828d0c75 0x37de03586cf0ddd 0x7560ea86db0e49) (w 0x313a6fcc545181d 0x14fc6704dfb939e 0x37fe08e8dc69bfb 0x443f84e0181e2))))) (q (q (q (q (w 0x380e49680150016 0x38162fb84990c6d 0x327a703c6dd085d 0x38261e483cf0742) (w 0x28cc193864b0b75 0x5ca706c7691c17 0xc220bcc17102f2 0xbc1294e0f8396)) (q (w 0x195434a4e1184b2 0x3dc07788529c27 0x2c560de8b149c2b 0x9b6132826d0731) (w 0x2c421d7c263075d 0x14fc3cb4e178682 0xa943064e198a86 0x2ac61058ab09c37))) (q (q (w 0x38761a2833d0672 0x21c619e8ab110e1 0x34aa558c3b30d6d 0xd044434d2b86f6) (w 0x387e08684de910f 0x3886328865906d5 0x388e173811d0649 0xc5432e80d90ee5)) (q (w 0x1dce2f185e511e2 0x38963cb8785080d 0x2a4a095c4170255 0x2cfc351441783fa) (w 0xcdc67683389c4f 0x38a608e84ea99db 0x2dba3c8c6dd0f21 0x341a5b7c33f07fa)))) (q (q (q (w 0x1682715c3270c9a 0x1a6a716c5a31b2e 0xdb418c4e2f8a72 0x1b2c25486369c63) (w 0x17846408e33925a 0x2a6271ac5e30bbe 0x253254cc05900aa 0x9bc13482e31c6a)) (q (w 0x68c08e84149c6b 0x345427544158a8a 0x32044a64e378a8a 0x38e62f185e1125a) (w 0x25342e482491711 0x38e471a85e30bc2 0x18d631a84269c6b 0x164a71cc02303a5))) (q (q (w 0x260271dc2810512 0x247c487811d0346 0x15e42b28533125a 0xe7c46c88c10732) (w 0x2c4c34a8873145a 0x9a46628dd90d72 0x177c13985e10bca 0x6540c2816c9c7b)) (q (w 0x14dc579857301ca 0x15ac2208437121e 0x25445b4885d06fa 0x388c46c41858a7a) (w 0x6142788873123e 0x1dd43be897b0fa2 0xe6c1cf837d078e 0x28b435886af1182)))))) (q (q (q (q (q (w 0x9cc2f085e504d2 0x1afc71e8951058e 0x2c121cdc94d030b 0x17941cd892d0d82) (w 0xcea1cdc94d0bc2 0x253221bc2f31556 0x13dc48f46c189fe 0x217649682c7082a)) (q (w 0x44c19e839f181d 0x151446080f71b8e 0x68c27b891f086e 0x23641a2890f125a) (w 0xe6c4aa86c110ba 0xe6e4a684fd129a 0x1f6242ec6cb1259 0x372465e4aab896e))) (q (q (w 0x2c161c184cb15e7 0x32f617482eb03f1 0x197c71fc4a70c6d 0x9a417185df0bc2) (w 0x2bec4604e4184de 0x1b1446c8951086e 0x243c48f8637082a 0x178427e84f7094e)) (q (w 0x9a417182c70bbe 0x38cc1cd8e4104de 0xe6c17185df0bc2 0x10564a6826f04d2) (w 0xcfa21bc6091645 0x2e7a719c39f0226 0x38fa5cfc4030242 0x10544aa894d0d7e)))) (q (q (q (w 0x1784134839b05c6 0xf321cdc5df04de 0xeec5c744158346 0x390e27b84c29c83) (w 0x2c6c32e84d701b2 0x9bc2f2822505e6 0x90c71a85e30882 0x43a112c39b129a)) (q (w 0x894002800d072a 0x15940c544d7898a 0x29ac08e8955123e 0xe740b38161154a) (w 0x9cc13484d712a2 0x23640298057058e 0x3941cd82250422 0x474552416186da))) (q (q (w 0x58448784f1123e 0x84446c894d058e 0xdb4072839b044a 0xb1c4f541618346) (w 0x89410888d903e6 0x58418982e50346 0x92412186c1125a 0x6144aa41618736)) (q (w 0x84446c8161074e 0xe6c360892d044a 0x2a345974161929a 0x23640f982c70346) (w 0x1b0449682250422 0x58418b8a2d05ca 0x25341cd82430492 0x59e57d890e82c3))))) (q (q (q (q (w 0xe6c12486611299 0x89627b894c830b 0x2552121cafb12a1 0x273c71e87cd1ad2) (w 0x253457d84cb12a2 0x58446080f70346 0x586112891f095a 0x584112c4fd121d)) (q (w 0x6144a6885d129a 0x177c2f08e3e82c3 0x9a40b0826f05c6 0x6143628242830b) (w 0x390c32e4185929a 0x13140c288c105e6 0x342f184410bca 0x9bc0b0821f0442))) (q (q (w 0x8944a68e350736 0x293c7114161929a 0x17840b08638830b 0x13fc496421f8bbe) (w 0x266441886a6844b 0x151408e83a71a2a 0x9a6362821e8487 0x389a137c6bf043d)) (q (w 0x22243b94273946a 0xe7c1d388d905e6 0x2f44682836d04e6 0x1dfc4c184571342) (w 0x15dc3ea87cd0f96 0x250c3ed863b090a 0x177c2f08c810346 0x19940b088f30bc6)))) (q (q (q (w 0x243c134895112aa 0x896112826f09fa 0x24e42d084210c75 0x178c2ef85e1044a) (w 0x13f40b3416182c2 0x584460826912a2 0x26642db8a7682c3 0x90c2a28d151c6e)) (q (w 0x5820b3c11d074e 0x131a0b0c21f0cbe 0x275c1e7421f895a 0x9a658386da844b) (w 0x2b744cb89991061 0xc12137c3a7023a 0xdb418342738396 0x11062a28e288737))) (q (q (w 0xc8a26bc2e90609 0x181c350432385da 0x1c940e944f18a8e 0x178636c87f48bbf) (w 0x9022f1c6db193d 0x1d522f2c1c7059a 0x1b0625d82fb024a 0x1c960e683e50b29)) (q (w 0x2b923aac0d30e01 0x1a023b9cb2303f6 0x46c36e47db8cce 0xd044b147f5822e) (w 0x21760d18d869063 0x38aa460c11d1719 0x236608e80430082 0x23ce10486e50e51)))))))))) (q (q (q (w 0x243e1d483a30e81 0x2c2a051c0a30321 0x1124344491f895a 0x484572492d8aee) (w 0xf1c1148a929273 0x250e1028b9e8453 0x254615382af0b75 0x2d924aac1a51a85)) (q (w 0x5844a64997812a 0x18c08d813a82c3 0x27ae0218df6929b 0x13a224fc559093d) (w 0x293e3fa86dd0806 0x64402982bb0441 0x29de0d48d770776 0x131a51fc6c9147d))) (q (w 0x35dc4314a9387c6 0xbc44024add909e 0x11ca130c5dd04c2 0x29da239ca7907fe) (w 0x11c46754a778ab2 0x53cc54b09ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,959366236432547868),(20,1026920227353051177),(21,7674638256168252850309),(34,186922681647133),(36,13208337187768711176199),(38,84929621543246900267909127),(70,4482939936853616213817596201468037),(71,887303695062114436),(75,38884340957047103400135936313234882695),(81,67102983902946036691419280),(88,34087612088337),(90,792366256628539485558313058326),(93,1121523314164293729),(98,175925887344657),(103,1270046982634954773),(105,186922681163795),(111,100067639189659),(113,118209647976595),(118,886461786031288140784453672992),(136,8117414157133615890579),(145,1860056471401062422),(147,136353871487108),(149,1040453574143393927),(167,9224371956933029240979),(170,85836721911973377791442964),(176,235),(179,4686022490508124414007),(181,8301958157414907936913),(188,8228238752157111845004),(189,631420755293017883389604470946),(193,1148548762098712766),(194,3210012724991399206944),(195,1585320400316006417),(216,51177427936563469212387987540404125700),(217,2988723844902211919876),(218,127006881996969),(219,1031445275242807444),(220,4612235510914549547037),(233,10773132750418941878276),(234,247607956756593339174915981316),(235,10773348927599370608644),(242,828761848849604741),(245,810742502202318980),(246,193529012559904),(247,1026915284316102788),(248,1026919682631049348),(251,1589840494832894014),(252,2150190453584585897409895756611588),(255,10920940922624901677063),(259,7261830578286269596025549368918022),(260,10847144907794660253702),(270,819750800968704134),(271,186922815889476),(272,1035923583082487942),(273,1035927981128999046),(274,436900844928368672),(276,792375319181330021054232731685),(278,886471457437845056170932953120),(280,1468220762757849127),(289,572017632325853239),(304,1022659368979730199605074624530),(305,1806001728584532012),(308,1002816059063748984961822244868),(310,103915929854108),(311,572025878461734967),(312,8412562077158187901096),(313,11363649245956354228265),(317,59488956659663841706005026728650768388),(323,4685968442362444513312),(340,1396146124410445839),(344,128452426897000134244352014),(353,131401304367238),(376,14757656497436332810258),(383,837769598330101906),(385,148568824826192081376132628492),(400,4021840609817492029444),(401,1396149973305188390),(405,2109625640725028670359478737354774),(428,155039394127890),(429,196268530483268),(433,1153061707239088283),(435,1053947328648847525),(436,1544804499565822007),(443,208915598368797),(452,307041168527758110209454997532),(461,1387212592636117012),(471,38085074311363111413989420),(473,9408893424920318804130),(488,80273342496835),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,1459212463857246212),(500,30225949706249592599789572),(509,1026937276964839556),(512,108202698242201285713911815),(514,37782769240641937435402317),(515,1468229558850871302),(519,130857387614374),(522,175928370511920),(523,11437445230550093045801),(524,1035945575865442438),(534,184724061036560),(535,15053020595190753755202),(537,923326993851793540),(539,119688342114800850189107244),(540,932334193106534532),(542,1148556458747240655),(543,986377388634980484),(544,12618144956902162350135),(545,119860593524899),(555,1878069770868924493),(558,7564052382712339865754),(559,9445872513899875115196),(569,2194789538986264161873917546418266331598153861974550691844),(570,9445804942310728138925),(571,9445877009802451091630),(582,9445881507354093674656),(584,1071978770998018193),(586,8634089656273022886021),(591,140204712927415),(603,11363649242107861958661),(609,981902380739747986),(612,240188780588241035894852943892),(615,309521885785468468857410125844),(619,1387141674538803236),(622,1031448573777313941),(632,14093884496543895789647),(644,3449173),(645,15385134048311459332122),(649,1396220891536605206),(652,9224371956933029675165),(678,13245230645675735433224),(686,136354408882380),(692,1531270608053510173),(705,15436906723),(712,193520556695584),(716,229256698241084),(719,9445872502353392214173),(735,272378244514514778272773226518),(737,1927609364018274324),(738,131404995559591),(751,14905203422929881440260),(752,1643872141999194156),(753,262463237744567271133242507268),(754,10920940921525658525704),(758,1639370194458083372),(759,1639378441399271468),(768,1878069768117198868),(769,1135037413527748780),(773,1648386740300070990),(774,1648378493358686254),(775,1648386740299874350),(785,1144045712428351662),(794,1157533969040154760),(807,1927607717301207090),(823,1148557009174143198),(830,1144052860663316671),(835,14020088513049668460604),(864,117110270566547),(871,1751936540138848260),(872,229253879316500),(873,1769950938648330244),(874,1589839391965487124),(875,1157562005646721078),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,7748447747163028619411),(880,130855843242033),(881,2213848007115335188500),(882,1769972931565568044),(883,29319919505397767626555414),(884,3547445),(885,124825649438156246720233486),(886,7674624745369370738828),(888,3350793),(890,1720444884026376251),(891,3318031),(892,139104932520117),(893,3547409),(895,9445881522747793481828),(896,25994340335139282386731012),(899,9371909852130196578344),(901,3514649),(902,3547417),(903,3219739),(906,3318043),(907,3350811),(908,3416349),(909,25692182568136027200978956),(910,3514653),(911,3547421),(913,3252517),(914,107598235323386772274356229),(915,3350821),(920,3449129),(921,3481897),(923,3547433),(924,262462330902642123870004674578),(925,126035017979635242799349786),(926,1126024165952250003),(927,14352044320389790793794),(928,1819512527466643500),(929,1842030525603495980),(930,14499618272979467206722),(931,14794766178158820032578),(935,14942340130748496445506),(936,15237560095721782919194),(938,841825221755424061253048385540),(939,562996686222671901),(942,9408852909568585629841),(943,945824577910286286126261583916),(945,3137847),(948,3547447),(949,1878068121400131634),(950,1153051260938985617),(951,1139547059999326365),(952,4686022485557973057568),(953,17613609726801645310645872814238875652),(957,208919893893245),(959,3547457),(960,1153060606787821713),(962,3252551),(963,1535760461839237140),(964,3099395315889445421062),(966,3252585),(967,3318087),(968,30830486412040401280090116),(969,209460992016416),(970,80273342496875),(971,14610298737421724516418),(972,756685010740740136),(973,1026900988382969956),(974,954843394345042004),(975,32039854998555396720312336),(977,8523413684433464918150),(980,2941269),(981,1261054627055542277),(983,140203706269883),(985,436893148481191968),(987,4686035998007800537158),(989,3449189),(991,1134987379439861884),(992,1143994578694602878),(993,37783433336941040001228877),(994,963850593599782998),(995,819735405523927094),(996,38387896201690915220488221),(999,1396172513025081391),(1000,3514721),(1001,1035908187637710950),(1004,421967749342159459622661963987299036446724),(1005,208915598770267),(1006,3481957),(1007,37783433323421443952320580),(1009,1040455769877504071),(1011,1616862093402554430),(1012,3481959),(1016,1008886589873487968),(1018,1842020080779714564),(1019,7010591510958326538409),(1022,810728206269186100),(1025,657604719426961424),(1026,1860053722890649650),(1027,70730683699002957085638806),(1028,881506399244266231986032812052),(1029,126034354072493372836585513),(1030,1157562007659970644),(1031,12581165904211053658180),(1032,51177427936563469212387987541813526534),(1033,136354073264332),(1035,1139547610896007344),(1036,1040455772025577641),(1038,186923084324932),(1041,8117553784115428565140),(1042,1950092727203282966),(1048,855784546662424726),(1051,633901773121805018081938186396),(1059,1153060607928934576),(1064,9408969982265559056532),(1070,1441220606745362485),(1075,1153060607592603709),(1077,140754602811568),(1079,8449437547607555735699),(1080,5172593862300327173842513933123734),(1081,140754199961769),(1083,96724396218762560299859988),(1085,140204444541154),(1089,8338788611661828890771),(1090,3136315820688974053396),(1091,7859137233649826865285),(1092,1121500773102297223),(1094,279256164393467924),(1096,6789217063577542893701),(1101,824258248953725061),(1113,522466313918402277334697787524),(1120,423386199433338900),(1124,1491011),(1125,250089580634849888059726635013),(1132,12618969110134265028615),(1137,38386863152510234679238678),(1139,1071983720276615337),(1141,1148544913740587177),(1143,1396214294936739862),(1144,846777897163571333),(1145,262474118076930293647676858374),(1146,1747442840008957956),(1147,15385147566807795408932),(1149,136349240836228),(1151,262468981064678267941168398340),(1153,436895897662758934),(1159,1819524075560099884),(1167,15385147574503235821645),(1174,114860939934220948024557600),(1180,119989097627488584571437060),(1185,108211478896886720403791879),(1190,1261055727171174407),(1192,13208337187768711503919),(1194,1441205211233591313),(1198,12618036870511105556559),(1199,76473782579684614330622005),(1200,2892057),(1201,855785096552554646),(1202,6936804533563372576901),(1203,1720444885033271358),(1204,1540282755446382614),(1205,186923755413509),(1206,1720444882952806462),(1207,3416421),(1208,1265563178176659478),(1209,3468379737510031573000),(1210,1387155418501308469),(1211,1387155418501275701),(1212,3383639),(1213,3383607),(1214,1265545583842869270),(1215,2287643992258695577620),(1216,3136225745947647541270),(1217,3416445),(1218,4612172460518827065376),(1219,4686036004055785652256),(1220,37783433323428041827393568),(1221,2287666510258040504352),(1222,130857387319462),(1223,1261055728110796820),(1224,1265563178176782358),(1225,1265563178176757782),(1226,5192923331761277002917761473871892),(1227,792721505079328903),(1228,1540282755446104086),(1229,1396149973036736534),(1230,1153061709319676109),(1231,186922815889428),(1232,3383679),(1233,38388007008281438160666684),(1234,6936791011218812985484),(1235,1387141674136125469),(1236,169330361147421),(1237,1148557009912430812),(1238,13208364209916567396422),(1239,12080283700),(1240,2892061),(1241,7563957791726800871560),(1242,3468379745758919294996),(1243,127006881996966),(1244,311992929939422362203222278210),(1245,1153061709319733436),(1246,3579091736499086557206),(1247,4686022494356415168544),(1248,77380661348783180349800610),(1249,3121461),(1250,7932847631706153353351),(1251,12654934865557425012774),(1252,1400652473018236948),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1256,194069507227668),(1257,139103590695125),(1258,3579091736498885148704),(1259,176478126587936),(1260,124258908332187),(1261,210474592166844174227206209548),(1262,115465033918161135642271766),(1263,1535780805556174880),(1264,1153061709319864508),(1265,1720506457818873950),(1266,226505905651744),(1267,1148557008301686972),(1268,2287643989510319243286),(1269,21460868448531279285133316),(1270,621503028255454755554388623508),(1271,1860020734655873062),(1272,1387155418165714980),(1273,1153060608197492924),(1274,1153060608666992819),(1275,262470492037476332793191841836),(1276,9408915966558156980386),(1277,1148549309102653602),(1278,846777897163399315),(1279,959370087072440467),(1280,968383332164452484),(1281,6936804533563641110676),(1282,176480005865532),(1283,382843353869484040),(1284,9445872513898734067869),(1285,1950105370647330821),(1286,1040432680804884615),(1287,3416373),(1288,1153060606586618013),(1289,1441184868859117585),(1290,2793781),(1291,1535756613347213332),(1292,25692699239112873404039188),(1293,76169374120719644240347284),(1294,257522057164249056065618214932),(1295,1071983718196240553),(1296,9334881264245931221140),(1297,7010591510958125162646),(1298,3137857),(1299,210560637861920),(1300,3514709),(1301,140204713124024),(1302,140754199945385),(1303,101166412488840),(1304,1130524467044843668),(1305,3383655),(1306,572010485097414688),(1307,436895897662758920),(1308,1387199398496583700),(1309,1531270607113969684),(1310,1121499673590669445),(1311,1139548159779184797),(1312,1144045712428294318),(1313,1153052360450875589),(1314,15237506058024618049606),(1315,828757450534715528),(1316,1153060606787821737),(1317,115465033918152339079282710),(1318,1540278906014556182),(1319,1012738319093439253098075930628),(1320,3121509),(1321,1955580071587937943560),(1322,3449113),(1323,2629913),(1324,1400667318371532822),(1325,1396185707164614694),(1326,4685743240939793858592),(1327,154485544845344),(1328,572025876314030112),(1329,828762948696006679),(1330,2629929),(1331,125909249728676),(1332,1017933926403367090),(1333,572025876179771424),(1334,1387154318989631508),(1335,274854729019115366590001463342),(1336,3449175),(1337,1724930340168548422),(1338,1153061709319880926),(1339,631418941572030871145016434838),(1340,115465033918169381509677135),(1341,208923115102330),(1342,9335106447525834768546),(1343,4612235510914549776416),(1344,4612235510913610252320),(1345,1387141674270367780),(1346,1017933926738911410),(1347,262473514794756239832709087236),(1348,828762948898160788),(1349,12618144956902162448454),(1350,4685720720192743718944),(1351,139102919516317),(1352,1441221703438303264),(1353,1531279404348096589),(1354,9335106447525364908189),(1355,4686022487209387999264),(1356,76774980796214072717869191),(1357,9482693908164808835208),(1358,77682671420237203461447816),(1359,1711436586065690677),(1360,77380661366799227187118225),(1361,70728949673533180319285396),(1362,270242368068960276),(1363,1126024165750956215),(1364,3514711),(1365,231997674965759239698600960166171356478977818618920978),(1366,1860038328989663302),(1367,89464348029142593159110694),(1368,631424986680973997978596769954),(1369,1139534965237235890),(1370,140753461895344),(1371,130855843790957),(1372,436900845062684704),(1373,1387177408264028180),(1374,1153052360450629799),(1375,563017030140674077),(1376,2287666510258040471572),(1377,140753461969069),(1378,188572754493472),(1379,77380550686334786272362700),(1380,833265998501306502),(1381,9187550532427432124542),(1382,1148555905367113890),(1383,136903559659604),(1384,1445724208050831420),(1385,140753461895217),(1386,1544764912113598486),(1387,3468379737511575330854),(1388,136901412159542),(1389,1261037034869424133),(1390,53803323994527483543601180),(1391,13208945174268498165798),(1392,139654687866964),(1393,63145591533838133689800915741594583078),(1394,1787965337157812228),(1395,1148554810150936802),(1396,98966516178965),(1397,193528073035808),(1398,187475122143340),(1399,69219341839917903522734100),(1400,14021056788617746677780),(1401,844312890225939258126272790548),(1402,4685909891720340357152),(1403,186922681393172),(1404,391859898973077524),(1405,8389304373),(1406,57128534157826009028796549),(1407,77380550686334786272100524),(1408,8191210155471317213334),(1409,114854631386475358013333626),(1410,37783433309910645069815828),(1411,1261038134985228295),(1412,1261030437799772177),(1413,15385147574503101579341),(1414,626468995135826796303411855517),(1415,186926976639044),(1416,846777897297813668),(1417,1153061709319880894),(1418,8634116660276118233255),(1419,9408979016955356160162),(1420,8449437548707872874653),(1421,1121496924677243028),(1422,139654687866976),(1423,1153061709319749822),(1424,810740300292726824),(1425,1783483730447679532),(1426,4612235504316674703380),(1427,140754199961781),(1428,981902380739747991),(1429,8633927506343123763357),(1430,176480005750844),(1432,1878069769795043388),(1433,141303955308668),(1434,175930249445405),(1435,1148538865957093533),(1436,2531609),(1437,633901773306322005013212659874),(1438,10957834409676634619940),(1439,314470321470415540720478142508),(1440,828761849185280148),(1441,1387155418031472676),(1442,71333560125763489279221905),(1443,1860056471401062438),(1444,1121499673590669476),(1445,1724945734069534770),(1446,9224227824150620029085),(1447,154487893917728),(1448,1121500773102297238),(1449,1139536614974136484),(1450,1720444882952634419),(1451,2287643984012358369288),(1452,2793753),(1453,1265558230038773780),(1454,154487088627732),(1455,153938137628680),(1456,2810165),(1457,31433842382079912250097672),(1459,14508622639546173476732936),(1460,193520556818461),(1461,26297162157928486757777430),(1462,3210116313280386695188),(1463,846811137941312940441556729943),(1464,1148555359906676919),(1465,1035950524204638342),(1466,382851050450894868),(1467,1148554806459539606),(1468,12618469232568678670418),(1469,1148555359906652350),(1470,140203706245310),(1471,124825649627337670324174870),(1472,819740899793092629),(1473,186922815889437),(1474,7674638264415596716168),(1475,8523251547150365376687),(1476,16711950520),(1477,127008962560166),(1478,423386199433068564),(1479,1153061709118447806),(1480,3136315805293730758664),(1481,257522661627167870579594543126),(1482,15384967400829514850324),(1483,1540347076876484630),(1484,896317493198864519),(1485,74960337620641672521244806),(1486,1787965339640979460),(1488,1071983720276615343),(1489,13208765030283403345958),(1490,846777897163235461),(1491,1117024114731335884),(1492,1153060609606852796),(1493,1035945576267300947),(1494,1153060609606852828),(1495,1153061708313157822),(1496,1022420481855627428),(1497,1022418282630906004),(1498,140753462108336),(1499,8523224525002509566087),(1500,8191210148874247389329),(1501,1153047412648550576),(1502,8449437547608159715461),(1503,1076461478293684399),(1504,828762948898250902),(1505,1540298698834763798),(1506,5132071146352543551689834926194838),(1507,13208364209916567396390),(1508,631420148985217473379543826582),(1509,8301827554674377588872),(1510,66497856797758229383905413),(1511,136349105922089),(1512,208915733127228),(1513,4686036005155297280032),(1514,6494006103054195196039),(1515,828762948495523990),(1516,116558702747783),(1517,140204712976574),(1518,15369781453),(1519,130857387729094),(1520,1720444885033402430),(1521,1135007172124975158),(1522,9445881505702812680354),(1523,3579091736498884837398),(1524,93701196901639459355156502),(1525,77380661348778229326250146),(1526,564568668108900889777277214868),(1527,64079746868077093224218708),(1528,1270064574820999191),(1529,1261025489796005893),(1530,13208364209366676987945),(1531,9408965480865357799581),(1532,51509735027119074808543427315323944964),(1533,16644784337),(1534,77380587624850132395589789),(1535,1153060608197230779),(1536,15503843494),(1537,4538335942979289874454),(1538,1711436586065633357),(1539,210562987048992),(1540,1585336894333083680),(1541,1396149973036482579),(1542,170428463505427),(1543,38386973864499874327953428),(1544,37782510954693659118010390),(1545,1396161518378606614),(1546,8449491592453157060756),(1547,207993875794555023565875363844),(1548,4686035998008270110752),(1549,14094708658021262041135),(1550,11437229051169969717255),(1551,1144034165945630846),(1552,7674638256169058181253),(1553,13023973324872827199510),(1554,208924121587772),(1555,25502392427),(1556,7674633757517434462344),(1557,25502392379),(1558,279256164393467912),(1559,16644759636),(1560,1720444884831576111),(1561,999887088542466111),(1562,9150431836806961201300),(1563,1026940575633997924),(1564,1153060607526084765),(1565,1639378441399271473),(1566,140204713033950),(1567,1153061709319749815),(1568,1396146124343336982),(1569,14020966716623521423392),(1570,15385147564608570695757),(1571,1148547662855405744),(1572,15237433991081509568534),(1573,62870636653085369849487496),(1574,1261054627659644933),(1575,841831266974903526344485814276),(1576,990912328840544404),(1577,1396170314471628822),(1578,13134568226422474448964),(1579,77380587498732848476881044),(1580,210015244607582),(1581,140203236540631),(1582,115465402853049207104331808),(1583,1441221708136013856),(1584,207993875794555024665588318212),(1585,108312969494662),(1586,15237560100670256332850),(1587,125909249466541),(1588,1148555359436914878),(1589,633901773896631307477961785506),(1590,140204712886460),(1591,169876694155284),(1592,15680200863405396246536),(1593,4686035998008270094368),(1594,31433842382078812738453512),(1595,140203236311206),(1596,68916594074378699415814276),(1597,1720480069539807326),(1598,968378385771675814),(1599,8634058124478226407589),(1600,1121527164602957921),(1601,129757876101284),(1602,138004683088038),(1603,4624914339080907636745215457599633),(1604,1148554809681100897),(1605,932341890627543180),(1606,70730204196258027511496836),(1607,14021056788617746849869),(1608,269902968788186869195566759980),(1609,1837529677708247086),(1610,567611759686275936993954489629772188106758),(1611,17114800312),(1612,9334908288592877338781),(1613,140203236540582),(1614,9445881514501657575622),(1615,1819512527466668073),(1616,2941239),(1617,127008761110703),(1618,140204712566957),(1619,981902380337037398),(1620,936844940499099788),(1621,9150521906049991196817),(1622,9445881505701806047394),(1623,633902377769191262887582384285),(1624,4612235516959716245536),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1627,129757876101316),(1628,4685909895568832315421),(1629,188022327394323),(1630,2150190453584401461496005454520324),(1631,6457112614906776092808),(1632,1139547608681193629),(1633,1148536114828992693),(1634,1148557009912430780),(1635,140203236565207),(1636,7859128219301800099880),(1637,103366442524835),(1638,1130504673687797908),(1639,8523395679381877997718),(1640,7674633752568625479820),(1641,4685743240939995267094),(1642,4611965271843002359830),(1643,66498779337645340180627590),(1644,208924054626412),(1645,563009331076136992),(1646,1860020734655774742),(1647,208919893876844),(1648,3579091735399373209620),(1649,229253879316509),(1650,1148557009912176828),(1651,1040457421293019271),(1652,16980582584),(1653,1720444885033402462),(1654,69520245219352135872135336),(1655,136348636086288),(1656,140754603163823),(1657,1040432681274720431),(1658,579420320474669516182225436829),(1659,1121527164602982497),(1660,5192928278685214803058177340702882),(1661,10478448724796764299284),(1662,1035925232349929606),(1663,140753327890608),(1664,8449437547608159789189),(1665,436899197472735254),(1666,1711543788650209312),(1667,1540278906820018231),(1668,1126026915805282482),(1669,1387141674270367764),(1670,193520556703773),(1671,1261037034869596182),(1672,153938137628692),(1673,186922681532445),(1674,12655038445049581330454),(1675,9445872502354197520541),(1676,1585336894333050909),(1677,25692699239116721896177684),(1678,1153061707239112879),(1679,9445746397716004733073),(1680,572025876313800733),(1681,130857387704527),(1682,140203236540623),(1683,1153061709118496990),(1684,1153061707440578750),(1685,1387155418031472669),(1686,8449626707038980866180),(1687,1153061708313141438),(1688,140754602811582),(1689,9335178530960543547549),(1690,1544768760739938326),(1691,17114833071),(1692,3210116313280386695197),(1693,1148557009912316094),(1694,176477321068573),(1695,2287666511357552099350),(1696,37781219506949421613187094),(1698,1720444884832075831),(1699,761199607497760904),(1700,139103590695076),(1701,1396185707164614678),(1702,1396185707164639254),(1703,1148555910400819431),(1704,8707894651363075236021),(1705,633901773896640338319736512693),(1706,15385134050509878386741),(1707,1153045214564941984),(1708,9445804952206936891567),(1709,127008962543780),(1710,153933574225940),(1711,1400686560898859058),(1712,1396185709312139317),(1713,208915598770229),(1714,1387177408264028196),(1715,1148557008569802909),(1717,140753327743152),(1718,129757741613093),(1719,1153051260871901359),(1720,1441205211233746973),(1721,824256599484973119),(1722,1441185969176051741),(1723,1148518522240155798),(1724,1139536614907412668),(1725,140204712960220),(1726,8523224525002509721750),(1727,810740302977540228),(1728,846777347407683732),(1729,1031424932129874068),(1730,828755251310133381),(1732,10330568541177865740320),(1733,1153061709118423223),(1734,981901280825409620),(1735,77077654891907956163715217),(1736,8449455565305607004329),(1737,5192923327529963504891684208263325),(1738,1040432680737775752),(1739,887308094182588581),(1740,71335072983966311997833381),(1741,9335174023513095176360),(1742,959366236768223379),(1743,633902378470239620021729198242),(1744,1860038328989499447),(1745,633901773896631326170330546338),(1746,1261030437799755793),(1747,1711437685778194461),(1748,1468229559052197894),(1749,115465033918153988346667030),(1750,7748752081750438496603893685411872),(1751,1139536614974202029),(1752,136351858475049),(1753,1116972981131706408),(1754,75564874335441879278198931),(1755,1400689311288770615),(1756,1130525566690705558),(1757,77077802650529023699435670),(1758,69219341839931097863897173),(1759,14093884498193632993367),(1760,9224227824150620070045),(1761,1013406683718885509),(1762,9445872501803636400285),(1763,3468379745756368781332),(1764,562996686692442132),(1765,1540282755446358035),(1766,990909030104359060),(1767,999919528229519510),(1768,6896266878942124295345860362944516),(1769,1396163716931960851),(1770,10773348927599706152964),(1771,9408965504507206680751),(1772,1148557009912447198),(1773,9445746397714998100125),(1774,208915598884909),(1775,8302034716959037333646),(1776,2576128491667288936085707345477676),(1777,1022438075987951764),(1778,139104932520105),(1779,252559716987521837668862312452),(1780,2251607453362558651177463149805572),(1781,262463237744553761983627837444),(1782,2150158271677774314969489413120046),(1783,8412679160296561352741),(1784,626460531658767154985043107976),(1785,76775497444674020832575662),(1786,130855843766437),(1787,19948751844240868136501252),(1788,38386973832974676936359956),(1789,1032474033024852088678950944772),(1790,29319808824936074953621524),(1791,3468379745757912367124),(1792,3468379745757912367133),(1793,1008926177124515936),(1794,140754468847821),(1795,262470492037476332790507159556),(1796,122113314174699270299787296),(1797,1022632168259496368033604354070),(1798,1072180899670766655730818007062),(1799,11363649242107862130708),(1800,828759099802173573),(1801,1153060608667254963),(1802,116558701961237),(1803,846777347407683748),(1804,119687567288493311217205314),(1805,1648378493358686257),(1806,616564868735153834017265303702),(1807,8117526774614708363397),(1808,1022421581635739802),(1809,1396163717401862197),(1810,262474119257666047147430658054),(1811,63473212966837899439544735333379162156),(1814,8707894651362471149736),(1815,5132068671078403787905528015323292),(1816,815249400095998013),(1817,824256599484260375),(1820,10773132750418941878293),(1821,13134550210374361653293),(1824,1153061709118447799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a597c19f00d5 0xc572826108e6 0x9865198979095a 0x31c23e80950831) (w 0x128c2804473884e 0x184453a4b65884e 0x1d762ac875c973f 0xeec6a1c6c30d69)) (q (w 0x1a0a6b4c6110ab2 0x8644db4d878bd6 0x38a6025823c936f 0x1a0a68bc6c91a2d) (w 0xf4c1f44e2b8cd2 0x8f46ea823e9c6b 0x38de1bd830a9bab 0x152c332891f085d))) (q (q (w 0x37742f64e3d8a92 0x390e1fa83d89c7f 0x39161bc81cf0615 0x243a597c043165d) (w 0xe046c345e58bca 0x187c1de8b129b0f 0x39263618d569c8f 0x2eb2725c5f10c81)) (q (w 0xdcc7154e4d8ce2 0x393e32c833e9c57 0x172a5e2c1611789 0x31ec19c4e518436) (w 0xde41854c7b8cc6 0x19ac21741c5838a 0x19ae35386a508e2 0x202418582890bdd)))) (q (q (q (w 0xd4435242898396 0x127c49f43518cda 0x16a22f7c8d3124e 0xdd426b4e538be2) (w 0x24e156809289af 0xa221abc35702b1 0x14c11042898ff2 0x29d41ae89f89cab)) (q (w 0x394c0dd829317ca 0x1aec0b086711752 0x395e61f88d093f3 0x8f2714c0431c51) (w 0x38a42748047007e 0x38a60d48d56808f 0x35fa72bce571265 0x6f419b4d7f8062))) (q (q (w 0xabc3074e59837e 0x396e2c08c9a855f 0x19ba72ec6510b41 0x47c605466f8c3e) (w 0x397e0fe84069817 0x25a13ac16104e9 0x584403409782c2 0x2a8e0b08aa2900f)) (q (w 0x2a5257fc16115fd 0x5845954a9582c2 0x2b1e0b08ac69657 0xd9a4e0c1611381) (w 0x5841d9436782c2 0x29f60b08a7c8767 0x2f225f5c16117d5 0x5840054bc982c2))))) (q (q (q (q (w 0x460b080108017 0x2c5a00ac1610029 0x58459d4b1782c2 0x31ae0b08c6a9677) (w 0x33d2657c161195d 0x5840bd4cf582c2 0x2a860b08aa082f7 0x33e2646c1611919)) (q (w 0x5846d14cf982c2 0x367e0b08d9e9b47 0x363a6c9c1611b25 0x5845864d8f82c2) (w 0x12560b08494961b 0x387263fc16118fd 0x5845584e1d82c2 0x2c560b08b149563))) (q (q (w 0x20120b0c16110e1 0x396c440487185da 0x39860de887f1126 0x1ff2438c66910e1) (w 0x4a419e4e638016 0x399e1d287409ccb 0x39a600580150f8d 0x1efa735c5f90d35)) (q (w 0x8142df4e6d802a 0x78460a45bf8806 0x39be30c8bb4982b 0x398e00a80111cc5) (w 0x16a2738c5f50b45 0xc62739c1dd0bea 0x16a432c85e719be 0xeec0b04cdf8b4a)))) (q (q (q (w 0x2c00a879882c3 0x39de6788bea9ceb 0x29f468ec3bd1a39 0x39ee2bf85929cf3) (w 0x1ada73ec3bd04e9 0x39fe32a82f513f6 0x1d02740c0f7115d 0x81a741cc2b1a0a)) (q (w 0x20401d40498092 0x3a163238304840f 0x39b600580111cd9 0x3a1e1b783790e81) (w 0x22e2744c3831095 0x3a143424e8b81ee 0x3a3630c8a7c9d0b 0xc5a417c19f105d))) (q (q (w 0x1ad2747c1bf0376 0x3dc45d4e91877a 0x375e1de8dd69d27 0x31b274ac5231c05) (w 0x96273cc6bb1cf2 0x2cac5014e9785c2 0x4f2501c3b90766 0xb7413a4e9980c2)) (q (w 0x3a7612a8e9b85ae 0x273c26683e51bf5 0x20c0a582749bf7 0x3a7e54a817302da) (w 0x9d2750c1e11c2d 0x1aba751c3b70762 0x11e620c847908f6 0x1a5c32082b714f9)))))) (q (q (q (q (q (w 0x3a962fb84991c0a 0x29f474d86190c79 0x1a5434b8455071a 0x385a31ec6710bee) (w 0x15647144ea783b2 0x142e333850a9c53 0x3aa62af85671c05 0x18e2755c3e515c9)) (q (w 0x39d2756c61105ba 0x447344e758022 0x3abe1798d7c9cd3 0x3ac66be86591031) (w 0x15ca104c2a70411 0x3ace2a281338266 0x9d275ac2111cc9 0x3a8c5114eb786d6))) (q (q (w 0x3aee1c98eb994fa 0x9d275ece9b04b1 0x3b0634b8ebf8cea 0x3b0e09281290fe1) (w 0x3b1607580f50db9 0xe3453e820b1d39 0x3a760ef802d11e2 0x3af2763c9cf1525)) (q (w 0x3ac46be841f05f2 0xa141824ebd8426 0x1a8c70d83c6850b 0x1b24249857a9c37) (w 0x3a8c58082749d93 0x6fc6be88809d97 0x3b3e2f88e5c9d9b 0xadc7024ed1975a)))) (q (q (q (w 0x222a423ca95108e 0x3b4e0dd88691636 0x2d045958ea30fed 0x23ea3fbc2f3062a) (w 0x230a76ac129024a 0x3b4c3fb8ed79712 0x3c442f4ed981ca 0x3b6676c8b891db7)) (q (w 0x1fdc76ec0f110ad 0x3947698ed91172 0x2cac6c04ed98a8a 0x256450183370416) (w 0x3b7e5c48a0385e6 0x230c770cc97118d 0x3b9676987f71dc7 0x33e2773c0f110c5))) (q (q (w 0x3b6c5a08ee70d7e 0x2ba429e80e505e6 0x3947698ed91dca 0x1fde76987f699f3) (w 0x1f3406683731929 0x15cc5f38a7f0c12 0x100c33284ad17a6 0x3943fb4ed98f6e)) (q (w 0x24c2775cedb1dd3 0xcda776c8611a32 0x29f41058eef876e 0x3ba45c48bd11dda) (w 0x1ed44bc89830f96 0x2a8c1b6811312d2 0x3b4c1798eeb062a 0x3b5c774ccf901ca))))) (q (q (q (q (w 0x3bb60d18be69dd7 0x68c76c4ef18226 0x3bc475888b1117a 0x3ac625687b707fa) (w 0x2aa43e88eb312d1 0x3b666f288c49d67 0x33e477588b91d62 0x24ca758cee91186)) (q (w 0x44c1dc8edf1dda 0x2cac1058bc1066e 0x3b7e17984ad062a 0x160c32e80dd07b9) (w 0x222419b82131dd3 0x3b9c4288bc90766 0x3b6c58d8b4103be 0x3941798d831dbe))) (q (q (w 0x3b4c67c8eb11dc6 0x2cac7534cf981ca 0xcf4753c3b71d46 0x41c47d82111daa) (w 0x3ac644587f70202 0x274625689d11a31 0x3ae2582c6651609 0x2c144ab83151682)) (q (w 0x3b5475789450afe 0x360c49d888b05e6 0x2c1642f84ad1136 0x2c9633283831649) (w 0x3ae61f1807d13b5 0x222c1798e9d1da9 0x3a762568b2512ae 0x3a8c5e28a231d6d)))) (q (q (q (w 0x385c08781d901ae 0x131474e8ebb11e2 0x2c944ab888b05e6 0x3ac458284ad10be) (w 0x3b5419d4b0599f2 0x40408388fb0422 0x2c1444582f31406 0x273444d8ed49407)) (q (w 0x207c5714e9d85e6 0x1e9c514853d1466 0x29f44ab84cb171a 0x23c444584ad06da) (w 0x7cc1058213128a 0x35408783bb066e 0x273417984c50226 0x2c144ac8a031d3a))) (q (q (w 0x37e2501c2f319f2 0x3a9c19b4ae38346 0x2c161798b2b0416 0x3c5718b890fe1) (w 0x4045828e59073e 0x15144de4e9d820e 0x2e242138ec3090a 0x318c1ed8337048e)) (q (w 0xbcc08981291d46 0x3a745a48ccb03b2 0x33e43fb8101020e 0x6f475347f79406) (w 0xbcc3fb8b510676 0x82c56647f79406 0xf7c1ee83370cba 0x7640948ea30f82))))))) (q (q (q (q (q (q (w 0x4041798b051692 0xeec72c49bd820e 0x2f224dec9bd1126 0x2cac3e08b4903b2) (w 0x2f0419d81bd0422 0x3b940808107137a 0x1fde50182f30fee 0x26f61798b411d45)) (q (w 0x82c10989ed1dd1 0x77c4de8889066e 0xbcc6c18b1b062a 0x2bf475149bd9406) (w 0x18d412d49ed866a 0x2ca421d88730832 0x2bf627085830cba 0x2a6e2d48a9b164d))) (q (q (w 0x2bf41b08a470739 0x2a6e17984c51536 0x21844e88b891261 0x84c53e8a9a95fb) (w 0xdc4f683370416 0x1451e81df005a 0x13144de80d5021e 0x26f63fb8a0305e6)) (q (w 0x4c004810f1d1d 0x26f63fb84c5137a 0x215a4f6c6cb10e5 0x12b45928ae31712) (w 0x2f1432e4a9b95fa 0x43c0ec858301b2 0x29f451e8b491d42 0xe7c0de8aa31536)))) (q (q (q (w 0x3abc5a88bc10676 0xbcc67c84c5137a 0x18d254dc7f71406 0x13a4330825b07fa) (w 0x12b426587a712f2 0xc5453e8a1a8c6b 0x16ec15282629437 0x30ac1ac86430e26)) (q (w 0x207c1e581570d0a 0x28a43bf871f1466 0x65c26587b10f4e 0x12b4431895b1292) (w 0xeec131c277073e 0x198c63243598196 0x197461b8dc90f4e 0x1f4c3df84cb0b4e))) (q (q (w 0x10fc219843907b2 0x6f425688b307be 0x18d22d3c33b0422 0xdc1dd8263022e) (w 0xa641ac85a7005a 0xc441ae8a7d04ea 0x286c0f98eaf06da 0x2d445e0833b037a)) (q (w 0x220c3e0402d85e6 0x7642c1816104ea 0xb451e8b491d42 0xcec0de82111436) (w 0x26f47578b511782 0x33e450187f71536 0x18b4213402d85e6 0x58635f86b108f2))))) (q (q (q (q (w 0x231c131c6bf10e5 0x11e635c89ba86b3 0x68c2d3c54517cd 0x230c2568b891172) (w 0xe8c64a87cc8c5b 0x151457185730752 0x22e40d181170236 0x12b4332862d1712)) (q (w 0xb446188b119f2 0x18d613b89f68c5b 0xb4461862d1db1 0xb601688c306b2) (w 0x2d4a1acc53d1b15 0xd04461462d83ba 0xb60168713868a 0x95c06a804f0261))) (q (q (w 0x36cc12c47f78636 0x52c06d88839d36 0x3a5a459c88b044e 0x118404589bb80ea) (w 0x22e459816902da 0x26f615d82b9031d 0x280e42f8edb1649 0xda62a2836912d1)) (q (w 0x17c677819f1859 0xdb459582d704b2 0xfea50dc88b044e 0x164213845d88ba) (w 0x22c06a81311b66 0x25943fb88b303b2 0x44c11384a31436 0x161427084c50352)))) (q (q (q (w 0x2caa045c8db074e 0x35406d8315137a 0x22c02b813105ee 0x222c0d4826f0a7a) (w 0x12b450188db09c2 0x236c0898369125e 0x18542e44057805a 0x1fde28e88128117)) (q (w 0x286c15d82b90321 0x220a459c88b1656 0x222c113814b0292 0x2a6422e8b649107) (w 0xc540808db311f6 0x63415f83bf05ea 0x6a411388830316 0x161427084c512ca))) (q (q (w 0x9bc29e88b30d3e 0x236c1d381a9023a 0xbbc75584cc8317 0x15fc201876b1d8a) (w 0x23ea15fc9cf095a 0xafc4a2821513fa 0x38f4554879709d2 0xca43b08767188a)) (q (w 0x22cc4b2818b03e6 0x9bc29e85490a96 0x232425681a9023a 0x62e46d83a70cca) (w 0x62c497811d06d1 0x280c02b802d11b6 0x10f43fb4057895a 0x62e3618e491bb6)))))) (q (q (q (q (q (w 0xafe13a8acd17ed 0x83c6eb861f1909 0x6a42ac818a877f 0x256433f858508bb) (w 0x2d644c7405780ae 0x22ce25684cd1107 0x26f625282db1955 0x140250dc9c71a0d)) (q (w 0x15c54cc4e1098a 0x2a6e0cb8b7480af 0x220e26581971105 0x2b8e42f84ad1db6) (w 0xe9457ec2cb0795 0x1f2c3bf887113ee 0x129c2bb88410faa 0x15c5714b05890a))) (q (q (w 0x2ff202bc02d11b6 0x204a594c6730aae 0x2ca46ab4b598aae 0x255c1ca8a3f0d92) (w 0x155c7644b298352 0x217c76d8a9a97ef 0x2ca62968b2897fb 0x24bc08e8c2d97fa)) (q (w 0x31964ab88db095a 0x25a2642c55f1025 0x3472665c5451a2a 0x2f9c1ca82bf0a7a) (w 0x12b435d8ca517fa 0x256467cc1a31116 0x236c632811d1996 0x15e016805712ae)))) (q (q (q (w 0x17c5ab819f19dd 0x25642ac8d4298cb 0xaf415c8c65074e 0xb5c12d825303e6) (w 0x319644582271656 0x96c129805111f5 0xc6c4b28e9b0202 0x7844458c651b22)) (q (w 0x1d844e7899e98cb 0x236c6328ae29a87 0x236c08e892f1276 0xe441de8e7e98cb) (w 0x14f418d83171656 0x68c5ba8be701ca 0x12b41b4895915c6 0x319408e81e11116))) (q (q (w 0x15c49d802d11b6 0xe9c6a1832498cb 0x39417289591b67 0xe5418d831313ce) (w 0x1b245d649e78a5a 0x3a7617283129d2f 0x279c753c4ad17f9 0x255c49d81e111b6)) (q (w 0x3aae2ff827493cf 0x332c4ac8d6717f9 0x24bc4ab893b095a 0x9d24f3c8db13ce) (w 0x4744f34b5396a6 0xb446d805718ca 0x36445d88b5280af 0x95c12d82b314fa))))) (q (q (q (q (w 0x65c1d3888c93cf 0xe5442f8edb16a7 0x2cac15f4c6586da 0x10bc4a186dc9b23) (w 0xd6c2ca494392ba 0x78451789e686b7 0x2096325882493cf 0x12c3c84eaf8f62)) (q (w 0x1da44bc83291a0e 0x3ac608e87e10fae 0x4e409d8b2f1a0d 0x2cbe08e870b1552) (w 0x10bc75bc3e306b5 0x65c4594ec99d8a 0x81419548b381e2 0x2d2c37a4ed98806))) (q (q (w 0x15a37ac66d05da 0x1ae45164b4b9712 0x3b8e1d489669dbf 0x45c1b989a1192a) (w 0x29fc3e687cb0236 0x12b40d1857317ce 0x234464ac5450cca 0x6d2772c8c911ba)) (q (w 0x9d26cacd95083e 0xc5418d82f503b2 0x1d844774ee99656 0x3b140e18e3d062e) (w 0x12b42bf8ed91d92 0x47447185490a96 0x365449448ef81ca 0x39476e8ee911de)))) (q (q (q (w 0x1732477c87d1262 0x85450684130c56 0x1d42538b84941b 0xb5c0ca819f107a) (w 0x303271ec4ad16ea 0x2cbe36e8b2f0ece 0x67c41e82e1132d 0x1fc40378b75032a)) (q (w 0x2cac77489650202 0x2c9442b887d1c7a 0x23bc08e8ccb095a 0xe9c6658931124e) (w 0xb44648ee5023a 0x325c49948ef9696 0x1b5e36b8660932f 0x38f6016805711de))) (q (q (w 0x3b62772cc971291 0x38644fb8ae50742 0x3bae2a185eb0bd2 0x10144bc8a331285) (w 0x12b43448985102a 0x70c75b44058afe 0xdcc1c0831b13ee 0x340c775840506da)) (q (w 0x15fc2568be70a86 0x1b6c2ef8ec8880b 0x101412e83a51db2 0x3d407580e50afe) (w 0x12b45f385431a06 0x4f212ec11d0346 0x325c431440591b2 0x9747728d951dd2)))))))) (q (q (q (q (q (q (q (w 0x3a3c07888c9044e 0x23bc4cb8e3d01ca 0x97601680571696 0x9742efcc97127d) (w 0x271a12ec05711de 0x271e5278403040a 0x256a75bc3ff0dcd 0x15c477825d192e)) (q (w 0x265c25681a316ea 0x47402b8b4b11de 0x474665425d9c7a 0x15c674825c91df) (w 0x2ecc2118a9c84bb 0x265e51681e1182a 0x8341938b2b1d39 0x1fc4037825703e6))) (q (q (w 0x2a6c42b8101020e 0x234443e811d1a86 0x1b5a54dc0e5095a 0x2a6c46488dd192a) (w 0x1b5e0f08b89132e 0x1b5c54ec11d16e9 0x7842568a9b0346 0xb44cb80e51712)) (q (w 0x215a36bc25d00ae 0x394080836d16a6 0x47417b886f0626 0x78446889330fe2) (w 0x305443783d8932f 0x404427486f9d1e 0x4044314a9b8f8e 0x2a6c08e8ccb0f82)))) (q (q (q (w 0x1f403c83e89537 0x1c7c4e7815b09a2 0x2f9c3ea87cd0236 0x237c41a85451a32) (w 0x1f60d188c9095a 0x2f9c446853d1865 0xc4c1b6807d023a 0x32c17b80d701aa)) (q (w 0x2a6c0a9810f035e 0x39425684c50346 0x1d427f899710de 0x279c76f806f00e6) (w 0x9742c281e10dae 0x131a02bc057005a 0x15c76b407d901e 0x230c1b48ee08197))) (q (q (w 0x231401688af023a 0x97602b80cb1172 0x22ba1b4c57f138d 0x28ac46383e991de) (w 0x32c45c88c304ba 0x389a02bc02d00ae 0x17ac2f489a110e2 0x15fc263807d0f4e)) (q (w 0x3b1459740cb8cca 0xf8c1f2842f0de2 0x238c2a4854b0196 0x12b41d3811d1db2) (w 0x204c30d8bb48197 0x19cc2fb8e9b04ea 0x222c34c869d0cea 0x97636484a31492))))) (q (q (q (q (w 0x319412e852d17f9 0x232425680cb12ae 0xb446d8227023a 0x3372065c057068e) (w 0x386c30687750402 0x341a36bc3a70d46 0x1da453883290096 0x3782378c82d1052)) (q (w 0x30ac6ee82ab0bd2 0x207c19486a30d02 0x1e9c51487691342 0x203e33283a70f62) (w 0x18ec1fe82490b99 0x23dc55485e71a0e 0x74c19487610ece 0x181430683810402))) (q (q (w 0x47411386a30dae 0x1ffc3788665074e 0x10bc3a787271d8a 0x131c265896b07c6) (w 0x152c46484ad101e 0x4741d388e30a92 0xd1c4a2802d11b6 0x2ca44ab424980ae)) (q (w 0x32c2518bfd0492 0xb446d811d095a 0x24bc49d8057068e 0x2b8a065c057068e) (w 0x2564497867f08ba 0x19c451f4249868e 0x12b45fe824912ae 0xd1c4ac892f023a)))) (q (q (q (w 0xd1c01688db0196 0x3abc2ca40cb80ae 0x8043754249898e 0x1f2c4fb80910596) (w 0x129c2bb83731082 0x161c0bd8485160a 0x314a048c88b0bce 0x24447b85930ec2)) (q (w 0xafc13b81d30492 0x251475883bf1656 0x2b943ff83690c16 0x3864217874f0e46) (w 0x24ec5fe888b1192 0x3ac6818ccb12b2 0x150c29e8b7501ea 0x236c08e84ad17ce))) (q (q (w 0x15c1a382270346 0x1f2048c0cb005a 0x17a41f1876118a6 0x4742568091188a) (w 0xd1c49d802d11b6 0x1dfc062409180ae 0x2614344879f1042 0x340c4fb83810bd6)) (q (w 0x4742568be70a86 0x207c340417b8346 0x1f4514864303a7 0x9262f483e3098e) (w 0x2441d083a502f5 0x92401688db1192 0x15c1a3893b0196 0x12c1944091895a)))))) (q (q (q (q (q (w 0x24467c895682f7 0x4740658ccb12b2 0xb402b834711b6 0x21046778d468123) (w 0x67c05a40cb844e 0xc940f982e50196 0x1c343b4877f0652 0xb1c6778254816b)) (q (w 0x89c1e483c7033e 0x4ec01084cc8197 0x161e52f813c88bb 0x182e17286471605) (w 0x7cc1728e310195 0x1dfc3b48329064a 0x131c1f08cde8197 0x78406587b11042))) (q (q (w 0x132c05a87b08197 0x47425680cb01ca 0x204a05ac34703c2 0x376c35a851d0c2e) (w 0x26f2306c6c31c92 0x2cac15f831905ee 0x210467784a51852 0xafe0d4888b044e)) (q (w 0x25641cf853d0c19 0x1b6a306c92f0352 0xc9c741813d0082 0x260c15f860b033e) (w 0x3d43bf87690e1a 0x1ef43da80e501d6 0x25643068969171a 0x24bc05a83a7074a)))) (q (q (q (w 0x2b8c0f0811d1192 0x32a05ac34711b6 0x12b40d18b7501ca 0x1f643c840cb823a) (w 0x341c3058d0511b2 0x1c344bc881f027a 0x1e9c514877f0ed2 0x261215fc11d0f62)) (q (w 0x111c22686591c62 0x131c1f08a870b4a 0x32c1d083a5057e 0x39407580f50a86) (w 0x68c6818b7517ce 0x47446484ad016a 0x7842c2834711b6 0x12b468b8bfc816b))) (q (q (w 0x32e4978957023a 0x140215fc6210d6d 0x2d4065860b8ad6 0x13141a388db0122) (w 0x15e02b802d09c2 0x15c45c84ff1185 0x2d627f88b88123 0x22f2065c671171d)) (q (w 0x2b941b4860d9912 0x230c1248e19085e 0x150c29e8ccb118e 0x3d40758be70a7e) (w 0x12b40d1811d16ea 0x2fa46ee8bf88493 0x1ec45148769103e 0x18866568bea86d3))))) (q (q (q (q (w 0xda426383e11ce6 0x1afc64488bd1db2 0x2dd407a82491176 0x332c46388691192) (w 0x4742568be70a7a 0x15c45788c30346 0x3312124c091005a 0x21a45748a950bf2)) (q (w 0xef45f58b75077a 0x92446286b91a76 0x21a42568be70a7a 0x24466588c70346) (w 0x230c01688af023a 0x34dc54a424980ae 0x1d042df86da86d3 0x1ad445e82770c0a))) (q (q (w 0x3d435f8c8917ca 0x2f9c29e8b7501d6 0x9241cf83a1074a 0x24466581a3118e) (w 0x230c43488af023a 0x12b401688c900ae 0x222c0898eba805b 0x12b461640578682)) (q (w 0x24608e8957125e 0x255c1ca852d04b9 0x97629587f68493 0x16fe2f983ed0b51) (w 0x15562a785551025 0x321236bca7d1751 0x143429c46eb8ace 0x1c9e5748b748de3)))) (q (q (q (w 0x255c3fbcafb0059 0x21be30285cc901f 0x291a438c6cb101d 0x236673981dd0846) (w 0x238e0f183f50b51 0xc1a47bc14911f5 0x28a44cf49979332 0x1c1409d49998eb6)) (q (w 0x271e7518e1c937b 0x35f419e86ab1319 0x1f9c5e349e78426 0x28fe07d89d08fcf) (w 0x28562b48a151a55 0x15145994a4785ce 0xb407b81131b8e 0x21c43fb89310346))) (q (q (w 0x15146704a5f901e 0x12b4571c95b1537 0x68c01680f71607 0x2c1643887f71262) (w 0x7cc597c4e30b79 0x28cc3e689cb0ae6 0x2dd426587a7139e 0x2c144f389470afe)) (q (w 0x203c256834514be 0x68c01680f7127a 0x279e43887f71262 0x279c52fca9d11b9) (w 0x68c01684ad01ee 0x279e43887f71262 0x1efa46cc8d9138d 0x2dd24e3c1250252))))))) (q (q (q (q (q (q (w 0x3dc2568b058226 0xd1444788d89697 0x279c01681a31696 0x21c43fb8931101e) (w 0x3dc0d18a9c91b3 0x1fdc49888d911ba 0x21c6438802d095a 0x2c022f0c5e10bd9)) (q (w 0x124c40945ed876a 0x279e1db833e91b3 0x378254ec4990c81 0x371c1d183a9059e) (w 0x203a167c88d154a 0xff42134aa589fe 0x2d2e36887609603 0x3dc0d1887314bd))) (q (q (w 0x12b455287f71262 0x1fde4078871005a 0x84c40c841f04b1 0x203e27f88d0883f) (w 0x21c620183ff1c0d 0x37ea437c3fd10dd 0x24ba52fc543095a 0x2d4e3fb8aa58d92)) (q (w 0x243a5c7cd3512d1 0xb2c1434bb58db6 0x182e270860a978f 0x2d4e5a98bf9898a) (w 0x1baa60ac2e71b65 0x19c469386111c0a 0x30b61d08e669853 0x30ce74b86511a91)))) (q (q (q (w 0x28562968a1510bd 0x35ba629c5ff13c1 0xe3e1c78a951d36 0xe3c5ff8e9b1ad5) (w 0x211c508438f8be2 0x2fdc6ab85511026 0x211e0d4852d1116 0x31964978b530fee)) (q (w 0x25d44878afd0e85 0x1c2c507877d1c8a 0x65c1bd80f70e0a 0x4fc03287f495fb) (w 0x10bc3a78afd0272 0xdec07b84ad1d72 0x2bf62a4854b032e 0x26c38f8cfb1bbd))) (q (q (w 0x132c40981130f62 0x347c28d852917fa 0x14f457e88410356 0xdec07b88f9095a) (w 0xcfa57ec85f032e 0x29243118ea30426 0x1a74709826d1c0a 0x1544409849d0bee)) (q (w 0x127c4458d5717ee 0x6345248ea284db 0x124c38f81570282 0x132c40987b10aae) (w 0x12b4136851b0a52 0xf12136c85f1116 0x39140ad80a7121e 0x1c34374871f027e))))) (q (q (q (q (w 0x232c3d886db0efe 0x65c1bd80f70996 0x46c13681ab1082 0x2bf46e38113022e) (w 0x12b424f895904db 0x2d4c47c87f70602 0xb41bd892f01ee 0x2bf6632885f032e)) (q (w 0x196417c808b04e9 0x2bf25fbcea3067e 0x31fa57ec8db17f2 0x3b443398493093a) (w 0x124e74b8c33106e 0x1fdc49d8b530602 0xb457e8c65125e 0x51c5728710893b))) (q (q (w 0x4fc0ad81570036 0xba43d8870d0e3e 0x46c24e8a150996 0x12b42a48ea7022e) (w 0xb41bd80f711f2 0x2564632885f032e 0x236c49787f7093e 0xfb472e8694893b)) (q (w 0xa0c0ea48378bfa 0x4fc185815b003e 0x1ec438686e90e3e 0x371c08b811b0996) (w 0x23e411384ad093a 0xb41bd8afd01ee 0x756632885f032e 0x14f42a28c3f12b1)))) (q (q (q (w 0x7565fc81d48507 0x347c420819f16e9 0x6a408e84ad0a7a 0x1ba44bb449d925e) (w 0x25a45c783c30f7a 0x47417380f71bfe 0x34ac59c8d888787 0x127257ec2e7032e)) (q (w 0x3dc256892f142a 0x2bf442f83c305ce 0x28560d18b74893b 0x12b40ea811d093a) (w 0xb407b8b530fee 0x75436287f683ab 0x2e3e08e8c1496a7 0x2cea5fcc3451d79))) (q (q (w 0xb260ac1b5152a 0x21cc46a4c3381ee 0x3216439880e98cb 0x30cc5a9802d171e) (w 0x68c6704c9583aa 0x325466ec545195b 0x4e2619c4ad1866 0x46c2018b7f0e06)) (q (w 0x21cc5cf88de96ff 0x159c7344b9f98ca 0x18447028c658abe 0x21cc46a88df173e) (w 0x1fdc0ea8b531866 0x325654a8698973f 0x297c27187e51359 0x37643028b7f16ea)))))) (q (q (q (q (q (w 0x32140d184ad0a7a 0x3dc5cf887311be 0x30cc01681d516a6 0x277c26549ad8fee) (w 0x19c473b8a49090a 0x109c02a818893bf 0x11640b0835f035e 0x1ab41cc82e1049e)) (q (w 0x2a5452486410d2a 0x339424c85f71c0a 0x371c08989df18ca 0x12b42708cf1135a) (w 0x16ac0d1856b0602 0x237c338886d190a 0x3dc5cf88730cc2 0x1fdc0ea8b53005a))) (q (q (w 0x138c52240559866 0x15f42658b750f4e 0xef430282750c5a 0x14f458f8dd9076a) (w 0x70c2df4161895a 0x17c44ef899518ca 0x234c0b0867110da 0x21cc46f886d00aa)) (q (w 0x3dc64281a3173e 0x1fdc0ea802d095a 0x285202acc3316a6 0x47407b8161895a) (w 0x388a4d6cb1d0d5b 0x291658f839f1696 0x3dc1e1853d135a 0xb42568c3300aa)))) (q (q (q (w 0x1565a981d50fee 0x32020eac1bb1a91 0x2b5427347f793c6 0x285e50b84ca93c7) (w 0x19c4358847f163d 0x2b560d08b0894bf 0x1902584c1a11b49 0x12b46704b53894e)) (q (w 0x2e7e3258a1c96ff 0x30ce1fe81f31715 0x202266fc36d0615 0x1ec43d686e90fba) (w 0xb9c6a1832699f3 0x345e3028c8099f7 0x202268cc5451719 0x10ba433c30b10ce))) (q (q (w 0x314c5f54d1f8a92 0x314e58f83bd14fa 0x1402883fb084d 0x2d365a682749a57) (w 0x2a5469ac21917ed 0x35f659c813a9ad7 0x18fa6c4c29303d5 0x184c31b4db38c26)) (q (w 0x37ee04e82749bbf 0x1692709c50d1025 0x172270dc3f503d2 0x8645a64e1d8c3e) (w 0x38343d34b4d867e 0x2212713c4cb0f62 0x38c625686d30392 0x265271ec4a31c95))))) (q (q (q (q (w 0x355445f4e498396 0x392e59c830a9aab 0x1ba45ca858d0615 0x3ab25cac7bd0f6a) (w 0x2c5470e4e5d8bf2 0x123c6d94b1584ea 0x38761a486609b67 0x1a34409840b1675)) (q (w 0x367a733c88b0ce6 0x39ce66286110bf2 0x2562741c5230d31 0x110c13a4e979852) (w 0x19d464086150c26 0x17dc2fc86510ce6 0x3a8c1978b4c9d3b 0x2ba40898ed317ee))) (q (q (w 0x33845f380e501ee 0x198425685f91d3a 0x18144df4ea78346 0x1a5c32886631902) (w 0x3a9e2a281a31d4e 0x2d3470183331801 0xb941bd88570a46 0x1ec43748b430616)) (q (w 0x3a8c2fb868d0996 0x380a346c87d0bf2 0x1a6459d86730816 0x1a3643e85f70d1a) (w 0x2844701848f1bbd 0x1ba4185837b10ae 0x1a5c33984cb0f62 0x22e474581cb0d1a)))) (q (q (q (w 0x198427f8e1d1d4e 0x12b466e468d895a 0x2ff266ec0f71677 0x1a64403852d0226) (w 0x17e42fb8e671d46 0x146c5d34bfd9116 0x2ff434e86370a52 0x24bc24e84a311b6)) (q (w 0x1a34461834f19ba 0x184c60f468d895a 0x3a8c5a64ba78c22 0x2e9c64081c1169b) (w 0x18446cf4bfd8a46 0x2ff442488631bbf 0x2d0c18582e506f6 0x2dd43d881130dd2))) (q (q (w 0x12b40e580f70996 0x377c4634bfd8346 0x1a645fe8e6790d2 0x2ff62fc85f71d3a) (w 0x1c343c08b091089 0x2e9c3d882750932 0x3dc64084cb0c2a 0x231c32886730cea)) (q (w 0x2ff466286971126 0x21f47394bfd895a 0x13fc70e8bfd1266 0x9d2346c68d1d2e) (w 0x328c34e8bfd8bf2 0x3a5e34c86510cea 0x17e474ec3b504e9 0x3ab66628bdb1c8e))))))))) (q (q (q (q (q (q (q (q (w 0x249c7538e73127d 0x24ec43f84ff1c3a 0x2ec213468d8d1a 0x377c42284a717ee) (w 0x6f46bb88928177 0x44c1f080bb037e 0x4fc09c84cd00be 0x1d6c3858a291612)) (q (w 0x12b40e580f70616 0x392205dce670346 0x18445d388c70ce6 0x2ba432086390932) (w 0x2e9e2fc8397051e 0x2ec499887d1bbd 0x13fc1b684ad174e 0x26664cc830a8177))) (q (q (w 0x35aa5d3c1cb01ee 0x27446e3884d0226 0x35ae43485450346 0x8641e78ad30b99) (w 0x3acc54a877d0c2a 0x15140d1836d15d2 0x35ac1cb884c95a7 0x2e9c4348ad313a2)) (q (w 0xb6440b4ad386da 0x3a2c0e588849ad7 0x12b405d8ad31172 0x31da05dc4ff06da) (w 0x22165618331083a 0x2b4e3088bdb1b3e 0x18e205dc0bb1c39 0x2e126efc5f9051e)))) (q (q (q (w 0x2e9c4614e4985b2 0x34d205dc36d0176 0x21640898a95072e 0x24fc4e885451b8e) (w 0x3a4c4938ad30346 0x21fc33084ff1c3a 0x2ee34680bb1276 0x2ec36286c91531)) (q (w 0x1a363098d228177 0x15c242cc2b30c71 0x1e94217848b0a7e 0x2c2409c895d0fea) (w 0x1ed43e683e507c6 0x15fc3688a1d0e0a 0x3dc0d181cb0ba2 0x254c480893f1292))) (q (q (w 0x370413a487f895a 0xeec69b85670886 0x148c5088671187e 0x17e436286710d32) (w 0xcb432e49d1998a 0x14e4286850f1a76 0x19c434c89d119ca 0x160c262866110fe)) (q (w 0x28aa196c56b0d8a 0xcb443f8ad38692 0x21fe27f8928865b 0x1f742f788090ba2) (w 0x132c3d887ad0dd2 0x3dc58e8cc50bce 0x2c722f7c4ad063a 0x2ec19685ef15a6))))) (q (q (q (q (w 0x14e42868d3a865b 0x17e41a489d10766 0x3314672869909fe 0x21a446386711456) (w 0xcb636284c5065a 0x2af22f7c0f71959 0x9d4751833f057a 0x1f7452782889013)) (q (w 0x1ec43d682eb0dd2 0xf8c1f284cb142e 0x12b40e5857f143a 0x1ed4144c5d101ee) (w 0x249c49488e90da2 0x13fc07b867f095a 0x274619680bb19ba 0x19aa50bc6c51c39))) (q (q (w 0x1b6c39b89a10bca 0x3ac08d87f5026a 0xf941f187d50f96 0x15cc6708be715ea) (w 0x12b434b85e700fa 0xbc22f2c1a30a8a 0x2684001866b06aa 0x46c3fa8ec70ed6)) (q (w 0x1f343e580eb01ea 0x15cc6708be715ea 0x198c2a2857f095a 0x22e40d180038bca) (w 0x22fc362831d09fe 0x38742bf85d11162 0xcb44e888bb117a 0x2652178c6c50176)))) (q (q (q (w 0xcb6256869301ee 0x1a521aac6191b3d 0xdb45d3432d865a 0x257424585708bcb) (w 0x1ed43e687a1014a 0x1b44718828f05c6 0x17dc08d81170c82 0x30dc6e384450932)) (q (w 0x34dc2af85670a7a 0x24fc74981a3187e 0x12b42f2893511da 0xd522f2c36d0d8a) (w 0x39ea1aaca95072e 0x1d642f387dd0ba2 0x19ae0e5830b132a 0x21fc33586ff124d))) (q (q (w 0x1b1458e867101ee 0xdb405d84ad0bca 0x186c31b45e585e2 0x1a4e15e88588cd7) (w 0x1d4c1e989790511 0x17442bf830b143a 0xdb433f84ad0396 0x13fc49346ff81ee)) (q (w 0x179466e887f0dfe 0x179650b82f10176 0x112c3d2842d0f3d 0x56c4ae8a4f0ae2) (w 0x1f3429e8b09189a 0x30fc386871f12f2 0x132c3d887a7139e 0x21343938ae9022e)))))) (q (q (q (q (q (w 0x21a41b684ad06aa 0x10b60d188b1117e 0x7e436d84030b79 0xf3c1d182cd193e) (w 0x3acc3be87eb0792 0x15145bf80eb01ea 0x22e40d1842d118e 0x22fc1b686c509fe)) (q (w 0x10b62bf85d11162 0x2d22b8ca2516a9 0x10b456988c707d2 0xbc42f288bb117a) (w 0x384c35942f18176 0x17dc6cf83b30c2e 0x222c4f086990bf2 0x30fa1f4c6bb0ce2))) (q (q (w 0x19fc144442d8dd6 0x23e425686d10f6a 0x72c4cc428981ee 0x2ec14489448bcb) (w 0x2ee17888c31276 0x1084144c28d0c81 0x32dc178ce2d0b46 0x16fc29c46d18b02)) (q (w 0xd5461f81c30a1a 0x252433889e1132a 0x1b142f884c50da2 0x16147308d9b095a) (w 0x15142f746ff89fe 0x3374368887e8e4f 0x3dc36285f10dfe 0x129c3c08e2c8dff)))) (q (q (q (w 0x331434b88450ca2 0x18da426c6c50be2 0x16a42dd84210c0a 0x70c11582350c96) (w 0xdb4347832d060e 0x68c584813f109a 0x1ec4374870d0be2 0x12b426587a71466)) (q (w 0x12b439386c51b36 0x13fc3788e56865b 0x168c22c81c106aa 0x27844ca81c30b52) (w 0x17c42628b1d0ce2 0x1682347c31d0d8a 0x65c42b42f185e2 0xea454a83c50de3))) (q (q (w 0xdb4408829f0592 0x24ac17886511752 0x17c427f88e910fa 0x253434781c50d8a) (w 0x1dfc38686e9065a 0x366c25684cb0f62 0x387407b80bb0dfe 0x140f5432d8d8a)) (q (w 0x16fc6bb82930442 0x14346e385390226 0xd546788c3f0a7a 0x231a347cba9098a) (w 0x21a4256868f1536 0x2ae237fc8b90346 0x231c2a28be71c66 0x2ba454a83550d26))))) (q (q (q (q (w 0x68c5d4836d0dfe 0xbc445c86510cb2 0xcb4434834909fe 0x1b146cd86d119d2) (w 0xcb605d85f1095a 0x140c175844b10e1 0x346c4ed89b50992 0x16a42df83e10a72)) (q (w 0x70c0e48945033a 0x26541b68c2910be 0x19c472689e106aa 0x252c2f884ad098a) (w 0xa0c2b5888b11f2 0x38b414485a28993 0x1a5c291865117f6 0xcda144c5f10d3a))) (q (q (w 0x1a4c32c8ea3069e 0xa241cb8a951c5a 0x13244ac8a3f10be 0x1326461888b0be2) (w 0x1a4e716828d0b45 0xe641ae834f19d9 0x2eb45d4852d051e 0x1a4c32886590b02)) (q (w 0x38f42518637056e 0x13221ccc5f1125e 0xcb4461839901ee 0x19ac40943998176) (w 0x2eb429a852317f6 0xe5c54a8e2d0ca2 0xa2644585f10512 0x236c1448a4710bd)))) (q (q (q (w 0x230c05d84ad0732 0x148c34d40bb865a 0x17bc46142898ce6 0x151425686c9125e) (w 0x1b2449786bb12b2 0x13260f9886e8733 0x2ee19683990175 0x1bbc386806b027d)) (q (w 0xb8c36787b1014a 0x212c14781d10ad2 0x17dc54a8641132a 0x46c08b8ce50932) (w 0x157c2b38dc71cea 0x19c461f8d370a7a 0x3dc44c8865095a 0x17ba035c6c50346))) (q (q (w 0x12b4270806b0e0e 0x1ac356889680d7 0x15ca035c8a3112a 0x273c34787cd0e0e) (w 0xd2432886590996 0x33a417880f70346 0x1ac2f88d9b0da2 0x219436284ff1142)) (q (w 0x138405d88a9112a 0xed473e406b895a 0x19d46518274814b 0x3a8c0c840bb8ca2) (w 0x1a647238a94865b 0x194433187f68733 0x19ae58084e48bdf 0x15d2347cea3100d))))))) (q (q (q (q (q (q (w 0x67c63a4693890e 0x1ed402346d180d2 0x35b44ca40478e5e 0x1bbe41b85fd08b2) (w 0x39d237fc6751d55 0x68c6ff47278abe 0x201e031813c8fef 0x2a5434c86ff0d39)) (q (w 0x204610c89e68dff 0x9d237fc52d0dfd 0x21423248378bda 0x17f41f685350936) (w 0x127c24e88da909b 0x2b0224fc92f0d7a 0x145c26145718ae2 0x2a9c1b580e181c2))) (q (q (w 0xcc04744c385f2 0x23e17988868067 0x75228bc1ab0eb9 0x1b2471e41d58382) (w 0xf5e1eb88fe8ebb 0x1e4242cc565162d 0x1aec31e479187aa 0x21be7478ee88c7b)) (q (w 0x2a8a1aac6bb06a9 0xf4c543487f9d1e 0x22ee1ea8e24910f 0x3ab21eac3d510e1) (w 0x136c04648718d72 0x136e2598dfc811b 0x31ea476c2df1be1 0xeac37a48ff8caa)))) (q (q (q (w 0x9ee0e5827a8deb 0x37423afcc590ebd 0xe544fe495d87ae 0x167e2cf8dc49333) (w 0x23b24dac1bf1cfd 0x2e6467348ed892e 0x1be637c806a93a3 0x13fc08e8a151265)) (q (w 0x2b2250ec8df095a 0x7044384a3f9a56 0x2ad463b487190f6 0x21c453e82b9056a) (w 0x184443d8bdb0382 0x19bc6d142b98d72 0xae450e466f963e 0x39da15cc06b0df2))) (q (q (w 0x19c46528ea518ca 0x24a2438c86d0d72 0x285608e84ad142a 0x1c0c58f897b0a25) (w 0x4743fb8d110a7a 0x14f43028dd88a27 0x47425688c11c4e 0x1b5a523c5d103fa)) (q (w 0x230429e8dd90c32 0x7f4289887d0ce2 0x144c52389270d72 0x13fc35c8a1503fa) (w 0x14f45bf46d790e2 0x302c1f2894290e3 0xe7c45184c71526 0x273c4bd89791466))))) (q (q (q (q (w 0x1c143818b1f18a6 0x14f429f8b6d0b66 0x1fdc0d185131a22 0x47443288a7095a) (w 0x228e27f88a08fef 0x1b5c45288970fee 0x1be450e86b91192 0x31aa15cc06b0572)) (q (w 0x17c46a943b5876a 0x1fde59d880e8daf 0x102c6008a3f1b65 0x30e46608e03091e) (w 0x230667486c509fe 0x15244bd817b1175 0x37fc23783e30e06 0x65c69c88b3131e))) (q (q (w 0x215a0bdc11d074e 0x1314493817b1182 0x332c27f892b0b56 0xfb463f417b823a) (w 0x32dc64186731167 0x33a42f886d70d1a 0x1fdc0bd85810d8a 0x7f45a5832882f7)) (q (w 0x332c1d384ad1252 0x9d24a1c4ff023a 0x28563208637056e 0x5ee3fb817b1285) (w 0x19442478daf1429 0xae437c817a8fef 0x332c451417b80d6 0x1b145938897023a)))) (q (q (q (w 0x5ee15c806b02f6 0x2e5412784590cd5 0x17dc1b686410d2a 0x277c6328ce50932) (w 0x1ae4338886d095a 0xd140d188d700aa 0x1fd475c842e80ab 0x2a540e88835109e)) (q (w 0x26545a98b7506da 0x2fac16e85f9198a 0x15429e85430a7e 0x21b446484ad19e2) (w 0x68c46b86b90ce2 0x292202ac34511a2 0x7742ff85a90842 0x319458f83bd17d6))) (q (q (w 0x1ae402a88d30dde 0x22bc46f886d0ce2 0x15667484ad068a 0x776363856b1909) (w 0x58202ac17b00aa 0x3a520b0c055023a 0x187454a8da319ca 0x14f46ec8b1f077e)) (q (w 0x2bf41e1867110ae 0x93e45c893310fa 0x93a15cc9ad118d 0x5860bd805502c2) (w 0x1ae446386ad1265 0x58602a8161049f 0x22f428985b30059 0x2db435688c7117e)))))) (q (q (q (q (q (w 0x14f452243bf8346 0xefc45c89330786 0x5ec0b0824f095a 0x2ff202ac4ff00aa) (w 0x2a5434c869d0cea 0x123c30d863e82c3 0x33746f288d0849f 0xefc6f288ae877f)) (q (w 0x77602a817b03ba 0x4746658b8f0169 0x33a202ac05503ba 0x5ec02a80b5868e) (w 0x5ee206842680ab 0x23ac40c8b7912b1 0xefe02a8a9883bb 0x236c47c84ad04d9))) (q (q (w 0x65c2b5894b093a 0x1b24423885f06f6 0x9b602a88c300d6 0x11fc5ff835f0325) (w 0x3a6c4098ed50902 0x146c29488e30c6e 0x24ec24985f10eba 0x222c4238ea304da)) (q (w 0x127446d84a31492 0x1ac1df856b0d92 0x2562136c0551186 0xefc2b5826d093e) (w 0xcfa136c0551186 0x15445ac43c38caa 0x127668e81608927 0x2ca224fc4e10a01)))) (q (q (q (w 0x124417145138cfe 0x184c2058db31586 0x14a428d85791026 0x222c4088a7d1d2e) (w 0x146e25186c905e6 0x32a42f38a7d1d81 0x1e041f0803300fa 0xff44208b650356)) (q (w 0x4fc272805f00d2 0x1ec43d3870d12f2 0x1b2444584ad0996 0x15413685130946) (w 0x15fc2e884e1098a 0x22a446d851b128a 0x9b41df8dc70226 0x36d4087403380aa))) (q (q (w 0x288c6c088f118d6 0x222c0898057178a 0x2e34751834105e6 0x19fc01982491492) (w 0x236c136888b098a 0x1541df84a30d92 0x65c289885e8067 0xf8c115835a80af)) (q (w 0x15fc2e882610b7a 0x28cc4a28c4d027e 0x1ec43d3851b0e1a 0x44c08b811b09c6) (w 0x23e42568b750996 0x22a446d826d0602 0x15c019854900aa 0x15413683bf12b2))))) (q (q (q (q (w 0xb5c7088ed48067 0x222c53e8ebb0416 0xdac63540578682 0x43c5e28a2301ae) (w 0x15c6c088f11736 0xd045248ea31d6a 0x222c26285130066 0x9b402a88db05e6)) (q (w 0xce1df84a30d92 0x2ea413a86511b5d 0x18dc15b8a7d17fe 0xcc49d875d0be2) (w 0x9b402a888b0946 0x3b2a019c3bf0d92 0x24202bcea31772 0x474665826d0cfe))) (q (q (w 0xce02a89590066 0x367a048cca10b79 0x1aec44583e91d1a 0x1bac73b40d7994a) (w 0x1aec7528ca5021f 0x9b401986711116 0xed45ed403380aa 0x15635d86711c8e)) (q (w 0x329435d8671021d 0x43e44588a90c7a 0x1242124c45f13c1 0x872130c5670c3a) (w 0x9b66008db30566 0x2a1adc5710791 0x39a21b5c00504da 0x109a1dacc1f11de)))) (q (q (q (w 0x300413683bf80a2 0x123c1b583fb0816 0x17442bf800284db 0x235c44b88d311aa) (w 0x68c464811d11be 0x12b42d388de8007 0x179c4fa436b8346 0xfec01c807d0632)) (q (w 0x31c203ec4c507c2 0x4f41d08709193e 0x1f4213805f16ae 0x286c1fe84030db6) (w 0x24fc0fe85d10afe 0x332c45689531292 0x123c136800306d6 0xe546608c39076a))) (q (q (w 0xc0407284ad098a 0x68c07a86c51192 0x23bc431400381d6 0x9d203ec0f1109e) (w 0x194431b8daf0c36 0x17c45ff87f684db 0x30e400183b51752 0x1b1403e83951982)) (q (w 0xf542a484e68007 0x1d843b38ec71552 0x7f42e8832b0652 0x131449388c11252) (w 0x1f61d3892b095a 0x17c45d48bff04d9 0x30e4701848f00fa 0x3ac08e83951982)))))))) (q (q (q (q (q (q (w 0x3b74450893301ea 0xe3628003101e 0x21f444988ef10d9 0x192c5b540038006) (w 0xa03ec11d1436 0xe019806b0df2 0x9b6034819f0b0d 0xb2416683510711)) (q (w 0xcae0d184150792 0x1b6c0f98c9f0471 0x44c09a811b067e 0x68c47c894b17ce) (w 0x236c17981c31152 0xcac1cf83a70746 0x1cd44158395186a 0x3ac75988c30efa))) (q (q (w 0x3b6c07a80f701e2 0xcc07284ad0cfe 0x25642a288a91296 0x109a001c003125e) (w 0x2faa195c13d00be 0x29d430b86190886 0x159c221436b8d72 0x329469b836b1b22)) (q (w 0xdae66086b91872 0x29f42af853918d9 0x1ae43388ea51cee 0x21221dacd37194a) (w 0x13141b583b501e2 0xdae001806b0066 0xc6a138c38d04e1 0x29f413a89e1052e)))) (q (q (q (w 0x9c452f83bd1d1e 0x284461c834d1026 0x3b6c1ca86bb01ae 0xc01980e500d6) (w 0xcc76d8d6706d6 0xe1b5800300d6 0x222c6c886eb1d21 0xdae3b7861704e3)) (q (w 0xafe2b383bd057d 0x14e415a850d0d69 0x2eb42f88ea50c72 0x2ea453e86191ace) (w 0x2b9a1c6c6bb0ce2 0x315a1dac5810c3a 0xfa6296839517da 0xa22fc0f11095))) (q (q (w 0x1d8c194451b89fe 0x39436483e88a53 0x3b6c03580030066 0x15ea035c0330a36) (w 0x6421f4c1a90926 0x3a8c24980a11daa 0xc54409834d0352 0x1a7432a81e90bfa)) (q (w 0xe545048c3918ae 0x14b437f88c304ca 0xcc0728edb01ee 0x1ac28d888b0006) (w 0x398a001c0030d92 0x148c2fc8e770ace 0xda40b08cc519ca 0x2ba467880f710d2))))) (q (q (q (q (w 0x1dd2035c6710066 0x9821b4c4151b42 0x295420242618816 0x1dd43bc897b12f2) (w 0x3a0403582b8880b 0x1ae001803310e6 0x1ac35c80f7118d 0x23bc740406b8066)) (q (w 0x1b1400188730066 0x13fc0198e8b00d6 0xca035c003016a 0x2d603588c301ee) (w 0x329435d863d06d5 0x23bc1ca895918da 0xcc1a08edb11b6 0x1ac49780031116))) (q (q (w 0x89c08742b9816a 0xe00180b500d6 0x3b6c4778a2111b5 0x2564035803301ca) (w 0x1ac49782b90006 0x2d476d8513016a 0x3aca001c06b0066 0x377c34b40338a8a)) (q (w 0x2f6c30883b30bf2 0x18da035c6710d76 0x2ea42518a7d0c32 0x17c433886bb071a) (w 0x43e2238e34816b 0x320a15cc6590671 0xeca1b5c5811b32 0xe3635d8bdb1cba)))) (q (q (q (w 0xe361c681c111d5 0x181419f839f0d4d 0x44c2e585cd0cb2 0x268454584e707fa) (w 0x364a289c54512f2 0x1b240ea85f10a5a 0x14e609487c08a37 0x6f40e08c9b1125)) (q (w 0x5400583de8aa3 0xbe458a45718022 0x84c1d983370cb2 0x15ee57089588af3) (w 0x109c31386290d2d 0x198c386813f00be 0x18142b989bf0faa 0x14cc6c64587952a))) (q (q (w 0x169e74b8a110a46 0xa242dec3eb1025 0x1a342e385870c4a 0x161e3628911152a) (w 0x45c0338bb516a9 0x4fc4a68309038a 0x1c34374882b0272 0xff454587bd1552)) (q (w 0x24ec0e5858711f2 0x1b144a588c31152 0x328c3468a950b4e 0x7162a281a30006) (w 0x161e34b85f91699 0x244469985f90d1d 0x17f62c386c5069e 0xff42fe89b71529)))))) (q (q (q (q (q (w 0xc2738a8b0226 0x8646b945ff8a8a 0x17f41b68a950792 0x1dfc38681390226) (w 0x194432c85ff0f7a 0x7160d18003038a 0x17fe42f84fd10a5 0x24bc31cc4fd120d)) (q (w 0x1e3c6d485748c7b 0x9dc3ad890f0fa2 0x72c347835b0616 0x230c454893b06f6) (w 0x192e2d5894b069e 0x21da335c1a31589 0x1d6c507870b0eee 0x242444e81cb0616))) (q (q (w 0x192c4d784fd06f6 0x139c54581130236 0xc0e285ff0cd6 0x15ca335c5450346) (w 0xc24377c75b0fa2 0x22a449d86f98396 0x1be444e46ff9186 0x1bfc4d784fd1212)) (q (w 0x151433586f98c9a 0x17f2335c1a30006 0x194432c8be70226 0x15ec2a285a70d1a) (w 0x4e22d3c00300d6 0x1dd438183c91c66 0x328c10c86590a26 0x68c2d3836d152a)))) (q (q (q (w 0x169e001806b0af6 0xc035866b0af5 0x19ae27c89108bfb 0x1fde31e875d89fe) (w 0x1e722fec0030bfa 0x3c445884789fa 0xc2a424c0130012 0x242444e81cb0dde)) (q (w 0x68c4d784fd06f6 0x44c32548778a8a 0x25e402384e71516 0x11e1858753141e) (w 0x22a449d837b0396 0x169c2ff88771186 0x15ec2a281a30bfa 0x1be4001884900d6))) (q (q (w 0x1ac2bd81a30a8a 0xc3fb80031092 0x1ac0e2857a8b4f 0xc364863d1092) (w 0xdec02341c58b4e 0x72c2fe81c50bfe 0x1b14461893b1152 0x1b2431e85450346)) (q (w 0x2124035857b0b4e 0x193437f40478006 0x18f40d18545008e 0x15ec2d386c50d92) (w 0x11e001884900d6 0x294a0e2c7d50ae5 0x25bc43345a78396 0x236a2fec1cb141e))))) (q (w 0x4e2023c047142e 0x18f608985ff9326 0xbac08b8c6f0611 0x12d408b85fe8c97) (w 0x1be64b881388bff 0x391418581d10361 0xdff 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,959366236432547868),(20,1026920227353051177),(21,7674638256168252850309),(22,6235476935654773530676),(25,15827878425727624454165),(34,186922681647133),(35,626467483757011201843094011924),(36,7261830578286269596025549368918039),(38,84929621543246900267909127),(42,1148557008704020642),(43,549700692145365843807141281937),(53,1148557008704037026),(62,31435871731117794966036518),(69,127008761045158),(70,547233879010451197975512285317),(71,959367338091946117),(72,11474343244840013709350),(73,1216014784571498502),(75,4422080338314117699579800034803847),(81,67102983902946036691419280),(82,140200551743650),(88,34087612088337),(90,9408979014205906002082),(93,9335183031809378451618),(98,175925887344657),(101,1153061709319774398),(103,1270046982634954773),(105,186922681163795),(107,1148557009844887733),(111,100067639189659),(112,117661972979867),(113,118209647976595),(118,886461786031288140784453672992),(135,3689713644246086500356),(136,8117414157133615890579),(145,1860056471401062422),(147,136353871487108),(149,1040453574143393927),(153,1585320401456783381),(167,9224371956933029240979),(170,85836721911973377791442964),(176,9445872497402972487837),(179,4686022490508124414007),(181,8301958157414907936913),(188,8228238752157111845004),(189,936862535100989575),(193,1148548762098712766),(194,3210012724991399206944),(195,1585320400316006417),(197,631425591512791666821495521437),(216,51177427936563469212387987540404125700),(217,2988723844902211919876),(218,127006881996969),(219,1031445275242807444),(220,4612235510914549547037),(226,237501021929504),(233,235303877951596),(234,16980418723),(235,10773348927599370608644),(238,6937198172532161668924108513665106),(242,828761848849604741),(245,810742502202318980),(246,193529012559904),(247,1026915284316102788),(248,1026919682631049348),(251,1589840494832894014),(252,2150190453584585897409895756611588),(255,10920940922624901677063),(259,59243416400319521383055493),(260,10847144917140509089798),(270,819750800968704134),(271,186922815889476),(272,1035923583082487942),(273,1035927981128999046),(274,436900844928368672),(276,792375319181330021054232731685),(278,886471457437845056170932953120),(280,1468220762757849127),(289,572017632325853239),(292,9445881522749269713084),(295,140751381332143),(302,1117016417478754461),(304,140203236384913),(305,140204444147881),(308,1002816059063748984961822244868),(310,279249567927681041),(311,572025878461734967),(312,633902378285772162791825047709),(313,11363649245956354228265),(314,102266259734690),(317,7261835529744121302002566739337220),(321,77380587624830883626475607),(322,11363685274753373192237),(323,4685968442362444513312),(324,1139540462795194525),(340,1396146124410445839),(343,1648386740299874367),(344,128452426897000134244352014),(348,1022421581367271574),(351,140204511453359),(353,131401304367238),(359,172881056431560997871109930678285964050449),(376,9445795941160599322792),(383,837769598330101906),(385,148568824826192081376132628492),(400,4021840609817492029444),(401,1396149973305188390),(405,10331113538864646717462),(406,67102135271651103980306574),(424,1720444882952626235),(426,9408978992213727133853),(427,85836057752640374190612492),(428,1153061709118103647),(429,38386863039906499495460884),(433,1153061707239088283),(435,105015844151461),(436,3579091736497542848560),(437,8707903660211597377704),(443,208915598368797),(452,307041168527758110209454997532),(454,1148557008704037033),(455,77380587539275689678356637),(460,633902378470293661570473148573),(461,1387212592636117012),(471,38085074311363111413989420),(473,1148522920622260386),(474,1148554809681158351),(479,936857587298918535),(481,1130507972356915350),(488,80273342496835),(490,262474421489161483201370275844),(491,32039670540121858879045636),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,1459212463857246212),(500,77380403053827703516528797),(509,1026937276964839556),(512,108202698242201285713911815),(514,11843201538727830798343),(515,1468229558850871302),(519,130857387614374),(522,175928370511920),(523,11437445230550093045801),(524,1035945575865442438),(527,8523413676736950698153),(534,9445881522749135487159),(535,15053020595190753755202),(537,923326993851793540),(539,119688342114800850189107244),(540,932334193106534532),(542,1148556458747240655),(543,986377388634980484),(544,12618144956902162350135),(545,119860593524899),(555,1878069770868924493),(558,102769025226775806978719749),(559,756690505009790997),(569,569517103277352646072343863432),(570,9445804942310728138925),(571,9445877009802451091630),(572,1148557009912299708),(582,9445881507354093674656),(584,1071978770998018193),(585,136354543165644),(586,1013429776952729733),(590,77380661434346625333215389),(591,136354475966551),(603,11363649242107861958661),(609,619038331847659695132846284983),(612,127001042673703),(615,309521885785468468857410125844),(619,1387177408666705956),(621,3579078225700204052500),(622,1031448573777313941),(632,14093884496543895789647),(644,3449173),(645,15385147559110341443610),(649,1022608294668062850242853920850),(651,140202833838225),(652,9224371956933029675165),(653,9335092958720137961629),(660,1724912745834659862),(668,9371770231199187894398),(678,13245230645675735433224),(680,15503483006),(682,1148554259522642124),(686,136354408882380),(692,1531270608053510173),(696,124809201172684),(700,77077544224957611994587298),(701,17046683732),(705,15436906723),(707,42540427933786873851111995181955784854),(712,193520556695584),(716,229256698241084),(719,1153060607123431581),(723,30527332525343723378343944),(734,1117012568651186373),(735,15369609380),(737,1927609364018274324),(738,131404995559591),(751,1121521663889883236),(752,32947139744644019507281964),(753,262463237744567271133242507268),(754,30528587061577169355743252),(758,9408839379524223475862),(759,115461677160245397711233118),(766,8458398706495535807934369781587988),(767,423386195876282387),(768,1878069768117198868),(769,1135037413527748780),(773,136353669718103),(774,77078208478879397412872244),(775,1648386740299874350),(784,1153061707238965410),(785,1144045712428351662),(790,1139536614974136489),(794,428359293447726618612752400430),(796,136904230830164),(798,5571340096459516411924),(805,3209972179399069564947),(807,1927607717301207090),(821,16644841556),(823,5192928284428645675588068839227554),(830,1144052860663316671),(835,14020088513049668460604),(838,15503999183),(839,8523224525002107011222),(841,12986944728737727643665),(854,436896998315450421),(864,117110270566547),(871,1751936540138848260),(872,3837138962656104972305),(873,1769950938648330244),(874,1589839391965487124),(875,77380587633863380306436277),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,7748447747163028619411),(880,130855843242033),(881,2213848007115335188500),(882,1769972931565568044),(883,29319919505397767626555414),(884,3547445),(885,140204377366732),(886,7674624745369370738828),(887,169881056821280),(888,123155772080161),(890,4685968444562810036279),(891,3318031),(892,3468379737510031573012),(893,3547409),(895,6247244631740855176926266120110086),(896,25994340335139282386731012),(899,9371909852130196578344),(901,3514649),(902,3547417),(903,3219739),(905,101717107875892),(906,3318043),(907,3350811),(908,3416349),(909,25692182568136027200978956),(910,3514653),(911,3547421),(913,3252517),(914,107598235323386772274356229),(915,9408843893572164190248),(920,3449129),(921,3481897),(923,3547433),(924,262462330902642123870004674578),(925,126035017979635242799349786),(926,1126024165952250003),(927,14352044320389790793794),(928,1819512527466643500),(929,1842030525603495980),(930,14499618272979467206722),(931,14794766178158820032578),(935,14942340130748496445506),(936,15237560095721782919194),(938,841825221755424061253048385540),(939,562996686222671901),(942,1843284),(943,115457101795687044351639596),(945,3137847),(948,3547447),(949,1878068121400131634),(950,1153051260938985617),(951,1139547059999326365),(952,4686022485557973057568),(953,17613609726801645310645872814238875652),(957,208919893893245),(959,3547457),(960,1153060606787821713),(962,3252551),(963,1535760461839237140),(964,3099395315889445421062),(966,3252585),(967,3318087),(968,3763487110841554223108),(969,209460992016416),(970,80273342496875),(971,14610298737421724516418),(972,756685010740740136),(973,1026900988382969956),(974,954843394345042004),(975,32039854998555396720312336),(977,8523413684433464918150),(980,2941269),(981,1261054627055542277),(983,140203706269883),(985,436893148481191968),(987,4686035998007800537158),(989,3449189),(991,1134987379439861884),(992,1143994578694602878),(993,37783433336941040001228877),(994,963850593599782998),(995,819735405523927094),(996,38387896201690915220488221),(999,1396172513025081391),(1000,3514721),(1001,1035908187637710950),(1004,421967749342159459622661963987299036446724),(1005,208915598770267),(1006,3481957),(1007,37783433323421443952320580),(1009,1040455769877504071),(1011,314473646274736963223181312038),(1012,3481959),(1016,1008886589873487968),(1018,1842020080779714564),(1022,810728206269186100),(1025,657604719426961424),(1026,1860053722890649650),(1027,1261030437799772167),(1028,633888171119747713485277249686),(1029,126034354072493372836585513),(1030,1157562007659970644),(1031,136901412257846),(1032,1040432131183337622),(1033,136354073264332),(1035,1139547610896007344),(1036,1040455772025577641),(1038,186923084324932),(1041,8117553784115428565140),(1042,1950113068638199830),(1047,85771570913308),(1048,855784546662424726),(1051,631416521838774197975761789078),(1059,1121476580557750356),(1062,1139536613564719249),(1064,9408969982265559056532),(1068,1148557007630278818),(1070,1441220606745362485),(1077,140754602811568),(1079,6789217066326523355284),(1080,8227684753872775282708),(1081,140754199961769),(1085,140204444541154),(1087,828762948898046100),(1089,3210116319877456437268),(1090,633902377916805748973685366957),(1091,32040223973969267557703684),(1092,1121500773102297223),(1094,279256164393467924),(1096,6789217063577542893701),(1101,824258248953725061),(1113,1031444175261311141),(1117,32040297760945562395926534),(1124,1491011),(1125,250089580634849888059726635013),(1132,1117016417277452492),(1139,1071983720276615337),(1142,9334984841538728763528),(1143,572010484829167671),(1144,846777897163571333),(1145,262474118076930293647676858374),(1146,1747442840008957956),(1147,1116979029653635204),(1149,136349240836228),(1151,115461676867485035196833886),(1153,436895897662758934),(1159,1819524075560099884),(1167,15385147574503235821645),(1174,114860939934220948024557600),(1180,119989097627488584571437060),(1192,13208337187768711503919),(1194,1441205211233591313),(1198,56494340003890612084253989675800248324),(1199,76473782579684614330622005),(1200,2892057),(1201,855785096552554646),(1202,6936804533563372576901),(1203,1720444885033271358),(1204,1540282755446382614),(1205,186923755413509),(1206,1720444882952806462),(1207,3416421),(1209,3468379737510031573000),(1210,1387155418501308469),(1211,1387155418501275701),(1212,3383639),(1213,3383607),(1214,1265545583842869270),(1215,2287643992258695577620),(1216,3136225745947647541270),(1217,3416445),(1218,4612172460518827065376),(1219,4686036004055785652256),(1220,37783433323428041827393568),(1221,2287666510258040504352),(1222,130857387319462),(1223,1261055728110796820),(1224,1265563178176782358),(1227,846844077627690166491336065044),(1228,1139511872942481555),(1229,1396149973036736534),(1230,1153061709319676109),(1231,186922815889428),(1232,3383679),(1233,38388007008281438160666684),(1234,6936791011218812985484),(1235,1387141674136125469),(1236,169330361147421),(1237,1148557009912430812),(1239,12080283700),(1240,2892061),(1241,7563957791726800871560),(1242,9408839381174900383916),(1244,311992929939422362203222278210),(1245,101166412513425),(1246,228699895136264),(1248,9445881510652762488994),(1249,3121461),(1250,7932847631706153353351),(1251,1135007721545826428),(1252,1400652473018236948),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1256,8523427187535832825991),(1257,139103590695125),(1258,3579091736498885148704),(1259,176478126587936),(1260,124258908332187),(1261,210474592166844174227206209548),(1262,115465033918161135642271766),(1265,28412966863738020437475350),(1266,226505905651744),(1267,824256600089084054),(1268,2287643989510319243286),(1269,21460868448531279285133316),(1270,136904298651817),(1271,1860020734655873062),(1272,1387155418165714980),(1273,1153060608197492924),(1275,262470492037476332793191841836),(1276,1148557008570138820),(1277,1148549309102653602),(1278,846777897163399315),(1279,959370087072440467),(1280,968383332164452484),(1281,9150287691929185067090),(1282,176480005865532),(1283,382843353869484040),(1285,1950105370647330821),(1286,1157552110176641159),(1287,3416373),(1288,1153060606586618013),(1289,1441184868859117585),(1291,1139547607137681576),(1292,25692699239112873404039188),(1295,1071983718196240553),(1298,3137857),(1299,210560637861920),(1300,3514709),(1301,140204713124024),(1302,140754199945385),(1303,101166412488840),(1304,1130524467044843668),(1305,3383655),(1306,572010485097414688),(1307,436895897662758920),(1308,1387199398496583700),(1309,1531270607113969684),(1310,1121499673590669445),(1312,1144045712428294318),(1313,1153052360450875589),(1317,115465033918152339079282710),(1318,1540278906014556182),(1319,1012738319093439253098075930628),(1320,3121509),(1322,3449113),(1323,2629913),(1324,1400667318371532822),(1325,1396185707164614694),(1326,4685743240939793858592),(1327,1153061709319626942),(1328,572025876314030112),(1329,828762948696006679),(1330,2629929),(1331,125909249728676),(1332,1017933926403367090),(1333,572025876179771424),(1334,1387154318989631508),(1335,274854729019115366590001463342),(1336,3449175),(1337,1724930340168548422),(1338,1153061709319880926),(1339,631418941572030871145016434838),(1340,115465033918169381509677135),(1341,208923115102330),(1342,1139514621721690274),(1343,4612235510914549776416),(1344,4612235510913610252320),(1345,1387141674270367780),(1346,1017933926738911410),(1348,828762948898160788),(1350,4685720720192743718944),(1351,139102919516317),(1352,1441221703438303264),(1353,1531279404348096589),(1354,1139514621251829917),(1355,4686022487209387999264),(1357,38386973832974678278537236),(1358,140753327726768),(1359,1711436586065690677),(1360,9445881514500113580177),(1362,141304224743520),(1364,3514711),(1365,231997674965759239698600960166171356478977818618920978),(1366,1860038328989663302),(1367,89464348029142593159110694),(1368,77078245444448234050519202),(1369,1139534965237235890),(1371,130855843790957),(1372,436900845062684704),(1373,1387177408264028180),(1375,563017030140674077),(1376,2287666510258040471572),(1377,140753461969069),(1378,188572754493472),(1379,9445868003702574022860),(1381,9187550532427432124542),(1382,1148555905367113890),(1383,136903559659604),(1384,1445724208050831420),(1385,9408979025199009005736),(1386,1261061224729329681),(1387,3468379737511575330854),(1388,136901412159542),(1389,1261037034869424133),(1390,53803323994527483543601180),(1391,13208945174268498165798),(1392,139654687866964),(1393,5152355998587603587604857382764564),(1394,1787965337157812228),(1397,193528073035808),(1398,187475122143340),(1399,69219341839917903522734100),(1400,14021056788617746677780),(1401,844312890225939258126272790548),(1402,4685909891720340357152),(1403,186922681393172),(1404,391859898973077524),(1405,8389304373),(1407,9445868003702573760684),(1409,628949706858838328565045657620),(1410,680090278480314388),(1411,1261038134985228295),(1412,1261061224729313297),(1413,15385147574503101579341),(1414,76473265944715673285705885),(1415,186926976639044),(1416,846777897297813668),(1417,1153061709319880894),(1420,8449437548707872874653),(1421,1121496924677243028),(1423,1153061709319749822),(1424,810740300292726824),(1425,1783483730447679532),(1426,4686035991410394767380),(1427,140754199961781),(1429,851279847053607069),(1430,176480005750844),(1431,886396504000112941366606348311),(1432,1878069769795043388),(1433,141303955308668),(1434,175930249445405),(1435,1148538865957093533),(1436,2531609),(1437,572010484829167636),(1438,10957834409676634619940),(1439,314470321470415540720478142508),(1440,828761849185280148),(1441,1387155418031472676),(1442,71333560125763489279221905),(1443,1860056471401062438),(1444,1121499673590669476),(1447,154487893917728),(1448,1121500773102297238),(1451,2287643984012358369288),(1453,1265558230038773780),(1454,154487088627732),(1455,153938137628680),(1456,2810165),(1457,31433842382079912250097672),(1459,14508622639546173476732936),(1460,193520556818461),(1461,26297162157928486757777430),(1463,846811137941312940441556729943),(1464,1148555359906676919),(1465,1035950524204638342),(1466,382851050450894868),(1467,1148554806459539606),(1469,1148555359906652350),(1470,140203706245310),(1471,3579091736499086163988),(1472,819740899793092629),(1473,186922815889437),(1474,7674638264415596716168),(1475,8523251547150365376687),(1476,16711950520),(1477,127008962560166),(1478,423386199433068564),(1480,3136315805293730758664),(1481,257522661627167870579594543126),(1483,1540347076876484630),(1486,1787965339640979460),(1487,257522056684620191652565516308),(1488,1071983720276615343),(1489,13208765030283403345958),(1490,846777897163235461),(1492,1153060609606852796),(1493,1035945576267300947),(1494,1153060609606852828),(1495,1153061708313157822),(1496,1022420481855627428),(1497,1022418282630906004),(1499,8523224525002509566087),(1501,1153047412648550576),(1502,8449437547608159715461),(1503,1076461478293684399),(1504,828762948898250902),(1505,1540298698834763798),(1507,38387453479833145385943057),(1508,77075810226509984157679766),(1509,8301827554674377588872),(1510,66497856797758229383905413),(1511,136349105922089),(1512,208915733127228),(1513,4686036005155297280032),(1514,6494006103054195196039),(1515,828762948495523990),(1516,116558702747783),(1517,140204712976574),(1518,15369781453),(1519,130857387729094),(1520,1720444885033402430),(1521,1135007172124975158),(1522,9445881505702812680354),(1523,3579091736498884837398),(1524,93701196901639459355156502),(1525,9445881505701738938530),(1527,64079746868077093224218708),(1528,1270064574820999191),(1529,1261025489796005893),(1530,13208364209366676987945),(1531,8523220015354763034774),(1532,9187518980837935956118),(1533,16644784337),(1535,1153060608197230779),(1536,15503843494),(1537,4538335942979289874454),(1538,1711436586065633357),(1539,210562987048992),(1540,1585336894333083680),(1542,170428463505427),(1543,38386973864499874327953428),(1544,37782510954693659118010390),(1545,1396161518378606614),(1546,633901773195591988878479999133),(1547,207993875794555023565875363844),(1548,4686035998008270110752),(1549,14094708658021262041135),(1550,11437229051169969717255),(1552,7674638256169058181253),(1553,13023973324872827199510),(1554,208924121587772),(1555,25502392427),(1557,25502392379),(1558,1819512527802261548),(1559,16644759636),(1560,1720444884831576111),(1561,127008961519655),(1565,1639378441399271473),(1566,140204713033950),(1567,1153061709319749815),(1568,1396146124343336982),(1569,14020966716623521423392),(1570,15385147564608570695757),(1571,1148547662855405744),(1572,15237433991081509568534),(1573,62870636653085369849487496),(1574,1261054627659644933),(1575,841831266974903526344485814276),(1576,990912328840544404),(1578,13134568226422474448964),(1581,140203236540631),(1582,115465402853049207104331808),(1583,1441221708136013856),(1584,207993875794555024665588318212),(1585,108312969494662),(1587,125909249466541),(1588,1148555359436914878),(1590,140204712886460),(1593,4686035998008270094368),(1595,140203236311206),(1596,68916594074378699415814276),(1598,968378385771675814),(1599,981897982156251301),(1600,1121527164602957921),(1601,129757876101284),(1603,4624914339080907636745215457599633),(1604,1148554809681100897),(1605,932341890627543180),(1606,8043748802220791185540),(1607,14021056788617746849869),(1608,269902968788186869195566759980),(1609,1837529677708247086),(1610,77380587633858429014261917),(1611,17114800312),(1612,9334908288592877338781),(1614,9445881514501657575622),(1615,1819512527466668073),(1617,127008761110703),(1618,140204712566957),(1619,981902380337037398),(1620,936844940499099788),(1621,9150521906049991196817),(1623,77380661294716892325626013),(1624,4612235516959716245536),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1627,129757876101316),(1628,4685909895568832315421),(1629,188022327394323),(1630,2150190453584401461496005454520324),(1631,6457112614906776092808),(1633,1148536114828992693),(1635,140203236565207),(1636,7859128219301800099880),(1637,4685909891720541560854),(1638,1130504673687797908),(1639,8523395679381877997718),(1640,7674633752568625479820),(1641,4685743240939995267094),(1642,4611965271843002359830),(1643,66498779337645340180627590),(1644,208924054626412),(1645,563009331076136992),(1647,1387212592636002324),(1648,3579091735399373209620),(1649,229253879316509),(1650,1148557009912176828),(1651,1040457421293019271),(1652,16980582584),(1653,1720444885033402462),(1654,69520245219352135872135336),(1655,136348636086288),(1656,140754603163823),(1657,1040432681274720431),(1658,64382089111547529435299997),(1659,1121527164602982497),(1660,103064911087296948547690516),(1661,26297272770837834287464468),(1662,1035925232349929606),(1663,140753327890608),(1664,8449437547608159789189),(1665,436899197472735254),(1666,1711543788650209312),(1667,1540278906820018231),(1668,1126026915805282482),(1669,1387141674270367764),(1670,193520556703773),(1671,1261037034869596182),(1672,153938137628692),(1673,186922681532445),(1674,12655038445049581330454),(1675,1121523315975774305),(1676,4685909891720541290516),(1678,140754602934447),(1679,1010197459362780702218998349890),(1680,572025876313800733),(1682,140203236540623),(1683,1153061709118496990),(1684,1153061707440578750),(1686,8449626707038980866180),(1687,1153061708313141438),(1688,140754602811582),(1689,9335178530960543547549),(1691,17114833071),(1693,1148557009912316094),(1694,176477321068573),(1695,2287666511357552099350),(1696,37781219506949421613187094),(1697,170979897286676),(1698,1720444884832075831),(1699,761199607497760904),(1700,139103590695076),(1701,1396185707164614678),(1702,1396185707164639254),(1703,1148555910400819431),(1704,8707894651363075236021),(1706,126037158072189611890327607),(1707,1153045214564941984),(1708,9445804952206936891567),(1709,127008962543780),(1710,153933574225940),(1711,1400686560898859058),(1712,1396185709312139317),(1713,208915598770229),(1714,1387177408264028196),(1716,140203236532407),(1717,9335174028460092154001),(1719,1153051260871901359),(1720,1441205211233746973),(1722,1441185969176051741),(1723,1148518522240155798),(1724,1139536614907412668),(1725,140204712960220),(1726,169876023050248),(1727,98967322140813),(1729,1031424932129874068),(1730,828755251310133381),(1731,1711436586065633325),(1732,851279296895164548),(1733,1153061709118423223),(1734,981901280825409620),(1735,9408654726442077364369),(1736,9408654724793481052317),(1737,633901773380108981306104496285),(1738,127005942472873),(1739,887308094182588581),(1741,9335174023513095176360),(1742,959366236768223379),(1744,1860038328989499447),(1745,77380587633858430155210914),(1746,1261030437799755793),(1747,1711437685778194461),(1749,115465033918153988346667030),(1750,7748752081750438496603893685411872),(1752,136351858475049),(1755,1400689311288770615),(1756,1130525566690705558),(1757,77077802650529023699435670),(1758,69219341839931097863897173),(1759,14093884498193632993367),(1760,9224227824150620070045),(1761,1013406683718885509),(1763,3468379745756368781332),(1764,562996686692442132),(1765,1540282755446358035),(1766,990909030104359060),(1767,999919528229519510),(1769,1396163716931960851),(1770,6004316231099598000573751083728900),(1771,1148555359436914863),(1772,1148557009912447198),(1773,9445746397714998100125),(1774,208915598884909),(1776,2576128491667288936085707345477676),(1777,1022438075987951764),(1778,139104932520105),(1779,252559716987521837668862312452),(1780,2251607453362558651177463149805572),(1781,262463237744553761983627837444),(1782,2150158271677774314969489413120046),(1783,8412679160296561352741),(1785,76775497444674020832575662),(1786,130855843766437),(1787,19948751844240868136501252),(1788,38386973832974676936359956),(1789,837764099563708551),(1792,3468379745757912367133),(1793,1008926177124515936),(1794,140754468847821),(1795,262470492037476332790507159556),(1796,122113314174699270299787296),(1797,1022632168259496368033604354070),(1798,1072180899670766655730818007062),(1799,11363649242107862130708),(1800,828759099802173573),(1802,116558701961237),(1803,846777347407683748),(1804,119687567288493311217205314),(1805,125909249466501),(1807,8117526774614708363397),(1808,1022421581635739802),(1809,1396163717401862197),(1812,1153061707440685213),(1813,208915598770235),(1815,5132068671078403787905528015323292),(1818,3689691126247949647876),(1819,1387137824704405524),(1820,10773132750418941878293),(1821,13134550210374361653293),(1823,114861382656092463096954956),(1824,1153061709118447799),(1825,1031432627436011654),(1826,1387164214124453908),(1827,1153061709319823535),(1828,936844940499099784),(1829,1265544484197007380),(1831,1022421581300023446),(1832,1040455772025577607),(1833,139103590449316),(1834,1035923583082487951),(1836,104465954168995),(1837,140203236565158),(1839,98530332310453589293457414),(1841,981897982156111924),(1842,855785096552431751),(1844,981897982156128310),(1845,1139548159443697837),(1846,1135026966690889852),(1847,1153061707440324783),(1848,125909249400996),(1850,981897982156013608),(1851,9445881521098122952866),(1852,9408979010358152175778),(1857,9445872513898667016349),(1858,14020912673427993042980),(1859,1819512527668027438),(1860,756690507694317608),(1861,1008905279020638229),(1868,1261025489326317575),(1869,102266461036706),(1870,1148522920018280610),(1871,626464157218677832465591206033),(1872,1031427681043259561),(1873,105015642783906),(1876,1148541065248735328),(1882,855785096552456327),(1883,255044968012293734397450125334),(1886,8523224525001905684630),(1887,1139548706112372898),(1889,1008906931979452512),(1890,1842018981268070406),(1891,1878056575655624781),(1894,6789226070776596316262),(1895,139105067114692),(1897,100616253898804),(1898,136351724003460),(1901,136349911523349),(1903,1148557009911980201),(1904,1121497474365636660),(1905,1720444885033271343),(1907,1144000075715485717),(1911,828762948696924326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241a3fbc90f0791 0x219e488884989fe 0xe6633886b90731 0x160436285f105e1) (w 0x274a451c04710ef 0x230600189110b02 0xdae2f8836b1af1 0x11e02388a31181)) (q (w 0x18fa451c9610271 0x187435b48c1894e 0x231a475c3bb11c7 0x250e1cf83bb1aea) (w 0x25363478a951cd5 0x25860df81bd0675 0x1e424b8c2e5067d 0x2584347499388e2))) (q (q (w 0x20408481728d1f 0x26b62378790932b 0x5340bf84950181 0x155c04d819082ff) (w 0x155e2c08a66892b 0x26de0018de51221 0xc1c4b8c39f12e1 0x217c141837b1572)) (q (w 0x3af24dfc21310e6 0xf224e9c345145e 0x274c4af830712e2 0x1dfc386813f00be) (w 0x3b3475e49718426 0x25624e9c5ab068a 0x15144e9881311d6 0x25c43ea85730a7a)))) (q (q (q (w 0x44c4df868b0d22 0x14cc0d1852f0a3e 0xa0e43982828d23 0x238e4ac894311c5) (w 0x1a2c27e885f1026 0x15cc29e85450506 0x1c2c386877d0faa 0x14bc0d186910272)) (q (w 0x7c2348c5330a3e 0x7c61298e11052e 0x1b6c0e885f11275 0x17e413a829f1d0e) (w 0xbe434d8309060e 0x252c19f83c305ca 0x28e20e8c88b11f2 0x2240ee829d0c9a))) (q (q (w 0x11ec414881314e2 0x19cc40c85c90d4a 0x1a6c42f86510cc6 0xd6c2fc8e9b06f6) (w 0x3a8c1d889590a8a 0x46c0e8839f0776 0x222c1098113022e 0x15140e241d18346)) (q (w 0x1c341c681dd92b2 0x13f40d181d10272 0x74602389b70d22 0x1a4628f852f1025) (w 0x35dc1cf835b12b1 0xb94326863d067e 0xad413a463d860e 0x15141c689588d4b))))) (q (q (q (q (w 0x13f40d182130c7a 0x11c4db81d106da 0xe360d1857283a3 0x44c68842838506) (w 0x1514471463d93a6 0x1a442b9885f0a7a 0x952345c5330d16 0x238e10982970522)) (q (w 0x1a6c147829304a9 0x375c17c827511c6 0x15144ac86711aee 0x44c34581c50a7a) (w 0x68c09f813900be 0x1ddc141863d1116 0x283c374870b0fa2 0x26dc10981d10eb6))) (q (q (w 0x13f449741d1808e 0x11c4db81d10507 0x27720e8c003135e 0x17344bc89a10c0a) (w 0x1b9c2ba83fd0f96 0xc56c463d8a8a 0x21ca0e8c1d111b6 0x1a2e001866b0d8e)) (q (w 0x1a2c46d84fb1199 0x11e023800303a2 0x18142e6898d16dd 0x19144b686a1073e) (w 0x26844bc85450a26 0x1494296885283a3 0x14b602187908a27 0x5fe04081a902fd)))) (q (q (q (w 0x1a2e1b8837f0e81 0x19c435e85590cdd 0x1af616584148cdf 0xcda471c2e9060d) (w 0x18141cf85cf0cb2 0x13ac4ee896d07fa 0x173e4bc89a109ce 0x110462484c913b9)) (q (w 0x446081811091d7 0x4443f882151a8d 0xc241b681c3132a 0x215c5078533060e) (w 0x34446ae8761107a 0x4ec02f82e71a9a 0x44608e8139032a 0x250e445866f12b1))) (q (q (w 0x13ec43a866f1229 0xc6ae85131286 0x149427d89428a27 0x245436380ca89f7) (w 0x388c1cf84fb1222 0x474289870312f6 0x14cc1cc40cb8006 0x24bc483887d1266)) (q (w 0x4746ae8d1110ae 0xe6c67243998006 0x34ec52f855f1c06 0xf3a1cdc9330d72) (w 0x13ee1bc830b04f2 0xc3ae8111120d 0x47409c819f1a22 0x32c1cc4111808e)))))) (q (q (q (q (q (w 0x2562088c0470222 0x3534711839f17b6 0x4441ccc70312f6 0x15ea289c047023a) (w 0x149608e8d4d0006 0x68c29281ed1a75 0xe7c06585130736 0x25ec3ea8e231a9a)) (q (w 0x1c14381870d141e 0x11c173811d0222 0x25e44d088ea8197 0x26ba088c545023a) (w 0x19aa065c0030196 0xe64688439b8006 0xe6608e839b125e 0x24521cdc0030c71))) (q (q (w 0x25ec6a684fd15a6 0x4741cd8d110e06 0x11c18e839909fe 0x285a1ccc0030196) (w 0x32c1cc88c3063a 0x14cc64a4047808e 0x83c0b0884e8197 0x20621ccc1bd0426)) (q (w 0xe6e32886531b9a 0x584651841b1bc5 0xf62289c533182a 0xfdc2218011002a) (w 0x8640b043f787f2 0x7c616b81f087f3 0x364c0b083990be2 0x21b4427834b0a66)))) (q (q (q (w 0x222c289885e8733 0x11c07780e50732 0xfe60de83f88733 0x58430a898d19e5) (w 0x222c42f853307f2 0x3bc1cc834f11b6 0xe660018911008e 0xe621fcc0590679)) (q (w 0x189434d4513954a 0x22c2e48525952a 0x1732337c6530cae 0xe6c20d81b50a4a) (w 0x217c299866f09be 0x39446d82131116 0xe6e001891101de 0x1e42292c90f0829))) (q (q (w 0x1c34238813d00c6 0x26840ee84eb13ba 0x68c2a2869f12f2 0x7760d1854513ca) (w 0x194c34685bd09bd 0xe5c4a682890ca2 0x222c34782650bf2 0x22a40ee81130a66)) (q (w 0x3bc07285ab10be 0xe6c46d80e901e6 0x144c1cd834f1222 0x77602380030732) (w 0x230a1ccc11b100d 0x12e428c41dd83ba 0x7c21cdc5330ce6 0x146c0b08d93041e))))) (q (q (q (q (w 0x4746d541f18d92 0x19cc46c83e88a27 0xc141b686991422 0x22a41b5893b0396) (w 0x144c49786c903e2 0x1da45078aa9105a 0x14cc6a687610ece 0x3bc445891110be)) (q (w 0x230c08e800305ce 0x77418e80470696 0x7c62a289e483bb 0x219a1a5c4fd03b9) (w 0x2a542c3436b8006 0x17bc10c832f0666 0x1b1467489a103a2 0x68c4f2854503ba))) (q (q (w 0x21d4429836b0a8a 0x3bc001834b119a 0x1d8c525432f808e 0x15141d38d4d1a2a) (w 0xc42481dc86d7 0xcbc08e836b0696 0xcbe7418d8c83bb 0xf3c1e483a3193d)) (q (w 0x77400189ae8697 0x19c472380ca83bb 0x53e0a780148197 0x14b21f4c3fd172d) (w 0x146627384e90a86 0x32a28dc3eb09bd 0x222c4ac885f0d76 0x244402380ef03ba)))) (q (q (q (w 0x14b627e80cb8006 0x18742c3c5671bb1 0x2a54672832e8b7b 0x19c443a8e470b7a) (w 0x14b448a88530d72 0x11c07781dd0006 0x14bc73140478196 0x33c46d1855f0ace)) (q (w 0x21a435d8bdb1a4e 0x231c00188b50ce2 0x3a7a065c04703ba 0xbac36d41dd834e) (w 0x1a9c3f184e4865f 0x254060452d92da 0x16f60908c1c8183 0x9ca2f7c7431925))) (q (q (w 0xbac3c4466f85ce 0x2ce468542eb8616 0x3bc371468f8272 0xb9c08e86a78332) (w 0x283c4bc89968d8f 0x1b2609c87050e06 0x2b52371c2c7155d 0x12e432e475d823a)) (q (w 0x1e260df81c10886 0x1b222c3c6170b0d 0x392c09f47e381de 0xb9c1bd86a6900f) (w 0xc9c32480908d4f 0x21ec440409196d6 0x193404848678382 0x153c693409180fa))))))) (q (q (q (q (q (q (w 0x22062b38d1c8a9f 0x9d246cc11d0d1d 0x19d43168e9b1ade 0x242316c5f10ca2) (w 0x23ae0fe8091823a 0x35424a1c9c91c45 0x33a44f98d9b0ca2 0xf724a6c5f1175a)) (q (w 0x18646b5496d8886 0x34c44408e9c92e3 0x26363458e089103 0xe944cbc2c90799) (w 0xfcc70f498d931a 0x265e1d48996936f 0x263a4dfc2d904e9 0xbac40549c98332))) (q (q (w 0x1fd2139c1cb04e6 0x19c5f942eb80ce 0x277e0338ada93a7 0x26844bc8dad0ae9) (w 0xdfc16683ce93c3 0xff4271832a93cb 0x47e08f89388657 0x343a49cc04115c9)) (q (w 0x3a436e49f3823a 0x1aec24e49f581e6 0x1cae3c7872a893b 0x292a29cc1250a71) (w 0x2a823c7c9791342 0x91419f4a09894e 0x337a50ac6590572 0x19446f1869b01ca)))) (q (q (q (w 0x6ec0e08a66942f 0x287625c8b369437 0x17fa510c129067d 0x12640054a2381d2) (w 0x12d46e54a2f891e 0x288610d8a209473 0xdaa216c99d0859 0x1b643a4436b823a)) (q (w 0x100c4b94a3f85a6 0x2f0a522c11b00c6 0x151408e81671a2a 0x291e10b88fa82cf) (w 0x252c524c4f71239 0x294e51286a29497 0xce252fc61317bd 0x2a2e1cf8a87825a))) (q (q (w 0x4e254cca6d0995 0x188c6fa4aa381ee 0x2a9613284310932 0x24c23b9c1f50ee5) (w 0x260c3444aa78d96 0x1146228807e955f 0x1f9e1d682030fcd 0x7060df81c10cb9)) (q (w 0x22da02dc05b067d 0x383a55ac8b50006 0x2af650789cf15ee 0xc6c64ac98e0a) (w 0x842684ad3994e 0x1f5438680f5027e 0x287256dc7cd139e 0x7409c4a1d8a42))))) (q (q (q (q (w 0x100c048401d827a 0xdcc6f04091840a 0x2bc2ba4ae78702 0x368438187cb027a) (w 0x24e409e4ae9823a 0x1c346068329003a 0x10bc0c387d50ed2 0x2c8c3a18ae90a86)) (q (w 0xf341c083730596 0x24e608e8d030792 0x4f40c380411c0d 0x30341948543003a) (w 0x25ec6d08a550fa2 0x24e43ba87790efa 0x2c8a49cc11d1a06 0x322574cd051856))) (q (q (w 0x313a57bc4a705be 0x25ac09c813f007e 0x102e2058a5e95fb 0x5960b2835f0739) (w 0x132c01f802107ad 0xd7e09c813f09a2 0x23321cec2cb0f3d 0x245252fc8cf0006)) (q (w 0x67c5094b01992e 0x44c072887e962b 0x37ca58bc13d027e 0x250a229c43108a6) (w 0xa444f494385ce 0x256a594c8b7163b 0x14742214b379912 0x2d2e2f88c828887)))) (q (q (q (w 0x1e22221c52b0885 0x1aec5d447898cee 0x12046dd4b4d8ce2 0x132a240c19108fa) (w 0x270c6d34b538962 0x21a400b83189387 0x10ec21a878896ab 0x16ec11885b88f13)) (q (w 0x16e65b08d068463 0xdb41be838316a9 0x6fe0dd800f037e 0x36925aac12d1aed) (w 0x4b402b4b59833e 0x2d961c08c2c96c3 0x34425b6c2e71a81 0x1b6a5b7c7670e16))) (q (q (w 0x5a25bcc0eb01ea 0xbcc32e4b8f8106 0x2e5e32284e8972b 0x2e661a0821104a1) (w 0x1b4a5cdc49b084d 0x254407646d381d2 0x1b406040ed8afe 0x12b42dc8976974f)) (q (w 0x2ed64c18e848b73 0x2ee63ea87cd0dd2 0x2ed20d2c1a51425 0x17441164a13941e) (w 0x72c3254bb58afe 0x14e419d4bc381d2 0xa3414b8476978b 0x13f44ac447784ca)))))) (q (q (q (q (q (w 0x2a0c59c813c97b7 0x17cc2d04b39823a 0x262e1be898a97db 0x2a5f9c6cd0c6d) (w 0xc2a5fec5310a42 0x1dca605c0ef070e 0x3a641694c1586ea 0x1b9436d874b0236)) (q (w 0xf3c1e482a30e82 0xf2415183ae983b 0x11ac2454c1f879e 0xf3a614c5770ae6) (w 0x1b6a0cdc3830336 0x113c71a4c3581d2 0x13440698063186f 0x4e44e9813f02b6))) (q (q (w 0x3c4385871d1452 0x16045658bde9873 0x314e16484149597 0x8ea62bce3f0d01) (w 0x1a0471a858f0b12 0x12b42638983123e 0x163471a458f939e 0x4d4222823f0472)) (q (w 0x157c2b389691cc6 0x163c33186b30a7a 0xea41cf82a7118e 0x1cdc4bc8ae9079a) (w 0x68c3ea87cb0efe 0x2de464f80eb098e 0x22c44e784ad0996 0x4d64c18c2b117e)))) (q (q (q (w 0x15dc2b98c8f1c31 0x13dc45b8399026a 0x22fc458834f0cbe 0x273c0d18c4d044e) (w 0xea477041359306 0xe043bf8b23079a 0x38642b982250faa 0x22fc5bc8c9f0346)) (q (w 0x3ac57289831856 0x22c44e784ad0996 0x2c2c3328ee08b1b 0x3ac57281350b1a) (w 0x140425683990996 0x15ac26288b1116e 0x4d64e781a3189a 0x31ca2c6c5fb1539))) (q (q (w 0x1024005458f8a8a 0x2cb40cd4409991a 0x316627b8ab4953b 0x9d2632c3bb115d) (w 0x131462c4c6b8582 0x141104c59918a 0x316662c89ae98df 0x31aa250c4a11951)) (q (w 0xd74320863f0532 0x31c65d78c8098d7 0x31ce4108e0d1029 0x2eea63ac2ed0ee5) (w 0x121c2b74c7b8932 0x32162f98cb68adf 0x3192451c8a30aed 0x68c49c4c65823a))))) (q (q (q (q (w 0x32362fa8cb69273 0x1192649c459084d 0x30f21f7c3ef010e 0x2d822b0c6170ac2) (w 0x1aec4ce4b61834e 0x368c1608a74933b 0x1aec53ac6710d66 0x27ee4fd8ab0987b)) (q (w 0x1ba407d8a6d0ad1 0x15a63e689cf0faa 0x2782369c0f30da5 0xa3c35249e18a8a) (w 0x224458d428f86ba 0xd060ef82130682 0x2152352c49b174d 0x6740dc489181de))) (q (q (w 0x29b601083e68373 0x13ac27286490091 0x3942024ca3312f2 0x16046334ba78826) (w 0x29a62608a68992b 0xbcc18a83330dbd 0x2e84160833e8dbf 0x2f7400a42c18432)) (q (w 0x16042e5847b88f6 0xcc418a4ba18982 0x5264dc2f306ba 0x16942d1845b0d1a) (w 0x130c4b1830d1943 0x12fc25d86530b02 0x172206ec4c101ba 0x36406e8c9b1742)))) (q (q (q (w 0x11ec2e440d98b02 0x36432e867b0b96 0x328206ec58105e6 0x1b7c06a8963061e) (w 0xd8433d836501ba 0x160406c865d13b2 0xe0c42940d985e6 0x864633827481bb)) (q (w 0x86606c80130b02 0xcec13a830f1ce1 0x4c17980d50582 0x8662c0821901b2) (w 0x79c2d182990631 0x9d409282c086c3 0x4c06c821906c2 0x2e9a06cc2f30b02))) (q (q (w 0x6ec5a542198b02 0x386c1ed42c1911e 0x17242e381bd0436 0x23ea0dec0d90b02) (w 0xf642d08625164e 0x6f406c85810432 0x222a06cc5811c36 0x6ec2d18625164e)) (q (w 0x3662c081bd01b2 0xea0ddc4bd1565 0xe4c18c403b820e 0xb241d741bd83ce) (w 0x2274001889e8433 0x1d5c07d8dc886c3 0xd961fb85a081f7 0x11ee48880031241)))))))) (q (q (q (q (q (q (q (w 0xd3a25fc4af0a15 0x130619f833d05e6 0x66a261c2f906cd 0xfc4646419b85a2) (w 0xa8c22489f68a17 0x30ac1e783c90d12 0x1cac10446df9a0a 0xe64572472b880e)) (q (w 0x824193475793a6 0x9fc3414209864a 0x133213fc381078e 0x296419447878f0e) (w 0x63a4ecc4ad023a 0x15647544a598296 0x114614584509567 0xe3a0d5c1ab0929))) (q (q (w 0x754316438f83aa 0x12062b38480892b 0x3ea316c28f18d5 0x12c39540fb870e) (w 0x17be2ec85ee8e57 0x15a13dc2e704f5 0x116c2294057834e 0x1b4616886d088a7)) (q (w 0x192a136c2d104d9 0x97c1ce464b81d2 0xe761c18a9c84bf 0x9ca54ec0f115f1) (w 0x97c6f64273941e 0x2ba66138ae884bf 0x235a36fcc270dbd 0x176e2ee85db1aaa)))) (q (q (q (w 0x32122eec0f71189 0x19dc2a74af987da 0xecc5f2454f8d86 0x31ae1c080c49743) (w 0x1a12521ca43158d 0xc4844ac78cce 0x4647624c859232 0x326e09f813d191b)) (q (w 0x119604485fb08c9 0x32860d1811d17cd 0x16924d3c387134d 0x2143524cad87ea) (w 0x19c07a89bc8d4b 0x26f645d8791123e 0x260c48f827f13ed 0x341c3de87b50efe))) (q (q (w 0x7d40fe81fb137a 0x9bc194854b0a92 0x26f608e84ad074e 0x327c7048b650799) (w 0x1dfc1cc898f16f2 0x3d409d4b658e1a 0x9fc3b94cc180ce 0xbbc1768647063e)) (q (w 0x33162548cd08ee7 0xe9c19287730651 0x2d8a3b9c31d1192 0x9ea5b1c069033e) (w 0x1d845078e0f01e6 0x9ee3b287e90e66 0x21fc7518b1917b1 0x258c5e0833b0442))))) (q (q (q (q (w 0x364179888f0226 0x33761a1887e99a3 0x286266fc0e50bba 0x1dfc1144a19973e) (w 0x1f544f042298ed2 0x2bda5cfc7030e1a 0x12b454d4af78106 0x339627f89569537)) (q (w 0x3e607c8447110d 0x221630888850765 0x1da4194823316bd 0x36844b487030f7a) (w 0xe7c44288dd023a 0x3224308853d18e2 0x24c44478b33192e 0x1a7c455895719ca))) (q (q (w 0x1a45048842910b 0x24c40d1888f16ae 0x23740fe811d19ca 0x39b25afc957164e) (w 0x194428a8d3117ba 0x2d7c1cf86b50d62 0x31ec1468d908a2b 0x380473688610b7e)) (q (w 0x2d7e447853d0abe 0x2fac359865118cd 0x2c9c46e888f16be 0x339449889570346) (w 0x10843b688429a1f 0x79c5ab85a900d2 0x343c5f5839f0bea 0x145430b861916be)))) (q (q (q (w 0x23740d1811d03fa 0x3394498888f164e 0x7f467d451592ae 0x17d41784b5f823a) (w 0x343e5d0865119f7 0xd66447853d06b2 0xcfa687cd0f0d65 0xadc32c81eb18de)) (q (w 0x31ec1788637051a 0x39b42f985bf0932 0xeec6988d0f0abe 0x68c1ac8dc70226) (w 0x23142ee8b5f11ba 0x1744599893d0a2a 0x223c34f8885128e 0x22ac4ab8ce51262))) (q (q (w 0x24c42ee8b3a86b3 0x2ef44e3488599ca 0x33446e380e519be 0x68c442834305e6) (w 0x22ac26285d1127a 0x24c41ac895b0a8a 0x1ec2442c95719ca 0x24c2505c7f51416)) (q (w 0x2caa59dcce51676 0x334618a8c6f99e6 0x3c41a182f310c2 0x223c59d80e50bba) (w 0x251c4ab835912b6 0x256a442c8dd110a 0x24c41ac8d0f91de 0x27c21acc88519ca)))))) (q (q (q (q (q (w 0x1c34374813b0456 0x3dc4b489e30f7a 0x221617384ad023a 0x231445585dd16bd) (w 0x14f42a28b3696bf 0x2cde4ab8ce51262 0x23145af8947110a 0x23bc59948859156)) (q (w 0x23164ab8ce51262 0x129c4ad86111541 0x1d7442188c511de 0x4744b487bd0e1a) (w 0x3394498888f166e 0x146259bc9471156 0x3304688813d01d6 0x2d7e0d1811d095a))) (q (q (w 0x343a5cdc3ed1735 0x339449888c50a2a 0x145659b88ab110a 0x1c942178dd30db9) (w 0x1c0c4b78ec712f6 0x15fc0fe84ad0e0a 0x2544400860e8e4b 0x374c19485bb0dba)) (q (w 0x15fc0fe897b1466 0x10bc76284ca8b77 0x33042dd87a71526 0x4742a2853f0e4a) (w 0x12b403e83ff0122 0x30ec11d407d83fa 0x1fe43a081c70b26 0xca436e86db12a2)))) (q (q (q (w 0x1da476387e91982 0xbb4381872d0fae 0x1ef43da87b905de 0x1f44b489e31892) (w 0x24428a893d0afe 0x12b447e894f023a 0x7f41ac8ce51262 0x2e4a03ec8ab166e)) (q (w 0x31620e3c4030242 0x255c03e88dd164e 0x44c66f8b028477 0x23744ab84ad17ce) (w 0x339449881a300fa 0x8ec35f8b330a8a 0x8ee4ab8ce51262 0x145635f861118e1))) (q (q (w 0x39b424c8ac31011 0x1ac42af86550cf2 0xeec698888f0d6a 0x19dc2af86b28b77) (w 0x17141df82208d6b 0x9d416f858c877f 0x210c1df833f05f2 0x72c50c86d107c2)) (q (w 0x171624c88ab111e 0xfb42d083bf1c9d 0x12642e2893d0be6 0x16ec30c86b51cda) (w 0x1afc1dd8d310a2a 0x16ec59d895a8b77 0x17740d18dc70226 0xd646728931095a))))) (q (q (q (q (w 0x8ec180807d11ba 0x2c142dd45c592ae 0x15144ad85dd0346 0x339449884ad0b8a) (w 0x255c03e88dd06b2 0x2b8a03ec23b0602 0x68c35688dd04c6 0x255c6728931095a)) (q (w 0x37e211dc0f700fa 0x33944988963073e 0x1f41a38c9712b6 0x3944ab823b18b2) (w 0xd640898be686b3 0x325c4ad8545095a 0x24c40d18c59068e 0x1f44ab823b19ca))) (q (q (w 0x21fc44d89c686b3 0x8ec62c834706b2 0x23721acc07d12ae 0x325c4ad835911de) (w 0x1f411d8c59068e 0x8ee672893112ae 0xbe433d84b91a11 0x328c34682751cda)) (q (w 0x2be42858581111e 0x142e672893086b3 0xcea2ddc77f12a9 0x1341cc45c585e6) (w 0x3d476287f500c6 0x132c5058b74809b 0x105415382ad009a 0x10bc3a789f7193e)))) (q (q (q (w 0x14fc2a184ad0346 0x22bc3318d8a809b 0x2d9446386810d7e 0x14f42a284491186) (w 0x207c2b985771856 0x1ec44e78a290f9a 0xab60d188b1117e 0x1f543e6870d0269)) (q (w 0xab426384470aee 0x2ad411d84ad0346 0x1f32156c8b5116e 0x2b9470c8573026a) (w 0x22c445f870d0732 0x3d407582ad0346 0x22d411d84ad0996 0x183209ac8b7156a))) (q (q (w 0x230c463842f149e 0x14f42a285430a7e 0x4d43de87d50ae6 0xab40d188b1117e) (w 0x12b426580f501d6 0x4e209ac8b5116e 0x14fc271842f1d8a 0x15cc615804d0a86)) (q (w 0x1f3440f8d050732 0x273c514877f0e1a 0x8ec15681350f62 0x22c445f88b5156a) (w 0x4fa026c8b70346 0x336a09ac13905d6 0xab616683810bd6 0xa6e14d84630c05))))))) (q (q (q (q (q (q (w 0x23d2175c5451dc5 0x131402644638e7e 0x177608d8b78809b 0x9ba306c1a30aed) (w 0x27ac4ec46ad8a8a 0x398a392c11d16ae 0x2f9435a82dd0b1a 0x1ee643486bf1a62)) (q (w 0x1f5e1b982ed1a7d 0xc92202c11d0809 0x1fa64bd8979149a 0x1752400cbbf19d9) (w 0x11723f9c74f0fe6 0x2c8c3a08ae516f2 0xbbc176831f04fe 0x81410185ad0ed6))) (q (q (w 0x26fa18fc983139e 0x2de43a0445d85be 0x7e607581f88b5b 0x12bc25f80cf19c1) (w 0xe044878b3f0e2a 0x2a5c5e987cd06e6 0x19942b98a7f0372 0xb343c98d86819f)) (q (w 0x28944cb44af8702 0x1df43e889e0897f 0xe9c6b848098eea 0x38406f865c9087) (w 0x3862fd863a81bf 0x1db22fdca5118a9 0x16bc5e9476d8bea 0x22ba442c5450f6e)))) (q (q (q (w 0x231c2568ca104c6 0x225401681a3110a 0x13fc45c8c59009a 0x22fc27b88b7135e) (w 0x3d4075872484c7 0xeec4578b751272 0x14f427187b9073e 0x12b445885b304c6)) (q (w 0x22540168885118e 0x22dc0d188bf009a 0x13fc45c89af09ee 0x2fa418f426398b2) (w 0x27643bf87690e1a 0x13a445787bd0f6a 0x1ee41cf8c650776 0x221446388b10d7e))) (q (q (w 0x22fc0268895005a 0x12b413189d50a7a 0x26bc27b88b70346 0x98e27f88b918b2) (w 0x4943fe81db1b09 0x84c5fc85791d6a 0x225443483450776 0x231c13188bd009a)) (q (w 0x26bc0d184ad15ea 0x13fc45c84f7116e 0x138e29e8c88863f 0x231c18f88af1942) (w 0x22dc4d784ad15ea 0x13fc45c81a309ee 0x231a18fc263117a 0x22bc3568ca109c6))))) (q (q (q (q (w 0x12b427f88b918b2 0x22f427b88b7135e 0x15145e9457984c6 0xcdc35588c70b67) (w 0x287c32c860510e6 0x15e41a282131032 0x98c45e831f07fa 0x22dc02681a3112a)) (q (w 0x13fc45c84f7135e 0x1bb2026c8c318b2 0x361c3af42638106 0xe0c36f8576863f) (w 0x30ac6828c1e8af3 0x1bb625d81b68d57 0x15e23dcc3a50db1 0x942314579833a))) (q (q (w 0xbb41d5873a88c7 0x137418d43ab8cda 0x58c65444dd9762 0x1ff604c81a7031e) (w 0x2a0a40cc5211045 0x1a92114c6e90452 0x20406146a5834e 0x208e428804c8187)) (q (w 0x244a428c2ef18e9 0x313a434c9230476 0x19944d1488592d6 0xb9c13d8416911f) (w 0x105e3088aca84f7 0x17ba44acb9d1969 0x191454b45ef967e 0x302a44dc54517ce)))) (q (q (q (w 0x306c15848af9386 0xeb415486090406 0xac622683208553 0x43a190c7691825) (w 0x164457e410f8962 0x154e2a98ba0875b 0x1646028804f0679 0x1df2458c40909d9)) (q (w 0x13dc52f48b59872 0x237a45cc4fd116f 0x23740d1887b0b66 0x203c64086051172) (w 0x16ce27b88cf0b02 0xd2a45ec36f12e9 0x21a21a5c9971d0e 0xd661ac88bf89ee))) (q (q (w 0xd14439862b083d 0xfe4673441f8b02 0x262c631839f0436 0x36402682e505f6) (w 0x294c42e421b8386 0xf640928339073e 0x15ec332821b13a2 0x197c2d085a30072)) (q (w 0x320443d86050c4a 0x1340d18afb0b02 0x107c178421b81b2 0xbc62c08c8101b2) (w 0x390c1fcca690029 0xbc42fa85f304ea 0x160464086131946 0xbc610d8581174e)))))) (q (q (q (q (q (w 0x12e44d08dbf1209 0x19ec54f865d102a 0x2c13a8665150a 0x2fb42f385f50af6) (w 0x18141788cb71a5a 0x107c3098ca310f6 0x13457d85811902 0x33ec13a42f181b2)) (q (w 0x328c10d82f105f2 0x3642c08c81083e 0x86c50d88748437 0xd6406c804d15f6) (w 0xbc65dc85728437 0x36410d8de510ed 0x191c54f421b8b66 0x207c2d183070bce))) (q (q (w 0x1ec451481c30dd2 0x3dc25684cd0f0e 0x13fc498435986fa 0x15ee27f8916899b) (w 0x21da309c003122d 0x3a2c185467b81b2 0x199454f88210dd2 0x134499890706fa)) (q (w 0x356c2f381c309fe 0x160443d80d9196e 0x1e1e27e867b099a 0x245a287c50f1a11) (w 0x13fc2c0890706b2 0x13343c383e109fa 0x13dc06c804d0cf6 0x239a10dc21b0b66)))) (q (q (q (w 0x86e2d9821b083e 0xd221accac509d5 0xe0c557441f8602 0x19ee1c087428b67) (w 0x1d0e429800310a9 0x305a3c3cc030371 0x4e44b486450372 0x1f543868be7003a)) (q (w 0x15cc3e589791472 0x2cac18a48c38346 0xa6014804c918b 0x117e07288c508bd) (w 0x241c0018afb00f9 0x1f627b8917044e 0x2cd454f86050dc1 0x1f627e807c8dc3))) (q (q (w 0x3a2c0cf84cf059d 0x1994180892b11d2 0x241c41e84ad06fa 0x133410984fd1376) (w 0xd1464b89331bca 0x13dc5fc8113122e 0x21f4468821b124e 0x234203ec07d1142)) (q (w 0x166438242cf9d86 0x16660898d5d099f 0x215c2cc80f10c71 0x2c9c5538c971266) (w 0x31bc1a1836d19d2 0xbcc43e82cf147a 0x234403e804d0686 0x215c0cb8a60859f))))) (q (q (q (q (w 0x166651e810706da 0x40442b81971a41 0x2edc1cf85990fe2 0xbcc1a1896310fe) (w 0x325c5538933059e 0x1341a18b2719d2 0x2eba03ec8d100fa 0x1f2167c87b0c22)) (q (w 0x1264734407d89fe 0x13dc4674599891e 0x207c53c831e918f 0x1e9c51489791342) (w 0x151433284ad098e 0x45c08d8992863f 0x68c5f383e517a6 0x233425687b7063e))) (q (q (w 0x237c18fc54509fa 0x86c46985ab1912 0x3642473c8c700fa 0x18fc5618b81056a) (w 0x184428a8b7f009a 0x237c0d18afb0d7e 0x21b42d58599063e 0x231c03e821b11a6)) (q (w 0x13f446688e70a7a 0xc7c2af88de856b 0x1f410d88d30b56 0xad615a88e7118e) (w 0xad615a88b911b9 0x14d46c6431f90e6 0xeec28a45998a46 0x4fc3268b5c8c7f)))) (q (q (q (w 0x169e0d180f70b4e 0x1d6c1a5832f1c1d 0x1f441d6432f8efa 0xcbc3858a2910db) (w 0x24942d3806700c6 0x241407b81a300d6 0x21e4525891911ca 0x13dc43480cb06c2)) (q (w 0x13403e821b09fa 0x1ae15a831f164e 0x1ac065cafb159d 0x13dc15a8b27009a) (w 0xad431f807c863f 0x169e0d18a7e865f 0x1514026866506fa 0xad4593806b063e))) (q (q (w 0x13f444e431f80fa 0x21ce57d8ae08c7f 0xc7c0358b27009a 0xa2035c32f056a) (w 0xd0444f431f95f6 0x494094831f0f8a 0x86c0dc8545120a 0x13f4434866500fa)) (q (w 0xcbe03586c5056a 0x1514383831f1209 0x25845fc81b91173 0x1afc03e821b065e) (w 0xd0c27e88690cca 0xcbe03586c5056a 0x231e429810717dd 0xe7c07281a3181e))))))))) (q (q (q (q (q (q (q (q (w 0x258c43f8bb71172 0x1afc03e896117f2 0x13dc434832f05e6 0xd0c27e806b0d8a) (w 0x215245cc21b056a 0x35468c87c5020e 0x215206ac11301ca 0x33cc59581a30b1e)) (q (w 0xc0418a8ed306da 0x4a406a48e785e6 0x231c46240d591ce 0xbcc1a18889170e) (w 0x4da462c85310ea 0x1bf4000804301fe 0x13ac23487471176 0x20a43818a711472))) (q (q (w 0xcd44b381d10c7a 0x262468188c5073e 0x238448485450346 0x44c06a8905121a) (w 0x21a4332832f1172 0xc041a184f709fa 0xad403e821b0b56 0x259a000c06b0d8a)) (q (w 0x169a021c85d144a 0xdf433289050a8a 0x1f427b886915f6 0x4026806b0d8a) (w 0x2084355400189fa 0x313461585e281ab 0x1dfc386881f082a 0x1ec451481170236)))) (q (q (q (w 0xe7c072899f16ea 0x12b40d1896310fe 0x3b9a07fcafb009a 0x44c5ba80e519a2) (w 0x12b402682f301fe 0x154415a8afb063e 0x86c59989531202 0x403e81a30cbe)) (q (w 0x4570806b0d7e 0x2b8203ec06b0d7e 0x3fe03586bf0002 0x13417983411789) (w 0x22b410980ff15f6 0x4599865f00fa 0x615a806b0d7e 0x218c0728d9510dd))) (q (q (w 0x12b40d18a9d16ea 0x408e84ff1266 0xc57d823a80d7 0x1f4035804c80fb) (w 0x249403e804d068e 0x68c6158b6480d7 0x8ec4a9831d1192 0x1ed44c187bd0006)) (q (w 0x13a427f893301ff 0x47403588ad095a 0x27da09bc001124a 0xe84682860d191e) (w 0x273c4c187d5074a 0x1c340fd840516ae 0x2d7c3c885190e0a 0x3fc23780f501d6))))) (q (q (q (q (w 0x68c6508b751a06 0x23242d584ff1266 0x8ec2568953063a 0x47403588ad0006) (w 0x1ae09b8001124a 0x1aa07fc2e71575 0x180a035cae109ee 0x41418c41378532)) (q (w 0x1b43e0421b85ee 0x18942d1429980e2 0xcbe6a786b6856b 0x30941e782791839) (w 0x260c3858775060a 0x1d843b3897b141e 0xdf407980e90346 0x25e45cb86848683))) (q (q (w 0x4f438287031306 0xc9c6f380410096 0x6141d283a10682 0x47418e88c906fa) (w 0x3cc07482e70346 0x6141cf85148683 0x11a6000806b0346 0xcbe30e8567065d)) (q (w 0x2240b9817702e1 0x159c64440898a62 0x145405280891cda 0xdb42d58867143a) (w 0x138443480e508d2 0x89c035834110c2 0x11c07785ab0002 0x287473640898602)))) (q (q (q (w 0x26a43a78861088a 0x1be468385430a7e 0xcbc39482090096 0x253c4348c2d0dca) (w 0x89c18e88c90b56 0xc0402381a309c2 0xc9c4bc8705141e 0xe841d2839f05ce)) (q (w 0x3444381897b1c46 0x13ec07f8001023a 0x1c143858a0f0efa 0x408e80891a22) (w 0x325a044c1a300d6 0x1df462140ff868e 0xe04382870b1306 0xcbe1d087d682ef))) (q (q (w 0x1ac04480ff0099 0x2b04011811e81ff 0xc74464898b1a7e 0x64a011c37d05ce) (w 0x325c035411f81be 0x11a630989068683 0x232419288510651 0x20845e84325863a)) (q (w 0x3052114c37d0452 0x146618e88c9070a 0x15f468b4305860a 0x138e271806a8b4f) (w 0x2e2a114c3a70451 0x1ae453a45e38836 0x184e29988548c07 0x63e04c83bd031d)))))) (q (q (q (q (q (w 0x63c6c88b2b171d 0x36421dec1010292 0x18f60c781690106 0x1c0c3b48cc10ee5) (w 0x1fa43de8775102a 0x12b41d3811d1a0e 0x1aae0cb8a9c8cbf 0x25b2192ccc10649)) (q (w 0xe9c44d46f98016 0x1d1e74488aa8dfb 0x1aba088c11103e1 0xe0c42a41f18ace) (w 0x4740d186fc8ee7 0xca46198d068dfb 0x20b4414876914e2 0x408e83a71a8a))) (q (q (w 0x1e44190882c8f23 0x408e83a71a8a 0x7cc4ec43218cca 0x18145ef85c907fa) (w 0x21ec03583a70642 0x241c48b84690476 0x13dc2c0800109fe 0x2c1c6268dea8643)) (q (w 0x1c3462f8997181a 0xc74464877f0ed2 0x282441e45c9874e 0x1844167839f04da) (w 0x245c08e887d0d7e 0x30344de47918002 0x351437a882d0ed2 0x1994256831d1192)))) (q (q (q (w 0xa7c10e47d7874e 0x9fc45d8de1007a 0x260c48f87751856 0x7cc194876112f6) (w 0x23242d586050b9a 0x152c1d38665063a 0x20b210ec3fd0a92 0x8746a287d7104a)) (q (w 0x19941d3826f0cbe 0x24ac450879100d6 0x245c000811d0476 0x1d141f187de843b) (w 0x152c2a485d50fde 0xc74464866504de 0xd1c1a084ad0476 0x249c10e8227005a))) (q (q (w 0x16ac495891708d2 0x13dc190804d0002 0xb3c035402d89fe 0x876000839f074e) (w 0xb627e802d1091 0x16040f082b519ed 0xad60268a2d005a 0x2afa167c0110df1)) (q (w 0x248c42a83a70cca 0xd0635689048643 0x1ac27e891309ee 0x41a38c9719d2) (w 0x230237cc02d009a 0x24e41b48839058e 0x1afc644839f0a7a 0x1ab403586110a2a))))) (q (q (q (q (w 0x4016831d1192 0x1e4627b8905121a 0x205c29e82c706d1 0xb400086111912) (w 0xda4088806a86d3 0x8741368839094e 0x4743c88913101a 0x444e84f7120a)) (q (w 0x13f437c802d0346 0x13427b8b1c8223 0x185475f421d805a 0x33dc1608c950dae) (w 0x1b141a3821d0b02 0x13433f800319d2 0x20b210ec111005a 0x29ac35183810b92))) (q (q (w 0x227c03583a70cca 0x33dc15a887b0c0a 0x22fc0d180010b02 0xb408884c5043a) (w 0x28343e242b5923a 0xc841b6896513fa 0x28b464b806b14d6 0x13415a8b1d068e)) (q (w 0x444262821d117e 0x13dc01681a30002 0x23bc2718ca0843b 0xb40888001095a) (w 0x22d459a402d843a 0x13dc44f41118706 0x3ac07a895c843b 0x1d041d28c52856b)))) (q (q (q (w 0xc8608a8d108583 0x24121b4c7cd0c19 0x15ca271c4fd09ee 0x13f445f41f783ee) (w 0x18b420e81b48daf 0x6d63388c6d1b46 0x6d4286858715a5 0x32241a484f71c0a)) (q (w 0xc7467486110a2a 0xb418084fd0002 0x1ac35c85ab10ce 0xc04023857a836b) (w 0x6d427b8349805a 0x14360cc83ac836b 0x2d2c65b82450bc5 0xc0467488770be2))) (q (q (w 0xb2c5914515805a 0x45408c8b9d1bee 0x3444548836f027e 0x383c25b82810346) (w 0x1c2c3ba89771686 0x1d843b3897b141e 0x4173831d1192 0xc04023891901ee)) (q (w 0x29544364281805a 0x1ddc3bc877d139e 0x4646f382a11522 0xe9c6a68a5b181a) (w 0x16ac70784b70346 0x3dc173831d1192 0xc0402389190002 0x8bc47942a1805a))))))) (q (q (q (q (q (q (w 0x2a4409f83791836 0xe9c52d83c906de 0x16ac08c82e70346 0x1d4c4d0800101ee) (w 0x283c3bb875b0e16 0xd2428a82810542 0x292427181b509ee 0x35340168301008e)) (q (w 0x13dc1a485150502 0x452484e3036a 0x6d60168301008e 0x2b02117cd7d1c1d) (w 0xbf41fc428186de 0x2bec12189048543 0x6d4434800100d6 0x2bec4824243805a))) (q (q (w 0x90c34f808905fb 0x2260da802d10d2 0x383c153804111e5 0x1c34374899b0276) (w 0xe141ba87bd0ed2 0x12b42dc84e916d6 0x249c483811d01ee 0x10617389171256)) (q (w 0x3532121c6ad01fd 0x267a1a4c6651b6e 0x27c43ad8a2901ee 0xfe418f891687f3) (w 0x1b5c27b84ff0002 0xb40e58585036a 0x164c2f48a6c863f 0xc9c3c182330b2a)))) (q (q (q (w 0x19c4bd87dd0d9e 0x8bc3a9875900c6 0xb9c18e88c91c1e 0x17ac61642338396) (w 0x1e0c34383e70b2e 0xc9c36d86cf0a32 0x1f744108e230b7a 0x1d4c3ac86e912f6)) (q (w 0x72c173831d1192 0x3cc32284fd121a 0x47432484b50466 0x6d436b831f09c6) (w 0xb9c6b2802d0002 0xb40e581b50dae 0x322403542338002 0xb9c4f1853d0a8a))) (q (q (w 0x13fc27e8907005a 0x418f84e3023a 0x26b427343e78466 0x19bc3a9897909d2) (w 0x8ba0fdc1fb0a32 0x2f0a117c0f300ce 0xf9c11781fb0346 0x241c486811d0466)) (q (w 0xb9c2d5831f09c6 0x1b5c27e84ff0002 0x250a0fdc02d036a 0x101c3c586d306fa) (w 0x13a4273846f0e56 0x1b5c18e88c90b56 0x408e802d036a 0x73c1ba88f2845f))))) (q (q (q (q (w 0x1ca436983091a16 0x1ba47118209054e 0x16ac11787bd0ed2 0x1b5c173831d1192) (w 0x4740fd802d036a 0x169c3b541cf8002 0x20ac07f86651b7e 0x2bec3da8aa9113a)) (q (w 0xb9c2d580411a0e 0x1b5c27b84fd09fe 0x7ec2c2802d036a 0x176c3da40418002) (w 0x104025822f039e 0xb41808001063a 0x13dc065404183f6 0x12e01681b50dae))) (q (q (w 0x32e4e780f70995 0x241c44e854501fd 0xc9c4f187610196 0xb9c025811d0082) (w 0x13f427f8001005a 0x90c44e404183f6 0x10402584ad120e 0x13f427f800103f6)) (q (w 0x222020c1b50dae 0x242444e8cf70c0a 0x13dc27e84ff120e 0x6d436b8afb0082) (w 0x2bec0164089805a 0xc9a065c1b50dae 0x106c5c581f316de 0x12c08e802d05ce)))) (q (q (q (w 0x242427f89070002 0x3fe02084fd0196 0x20841fe8b970d01 0x1d4c37487a312f2) (w 0x70c0f58309000a 0x32dc6ad85e7052e 0xb9c180831d01fe 0x89c01681b50dae)) (q (w 0x4025811d0112 0x13f406589090b02 0x187c41b40ff8082 0x110429e806b034e) (w 0x4025811d09d6 0x241c67b885310ea 0x13f4065890909fe 0xc1419341cf8082))) (q (q (w 0x7ee17387690dd2 0x187c0528acd023d 0x73c29e806b0586 0x1e8c1fe84eb0882) (w 0x7ac00380050262 0x89c27b8301063a 0x13fc4838cf710ea 0x1ef402089090b02)) (q (w 0x3a407981c303f6 0x13f4065890d01fe 0x1b5c044804b023a 0x47e000802d036a) (w 0x37c17f850f02e1 0x31fc3d18677001a 0x32dc1da83ed0836 0x99c14b829300d6)))))) (q (q (q (q (q (w 0x7ec416811f1b7e 0xc0418e81c31afe 0x89c0da86d709ee 0x4025811d0112) (w 0x18142c08853121a 0x242427f890719ee 0x39402084fd0196 0xb407f80f301d2)) (q (w 0x36fc20b806a81bf 0x7cc1938769105a 0x37c6ad841b1716 0x241c4848cf70c0a) (w 0xb9c025811d0196 0x13f427f8001005a 0x10602081b50dae 0x4ec483822b07f1))) (q (q (w 0x47404489c9064e 0x25ec07784fd09fe 0x269c3ad870b0ea6 0x6d436b82e70082) (w 0x60258001005a 0xb61c282850d05 0x2db2020c3470099 0x65c417404b874e)) (q (w 0xb9c1d38ac080d7 0x32e1d087b88113 0x13206fc45d0055 0x3944e440ff90b2) (w 0x4c62b38726823f 0xca209dc8f10099 0x8142d641b58406 0x323421741cf8406)))) (q (q (q (w 0x82656386de83f7 0xdf4117c10b0099 0x1ac2119c67f0e8e 0x2c8a121c6191ab2) (w 0x159431042858f9e 0x876270821c8527 0x34401f801b1bed 0x56c0ab8139027e)) (q (w 0x1c1a161c70d0e3e 0xbfe44b811316ee 0x1f444e4813916d2 0x227c3bc877d14aa) (w 0x1f542a18b68860b 0x340c386817713ee 0x225c08e83a1023e 0xf3c1cf82a31112))) (q (q (w 0x212c0d183050792 0x394119810b1992 0x13444f88a71132 0x47466e8896823f) (w 0x6c572431f8226 0x56c08d81171c32 0x1c7409c813f16d2 0x18042e187050f9a)) (q (w 0x1804382434781de 0x184245438586fa 0x1c343e5813d0c1a 0x1d143de89790f42) (w 0x150c70c8ae509d2 0x2f9c07a80eb07aa 0x2c8418f8b751a06 0x111445388990346))))) (q (q (q (q (w 0x22ac2568001114a 0x87444f84fd113a 0x263c17f8572876b 0x1c340d18b210272) (w 0x267c4e787cd0f62 0xed407282ff913e 0x22ac10e84fd113a 0xf9e5a8804c876b)) (q (w 0xf241cf86bf0d69 0x8cc0d1804d060a 0xbfc44e8a1d1096 0xb0c41043f981ca) (w 0x1ddc3e68579030e 0xd1c30084290587 0x140c50e884b07f2 0x227c0d188a71132))) (q (q (w 0x39417f889d0466 0x180421582c287f3 0x642161c1a3068e 0x225a0aec19302ba) (w 0x5741cf83bb030a 0x4240818799013e 0x229c44c82c31096 0x159c23381a301ca)) (q (w 0x54435f83628207 0xc141e4839f0326 0x3324082884b013e 0x159c081804d0216) (w 0x227c0d183f91cea 0x39417f889d0466 0x15dc225811e8207 0x229c44c82c302b6)))) (q (q (q (w 0x2274119889f0346 0x1c1438c80e505fe 0x10a4425870d0faa 0xe14026811f0216) (w 0x42607282ff113a 0x40c085c58f1159 0x8cc08481390226 0x39444f82ff113a)) (q (w 0xed4455821d0346 0xbcc5a08ba08207 0x39d2084c6bf0686 0x13208fcd310d6a) (w 0x199c53f415185ee 0x21fc08988c2843b 0x100c47788970686 0x226409888ad0f6e))) (q (q (w 0x13429e8001114a 0x22ac27e889d15f6 0x13dc44f8103076a 0xd6420188c28263) (w 0x17a424489848467 0x1c1c33b86b68587 0x117c5f383b7177e 0x2c841a182f3063e)) (q (w 0x227c43284ad05fe 0x24e40e7872485ef 0x1acc73b839f04ee 0xcbc45686770d7e) (w 0x3ac18f88971996 0xbfc59082f701ea 0x226473a84fd113a 0x44528865114e)))))))) (q (q (q (q (q (q (w 0x1afc69842f7913e 0x614182c39f05ff 0xbdc1be858f115a 0x227c0818131076a) (w 0x6160d188ab09ee 0x61444b83bb05fd 0xbdc1be858f115a 0x227c0818131076a)) (q (w 0x61645581a309ee 0xa3414a81a71915 0x195449c83191066 0x32bc1cf80a5112e) (w 0x1afc17f81090d5e 0x219445388990c2e 0x42438382328213 0xbdc0c2804d063e))) (q (q (w 0x445283b51132 0x40c27b889f0262 0x18fa084c1a31156 0x13444f831f0d56) (w 0x8c4bd82848263 0x9dc3ba86470cd2 0x2946b88abf112e 0x1afc08f839f0776)) (q (w 0x44528865114e 0x212c44f81310216 0x13dc0d181090e8e 0x8e45583b50206) (w 0x1ad2081ca3d0099 0x208457841098776 0x1c7c0ad410b8f62 0xe44026411f8216)))) (q (q (q (w 0x6160ec804c8263 0x1320ecc3130099 0x7940264233862e 0xa164b1804c83cb) (w 0x13214ac3150099 0xc6402642f78686 0xc5618d804c8627 0x13218bc9a50099)) (q (w 0x41c026431992ca 0x406080804c820f 0x132082c1050099 0xc3c026410d821a) (w 0x77e0ef804c861f 0x132179c2f30099 0xe2c02642f585ea 0x7860f0804c8637))) (q (q (w 0x1320f3c1e70099 0xc041a741e983d2 0x7ae18081ea863f 0x132186c30d0099) (w 0xe5402643118622 0xd1e1c9804c8687 0x1321a7ca2d0099 0x2d2402643599622)) (q (w 0xe2e43f804c86c7 0x1321c8cb2b0099 0x2c9c02643939636 0xed65d2804c872b) (w 0x1321fccb410099 0x2f24026441794fa 0x10ae5e0804c8853 0x132220cbbd0099))))) (q (q (q (q (w 0x2ecc026445f9762 0x38e071804c8917 0x132287cca50099 0x33d40264515995e) (w 0x5e00b804c8a33 0x1322bdc8890099 0x2c6402645959986 0x16b6680804c8b4f)) (q (w 0x1322dccd9d0099 0x2a2402645bd9b06 0x178e6c7804c8bb7 0x13230fccd70099) (w 0xc046cb459f8b3e 0x23e047804c8c43 0x13231fce170099 0x26d402646499062))) (q (q (w 0x1a0e73c804c8cdf 0x132343cd910099 0x3a8402646b993fa 0x1b5e76f804c8d9f) (w 0x13206bc0d70099 0x9c402646f99332 0x15602a804c84e3 0x132023c301008d)) (q (w 0x2c5c02640b5816a 0x1c665ca804c8e0f 0x132180c3011b11 0x27fc02647259732) (w 0xee01d804c8e4f 0x132395cc670099 0x36402641bd837a 0x17162e2804c81b3)))) (q (q (q (w 0x1323a3cccd0099 0x86c02644dd89ba 0x1d664db804c8437 0x1323b5c8c70099) (w 0xef40264783992a 0x13631e804c877b 0x12de1f28a3b096d 0x18f648880011215)) (q (w 0x27da3c8c5811959 0x4943e2479988ae 0x3b3c5d447a18252 0x1ee629989048f47) (w 0x1f5e31e80031235 0x1f7617a831b0625 0x19ea245c48b0b49 0x63c1c8467b86e6))) (q (q (w 0x1c340e2404d809a 0x1f7e07385fe831f 0x1f7c47c818f0ead 0x205e32281b88fbf) (w 0x1bcc22883571645 0x27940cd89d30592 0x22a41128ab90fbe 0x1dfc0cb894b0c92)) (q (w 0x1a243ea871f0e1a 0x44c1c187cd1306 0x2da43e5897909ce 0x205c65088db0776) (w 0xd5c077860086af 0xd5e1c18b690f9a 0x1a0c28788810d21 0x30fc38688db13e6)))))) (q (q (q (q (q (w 0x1aec2b986eb0faa 0xd5c4ab847b133a 0x11460cb84e11116 0x1aba341c1a91bb5) (w 0x8ea2adc6770ab6 0x15b40aa423b8006 0x283c4e78a9882ab 0xdec30989228adb)) (q (w 0x4490461386fa 0x7842d446af9236 0x20be27f8920904b 0xd921c3c3870c01) (w 0xd9629d85710be2 0x22a40cc8b4f1611 0x20c642f892f1082 0xd96299851f06c9))) (q (q (w 0x20ce25d84b9059d 0x5ee21c806f02f5 0x20de35a862516f5 0x109c028804f067d) (w 0x1ebc05082749097 0x214630b85670906 0x16a202cc05900b5 0x378a02dc5f503ce)) (q (w 0x189435b4859845e 0xd9235bce770c4b 0x1aec6bd863708fe 0xfc42f8899d13f2) (w 0x159c0c1436589f2 0x148415f857088ff 0xafe32886870a62 0x159e5b986170305)))) (q (q (q (w 0x106202cc0591095 0x3a8c02c45678ace 0x19641f8805b1436 0x2944ac457194ce) (w 0x24bc50d884b8d5a 0x236c1f8805b09f2 0x218627784fd1242 0xdb46888aaf0e09)) (q (w 0x179c24584dd01ca 0x20dc008448b8b52 0x2564245834d02f6 0x236c08e88610d5a) (w 0x286c00680050ae2 0x13f449084f9125e 0xfc42d485bf09de 0x204a006ca670ca2))) (q (q (w 0x25642b3883710a2 0x194449086ad1096 0x23c08288fa82f7 0x3b542dc408f8b7a) (w 0x86c0828de302ca 0x14ea0b2c67f11f6 0x15146558959106e 0x15cc1cf82c71082)) (q (w 0x1f441e483cf034a 0x1a24410881f0efe 0x4343ac831306da 0x23c4548165000e) (w 0x286c0d1817b11b6 0x19fc02d84ef1242 0x196432885bf0aae 0x24bc00685a90bce))))) (q (q (q (q (w 0x195c1f884f909fa 0x2ff4046400794ce 0x1ab44ac400d8eb2 0x248446d88610d62) (w 0x18bc313865109de 0x13e427e892f0b52 0x2361f88a67000e 0x66c07287dd10bd)) (q (w 0xcfc10b8b0904ea 0x259c1cf813d0226 0x1f2c3bf870d1342 0x6842a285750faa) (w 0xecc358408f80d2 0x1c9404788a882f7 0x2340bd895902ca 0x189c3178841001a))) (q (q (w 0x129c24784250c66 0x196432b8007090a 0x286c53385a90ca2 0x13f449084f9125e) (w 0x1e1f8805b09de 0xb4412085b10471 0x1f2c39b89a119d6 0x70c2a285750faa)) (q (w 0x13bc49080d9128a 0x13e449781a1090a 0x22a4253884100d2 0x3627e800703c2) (w 0x2e82046c52110b1 0x1142047cab10c52 0x23442f808f0a7a 0x286c328800d12b2)))) (q (q (q (w 0xfc402d84f9125e 0x13f45fd84ef1242 0x3941178830801b 0x15dc2d987cc811b) (w 0x2340db852110be 0x68400685a10bce 0x123c5fd88411066 0x24bc24284a70932)) (q (w 0x7841f884fd09f2 0x144438c400d800e 0x260c66c8718811b 0x291c19f408f8f9a) (w 0x3a8c76a86c10d0e 0x23c2b9854512b2 0x134c046853b0346 0x13f449084f9125e))) (w 0x236179867f09de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(3,1031441423663079476),(5,119860593524869),(6,8449568167390851604532),(8,119860593524871),(10,119860593524883),(11,959348643239198748),(14,153933775552517),(17,1135044006570106920),(20,1026874047126208553),(21,7674638256168252850309),(22,114859316620756203868667949),(25,15827878425727624454165),(29,59243416400315122732539956),(32,136901614182452),(33,4686035998008270110773),(34,186922681647133),(35,139103723774005),(36,8377363106487111451337596602859560),(37,4686035974915774218262),(38,5172564143276018026594486747013172),(42,1148557008703864884),(43,67102135271651103778979985),(44,7674728344656025108615),(45,125907236134964),(53,10470162465),(62,5839167541),(68,4685743240939995136020),(69,127008761045158),(70,307651983940570309700416505227638693789748),(71,106696042455168876836388916),(72,468430991934283783),(73,1216014784571498502),(75,4422080338314117699579800034803847),(81,67102983902946036691419280),(82,140200551743650),(88,34087612088337),(90,9408979014205905846324),(93,9335183031809378451618),(96,7674566190327542120583),(97,62870636581019528467644549),(98,175925887344657),(101,1751958533391704108),(103,21104029996760417688598360867195076640),(105,186922681163795),(106,1069676912657280242653191389216),(107,1148557009844887604),(108,127008962437172),(110,954848891298807869),(111,62871005538427247334113413),(112,1071971074282225837),(113,118208037281844),(118,108210667240147478122979360),(124,2150183033198901393649530917068821),(125,68725181423645),(127,1148557007630123060),(128,86321663205428),(129,1121499673590276148),(130,117107988783156),(131,86321663090740),(132,140754602909879),(133,1945623764205535252),(134,117107988668468),(135,30226281810701563914665988),(136,37782621594604262977175581),(143,37782068079683264107937804),(145,1860056471401062422),(147,136353871487108),(149,1040453574143393927),(152,103915459944500),(153,1585320401456783381),(154,123622995624126564679286804),(155,1135037413527748797),(157,846777896961876020),(167,75566055071188231870718099),(168,12013690932),(170,703179262270467858807965040660),(174,8191210138977971642510),(176,9445872497402972487837),(179,572013784035156023),(181,8301958157414907936913),(187,154489772679200),(188,8228238752157111845004),(191,68007870329103000978653317),(193,1148548762098712766),(194,95119098552372),(195,1585320400316006417),(197,631425591512791666821495521437),(199,154487894032416),(205,1441220602986995729),(210,1441205211099373585),(213,1013423728363749521),(216,51177427936563469212387987540404125700),(217,2988723844902211919876),(218,11437445230550092996630),(219,1031445275242807444),(220,563017030140936221),(221,1139534965237276850),(222,9335083923479846879284),(223,117108928127037),(224,16778936483),(226,237501021929504),(227,257522661627167870578587910151),(231,2150190459327278751542655389589525),(232,124830114095222515898785879),(233,235303877951596),(234,16980418723),(235,10773348927599370608644),(236,846777896962129972),(238,76472675441733133644497041),(239,92919806599220),(240,125905424130100),(242,828757449729155124),(243,125905692565556),(244,125905155432500),(245,774711505958502453),(246,193529012559904),(247,1026915284316102788),(248,1153061709118554319),(251,4685968444013859553312),(252,17614360242809067532587891706348871684),(253,2150158272886700134584118386286613),(255,10920940922624901677063),(259,59243416400319521383055493),(260,940931148534509032139898978336),(268,311992928758686608703602655273),(270,4612122919274396745760),(271,186922815889476),(272,1035923583082487942),(273,1035927981128999046),(274,436900844928368672),(276,572025875844210729),(278,886471457437845056170932953120),(279,117108525670452),(280,886463599641382996314285588558),(281,828760198978109492),(285,8322211925),(289,9445881521099062771887),(292,9445881522749269713084),(295,140751381332143),(302,1117016417478754461),(303,262470492148165809932799000625),(304,140203236384913),(305,7674624745370176069774),(308,1002816059063748984961822244868),(310,34087612104721),(311,572025878461734967),(312,633902378285772162791220944948),(313,8458022326779394266463513256206342),(314,102266259734690),(317,3800484176835083935785),(319,14020966716627682312237),(320,2287662006658413101076),(321,15034130528),(322,855785096552300596),(323,4685968442362444513312),(324,1139540462795194525),(327,105016045478050),(329,1153061706769203362),(330,846777896961998900),(332,1143994579432841342),(333,138554371768461),(336,1017926779175133331),(340,1052364497245899770231578312751),(342,563005481778749472),(343,1648386740299874367),(344,490947339595644932),(346,6896281738756178232941160849121286),(348,1022421581367271574),(351,631418034730227312273342570548),(352,1000352269719303057132277301289),(353,37782658542151550118395921),(359,981900731069595794),(373,14093884498192760496175),(376,37782510954678815241306144),(377,12282388532),(378,12550823988),(379,136901614297140),(382,963886876879142965),(383,140204444344510),(384,851272699623800885),(385,148568824826192081376132628492),(386,140204444344383),(390,103916265316404),(391,101715899752500),(392,103914923008052),(393,846774597487591476),(394,846777896022474804),(395,6936696433976699617332),(396,6936804526965497307188),(397,103916399468596),(399,136351858360373),(400,1261061225668837395),(401,1396149973305188390),(402,6288240255593688089911211581579286),(405,84632482101316465008893984),(406,67102135271651103980306574),(407,562982392705581078),(416,64685353340895792359702583),(417,139100905775156),(419,139100905906228),(420,4686036005152478371862),(421,122113314269300151107788832),(423,140754199846964),(424,1720444882952626235),(426,9408978992213727133853),(427,77078171148496455869325341),(428,846777897297674292),(429,38386863039906499495460884),(431,841883855432524203454439358484),(432,1139528367697362984),(433,1121499673590530100),(434,1148557008570065104),(435,105015844151461),(436,27918082128),(437,572010484828921909),(443,208915598368797),(450,154489772744724),(451,1878069767647240212),(452,307041168527758110209454997532),(453,828762946817654836),(454,23623114846),(455,9445872502352989462685),(456,851275997957562420),(457,1121496923536261172),(458,140754199961652),(460,1261055727171272711),(461,1139532766214004893),(462,563009330270674961),(469,15385156547615750807578),(470,7140250064340820585500926894407700),(471,38085074311363111413989420),(473,1148522920622260386),(474,846777894210412596),(478,631416521395998294261552521268),(479,72241804161104485893341351),(481,1130507972356915350),(488,80273342496835),(490,262474421489161483201370275844),(491,32039670540121858879045636),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,1121500773102043188),(500,1540347084392816662),(503,8707854109071897763973),(507,1031444175731146949),(508,828760199582089268),(509,1026937276964839556),(512,108202698242201285713911815),(514,1445703312832987143),(515,1468229558850871302),(516,981902929958592674),(517,15504023759),(519,130857387614374),(522,175928370511920),(523,1139514621251829812),(524,1035945575865442438),(527,101717040758837),(532,77075810226505035684167732),(533,828762948495392820),(534,9445881522749135560887),(535,15053020595190753755202),(537,923326993851793540),(539,119688342114800850189107244),(540,932334193106534532),(542,1148556458747240655),(543,986377388634980484),(544,8449437545956878884916),(545,1013431426018992285),(552,9408956423632082100253),(553,9371981930071911170222),(555,1878069770868924493),(558,102266460979345),(559,1022420481855488052),(561,262470492258846274375257702421),(562,8117504253867792375965),(564,1139533865390080096),(569,569517103277352646072343863432),(570,9445804942310728138925),(571,1153061158020030629),(572,1148557009912299708),(573,139104865665236),(575,1148548762098589886),(576,9408807865323961450646),(582,9445881507354093674656),(584,1071978770998018193),(585,136354543165644),(586,9445872514449094074537),(590,9408979010358152020125),(591,136354475966551),(592,923334141616988300),(599,4612235513110284541984),(603,102770058316503180099354629),(607,1724948479425716256),(608,9150440845105727586454),(609,860288146155643045),(612,127001042673703),(614,138555176222816),(615,154489907552316),(619,1387177408666705956),(621,3579078225700204052500),(625,16710811732),(632,14093884496543895789647),(637,11807303344999421444116),(644,3449173),(645,16912449632),(646,7140250064340820585500926894383124),(647,140204712501300),(649,14094852773212156780599),(650,77380661294716891050516532),(651,140202833838225),(652,64382089098034530724585524),(653,990909030104408212),(658,122113314269300154060636204),(660,1724912745834659862),(662,7748727289405614060789395989651518),(668,1144014920800567422),(678,13245230645675735433224),(679,140203236532443),(680,15503483006),(681,77380661308241984993198242),(682,1148554259522642124),(685,1153061708313092311),(686,136354408882380),(688,140204712845519),(691,77077507525141292794757254),(692,1589817401732931613),(694,1878047777884643348),(695,1585320401457242129),(700,7708187255893969360900892949757981),(701,1121500773101920308),(705,15436906723),(707,140204713124047),(710,140751247114413),(711,4686035998007800332320),(712,855785096552194183),(714,1148536114828992564),(716,9335047913376740253780),(719,1153060607123234868),(723,8449437548707335872564),(726,8449437545957482864692),(732,959351393092788276),(733,1950111969126457361),(735,15369609380),(737,1927609364018274324),(738,828762947891413044),(740,8782597832933994735695980168290336),(743,8377207150223629689048501349703702),(749,828762947757178932),(750,14942254559605991596053),(751,1121521663889883236),(752,32947139744644019507281964),(753,9408636703796895031348),(754,30528587061577169355743252),(758,9408839379524223475862),(759,2576140869556192473976843096408108),(765,14056905430107952029764),(766,8458398706495535807934369781587988),(767,423386195876282387),(768,1878069768117198868),(769,9408979025201693687970),(773,136353669718103),(774,23623114832),(775,1648386740299874350),(777,8154424768003639320629),(783,66498779337645338905329716),(784,887303695867617333),(785,1144045712428351662),(786,9482775009246549098686),(790,1153035866635477154),(794,428359293447726618612752400430),(796,136904230830164),(798,14227914836),(799,846777346602336308),(804,855784545856962612),(805,391842307055550483),(807,1927607717301207090),(815,314474552821451150514035548201),(821,16644841556),(823,9408839381174766108724),(829,1842040974185308206),(830,1144052860663316671),(833,1153045214564819101),(835,9408623198495906701364),(837,1819512527667970077),(838,15503999183),(839,2213857015963857371156),(840,1139547059999383758),(841,12986944728737727643665),(850,112710479126663),(851,436879403981709334),(853,47834460299286),(854,572025878663061559),(855,14362132566),(858,140754602909886),(859,77078245439944634892910754),(860,846777895552704564),(862,1441205211233640465),(864,117110270566547),(867,3579060196456274501661),(868,28412966764657727915606036),(871,1031427681043161140),(872,468396903650983953),(873,1769950940997263366),(874,1589839391965487124),(875,1148557009911881780),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,7708107968795030046200775557218336),(880,940931151596866730951564501021),(881,89467041267314542250369062),(882,1769972931565568044),(883,29319919505397767626555414),(884,3547445),(885,140204377366732),(886,1031445275242299539),(887,169881056821280),(888,123155772080161),(890,4685968444562810036279),(891,3318031),(892,1139511871331786804),(893,3547409),(894,69825498636343),(895,6247244631740855176926266120110086),(896,25994340335139282386731012),(899,10331005444217588940808),(901,3514649),(902,3547417),(903,3219739),(905,101717107875892),(906,3318043),(907,3350811),(909,25692182568136027200978956),(910,3514653),(911,3547421),(913,3252517),(915,959370087072161844),(917,125909249400884),(920,3449129),(921,3481897),(923,3547433),(924,262462330902642123870004674578),(925,126035017979635242799349786),(926,1126024165952250003),(927,14352044320389790793794),(928,1819512527466643500),(929,1139528367697264668),(930,14499618272979467206722),(931,1130504672546816052),(935,14942340130748496445506),(936,15237560095721782919194),(938,841825221755424061253048385540),(939,983009019209995691255138590738),(940,990909030103818292),(942,10330613578273650974737),(943,115457101795687044351639596),(945,3137847),(948,3547447),(949,7822090597270244720668),(950,1153047412648288401),(951,1139547059999326365),(952,4686022485557973057568),(953,963856090553565245),(957,208919893893245),(959,3547457),(960,1153060606787821713),(961,127008962355252),(962,3252551),(963,37782510954693657238937622),(964,140202431127715),(966,3252585),(967,15237582613719651172374),(968,127008962281605),(969,209460992016416),(970,80273342496875),(971,14610298737421724516418),(972,567611759361745005446402918074190282473516),(973,1026900988382969956),(974,954843394345042004),(975,32039854998555396720312336),(976,963870935705747542),(977,1153060608197296316),(980,2941269),(981,1261054627055542277),(983,140203706269883),(985,436893148481191968),(987,4686035998007800537158),(988,9335047914472962965588),(989,3449189),(991,1134987379439861884),(992,1143994578694602878),(993,37783433336941040001228877),(994,963850593599782998),(995,819735405523927094),(996,38387896201690915220488221),(999,1396172513025081391),(1000,3514721),(1001,1035908187637710950),(1003,1139537163924963430),(1004,421967749342159459622661963987299036446724),(1005,208915598770267),(1006,842263300809064500),(1007,982999348172499781774869790749),(1009,28412966764657727915663382),(1011,314473646274736963223181254703),(1012,15237402456538739040278),(1016,1008886589873487968),(1017,262475026394806660183716544552),(1018,1842020080779714564),(1019,122113314269300151577575456),(1022,67103057689934427164221585),(1024,72241804080033096134967464),(1025,657604719426961424),(1026,1860053722890649650),(1027,2213847999418753777672),(1028,11843381705806361255968),(1029,126034354072493372836585513),(1030,1157562007659970644),(1031,136901412257846),(1032,1040432131183337622),(1033,136354073264332),(1035,563003286044172317),(1036,8080633274370245238932),(1038,186923084324932),(1041,9408969982263881269300),(1042,1062975419295539252),(1047,15101247574),(1049,117112150016204),(1057,11806488217657130016797),(1059,1121476580557750356),(1060,136903425523796),(1061,614075992039844828114764619831),(1062,1139536613564719249),(1070,1441220606745362485),(1076,138552828133500),(1077,140754602811568),(1080,8227684753872775282708),(1081,1144051203006505013),(1088,1153061706232332450),(1089,3210116319877456437268),(1090,102762605831897403118223366),(1091,32040223973969267557703684),(1094,279256164393467924),(1095,4686036004055584063548),(1096,963856087936049173),(1098,2576128492272046993798201084141572),(1105,436893146467713044),(1111,572025875709853725),(1112,67103426737417438857805974),(1113,1031444175261311141),(1115,1139547609150963766),(1117,32040297760945562395926534),(1118,169330495414325),(1124,1491011),(1125,250089580634849888059726635013),(1132,3210003715043231006740),(1137,1387141674538803220),(1141,3837386685926659776553),(1142,9334984841538728763528),(1143,572010484829167671),(1147,1116979029653635204),(1149,136349240836228),(1151,115461676867485035196833886),(1153,436895897662758934),(1159,1819524075560099884),(1167,15385147574503235821645),(1174,114860939934220948024557600),(1180,309517049934625056153189933073),(1185,3210012724991399206932),(1190,9445872513349582553256),(1194,1441205211233591313),(1199,76473782579684614330622005),(1203,1720444885033271358),(1204,1540282755446382614),(1205,186923755413509),(1207,3416421),(1208,9408979025200753795217),(1209,3468379737510031573000),(1211,1387155418501275701),(1212,3383639),(1213,3383607),(1214,1265545583842869270),(1215,2287643992258695577620),(1216,3136225745947647541270),(1217,3416445),(1218,4612172460518827065376),(1219,4686036004055785652256),(1220,37783433323428041827393568),(1222,122113314174696520581120029),(1224,1265563178176782358),(1226,66498779238544706290983045),(1227,1441221702901375008),(1230,140204712829133),(1231,186922815889428),(1232,3383679),(1237,1148557009912430812),(1240,2892061),(1241,7563957791726800871560),(1244,311992929939422362203222278210),(1248,9445881510652762488994),(1250,7932847631706153353351),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1257,1261030437799829509),(1258,3579091736498885148704),(1259,176478126587936),(1260,3210116313280856645670),(1261,210474592166844174227206209548),(1262,115465033918161135642271766),(1263,1261037035473600517),(1264,124834577955048838641868832),(1266,1441176622521909277),(1267,824256600089084054),(1268,2287643989510319243286),(1270,136904298651817),(1271,1860020734655873062),(1272,1387155418165714980),(1274,1842008535035191302),(1275,262470492037476332793191841836),(1277,77078245372370848803291298),(1280,968383332164452484),(1281,9150287691929185067090),(1282,176480005865532),(1283,382843353869484040),(1287,3416373),(1288,1153060606586618013),(1289,1878069768117198884),(1290,8375677594009993519254),(1291,6247608626919592062976466960687140),(1293,15369674915),(1294,140202431127709),(1296,1040435979809603719),(1297,423386197285666835),(1299,210560637861920),(1300,3514709),(1301,140204713124024),(1303,14631444613),(1304,1130524467044843668),(1305,3383655),(1306,572010485097414688),(1307,436895897662758920),(1308,188022797295635),(1311,32038674262801896899411984),(1312,1144045712428294318),(1313,9445868003702574022853),(1314,3800452665380647993351),(1316,16710983766),(1317,876630),(1322,3449113),(1323,2629913),(1324,8191210155471317213326),(1325,1396185707164614694),(1326,4685743240939793858592),(1328,572025876314030112),(1329,828762948696006679),(1330,2629929),(1331,125909249728676),(1333,572025876179771424),(1335,274854729019115366590001463342),(1336,3449175),(1337,1724930340168548422),(1339,631418941572030871145016434838),(1340,115465033918169381509677135),(1341,208923115102330),(1343,4612235510914549776416),(1344,4612235510913610252320),(1345,1387141674270367780),(1347,968378385838825650),(1349,968375087236792383),(1350,4685720720192743718944),(1351,139102919516317),(1352,1441221703438303264),(1353,1531279404348096589),(1354,1139514621251829917),(1355,4686022487209387999264),(1357,4685909891720541372436),(1360,9445881514500113580177),(1361,1261054628464951318),(1362,1144040762948034725),(1364,3514711),(1365,231997674965759239698600960166171356478977818618920978),(1366,1860038328989663302),(1368,77078245444448234050519202),(1369,140202699489376),(1371,130855843790957),(1372,436900845062684704),(1374,15385039467768931754004),(1375,563017030140674077),(1379,208915598630972),(1380,10367525079719933714452),(1382,1148555905367113890),(1383,136903559659604),(1384,1445724208050831420),(1385,9335034403677772824780),(1386,1261061224729329681),(1387,3468379737511575330854),(1388,136901412159542),(1389,194069506818053),(1390,53803323994527483543601180),(1391,13208945174268498165798),(1392,139654687866964),(1394,1787965337157812228),(1395,2576175536713622981926657091674158),(1396,14611532850166615097376),(1397,193528073035808),(1398,187475122143340),(1399,69219341839917903522734100),(1400,14021056788617746677780),(1401,844312890225939258126272790548),(1403,779210707002597512),(1404,15504023757),(1405,8389304373),(1406,841883855432596264896902201364),(1407,9445868003702573760684),(1408,1121512867796861012),(1411,1261038134985228295),(1412,1261061224729313297),(1413,15385147574503101579341),(1414,76473265944715673285705885),(1415,186926976639044),(1417,1153061709319880894),(1418,175925887311889),(1423,1153061709319749822),(1425,1783483730447679532),(1426,4686035991410394767380),(1428,8412679160297299820596),(1430,176480005750844),(1431,886396504000112941366606348311),(1432,1878069769795043388),(1433,141303955308668),(1434,175930249445405),(1436,26296350433634148675747848),(1438,10957834409676634619940),(1439,314470321470415540720478142508),(1441,1387155418031472676),(1442,71333560125763489279221905),(1443,1860056471401062438),(1446,140204712960188),(1449,186922681139219),(1450,1148536114761842854),(1451,2287643984012358369288),(1452,153934379515921),(1453,1265558230038773780),(1456,67103315912816914985099409),(1457,3837138962656239206417),(1458,71947000835528613681042549002807353376),(1459,14508622639546173476732936),(1460,193520556818461),(1462,4611965271844411670550),(1464,1148555359906676919),(1466,382851050450894868),(1468,1824004582758588422),(1470,140203706245310),(1471,3579091736499086163988),(1472,819740899793092629),(1473,186922815889437),(1474,7674638264415596716168),(1476,16711950520),(1478,423386199433068564),(1480,3136315805293730758664),(1485,1031437027898433672),(1486,1787965339640979460),(1487,10367642179909597126688),(1488,9445881505702342918306),(1489,13208765030283403345958),(1492,1153060609606852796),(1493,1035945576267300947),(1494,1153060609606852828),(1498,886471457400942560273295024160),(1501,1153047412648550576),(1503,1076461478293684399),(1507,38387453479833145385943057),(1509,8301827554674377588872),(1510,66497856797758229383905413),(1511,136349105922089),(1512,208915733127228),(1513,4686036005155297280032),(1514,6494006103054195196039),(1515,828762948495523990),(1516,116558702747783),(1517,17047396478),(1518,15369781453),(1520,1720444885033402430),(1521,1135007172124975158),(1522,9445881505702812680354),(1523,3579091736498884837398),(1525,9445881505701738938530),(1528,1270064574820999191),(1529,76776087821565667518972112),(1530,13208364209366676987945),(1531,8523220015354763034774),(1533,16644784337),(1535,1153060608197230779),(1536,15503843494),(1538,1711436586065633357),(1539,210562987048992),(1540,1585336894333083680),(1541,1387177408263913501),(1542,170428463505427),(1543,38386973864499874327953428),(1544,37782510954693659118010390),(1547,207993875794555023565875363844),(1548,4686035998008270110752),(1549,14094708658021262041135),(1550,3568500365629886830936668127471297031527612420),(1552,7674638256169058181253),(1553,13023973324872827199510),(1555,25502392427),(1556,12988021090697735307280),(1557,25502392379),(1558,1819512527802261548),(1559,16644759636),(1560,1720444884831576111),(1562,14942159966418610733060),(1563,3689659573012676001796),(1564,129660983885322677324611613),(1566,1148557008100360354),(1567,1153061709319749815),(1568,1396146124343336982),(1570,15385147564608570695757),(1571,1148547662855405744),(1573,62870636653085369849487496),(1574,1261054627659644933),(1576,990912328840544404),(1579,14021164875011286925388),(1581,140203236540631),(1582,115465402853049207104331808),(1583,1441221708136013856),(1584,207993875794555024665588318212),(1585,108312969494662),(1588,1148555359436914878),(1589,175930249420817),(1590,140204712886460),(1593,115154243070420634778779670),(1595,140203236311206),(1596,68916594074378699415814276),(1597,140752857964720),(1598,968378385771675814),(1601,129757876101284),(1602,1139536064413335652),(1603,4624914339080907636745215457599633),(1605,932341890627543180),(1607,14021056788617746849869),(1608,269902968788186869195566759980),(1609,995409880617107592),(1611,17114800312),(1612,9334908288592877338781),(1613,123622995615119366364069896),(1614,9445881514501657575622),(1615,1819512527466668073),(1616,436900846740586551),(1619,981902380337037398),(1620,936844940499099788),(1621,9150521906049991196817),(1624,4612235516959716245536),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1628,4685909895568832315421),(1629,188022327394323),(1630,2150190453584401461496005454520324),(1631,6457112614906776092808),(1634,8301823051074750234764),(1635,140203236565207),(1639,8523395679381877997718),(1641,4685743240939995267094),(1642,4611965271843002359830),(1649,229253879316509),(1652,16980582584),(1653,1720444885033402462),(1654,69520245219352135872135336),(1655,136348636086288),(1656,140754603163823),(1660,103064911087296948547690516),(1662,1035925232349929606),(1663,140753327890608),(1665,436899197472735254),(1666,1711543788650209312),(1667,1540278906820018231),(1670,193520556703773),(1672,153938137628692),(1673,186922681532445),(1678,140754602934447),(1679,1010197459362780702218998349890),(1682,140203236540623),(1684,1153061707440578750),(1687,1153061708313141438),(1689,9335178530960543547549),(1691,17114833071),(1694,176477321068573),(1697,170979897286676),(1698,1720444884832075831),(1700,139103590695076),(1701,1396185707164614678),(1707,1153045214564941984),(1711,1400686560898859058),(1712,1396185709312139317),(1713,208915598770229),(1716,140203236532407),(1720,1441205211233746973),(1723,1148518522240155798),(1725,140204712960220),(1731,1711436586065633325),(1752,136351858475049),(1756,1130525566690705558),(1758,69219341839931097863897173),(1759,14093884498193632993367),(1760,9224227824150620070045),(1761,1013406683718885509),(1763,3468379745756368781332),(1764,562996686692442132),(1767,999919528229519510),(1769,1396163716931960851),(1770,6004316231099598000573751083728900),(1774,208915598884909),(1776,2576128491667288936085707345477676),(1777,1022438075987951764),(1778,139104932520105),(1779,252559716987521837668862312452),(1780,2251607453362558651177463149805572),(1783,8412679160296561352741),(1786,130855843766437),(1787,19948751844240868136501252),(1789,837764099563708551),(1795,262470492037476332790507159556),(1797,1022632168259496368033604354070),(1802,116558701961237),(1804,119687567288493311217205314),(1808,1022421581635739802),(1812,1153061707440685213),(1813,208915598770235),(1815,5132068671078403787905528015323292),(1819,1387137824704405524),(1820,10773132750418941878293),(1821,13134550210374361653293),(1824,1153061709118447799),(1826,1387164214124453908),(1828,936844940499099784),(1833,139103590449316),(1834,1035923583082487951),(1836,104465954168995),(1837,140203236565158),(1839,98530332310453589293457414),(1842,855785096552431751),(1847,1153061707440324783),(1851,9445881521098122952866),(1868,1261025489326317575),(1869,102266461036706),(1873,105015642783906),(1883,255044968012293734397450125334),(1889,1008906931979452512),(1890,1842018981268070406),(1898,136351724003460),(1901,136349911523349),(1905,1720444885033271343),(1907,1144000075715485717),(1911,828762948696924326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752569 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16418786ed11f5 0x25647518ed50852 0x248450d85730a8a 0x7a41f8805b09de) (w 0x13f449781a305e6 0x12ec047416589f2 0x594751805911f6 0x16842f3808d05e6)) (q (w 0x1c0f4800d17ba 0x13f450d83f100b6 0xcdc67e863a811b 0x2e40b4408f9002) (w 0x1dc05e80db10be 0x14f421384c108a2 0x18ec558856719fa 0x24bc1f88a1b17e6))) (q (q (w 0x1944277892109f2 0x388203bc4fd11f6 0x9d405cc4c101b6 0x2e205ec2b719fa) (w 0x1aa430c89fb0442 0x1dc05e86410d9a 0x23ec082808f061a 0x16c27c84fd00b2)) (q (w 0x3640f4867f07e2 0x2342cd865105e6 0x286c00381e1001a 0xfc402d8a1b1d46) (w 0x120c2068222801b 0x34940508631058a 0x2f74375881304e2 0x186450e884b0b42)))) (q (q (q (w 0x1c0f08a1b0d0e 0x1ab44ac83f100b6 0x13bc490800d11b6 0x1de27e84f9125e) (w 0x8bc03b82bf1bc5 0x25641f8805b1436 0x248400688db0d5a 0x13f427c892f09de)) (q (w 0x1f5449689f680ef 0x1c340bb83a51306 0x68c09e8b570e0a 0x1fb43bf8b34811b) (w 0xff447585c1046e 0x7f4046805f084e 0x16040c189450c0a 0xcbc4a588f90afa))) (q (q (w 0x256408e81a31a06 0x1b6a046c3830d5a 0x2c1c00e832b1976 0x1dfc3868979131a) (w 0x179c3448821102a 0x14f42a1808d0b42 0x1dc42f83570706 0x23e40d186ad12b2)) (q (w 0x22a4425811d1296 0x3446d800703c2 0x13bc49083f100b6 0x286c27e84f9125e) (w 0x7f472d894480ef 0x684575408d83e6 0x210456a870d0faa 0x7844548077094e))))) (q (q (q (q (w 0x3446d811d000e 0x13f449784ef1242 0xc4434d400789f2 0xd446b8400d836e) (w 0x1f7c4cb8b230746 0x1f2c3bf89a113ca 0x25642a285730faa 0x123c42f83650332)) (q (w 0x22a400686910a66 0x168441286510cae 0x1c4ab85f11ca6 0x13e4497894b07e2) (w 0x1e27784fd1242 0x1f5437480ef1c6d 0x6644ac85450ae6 0x70c247885f06ca))) (q (q (w 0xfc472986910a66 0x13f449084f9125e 0x1ada006c00709de 0x21742b9839f0a7a) (w 0x207c4ac877f0fa2 0x68c6b1858f1042 0x17d403bc5e706fa 0x286c53385a90ca2)) (q (w 0x248427c892f07e2 0x13f4006895709de 0x32ac420408f800e 0x97c46d81870d82) (w 0x302c26b8a8310be 0x121436f88210dd2 0x14fc1e78577058e 0xbc43bb87cd0a86)))) (q (q (q (w 0x70c1be81a31426 0x23e40068957011e 0x248427c892f1296 0x3600384ef09fa) (w 0x210426b818704bd 0x1b044108cab0dd2 0x14fc1e785770dbe 0xbc43bb87cd0a86)) (q (w 0xdf44a588f91426 0x378c5ee8832811f 0x2e600683f1036e 0x68c277808f1241) (w 0x1c27c84fd125e 0x15d40c38e18811f 0x18403287d115ca 0x39418588070eb6))) (q (q (w 0x129c24788410172 0xdf44a588f9090a 0x13e449781a30c96 0x1c27784fd1242) (w 0x109c4bc83e88173 0x39402f8753036e 0x4743478b391506 0x13bc49083f111b6)) (q (w 0x13f449781a3001a 0x2e4003837d09f2 0x36e5098006817b 0x22bc60586e901a9) (w 0xf3c163808f10be 0x2f418e80db0eee 0x1c4a5837d0172 0x13e427e892f0346)))))) (q (q (q (q (q (w 0xf241cf8a14811f 0x1ddc46d83011daa 0x59c34d895f006a 0x25643288de3141e) (w 0x35ec2d08a17128a 0x23c4ab85f1008e 0x13e449783f10346 0x1c27784fd1242)) (q (w 0x1da006c1c3001a 0x248427c892f1436 0x394c4ab800709de 0x16a42fa865109fa) (w 0x1e1f8800d14ce 0x27d2006c0a10905 0x277201ac1350732 0x1de4d089790a8a))) (q (q (w 0x23e1158cbd0611 0xc1a050c6c31a51 0x79c18940b98266 0x35627e88a8817b) (w 0x5ca06dc6c51299 0x22c2099c081020e 0x1944329867317ba 0x27e04f805c826b)) (q (w 0xd820b2cd3d1085 0x111c1af417b89ee 0x3540bd41b789a2 0x822011c8a90046) (w 0xc4a06ac46b06fa 0x13fc454417b961e 0x2a52011c0231142 0x12642fb8a110486)))) (q (q (q (w 0x1fec30782308413 0x3f425b421b8f16 0x2b405783ce81fb 0x12b40788882815b) (w 0x277c36d834a8447 0x4bc10b89e68463 0x8de3678022842f 0xe48a80031249)) (q (w 0x1dda120c22310ad 0xf243a1864d19c6 0x68c1b6834314ba 0x186c0064271874e) (w 0x2b4c20d84210a7a 0x19cc13a83ed152e 0x2ea45ff87a30cc6 0x68c43c81e70d8a))) (q (q (w 0x194434b400d874e 0xade2f886c50b46 0xafe4828b2904e2 0x329a162c0f7159d) (w 0x58433982d9049e 0xc0650888790d32 0x179c04786e30c81 0x1ec467c87370dd2)) (q (w 0x148c653846715fa 0x2d6441d84a70602 0x2844472891d027e 0xb14000891b0ba2) (w 0xdec42a86c509c6 0x245c0d1836d06f2 0xb142718ac909fe 0x1e8c23b8620811f))))) (q (q (q (q (w 0x1b140008b4d056e 0x3f430989048603 0x1c1450789cf0bfa 0x174404780f313be) (w 0x246c1b683011232 0x13fc48b81a30002 0x201a047c6c5044e 0x138a07ec0f300ce)) (q (w 0x1c2c51487d1075a 0x68c48e830b0eb6 0x37bc04784ff122e 0xc2611383011232) (w 0xc2407b87b91121 0x7fc61a830a8613 0x1dfc39b86e90696 0x24942f385930fc2))) (q (q (w 0x3f418484790d3a 0x24646f7857f0ba2 0x246c472891d0602 0x13fc48b81a30002) (w 0xc0604786c5044e 0x1c3439b81ff0461 0x34c11841ff8efe 0x1ddc514880700c6)) (q (w 0x1d6c3858139141e 0xefa118c1a30616 0xbe4689833f07c2 0x107c54a827510aa) (w 0x249451589711626 0x44c31687810462 0x20ec2718139094e 0x1d6c034870b1452)))) (q (q (q (w 0x239448e830b100e 0x245c0d1800110f2 0x23c362822709fe 0x18da118c2c50602) (w 0x1f9411a822b15be 0x24142b68a070842 0x168c1f084d90afa 0x37bc2f880db0b52)) (q (w 0x23c16282310386 0x68c36280011236 0x23e11384ff122e 0x136415f80b51249) (w 0x36c2f888790b52 0x89c27f89170052 0x23c1ca88cf03fa 0x36e000891b0d8a))) (q (q (w 0x2d449282710019 0xa443c800709c6 0x233c0fe84ff122e 0x246c362808f072a) (w 0x2492006c0db0002 0x283c3bb85871086 0x379446784ff122e 0x9d2047c00d0046)) (q (w 0x17e474d8ca7049e 0x1a7433986750bee 0x8c36288790d32 0xaa455540db801a) (w 0x1eb43b486e91342 0x221417387b10f4e 0xe9c4c08119022a 0x329c2338587124a))))))) (q (q (q (q (q (q (w 0xde442a85350a46 0x247407b837b06de 0x448d81a311ca 0x340118de5119e) (w 0x13fc48b84fd120a 0x1b141a7836d01b6 0x329a115c00d0046 0x1944339849517ba)) (q (w 0xdb411589191752 0x8ae00680230d8a 0x12546a488b30b41 0x17c436286510ce6) (w 0x2eec1268ce88463 0x1b1422c84551ca6 0x344c00d8c36846b 0x1c74514813f02b6))) (q (q (w 0x1d6c3828119022a 0xd3c4bb856d0d4e 0x241448b80f10346 0x148c653424d8b0a) (w 0x8d41268855071e 0x13fc3628231175a 0x340118de5119e 0x2bf2118c22b09fa)) (q (w 0x15b43ad87051452 0x119c1a780f712ee 0x247429a8523194e 0x379446781a30d8a) (w 0x13f4482800d0046 0x246411584ff122e 0xf9444a42358462 0x594607888d07c6)))) (q (q (q (w 0x3c4126c1a3074e 0x1ec61683c4849f 0x25ac36d8df7014e 0x1c74514813f02b6) (w 0x1ddc3828119022a 0x25dc2b686a70eb6 0x3c412789250dae 0x239448e823510aa)) (q (w 0x8c6f288cf0346 0x8ac27f8917001a 0x13f448282311232 0x23c2af8ca680f7) (w 0x26ac30189770bee 0x247412789250dae 0x3794467887911ca 0x13f4482800d0046))) (q (q (w 0x246411584ff122e 0x2492047c07b0462 0x1b1443c81611a6e 0x22403d808f10aa) (w 0x23c42a834301ee 0x2414115807b01b6 0x8c6f288cf09fa 0x13fc48b81a3001a)) (q (w 0x1ee2a3856e801b 0x8a047c25b0045 0x312c34340db83c2 0x8a0f0ce490bc6) (w 0x1854207422b84ae 0x63404a88f68463 0x66454042358322 0xcdc1058390849f))))) (q (q (q (q (w 0x95e38982f31cb2 0x395205fc071017d 0xeec0c886490132 0xc740358add0ab2) (w 0x65c34f819505e6 0x1ac1798a7680d7 0x1ac38989cc80d7 0xf9c497406b85e6)) (q (w 0x1ae0d1806b0776 0x33f41108099017d 0x2fe76180810252 0x2fc19b82f7125d) (w 0xc6205fc3bb05e6 0xeec05f871304ae 0x2fe42b883d1d86 0x82c34381850c7d))) (q (q (w 0x1c4c12b8e59066e 0x32aa12bc3bb05e6 0x110c40085e305ee 0x28428b84a91a5e) (w 0xeec17988030d86 0x1ad4005425784ae 0x156436180a10d06 0xeec094812504ae)) (q (w 0x68c0cb806b017e 0x217a12bc195033e 0x1ac05f825709fe 0x6540cf81a3032e) (w 0x24ba05fcd6900d7 0x1ac05f80010346 0x2fe0d186f080d7 0x5a212bc4ad1649)))) (q (q (q (w 0x5a604083b502fe 0x20f20bfc0510181 0xd9c5ea425b8346 0xe4404187f106c6) (w 0x3a8c1d881070202 0xf9c1c5833b0856 0x68c179887d125e 0x9c60cf825b032a)) (q (w 0xe440178cbf066d 0xa5411980811d46 0x21f4761810707f2 0x67c12d82710346) (w 0xaa040c19505e6 0x3b52015c099094a 0xcdc159802b1712 0x5a2015c2f3076e))) (q (q (w 0x19f46764169820e 0x44f6865d15a6 0xf74219843907be 0xe440b48ed5087e) (w 0x4a409682f30a32 0x2e244454169824a 0x1ac0ca802b02d2 0x2e24420402b8102)) (q (w 0x204015806b833e 0x1ae03580808057 0x3020b4cb890101 0x15c2c88493010a) (w 0x222c04a82631d46 0x1ae447d40c18952 0xedc751839103ca 0x5a444580c1050a)))))) (q (q (q (q (q (w 0x654040802b00d6 0x1ae0cb885e8057 0xac0358b89017d 0x20651c8ae48057) (w 0x30601582f700d5 0x8d402b81310265 0x4cc0bf88fa82d3 0x124c0428ca90722)) (q (w 0xcfc0d5825d02d2 0x5ba0b4c4a905e6 0x98c645818104ba 0x3a8c1c8808305be) (w 0x5a20bfc4a9076e 0x5a60bf81331daa 0x26466280850925 0x60625483910ffa))) (q (q (w 0x26c76a8a5901bd 0x14ac12e84930356 0x4040b641ab8952 0x6ac0b4816d8292) (w 0x67c420817f0302 0x65401582f70182 0x24bc01582f71116 0xae01582f70346)) (q (w 0x1662060c6710491 0x13dc47d41698a66 0xf6427b888a82ff 0x6ae27e888a8303) (w 0x8d61ec84ff1115 0x1f145fa87a9043d 0xe5427b80230f8e 0x26ac3df8afb069e)))) (q (q (q (w 0xf8431b86050c46 0xf6400087d304d6 0x9ae27b87c48493 0x1efc3e080cf0a8a) (w 0x68c12486c50d7e 0xf443ca80010fa6 0x1e743cd82350fe2 0x116422284310932)) (q (w 0x33e47d83fb08b6 0x33c124c1ab07b1 0xcc0c087c4819f 0x179c5778681103e) (w 0x1fc43ce86650b46 0x33c6a487bf046a 0x60612483df18c6 0x1f1c0118e2b16c9))) (q (q (w 0x28a417b8041103e 0x87c0d18afb0f62 0x1e543ce84f70f8a 0x8d43f883e107a2) (w 0x224c64b8d490f7e 0x222c2d185e70302 0x318c1ef80cf07b2 0x6fc1828cb08493)) (q (w 0xfdc0e086630346 0x179c124878909aa 0x604449888b0b46 0x318c1ef8d490f7e) (w 0x33c11a87f107b2 0x8ec0bf87c4819f 0x6060d5817f8f3a 0x10fc21c84fd1025))))) (q (q (q (q (w 0x5fe0bf81810866 0x1daa0c0c015059d 0x4b43d04017802e 0x6fe0cf825a8357) (w 0x12320e0c7b70475 0x1b143d142358d86 0x96e48f823a8493 0x154a05ac0070169)) (q (w 0x2406f42718d86 0xaa62eb85e081bf 0x71a159c6090fcd 0x176453741c7840a) (w 0xb162eb8c90857f 0xef2167c3d308c5 0x69c02643018026 0x4d60ea8134809b))) (q (q (w 0x8a0eac2db0045 0x76c01142db85ba 0x6160c2802283b7 0x8a16ec3450045) (w 0xb5c01142e185c2 0xb5616a802285af 0x8a03ac0750045 0x77c011406f80de)) (q (w 0xc16389802283bf 0x8a105c20b0045 0x83c011420d841a 0x85610a8022841f) (w 0x8a109c2130045 0x1cc01141e383c6 0x92e125802280e7 0x8a122c2450045)))) (q (q (q (w 0x8440114247848e 0x10602080228423 0x8a129c2530045 0x964011425184a2) (w 0x8e12a802284b3 0x7ba110c2270441 0x89c0f541ef844e 0x95611382e283d7)) (q (w 0x107a171c227063d 0x68c3ef4227844e 0xc46078850c8613 0x23ea18cc0db0b49) (w 0xf6c2e3431f89fa 0x1f041ef86110aa2 0x67c63587f68657 0x3a45728ae8868b))) (q (q (w 0x68c1be86ff01e6 0x1e721a6c85d0546 0xc7e0bf831f15f6 0x163c072836d0529) (w 0xbdc64b87c11536 0x68c0bf831f05e6 0xf521a7c4ff0fe2 0x87c6838577088e)) (q (w 0x3d43d887bd0faa 0xcbc5ba8b6501d6 0x68c08e8d03095a 0x1f0464b8041043f) (w 0x1fc41a787c702ce 0x5fc3ca83d109fe 0x211c00087d3063e 0x5fe47d826b11f6)))))))) (q (q (q (q (q (q (q (w 0x2f2a135cc31147d 0x28a18fc2e1035a 0x4b46bb83bb0902 0xd3e108817e8147) (w 0xd465bc8b530db5 0x15741abc41b09d9 0xfd409385a907da 0x19344ed435f8b52)) (q (w 0x7c010801b0606 0x252c0008940803f 0xb6c16b82748043 0x25604a82208607) (w 0xcec1cf86590a59 0x84c2e78113067a 0x9ea1b0c9a112f2 0x1594051427b874e))) (q (q (w 0x1cc037817e8147 0x104c10a85cc86cb 0xe3e1c18a6a86cf 0x9621daca270d45) (w 0xef619e833b0986 0xd3a1dfc2db011d 0xbee4e689cb05f6 0x5240a58dfb02fd)) (q (w 0x176a0c6c18d0322 0xdd4471434f81b6 0x13a423784e686eb 0xf462c48688878b) (w 0xb3464f8c2d0645 0x3b0c75182848647 0xf4e43e81df030a 0x8aa12bc25710ad)))) (q (q (q (w 0xef6108806f077a 0xf6619b828f04a5 0xf6e1d4860917c1 0x1a5420b84550485) (w 0x30633885f70182 0xd9a0edc1db0045 0x61404743678c22 0xf76106805104ea)) (q (w 0x5fa045c20f0115 0x2e0058011002a 0x462fa82db0c81 0x94a00ac0db0b51) (w 0x26404a43dd87ba 0xa4414b808e812b 0xf7e0c283588523 0xc14108812f0b89))) (q (q (w 0xc141a383de825f 0xa4c0528624868f 0xc6400a805b0ca2 0x1ad400543df8aca) (w 0xfc636180a107d3 0x1cea1fbc09b0015 0x1b940a2866905da 0x516169874b0e1e)) (q (w 0x4c004800f02fd 0x2a3c104800a8013 0x3e33886bb0ac2 0xefa009c3f5040d) (w 0x19640bd4207830a 0x5ee2d485a307c2 0x8264e7898315e1 0x94619a828f04a1))))) (q (q (q (q (w 0x1e4219ac29b0c81 0x156c00543bf83c6 0x3062b086bb0182 0xcaa0ecc2f503b1) (w 0x322037c06f00e6 0x3260d3808303aa 0x75616b820f04b1 0x96610983bb066d)) (q (w 0x349413a82a10655 0x36c57c87910116 0xd9c34f85810f06 0x327418184748543) (w 0x18442ac87af1382 0xc4a195c6c30a9e 0x2f2209c107179a 0x1c400940bd8262))) (q (q (w 0x12c4402401383d2 0x534026441f85de 0x14c110404d8abe 0x109622682a8829b) (w 0x33617780cd064d 0x2cc434480250561 0x1092158c9830412 0x260c6b18b311856)) (q (w 0x186420b42ef86fa 0xc82193cb4d0182 0xc7446486db16f2 0x10962fa8cfe8643) (w 0x2a214c5430d25 0x36c01144318a3e 0x1cc0f1808e8867 0x60c0458acc83c7)))) (q (q (q (w 0x22e004861118d2 0x69c4d983f7018d 0x2a0c1c2e1018f 0x128400543f7892e) (w 0x2d840c4856302c6 0x2a541cb83b70132 0x2454781a7025a 0x98c2b1832c8133)) (q (w 0x69c09684970136 0xba414041638012 0x1dfc37484fa8313 0xba632a869a8503) (w 0xb2c67780c71081 0x2102196cbfb058e 0x60e5fd8cef0306 0xce21cbc97d1a21))) (q (q (w 0x24751827505f2 0x3e004800e8873 0xfbc0b7814902fd 0x204c2fb80850d4a) (w 0x5be2538a8f034e 0x17c457c82890015 0x2d6452b8b1487df 0x110e279892e887f)) (q (w 0x8d436186830015 0x84419d42358352 0x14c4290800a889b 0x76e03981da88a3) (w 0x1f3456d89cf0ea9 0x15cc06a857688ab 0x1c344c1877d0faa 0x6c206ac7050e16)))))) (q (q (q (q (q (w 0xfc00f86e90502 0x2a8c09f87b10546 0x11ac0db8d71079e 0x15cc2bb87770e0a) (w 0x13bc48885690ada 0xdec0d188f91296 0x111c1eb401f81de 0x132c2688577004e)) (q (w 0x283c4e787d513e2 0x9e07b87050e1a 0x1e5c19684890f65 0x4fc0328b9d1646) (w 0x4642a38183004e 0x6246078379151e 0xe9c0448a351302 0x3dc0d188f91296))) (q (q (w 0x1492013cafb12ae 0x1ec2238cb304be 0x13442b985771812 0x1df43ea84fb117a) (w 0x1c2c3868a0f139e 0xfe07b81a30e0a 0x1dfc1408cb30a49 0x15dc3d88489015e)) (q (w 0x1c0422a80d30ae6 0x2a8c09f806100ca 0x13845478183007e 0x3dc0d188f91296) (w 0x25640138afb12ae 0x244457d8957001e 0x24bc00f885f09de 0x7e00f892e804f)))) (q (q (q (w 0x58c01fc76f02dd 0x236c420807b8132 0x3c4ac8089087e 0x2d0c0e1835e8113) (w 0x273c265864d0956 0x236a04cc0f7141e 0x21045ce803f02c6 0x31345518b091646)) (q (w 0x252c3bb8705132e 0xdb4007895911f2 0x255c044836f06f2 0x3e07b81a315f6) (w 0x2af449d85f10131 0x2bec4ab80f7001e 0x13bc488801f10be 0x9d2007c027125e))) (q (q (w 0x2454a401f8012 0x2260048390804f 0x105a04cc0090765 0x245f541638012) (w 0x6260048be482df 0x145207fc00901fd 0x2428c41b18012 0xa060048aa084eb)) (q (w 0x178a196c0090811 0x2458643918012 0xf5e004861e8767 0x3a8a204c0091ced) (w 0x2434344178012 0x116e0048bf688b3 0x58205dc0090175 0x2402b41618012))))) (q (q (q (q (w 0xd56004835480af 0x77205ac0090169 0x245b041dd8012 0x11be004862c88c7) (w 0x30f2052c0090149 0x2414744758012 0x11e60048ba0851f 0x22c222ec00908b9)) (q (w 0x2413844818012 0xa4e004829284e3 0x280202ac00900a9 0x2424e448b8012) (w 0x78600481e0891b 0x632247c0091101 0x24128418d8012 0xc0e004830284a3))) (q (q (w 0xf7a1eec00907b9 0x241ec43df8012 0x30600480c087b3 0xcaa150c0090541) (w 0x24026432b8012 0x260048326809b 0x4fa007c4f3001d 0x2bec483432781aa)) (q (w 0x2b9420f87a6892b 0x107e18e88c906a2 0x3a24bc2df00ad 0xb6c0ed400f89ee) (w 0x2354114894683b7 0xccc04a81908453 0xcce27c892e812b 0xe1409c449d8a8a)))) (q (q (q (w 0x68c1bd87e2870b 0x12962538caa8943 0x21020d0c1a11d31 0xbac15f44a5894a) (w 0x1c0c5cf89a100ee 0x256435d842c80ef 0xec61d88dc085d7 0x10b64ce86eb0919)) (q (w 0x4f21c2c1a30709 0x23e446d811d01aa 0x12de0d1800f1242 0x13060d180ef064d) (w 0x8d62938a1d0469 0x1b0c1dd868307e1 0x3a401681448987 0x250c1528a0f1306))) (q (q (w 0xe9c66983490ec2 0xdf4173811d1ac2 0x13e423d402d8cca 0x255c07d866a828b) (w 0x217c2a2892f028a 0x116a152c00f1242 0x47435342e78426 0x1aec4978c3f11b6)) (q (w 0x14f40078921028a 0xd26152895910be 0x3434056844b0f3d 0x1c743e8877702b6) (w 0x150c26085c30c02 0x56e077837b0a7e 0x1c144e78b830cd5 0x3bc0078921027e))))))) (q (q (q (q (q (q (w 0x19dc19886b288b7 0xa5c14888130046 0x4467f858d087a 0x1b0c23c84a305b6) (w 0x24ec2f2866a8523 0x1a442082df084a 0x11e422d805f0522 0x3c49088d911b6)) (q (w 0xa4636180ef06f6 0xd244ab815b125e 0x217c03582a512b2 0x3c490894b11f2) (w 0x12344ac42978a7a 0x255c23d8533093a 0x2442152c53d1242 0x24bc16dc4f915f6))) (q (q (w 0xa5c15289210a8a 0x1b540c34331801e 0xd260328ae51c32 0x69c65585ed08b9) (w 0x46c08b83491082 0x35409f81390226 0x23e446c88db0d82 0x68c1be853d1296)) (q (w 0x2bec4888a1d17f6 0xa5c1988959054a 0x3521a4c00f1242 0xb0c21744258346) (w 0x109409e87f5087b 0xdf44a588f90306 0x28742a1853f0346 0x24ec490833112b2)))) (q (q (q (w 0xa9457d8911000e 0xd24079800f052e 0x204c30b8b70884b 0x10bc4e684450caa) (w 0x35409e80350226 0x23e421282e3096e 0x14fc0d1853d1296 0xcc44ac8a1d0a86)) (q (w 0xa9457d89111242 0x10f206ac00f052e 0x1dda212c06113ea 0x72c16383cf1426) (w 0x10944208183018e 0x2fec1a480d500be 0x24440038a1d1276 0x68c29f854315f6))) (q (q (w 0xdf4490894b11f2 0x25640078297054a 0x2bec15240c78662 0x24bc11a8911001e) (w 0xa5c1988959018e 0x1bbc37f40c78a7a 0xdec1ad80d58752 0x11ec003893b05d6)) (q (w 0x3bc035894b11f2 0xdec36388db0236 0x248442f80c70942 0x1b545b44235801e) (w 0xdec063823512ae 0x51211ac85f01de 0xa5e11a892f001e 0x1ddc41086e119d5))))) (q (q (q (q (w 0x1d4c50786e91342 0x2444003893b0dfe 0x19941ad83a901f6 0x128c4a588f912b2) (w 0xa5c4ab8235125e 0x1ac07786c90236 0x248442f837b018e 0x156414840fb801e)) (q (w 0x24bc035885f01f6 0x35207dc297046a 0x23e4364835b0236 0x11ec003893b1296) (w 0x3c49089570346 0x63c09f40d5818e 0xb8465542358346 0x8d606382348523))) (q (q (w 0x2f1a14bc1a3031d 0x1b6c591890f0c12 0xa42152c06515ca 0xa944208291894e) (w 0x8d414b81390236 0xde406381a30bfe 0x252c36080d506de 0x236c23d80fb11f2)) (q (w 0x255c023894502ce 0xec211ac00f1242 0x32ac76a845d11fe 0x20b425381a7132a) (w 0x174436881ff1082 0x1b0411a82e30396 0x59c46d80d506da 0x3ec299894b11f2)))) (q (q (q (w 0x11ec003893b128a 0x255c02381a30bfe 0x356063800f1242 0xd54364811d11b5) (w 0x3544ac8c6d06da 0x14cc49080c70346 0x3ec007895708f6 0x3c4ab847b0666)) (q (w 0x27846c385ee81ab 0x26843e8882119d6 0x1bfc3a9875b0dd2 0x19941d483a31312) (w 0x252c47c89590086 0x68c364811b043a 0x3c490837d018e 0x2bec48880071276))) (q (q (w 0x68c193423581aa 0x1df41a683ce852f 0x1c143858a0f1306 0x2ab2175c1a306fa) (w 0x30744c4877507aa 0xc1c1ba86470c9a 0x46c1758117043a 0xbae1be81a30d92)) (q (w 0x1f443bb80ad0ae9 0x2512193c75b141e 0xc9c722806505d6 0x60c47c894b052e) (w 0x68c07d8235143a 0x31c1be800f1242 0x2bec48880071276 0x84c6bb406581aa)))))) (q (q (q (q (q (w 0xc9c183806505ca 0x236c47c8183052e 0x8d450e811311b2 0x1b2407d8afb1222) (w 0x3541be80c70346 0x32aa032c00f1242 0x273442082f908ba 0x2fec03282e3087e)) (q (w 0x44c3608235143a 0x2364364891111b6 0x3c49081a315f6 0x3541be80fb018e) (w 0x24bc16d80d480cb 0x63c09e406580ca 0x2b63bf80ac81ab 0xff427386e70f7a))) (q (q (w 0x17c26f84270956 0x27e206809e831f 0x5f404e80271031 0x204c1cd841b00ba) (w 0x33c76a8211013e 0x9e36083eb07e6 0x12e45fd818f0305 0x35402f802709be)) (q (w 0x14cc0d180e5018e 0x3ec03280f71222 0x11c4a2816711b6 0x1764ac800f1242) (w 0x33e1e480c5121d 0xf3c06782c70949 0x17408d86db13ae 0x3cc063894b11f2)))) (q (q (q (w 0x3ec36081a301d2 0x11c4a2816711b6 0x24444ac800f1242 0xa9202ec06501ee) (w 0x137c25c818300c2 0x252c47c805f004e 0xb2c42040278a66 0x243c14f841503ba)) (q (w 0x275c57286db1646 0xdbc01380d50236 0x252c47c805d06f2 0x3a407980e5018e) (w 0x3dc48885330346 0x59c46d80fb00ca 0x3c4908047128a 0x7fc0e2402792b2))) (q (q (w 0x3a402ec1cb0ba2 0x11c4a280270346 0x24ec063894b11f2 0x19407b8911000e) (w 0x9e007892112b2 0x74436d87750689 0x251403b82130342 0x236c0d1894b11f2)) (q (w 0x121c21240478d5a 0x11c1ea80d50dce 0x3a4079894b11f2 0x19944c4837d043a) (w 0x68c007892112b2 0x2444003893b018e 0x9c4ab806501ee 0x10bc4048344808f))))) (q (q (q (q (w 0x11c08d87f50db6 0x252c47c82911082 0x262410e80e901e6 0x24ec06381a30cca) (w 0x3ec1be86c1000e 0x9c4ab86ad11b6 0x2444007892112b2 0xe62023c06501ee)) (q (w 0x243c4fb86db173e 0xea41d18047095e 0x1994021821d1312 0x68c013895706fa) (w 0x3cc063894b11f2 0x2444003893b01d2 0x24844ac806501ee 0x3dc4888333001e))) (q (q (w 0x14cc216402780ca 0x19407b891101f6 0x31c6084043804e 0xdf400789210346) (w 0x23ea023c04312ae 0xd9c173821303b6 0x2dc4331898880ef 0x204c2338617085e)) (q (w 0x33e4a588f90dd6 0x2c8c715858b09ad 0x21741e780c50546 0x1dfc37489830092) (w 0x15d43ea87cd0f96 0x111421783d5090e 0x1ca403b8945019e 0x236c3698ae50d82)))) (q (q (q (w 0x44c08e811b0fea 0x252c47c8183008e 0x31c10e80e901e6 0x24ec00789210346) (w 0x10c4ab837d000e 0x19407b8911143a 0x2b52013c02701f6 0xbc2023cb1514ae)) (q (w 0x1c49d80270396 0x31c03280f71222 0x68c021895706fa 0x19407b89110666) (w 0x10e53986a0804f 0x2df2024c9b102b1 0x2c7a032c1090c52 0x205c4ea40778d76))) (q (q (w 0x72c17740c5833a 0xbc43e682a3059a 0xdf42b98ab9044a 0x19a455f40c78476) (w 0x33e3a789f7185a 0x3f206ac5590985 0x3449140f78392 0xd45da842e801b)) (q (w 0xd638287cd0fca 0x12c2a4819f0059 0x2452016c11d04de 0x4940bf40fb80fa) (w 0x3f617d812905f6 0x24140acc4fd004d 0x131417e417d801e 0x9c007800d02fa))))))))) (q (q (q (q (q (q (q (q (w 0x63e08e897e82fb 0x2aa441685130c71 0x9c6b087670ed2 0x7b403b41c582fa) (w 0x63c386839f0faa 0x68c0be811d1a22 0x34dc0b4816080ef 0x1dc70a81618b0e)) (q (w 0x5644898907122a 0x62203bc027038a 0x5a629e85430c6a 0x8143de80ad1bed) (w 0x2b5c27589730dce 0x2c22283d502d2 0xe7c1d282ff0d6a 0xcbc68180f301d2))) (q (q (w 0x24540d1838516da 0x564485890d120e 0x474464807706fa 0x9c000817d038a) (w 0x1dc0ac88cc80ef 0x1dc27f802680ef 0x1dc16e866080ef 0x1f40be4077804e)) (q (w 0x4e203bc077015b 0x1ddc38283c914c6 0x23741b584cc81d3 0x2b6408e804a81e7) (w 0x1dc36280f3015a 0x2342025c02702fa 0x68c0cb892b005a 0x1b2c36280f30096)))) (q (q (q (w 0x2b84013817d00ee 0x9c03b86bf015a 0x3c27e8868805b 0x12e01380770d8a) (w 0x5f4079c37d0b1d 0x13f424a41698096 0x9c03b86cb02d2 0x3b0c21c404b8096)) (q (w 0x1d461080c91c92 0x2fc0df82e1094e 0x1b2c02581950346 0x9c01682dd00ee) (w 0xb44398b32805b 0xb601380770d7e 0x3c11484fd0fad 0x2b62025c0270002))) (q (q (w 0x68c2a28167018e 0xb4025802702fa 0x13f45c4846880ef 0x1c49340bf899a) (w 0x12c5c488d104f6 0x9c016822700ee 0x12c5c484948097 0x3c1138077017e)) (q (w 0x3ea025c02d004e 0x89c025817d192e 0x12e0ac802d004e 0x89203bc1a301e5) (w 0x31c0ac890d193e 0x5f401685450346 0x191c05c40bf8746 0x1dc43c78a0f0fa2))))) (q (q (q (q (w 0x2fc3ba87770efa 0x243407b86db0696 0x242c5228a2311c2 0x5640138001018e) (w 0x5f401685450346 0xfd423b81ea8173 0x2e41b68249056e 0x1dc489880d0d3e)) (q (w 0x68c06381590002 0x9c0be802d0a8a 0x2e402e8c848173 0x238403b89131446) (w 0x68c063890b121a 0x9c000800f0a8a 0x1760ac817d005a 0x1740ac8849004d))) (q (q (w 0x181c1ff804280bb 0x1f402e40438a96 0x1c4213405d82fa 0xfb416f841903d6) (w 0x2c63d86a50b7e 0x3c1dd82ff0212 0x1afc025802d0002 0x242a03bc4a7004e)) (q (w 0x2b8203ec00109fa 0x2da202ec02700ba 0x3bc0ad83870f9a 0x14fc10e40b98346) (w 0x19041638224817f 0x214c24c85f706f6 0x5842c3800b0a7a 0x68c0258109187e)))) (q (q (q (w 0x9c0ac805d0d7e 0x19441218254818f 0x16fc5ee85f3051a 0x1264016807718f6) (w 0x4241dd82ff0016 0x1de02580270d7e 0x29142a182cf0615 0xd450782731016)) (q (w 0x1dc48481cb0ba2 0x42417f800b088a 0x1afc025807d0776 0xdf405f802700ba) (w 0x21a405c88530346 0x2434470800f018e 0x3e0ac817d005a 0x9c00781591091))) (q (q (w 0x2e74388400f815a 0xb61058336804f 0x11fa01ac52f0861 0x31f2025cd250c3a) (w 0x126c1fb405d882e 0x1f620583ee80ef 0x109a056c2d51709 0x287400540b99486)) (q (w 0x28e40a140c78096 0x14fc25986670ea2 0x45c57240ef92f2 0x3de2df800a81e7) (w 0xaa207dc5b71a89 0xd0c6994109888a 0x4141194143801e 0x397a0acc00f02a2)))))) (q (q (q (q (q (w 0x12d46e98cbb078a 0xc74464878515ca 0x1124162415b823a 0x8ac147859082c3) (w 0x3c108830504a6 0x5f640b8ca082d3 0x27ba0c4c97b1c15 0x2afc1e487750c8e)) (q (w 0x2f20c7c19d0706 0x656007872b0cb2 0x8943e682cd0561 0x65e1c1819d16d2) (w 0x12b44cf80f9098d 0x1dfc40f857881f3 0x15dc07c87b11452 0x67411d8383017e))) (q (q (w 0x1dfc4f282b081f3 0x150c07c87d50f9a 0x8ec0ce8383032e 0xefc10a817e81f3) (w 0x7163a682d2832f 0x15cc2bb854102c1 0x29ec0bd416198ba 0x5ee00789cf1306)) (q (w 0x306c13584890bdd 0x209c548860d1a8a 0x5ec3bb87610f9a 0xe0460c8a350a8e) (w 0x29ac1d3836d06e6 0x3c33280db0346 0xc5422f8dbc8393 0x1c0e489108397)))) (q (q (q (w 0x185c24141d19296 0x122c005809f00a6 0xd94281812702fe 0xf7c07189b907ea) (w 0x14f44ac894b09c2 0x27e00780db0b7e 0x3b14616840518d5 0x24e45ba874f085e)) (q (w 0x248408e84ad0a7e 0x12144a58187013e 0x15cc488860d08d6 0x27e0e880070346) (w 0x76e00781a703c1 0x256404f884119de 0x27e306848503a2 0x1f3c3ec80eb0995))) (q (q (w 0x25140bd86470c8a 0x161415882a106da 0x30ac4e780db1296 0x3c00389111306) (w 0x1dfc3b489831a0a 0x27c3ea87cd15b6 0x256400389110346 0x195c1af409f83a2)) (q (w 0x7862f88d4903a3 0x27c11d89571242 0x3c003891101b6 0x5860b08680813f) (w 0x17243ea8821105a 0x68c3328a6b0702 0x72e00781ca83d7 0x19bc04e815d0529))))) (q (q (q (q (w 0x1164052817f024e 0x14140e581e703d2 0x1c48884e11372 0x1ae429e89591296) (w 0xcbc4fb409d801e 0x14fc49c8177074a 0x2324490811d0eba 0x5de0d188db1296)) (q (w 0xdb42828a050349 0x5dc270809d1372 0x11ac4a588c9030e 0x18346d881a30ae6) (w 0x69c1808caa813b 0x14f404e88410722 0x68c3068573090a 0x24444a581eb12b2))) (q (q (w 0x232404f8585000e 0xb0204ec00f11b6 0x2c1c1908c2b1a0a 0x2b6c3bf870d1306) (w 0x5de0d187d50f9a 0x252c0038911013a 0x27646d88c9013e 0x122413681fb0161)) (q (w 0x11743158bfe83db 0x32ac196809b0906 0x7b4420884d007e 0x15cc2bb853d0a8e) (w 0x25641d38a351296 0x68c00389110012 0xd0c2f8828917f6 0xc84191403f801e)))) (q (q (q (w 0x1da43868a91160e 0xfc3ea8adb0efe 0x244403e894503fa 0x25641a181a31296) (w 0x1be400780070012 0x27411d89571242 0x27c00389111b62 0xfe00788c911b6)) (q (w 0x36c0e481e112ad 0x24844a580071222 0x9a03ec00f0dfa 0xd4c068814700ce) (w 0x1c6c51b890302ca 0x151c3cf844b088e 0x66451a85730aee 0x9a2013c3a70162))) (q (q (w 0x1da4386898d181a 0x9c3ea8adb0efe 0xe9c0cc894b00fa 0x1f62013c0071222) (w 0xe8413e81150036 0x4e409f8945074a 0x1c146638d71166a 0x372449087770ec2)) (q (w 0xe0c1118209023e 0x1c48880b512ae 0x256400781991296 0x11240e94027804e) (w 0x2c240db879f1452 0x217c76d802680fb 0x1c48888c9007e 0x123c1f4402791b6))))))) (q (q (q (q (q (q (w 0x3c5ee872b014a 0x2762fa8b44807f 0x2d400681670005 0x1c31e891309ee) (w 0x13dc0064003801e 0xe001809f8476 0x1c00188b711b9 0xc6c0ec4003804e)) (q (w 0xd0448a40a5801e 0x1c0208c9709ee 0x1ab427140b5801e 0x59630b81f0822b) (w 0xe7c35a83ed0015 0x6540728165072e 0x1944678845900b6 0x3c08e81fd007e))) (q (q (w 0x102429e817c8333 0xfc25386510eda 0x214c06e80471072 0x1afc271811d0332) (w 0x18f405a8115122a 0x24740e440b5800e 0x5440bf40dd91de 0xc0c11981e307ba)) (q (w 0x218c5ba80a501ca 0x249408e8223095a 0x10464b84f701ba 0x3c0d180b501b6) (w 0x23bc52581ea81bb 0x87c27b8924822b 0x45400089531292 0x4562c280b501ba)))) (q (q (q (w 0x329c1cf850303d9 0x59435985bf1076 0x5bc32881e70eda 0x11ac29e8d1d007e) (w 0x5dc3068573090a 0x3740d180b51492 0x3c08a84f70d7e 0xc4c210846e81bb)) (q (w 0x5bc35981e700b6 0xfc68e86510cb2 0x32845ba853d01ca 0x1afc06e811d095a) (w 0x3c05a81a3022a 0x11643288cf0816b 0x72a06ec00f007e 0x233c332858f06da))) (q (q (w 0x10464b84f711be 0x1c466802701b6 0x13dc0134115801e 0xea439c864e82cb) (w 0x3ac01983810b6a 0x163c0e08c1917a6 0x68c33285451536 0x20d2019c00f095a)) (q (w 0x394503876d00d2 0x16c0ca83e10842 0xcc46f86bf01ba 0x59446780f9109e) (w 0x235c46a81a3022a 0x1c2c280b5119a 0xc01380011192 0x3c0094003801e))))) (q (q (q (q (w 0x9e11d800c8027 0x1b6036807102fd 0x87c2ec8c73184d 0x4c2038c1fd023a) (w 0x3c11940b5801e 0x45600781e481f3 0xa52098c00f0509 0x3c1894165801e)) (q (w 0x5f6007831482ef 0x8ba0ccc00f062d 0x3c08241c1801e 0x436007810c820b) (w 0x5420e4c00f061d 0x3c1794151801e 0x74e00782f48397 0x75a0ecc00f0635))) (q (q (w 0x3c0f341d7801e 0x79600781e883c7 0xd0a0f3c00f0619 0x3c1ac41e9801e) (w 0x7b6007836283d7 0xe2a0f8c00f07cd 0x3c04441fb801e 0x7fe00783928113)) (q (w 0xe52081c00f0205 0x3c1fc4205801e 0x58e0078162842b 0x110210ec00f0855) (w 0x3c0714227801e 0x8a6007882281c7 0x3fa115c00f0a1d 0x3c1c440ff801e)))) (q (q (q (w 0x6c600781b0845f 0x3182119c00f182d 0x3c0144235801e 0x90e00782748053) (w 0x4ea124c00f0af5 0x3c2ca413b801e 0x9a600785a684ab 0x16e2135c00f0b59)) (q (w 0x3c1c84273801e 0x9ee00783d684eb 0x3752142c00f0b3d 0x3c22c428d801e) (w 0xa5600786b8851f 0x1c1a06bc00f01ad 0x3c3934297801e 0xee007803a8543))) (q (q (w 0x3620dec00f0379 0x3c2e240d9801e 0xa9600787468547 0x5a154c00f0eb1) (w 0x3c3c14017801e 0x40600781008563 0xc0215bc00f05ed 0x3c02a42c1801e)) (q (w 0x41e007810680ab 0x1f72099c00f0265 0x3c02d42cf801e 0x106007804080b7) (w 0x77a06dc00f01b5 0x3c0b641df801e 0xae007802a82db 0x61216dc00f0609)))))) (q (q (q (q (q (w 0x3c11b4185801e 0xb76007834e846f 0x81a171c00f068d 0x3c1e94207801e) (w 0xbae007831885cf 0x38e200ac00f0029 0x3c09742ef801e 0x260078008825f)) (q (w 0x2f2060c00f0181 0x3c20940bd801e 0x136007804c85e3 0x24ba007c00f0865) (w 0x6fa179c00309ee 0x17c0f98b5700ea 0xc0c1d3808f04a6 0x10464b80a51266))) (q (q (w 0xad20dfc11d01b6 0x1d846a189cf1616 0x197c19480430806 0x12b408e83a70cca) (w 0x78c07b404383fa 0xe7c06e82ff0d6a 0x65406e40f78d7e 0x3761948d4301ca)) (q (w 0x10c49986bf01ee 0x88c42b81bf03fa 0x24a449588c90b0a 0xc483811d0002) (w 0xbcc0138917000e 0xc0038907125e 0x260c3bd817a8087 0x13cc02140f78cca)))) (q (q (q (w 0x217c035838e82f7 0x6fe083817e832b 0xfc0f185f503a1 0x13fc23d403f8526) (w 0x2b9a0e8c00710d2 0x199438284cf04b6 0xb3c181800e84a7 0x4e409e80e500be)) (q (w 0x36c0f9820304a6 0xad2149c26f023a 0x1d846a189cf04b6 0x4744ec83290806) (w 0x33bc170800e856b 0x7cc149819f1082 0x19941d38585056a 0x9bc2a581951296))) (q (q (w 0x355a149c0071222 0x3004007825d0c62 0x3e06d8c8309fe 0x65c00f8101059d) (w 0x3a0cbc0db041e 0xac417581970846 0x6a414989450b02 0x24840ca826f0a7a)) (q (w 0x5ec0e888c909fe 0x13fc488400f8086 0xa4e0fe82b4832f 0x1c8403185d30519) (w 0x1d1439f88bb0fde 0x350c12d873301ea 0x7cc19487610eca 0xa4c4a285810b96))))) (q (q (q (q (w 0x9bc1fe85490a96 0x252c490811d0cbe 0x19941d388c90b0a 0x744003800f032e) (w 0x10c27f804302f6 0x65e68e828e801f 0x441818e6f003d 0x217a0e8c4a30d86)) (q (w 0x1b0c1118011032e 0x244449089590aaa 0x1c25184ff0b7e 0x974714428d81b6) (w 0x286361839f0142 0x234111885f01ba 0x24844ac811d0d86 0x13fc14680071222))) (q (q (w 0x3e021817b001e 0x236a021c7f918ad 0xe001800f101e 0xeac38b8bf11a95) (w 0x27dc21782ed06e6 0x2360e9801e801f 0x376434802708f5 0x245a0bdc16d02fd)) (q (w 0x82c1ec42418482 0x1c489828d82c6 0x8dc16d80db0396 0xa344ab42938006) (w 0x8dc16d80db0396 0xa4c06e84f70006 0x4b421c428d800e 0x1c27b89108527)))) (q (q (q (w 0x2f9c08981f08563 0x151460c8817073e 0x13fc64b8907122a 0x5c15889051222) (w 0xb7406d800702d2 0xc015823705b6 0x4414942b5851a 0x82c33f869f0d9a)) (q (w 0x8dc16d80db07b2 0x141c4dc80030396 0x55c242846b0896 0x1f3438f8d0d0ae6) (w 0x217c104811f0216 0x3941b688f9125e 0xa3415a802b05ba 0x82c04484e11496))) (q (q (w 0x72c16d80db07b2 0x4627b8003046e 0x16c00f835d150d 0x206c28484d107c2) (w 0xb74072836d17a2 0xb6c06d83d90416 0x16e00182370396 0x2564138826703a1)) (q (w 0xc00884f500b6 0x52008c2b5051a 0x3f434480370bce 0x267c4ac8a29103e) (w 0xdb4490892f1536 0xb6c16e80e5046e 0x221a00ac0030056 0x14243cf8d1300f2)))))))) (q (q (q (q (q (q (w 0x150408f881b0896 0x239442a8bd108d6 0x2a6c5408a7f1496 0x39411b836d0b0a) (w 0xc01582db05ba 0xa343328011056a 0xdc12b8916806f 0x82c04482dd01ca)) (q (w 0xa3415a801107b2 0x8dc0e582db01b6 0xa2c16240378006 0x183440f844b0d12) (w 0x47c3e68a290a86 0x8244cf80bf16fe 0x2404499892510c6 0xf641058089006e))) (q (q (w 0x72c2c28015192e 0x39411b836d01b6 0xc01582db05ba 0x5615a8011051a) (w 0x72c135810102fd 0xde00182db05ba 0x11bc2aa86790d65 0x36c25185bf03a2)) (q (w 0x25643618003046e 0x5a401b885f164a 0x8dc06d8921095a 0xc16d82dd01ca) (w 0xad40088015051a 0x2442008c01509fe 0x6dc2bb4015800e 0xde38187a70f96)))) (q (q (q (w 0x2e6c21d81bd012d 0x29043118bd900a2 0x1ec31d82bd0442 0xb1c1688841094e) (w 0xc06c81cb000e 0x7a028c5f10022 0x38c0bf82171932 0x1c7c0aa401f8396)) (q (w 0x15dc3d885470f3e 0x34c0688c090ae6 0x16e525870108aa 0x240c5ba810f1145) (w 0x1a4031806700b6 0x44001831d0b0a 0x6ec09a8e2e80b7 0x109c5cd859d0aba))) (q (q (w 0x79c00f85f1000e 0x105c09681cb0672 0xc0f081e303ca 0xaf431d4067894e) (w 0x19c208822105b2 0x17c0348841094e 0x1742f8801101b2 0xc0e581e103c6)) (q (w 0x79c00f8edb16ce 0x105c0f980510672 0x70c0f181e500ba 0x440e5812d03c2) (w 0xac434f80030056 0x244ac401f92ae 0x26279801f12ae 0x210423181e30139))))) (q (q (q (q (w 0x4400182c705a2 0x18346478b3e803f 0x1df44e789830fa2 0x7c1e683b50eee) (w 0x14f41b6838106e6 0x2a5c51a8a6110be 0x199447c802b157e 0x3644a282b10012)) (q (w 0x3b6a00fc92f0006 0x150403e8095034e 0x2a0429e8547099e 0xb441e0884114fe) (w 0x23e42708a4b0056 0xce463e80110cca 0x4b40e5801f073e 0x24bc06c82b10012))) (q (q (w 0x1f440b040518006 0x1cb439a89831342 0x377202ec6650e5e 0x3132033c3810f26) (w 0x70c0eb80f70e0a 0x44001802b0b0a 0x16c0d3885e80f3 0x18c4208b79012a)) (q (w 0x1c8c03c823900d2 0x16144878b2300ba 0x23e42708a4b0056 0xe8c1d480510022) (w 0x31f40f9812d0672 0x3641588009125e 0xc0e5801f073e 0x1574084898680b7)))) (q (q (q (w 0xe8c033805b0a7a 0x24bc00f80510752 0x1994001802b0b0a 0xf2200fc4f30012) (w 0x16141c18c390efa 0x14600880030056 0xeec5aa85650129 0xb4442081a704aa)) (q (w 0xc00880d90396 0x10a02dc01f12b2 0x1414563829f0cf6 0x39405e89b9051e) (w 0x15cc2358c8f036e 0x260c52a87d10c1a 0x1ddc3bc877d139e 0x14442f805b082a))) (q (q (w 0x292c01581cb0b0a 0x256447c800309c2 0xac4004892f003e 0x30ac61c881e8087) (w 0x16c1e083af10be 0xac2c282c9059a 0x7c18e84e11496 0xc02180110012)) (q (w 0x57405e40518562 0x72c110828f00a6 0x14e008800301b2 0x64c0f2815f02ed) (w 0x85c15d817f02ba 0x28c0d780e300a6 0xc0e58b55025a 0x44442f40538aca)))))) (q (q (w 0x15940298095034e 0xe7c028825516aa 0x3640e585850086 0x24001802b0022) (w 0x2600f89590562 0x72c07280bd1db5 0x1b0c01f40438006 0x2600f89590012)) (w 0x7e0f2810702ed 0x4c4f70011 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1876150),(3,1876181),(4,1876183),(5,14631420108),(6,136903559970902),(7,38093843211326643285699623509914927496649601548316),(8,1876008),(9,1031410636263923845),(10,16644874324),(11,81922609545244),(14,153933775552517),(15,1031427680707518597),(16,876646),(17,792724804889280552),(19,136903559970901),(20,125350835830825),(21,1499169),(22,7010591510958326538280),(25,314474552821523214706284339254),(26,139103053717710),(27,124523270566946329753550868),(29,7231862353554092130437),(32,16711622696),(33,1117018613279793173),(34,186922681647133),(35,436882151955415057),(36,13023671549610718085132),(37,140203236384958),(38,1148538312040022161),(42,17114833127),(43,8191178622027387027601),(44,7674728344656025108615),(50,1148538315530027191),(53,16644276257),(54,9799082121),(55,1040411787466358824),(56,2535558723118049077377487585337385),(57,9195003944),(58,9731907624),(59,14631444625),(64,119998505593084561080762372),(68,12685000861),(69,9408879931164336685096),(70,12013912236),(71,828759099466383400),(72,468430991934283783),(73,1216014784571498502),(76,140200551833772),(79,16711123029),(80,1148554259522101311),(82,102816686571677),(86,7674633752568625430568),(88,34087612088337),(90,12684992669),(92,77380550686331486395220104),(93,1139548709937668268),(94,1031422182813835412),(95,4612122917624860868640),(96,140204713033943),(97,62870636581019528467644549),(98,4612122919274128392221),(99,9408879926217474031773),(100,7674624743720103247912),(101,1751958533391704108),(102,1396146123604926483),(103,170158797699029966205144363584085859598365),(106,140202833535133),(107,140204713115831),(108,15504023735),(110,117661972267093),(111,7674683292164526555269),(112,1071971074282225837),(113,14429692051),(116,125735074465997151654903828),(118,108210667240147478122979360),(119,1022623706332129856048354246684),(121,14647106643978392485892),(123,15385615971956911218773),(124,101167016476820),(125,115457101795687592563761191),(126,1148519072331235368),(127,17114833111),(128,10537312403),(129,136901815623813),(130,14295408787),(131,10537312389),(134,14295408773),(138,101166680875141),(143,37782068079683264107937804),(145,1860056471401062422),(147,136353871487108),(149,1040453574143393927),(151,118209782013992),(152,104465954168982),(153,8117414157133615865989),(155,1135037413527748797),(157,103366442500229),(161,1139548160517644445),(162,139104865755350),(166,1035923583015182377),(167,75566055071188231870718099),(168,1466515),(172,117110337732755),(173,983027765787542158171166523396),(177,16980091054),(178,103366442500244),(179,572013784035156023),(180,851280945893924904),(181,8301958157414907936913),(182,990895282853224595),(183,1153061707238981804),(187,103366039732372),(188,8228238752157111845004),(189,8117414157133615775876),(190,103366442385556),(191,9798992004),(192,119860929085644),(193,1117012564891729936),(194,11611185192),(195,1585320400316006417),(196,124825649627337668176429078),(197,631425591512791666821495521437),(198,67102393526067036201074820),(199,4612122901679794602013),(202,1116978478018699319),(203,1153061707238965405),(204,846764701413171340),(205,1441220602986995729),(208,1261061223454220295),(210,1441205211099373585),(213,100615448461398),(216,1153061707239104669),(217,2988723844902211919876),(218,11437445230550092996630),(220,563017030140936221),(223,86321663197318),(224,14295474325),(226,14905189913230779416592),(227,31435871780660140451487751),(228,12416491669),(229,1499315),(231,2150190459327278751542655389589525),(233,1532083),(234,1040432680737505320),(236,12685107357),(237,1148532264726044808),(238,9335043388883103547537),(239,11074052136),(242,15369281669),(243,12685090981),(244,16980091037),(245,103366442541220),(246,136901815623844),(247,1026915284114505769),(248,136901949841558),(251,4685968444013859553312),(252,17614360242809067532587891706348871684),(253,101167351906452),(255,136901479923860),(258,17181909175),(259,101166680703016),(260,1878069769794977812),(261,100617059360808),(262,96218475716648),(263,127005338427432),(264,100616522227752),(265,127005875298344),(266,101167016550548),(268,311992928758686608703602655273),(269,7951590967784583843016944327966766),(270,101167352111254),(271,2535563674878206218898587181834281),(272,1035923583015108649),(273,47834460512285),(274,436900844928368672),(275,1031425481684189317),(276,1148555906038071444),(277,17114833069),(278,886471457437845056170932953120),(279,37480611392548597035008028),(280,127008022847654),(281,25389877308237277976117252),(282,25389877308238377689071620),(285,8322211925),(288,8265105201110486523959),(289,959367887646474397),(290,101716034101288),(291,91820295004200),(292,136901949841543),(293,101716033871912),(294,21103644618596734082429108872766791700),(295,4612235510913610252317),(296,472950223541218124266982146088),(297,5699671573178940876309589184233518),(298,140202162454711),(300,9408879910273146044456),(301,1878068120661958733),(302,1117016417478754461),(303,262470492148165809932799000625),(304,140203236384913),(305,7674624745370176069774),(308,1031425482019938461),(309,1031425481684263045),(310,34087612104721),(311,572025878461734967),(313,117108324352147),(314,140199612096657),(317,990909030104359046),(319,14020966716627682312237),(320,1153061708313002129),(321,15034130528),(322,140754468642973),(323,4685968442362444513312),(324,1139540462795194525),(327,140199410892957),(328,1116979029049745448),(330,103366442328211),(331,1261109063014678536),(332,1143994579432841342),(333,138554371768461),(336,117110606332051),(337,101167352037526),(338,138001058660500),(340,120960574963845),(342,563005481778749472),(343,1648386740299874367),(345,38387896246749454301323311),(347,16711622839),(348,1022421581367271574),(351,33551455035463848864268334),(352,9408839364680615092369),(353,37782658542151550118395921),(359,102815344337044),(362,97318524297256),(363,11879702568),(365,12416639016),(368,11879456808),(369,139100503253032),(371,8264970107969702985768),(372,1139540462862303411),(375,1315075283132653589),(376,8117414167029421940869),(385,12483698728),(388,119995037618713352267440157),(392,871612556682229075378531115037),(399,8301741978034784763944),(400,122414069849558378078060548),(402,6288240255593688089911211581579286),(405,140203236532264),(406,119861197504711),(407,562982392705581078),(409,16644743264),(410,9445867998203673444493),(418,122113314269310600025178129),(424,14943393970311716192260),(427,999917328870711446),(432,1022608294705032899583736995880),(434,9799016488),(435,140203235794984),(436,27918082128),(443,208915598368797),(454,23623114846),(460,1261055727171272711),(462,563009330270674961),(470,7140250064340820585500926894407700),(471,38085074311363111413989420),(473,9335115471767049961629),(474,4686022494354065981472),(478,828762946817548328),(481,1130507972356915350),(488,14020088503703819558972),(493,1720444885033345071),(504,140202833707198),(509,1026937276964839556),(512,108202698242201285713911815),(515,1468229558850871302),(519,130857387614374),(523,12819292332),(527,1002851422210201728095428329476),(532,12986944724889436946449),(535,15053020595190753755202),(539,119688342114800850189107244),(545,16644759648),(550,6789226075723526103080),(552,121510330744989),(553,9371981930071911170222),(555,1878069770868924493),(558,12483698833),(562,8117504253867792375965),(569,569517103277352646072343863432),(570,140204712902876),(573,139104865665236),(576,8191336271657402204310),(581,118210855846020),(583,140754602811564),(584,1071978770998018193),(585,136354543165644),(587,8191178624776166097041),(591,136354475966551),(599,4612235513110284541984),(607,1724948479425716256),(612,127001042673703),(621,3579078225700204052500),(625,16710811732),(632,14093884496543895789647),(644,3449173),(645,16912449632),(653,990909030104408212),(660,1724912745834659862),(668,1144014920800567422),(678,13245230645675735433224),(686,136354408882380),(705,15436906723),(710,140751247114413),(733,1950111969126457361),(735,15369609380),(750,14942254559605991596053),(751,1121521663889883236),(765,14056905430107952029764),(773,136353669718103),(774,23623114832),(798,14227914836),(815,314474552821451150514035548201),(837,1819512527667970077),(838,15503999183),(853,47834460299286),(854,572025878663061559),(855,14362132566),(858,140754602909886),(862,1441205211233640465),(864,117110270566547),(872,468396903650983953),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(882,1769972931565568044),(883,29319919505397767626555414),(890,4685968444562810036279),(891,3318031),(893,3547409),(894,69825498636343),(901,3514649),(902,3547417),(906,3318043),(907,3350811),(911,3547421),(920,3449129),(921,3481897),(926,1126024165952250003),(928,1819512527466643500),(935,14942340130748496445506),(939,983009019209995691255138590738),(942,10330613578273650974737),(943,115457101795687044351639596),(945,3137847),(948,3547447),(952,4686022485557973057568),(953,963856090553565245),(959,3547457),(962,3252551),(963,37782510954693657238937622),(966,3252585),(971,14610298737421724516418),(972,567611759361745005446402918074190282473516),(975,32039854998555396720312336),(981,1261054627055542277),(983,140203706269883),(985,436893148481191968),(989,3449189),(993,37783433336941040001228877),(996,38387896201690915220488221),(1000,3514721),(1005,208915598770267),(1012,15237402456538739040278),(1017,262475026394806660183716544552),(1018,1842020080779714564),(1022,67103057689934427164221585),(1030,1157562007659970644),(1032,1040432131183337622),(1038,186923084324932),(1047,15101247574),(1057,11806488217657130016797),(1076,138552828133500),(1077,140754602811568),(1080,8227684753872775282708),(1095,4686036004055584063548),(1105,436893146467713044),(1124,1491011),(1125,250089580634849888059726635013),(1141,3837386685926659776553),(1142,9334984841538728763528),(1153,436895897662758934),(1159,1819524075560099884),(1180,309517049934625056153189933073),(1194,1441205211233591313),(1203,1720444885033271358),(1204,1540282755446382614),(1205,186923755413509),(1207,3416421),(1209,3468379737510031573000),(1212,3383639),(1213,3383607),(1217,3416445),(1218,4612172460518827065376),(1220,37783433323428041827393568),(1222,122113314174696520581120029),(1224,1265563178176782358),(1227,1441221702901375008),(1230,140204712829133),(1231,186922815889428),(1232,3383679),(1241,7563957791726800871560),(1244,311992929939422362203222278210),(1250,7932847631706153353351),(1254,1148519072331612310),(1255,3416405),(1257,1261030437799829509),(1260,3210116313280856645670),(1268,2287643989510319243286),(1275,262470492037476332793191841836),(1281,9150287691929185067090),(1294,140202431127709),(1296,1040435979809603719),(1300,3514709),(1303,14631444613),(1304,1130524467044843668),(1305,3383655),(1306,572010485097414688),(1311,32038674262801896899411984),(1313,9445868003702574022853),(1314,3800452665380647993351),(1317,876630),(1322,3449113),(1323,2629913),(1324,8191210155471317213326),(1325,1396185707164614694),(1330,2629929),(1333,572025876179771424),(1336,3449175),(1340,115465033918169381509677135),(1343,4612235510914549776416),(1344,4612235510913610252320),(1349,968375087236792383),(1350,4685720720192743718944),(1351,139102919516317),(1352,1441221703438303264),(1353,1531279404348096589),(1355,4686022487209387999264),(1357,4685909891720541372436),(1362,1144040762948034725),(1369,140202699489376),(1371,130855843790957),(1372,436900845062684704),(1384,1445724208050831420),(1386,1261061224729329681),(1389,194069506818053),(1395,2576175536713622981926657091674158),(1398,187475122143340),(1401,844312890225939258126272790548),(1403,779210707002597512),(1407,9445868003702573760684),(1408,1121512867796861012),(1411,1261038134985228295),(1412,1261061224729313297),(1418,175925887311889),(1425,1783483730447679532),(1426,4686035991410394767380),(1430,176480005750844),(1431,886396504000112941366606348311),(1432,1878069769795043388),(1434,175930249445405),(1438,10957834409676634619940),(1439,314470321470415540720478142508),(1443,1860056471401062438),(1453,1265558230038773780),(1457,3837138962656239206417),(1464,1148555359906676919),(1466,382851050450894868),(1468,1824004582758588422),(1470,140203706245310),(1472,819740899793092629),(1473,186922815889437),(1476,16711950520),(1478,423386199433068564),(1480,3136315805293730758664),(1486,1787965339640979460),(1487,10367642179909597126688),(1489,13208765030283403345958),(1493,1035945576267300947),(1503,1076461478293684399),(1511,136349105922089),(1512,208915733127228),(1515,828762948495523990),(1516,116558702747783),(1517,17047396478),(1518,15369781453),(1520,1720444885033402430),(1521,1135007172124975158),(1523,3579091736498884837398),(1530,13208364209366676987945),(1533,16644784337),(1536,15503843494),(1538,1711436586065633357),(1539,210562987048992),(1540,1585336894333083680),(1542,170428463505427),(1543,38386973864499874327953428),(1544,37782510954693659118010390),(1548,4686035998008270110752),(1549,14094708658021262041135),(1552,7674638256169058181253),(1553,13023973324872827199510),(1556,12988021090697735307280),(1557,25502392379),(1558,1819512527802261548),(1559,16644759636),(1560,1720444884831576111),(1568,1396146124343336982),(1570,15385147564608570695757),(1571,1148547662855405744),(1574,1261054627659644933),(1576,990912328840544404),(1581,140203236540631),(1583,1441221708136013856),(1589,175930249420817),(1595,140203236311206),(1596,68916594074378699415814276),(1603,4624914339080907636745215457599633),(1609,995409880617107592),(1611,17114800312),(1613,123622995615119366364069896),(1616,436900846740586551),(1620,936844940499099788),(1621,9150521906049991196817),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1628,4685909895568832315421),(1639,8523395679381877997718),(1642,4611965271843002359830),(1652,16980582584),(1655,136348636086288),(1665,436899197472735254),(1667,1540278906820018231),(1670,193520556703773),(1672,153938137628692),(1673,186922681532445),(1679,1010197459362780702218998349890),(1698,1720444884832075831),(1701,1396185707164614678),(1711,1400686560898859058),(1716,140203236532407),(1720,1441205211233746973),(1723,1148518522240155798),(1731,1711436586065633325),(1752,136351858475049),(1756,1130525566690705558),(1759,14093884498193632993367),(1761,1013406683718885509),(1763,3468379745756368781332),(1767,999919528229519510),(1774,208915598884909),(1776,2576128491667288936085707345477676),(1777,1022438075987951764),(1779,252559716987521837668862312452),(1780,2251607453362558651177463149805572),(1786,130855843766437),(1795,262470492037476332790507159556),(1804,119687567288493311217205314),(1821,13134550210374361653293),(1824,1153061709118447799),(1842,855785096552431751),(1883,255044968012293734397450125334),(1889,1008906931979452512),(1898,136351724003460),(1901,136349911523349),(1905,1720444885033271343),(1907,1144000075715485717),(1911,828762948696924326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752569 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x105c110826917b1 0x1c580403f843a 0x2492028c003056e 0x14e00182b7192e) (w 0x16e072836d02c9 0x7ea02ec0091241 0x1c0f8833b007e 0xadc00880d90396)) (q (w 0x394074403f8006 0x40c11380f706da 0x14c01f81ab03ca 0x241402e82b7001a) (w 0xc01581cb000e 0x16c53f40538012 0xc0e585451536 0x24ba02dc23b0cca))) (q (q (w 0xc744a2894b0066 0x5411d800301b2 0x6a40c6405d80a6 0x14ac02c817a80cf) (w 0x6a400181cb07da 0xc0e5801e80b3 0x210416f8caa803f 0x10c05e80b10202)) (q (w 0xc0e5839f082e 0x124c0c840438022 0x79c04485bf0576 0x179c5688b1480f3) (w 0x7c2d4884106da 0x7941fa81070026 0xae45ee84928027 0x9940a6407b80ce)))) (q (q (q (w 0x16424980670322 0x6a400880d9003e 0x1e400181cb067e 0x6a400181cb067e) (w 0x4c008401f8946 0x7c134807a8023 0x128c02180111daa 0xc332805d1406)) (q (w 0x14c00a84ad0476 0xeec0328bfa8023 0x1c00485008027 0x39043288bdc8013) (w 0xeec00486c307e2 0x26001801112b2 0x1514135878710a5 0x4a4092890702fe))) (q (q (w 0xfc40686cb0226 0x72c00380510cc2 0x2415b80530056 0x9ac42b40078006) (w 0xfc0898ec30d56 0x72c33086cb00b6 0xc00482b70056 0x218a008c053000e)) (q (w 0x44c29c86ab04d6 0x14c0e58c97007e 0x1c0018009056e 0x30bc49040038022) (w 0xa8409d817e800f 0x4609d81ee8013 0x56082810d02fd 0x43400fc1df01f1))))) (q (q (q (q (w 0x8440b18008807f 0xb8c20b833d0416 0x24a004c2db0396 0x10e05b80b300c2) (w 0xc0e980110149 0xc2458c788023 0x14e2ae848080a3 0x14417880870cb6)) (q (w 0x114a02cc0e302e6 0x5d418189c5041a 0x109c0b883fb0296 0xd94245817f00a2) (w 0x14a02dc00301c6 0x14e32d82e90bee 0x14402d8179199d 0x5dc12281df0916))) (q (q (w 0x2fec071836500b2 0xa7410683b280b3 0x1a6c33a83030046 0x14421383fb0bee) (w 0x724083848b02fe 0x146001836503d2 0x1440f4805300b1 0x1460718a8f17f6)) (q (w 0x15d41e680af0279 0x48c61187750e06 0x1a6a02dc1a3074e 0x109c1fd85f71b72) (w 0x14c028813b0916 0x2fec071836503d2 0x379a028c003151e 0xf3460d8e3b039e)))) (q (q (q (w 0x1da44b789a1168e 0x2b6c07581190efe 0x19b43ea87cd0f96 0x15cc607805b0c86) (w 0x68c1d38ab9152e 0x109c32d835680a7 0xd946e78bfb00b2 0x2b6c20f405981c6)) (q (w 0xacc3068b230e82 0x109c4a284850afe 0x10d425e83fb0256 0xe04332894b098a) (w 0x24ec0d18a6b06e6 0x14da01ec003007a 0x16401e8bfb1926 0x131434f848b02fe))) (q (q (w 0x29ac1b680e306ca 0x16649781a312ae 0xd5c20e83350075 0x5dc181865b09da) (w 0xd9402c81df059e 0x255c535836d01c6 0x166001892f0346 0x35145fd86050171)) (q (w 0x122c0bf89a1007a 0x252c0728107006e 0x255c33280e30346 0xb2c1da405d8006) (w 0x290c222860513ee 0xf45fd842707f6 0x2324262848b02fe 0x19941d38a351296)))))) (q (q (q (q (q (w 0x68c53583730702 0xf6001895711b6 0x1ecc3e682cb0f31 0x27a2030c1a30c1a) (w 0x97c4fb83b50556 0x16408980610912 0x17401e81df02fa 0x29ac1b6838106e6)) (q (w 0x28d436689570cca 0x14f41b283a70346 0xa4442080530a8e 0x252c49d869f01c6) (w 0xc49788c911b6 0x109c29a83fa807b 0xd94093848b00a2 0xc5478bfb01c6))) (q (q (w 0x10bc0578c9a80a3 0x1c2c3e881870aee 0x7cc52d8a8d0ece 0x5dc18182e50046) (w 0x1440ef8107059e 0x151c01e802383d2 0xa4442080530a7a 0x232426280e306ca)) (q (w 0x68c51a893b1296 0x236c1d3869f125e 0x306c6f4403d8006 0x1da44d08b47079a) (w 0x2b6c07581190efe 0x303c02d87d50f96 0x68c1d3857303ee 0xed459f85d480a3)))) (q (q (q (w 0x122465a825f0f1a 0x29ac1c0837300c2 0xe9c0d18a350cca 0x255a029c0510a8e) (w 0x14f42a380530046 0xd94148884100a2 0x2324262803d01c6 0x68c51a893b1296)) (q (w 0x236c1d3869f125e 0x2b6c0c340238006 0xdc434589f70db6 0xf8c481403d8346) (w 0xdc401e89f70232 0x1f44188403d86fe 0x1de43be89cf14aa 0x1d2416940518eee))) (q (q (w 0xf3460d86d9007a 0x9341b8837f00a2 0xdc4bd89a1181a 0x217c76d8cb90a8e) (w 0xa40d18a350046 0x252c49d892f074e 0xc464800711b6 0x5fc08a84168047)) (q (w 0x72c09680e30672 0x2a2a01bc12f05b6 0x2ac0e2403d8396 0x112c1e583db1966) (w 0x47c5408777104e 0x255c33283830412 0x84c13b82e3128a 0x4b419c82a3082e))))) (q (q (q (q (w 0x217c76d803d1972 0xac01482db006e 0x72c52588f9125e 0x248400180070046) (w 0x39408981fa800f 0xde10782308047 0x344a01ec101037d 0x1661f185e915da)) (q (w 0x27dc62287c306d1 0x16e2bf86650566 0x321a02ec4f7000d 0xb8425384731366) (w 0x14c41d8061834e 0xe0414a805b06ca 0x29ac2a3836d06e6 0x13f44828a351832))) (q (q (w 0x23940208001074e 0x246400681a3123a 0x14e00180070d5e 0xdb4124803d02c9) (w 0x199454b8a7f073e 0x105c0f8405b8396 0x7b408181850356 0x2241058eee80cb)) (q (w 0x14c46781cb00ca 0x14e003804100ba 0x7ec19d82110029 0x1960e5803f0356) (w 0x51c05583a30795 0x55c3cf84b10e2e 0x3c4022842f023e 0x3024032890500b2)))) (q (q (q (w 0x13c442188cf049e 0x1c7c4d085090fa2 0x205440d881f0efe 0x19943b98bd11042) (w 0x246448e88550346 0x174472800d0d5e 0xc003804100a6 0x1c27b8916801b)) (q (w 0xa448b4007801a 0x1e001800700ba 0x90a006c0031275 0x1160ea8207011a) (w 0x2f5a029c6fd000d 0x399202cc2db0416 0x11ea02ec2db0422 0x3b5400384e10012))) (q (q (w 0x11ec16d81cb007e 0x255c46d800709c2 0x2efc57f400980a6 0xb6c0e582150cfe) (w 0x704121800305ae 0x2512032c2db0396 0x15cc01987cb06c2 0xb6c42f80651222)) (q (w 0x252c46d81a30372 0x2433f86650d9a 0x1c2a2869f00a6 0x21a2029c4fd0013) (w 0x1c270805319d2 0x1a032c0090082 0x2352033c0650d5a 0xce46b88cd0066))))))) (q (q (q (q (q (q (w 0x223c1818bbf156d 0x72c1b681d90112 0x5c09483bc80f3 0x15d4242807902ca) (w 0x15144b3882b0fa2 0x214c0e58041000e 0x82c0448164802f 0xe7c1248337007a)) (q (w 0x72c0208853002e 0x2a6c0118be6802f 0x5c011c545095a 0x15140dc81a30066) (w 0x1c02086650002 0x24032806700a6 0x23b45e782868013 0x28c46fa84230c0a))) (q (q (w 0xa240a1800b17f6 0x7a434f85f9154a 0x16ec42040178a66 0x11f427280c30f7a) (w 0x18c4213800b07fa 0x12ac0a18bfb0bee 0xbc1548a3118a2 0x151400b81ef0072)) (q (w 0x5e0018533050a 0x6940f98a650479 0x50c42083c300d2 0x9dc2fc81dd045e) (w 0x252c0f78ed504ca 0x5dc0e1853302a6 0x14e00181cb03d2 0x1b441fe823512e5)))) (q (q (q (w 0x2fec420842700d2 0xbc40178c51034e 0xe8c02980190072 0x8ec00b839f0752) (w 0x24ec2e885ab11f2 0x54c2a281a3148a 0x7a40bb81c30a66 0x89200bc0030396)) (q (w 0x68c2a282cd06fe 0x7dc1b88436805f 0x151418481a31572 0x2c8a029c94b005e) (w 0x14c032c3a90746 0x14e42f8309005e 0x5e4a58545002e 0x151400b81c100a5))) (q (q (w 0x1a340c040179296 0x50c6f18c510bee 0x7bc05d80390552 0x72c0f481770a66) (w 0x146c00540398006 0x50c32886530d1a 0x14cc01c85f90512 0x19b43e4403983d2)) (q (w 0x1df43e8838c80a7 0x15140298b23132e 0xbc032802f0346 0xbe4a585450612) (w 0x70400b80391289 0x236c003802f10be 0x2400386fd12ae 0x5e003823b1222))))) (q (q (q (q (w 0xbe0d185451831 0x2cfc2b980ef0f95 0x6407940398a8a 0x11b40bf83990dce) (w 0x1d7c5108b9f08e2 0x23e46df8039128a 0x72c0d184af1312 0x24ec0dc86ad11b6)) (q (w 0x301c00186650a8a 0x243c59187150d82 0x252c017839f0746 0x1ab446d81a3095e) (w 0x151449d81b910be 0x3b8a00cc0030cca 0x68c00c802f897e 0x5c00480070a8a))) (q (q (w 0x30642ee890e8033 0x12b41568a9b17ce 0x252c49d89110346 0x151400b801911f2) (w 0x260018009000e 0x2200bc21503dd 0x59c466401989fa 0x9c31e880d040a)) (q (w 0x16c429403989c2 0xcc0dc82b70046 0x1c2a286ad0346 0x1c01c86650002) (w 0x32a2004c0190012 0x85404481ef0062 0xadc0e581ff02ca 0x2414140198006)))) (q (q (q (w 0x1fa407d83288047 0x1c08e897b1342 0x2cbc4b34031874e 0x7c419d839f03e6) (w 0x28cc15b81cb0226 0x740ad40339342 0x378201cc11d160e 0x12b449588e91526)) (q (w 0x249c0118907000e 0x352a029c0030012 0x8ec33284ad1abe 0x2408e8023120e) (w 0x80c294405b800e 0x16c176805307b6 0x1dd440a87a704fe 0x15fc018826f074e))) (q (q (w 0x47449780011252 0x241c11d8665124e 0xc00380090046 0x2c9401e88568063) (w 0x7fc0f680e502d2 0x234449782b705ce 0x241c11d84ad0062 0x14e00480070046)) (q (w 0x129c20b87fd0111 0x39441e821502ca 0x94c09e813900d2 0x1aac4b488570a7a) (w 0x25e44d083db0066 0xadc0e5892b11d2 0xc4468802b0afe 0x1c01189070476)))))) (q (q (q (q (q (w 0x449480530ba2 0xc0048927125e 0xe641a887408067 0x1e9c62f8997189a) (w 0x12bc01987750e06 0x24ac474802b00a6 0x241c11d8665124e 0xc446880070046)) (q (w 0x13fc003c0030012 0x8e001893b0013 0xc92018c4f3000d 0x1da4386898304fe) (w 0xce41688270efe 0xc60038031105d 0x2f82029c4f9000d 0x26843f483290992))) (q (q (w 0x16dc5f0405b92f6 0x25ec4d087e90652 0x1d341a282d280cb 0x2a4c573874f078e) (w 0x1dd440a87a71b0e 0x47401182b300ca 0x152c2568665074e 0x19e018826f0a92)) (q (w 0x92c31d829b063d 0x21042e684a905c2 0x2a444ec819f07fa 0x181415f8c310556) (w 0x15242a5819517c2 0x2054602877504de 0x23e4033894500b6 0x236c08e83a71296)))) (q (q (q (w 0x1994029891105b6 0xc4270814512ae 0x1e60018023000e 0x3c6838201080d) (w 0x20a43b48a710652 0x1e1403c882d104e 0x20546c38c050f2e 0x1524033894500b6)) (q (w 0x12b4111826f0a96 0x23e44a580531222 0x8c33283a7023a 0xc4270814512ae) (w 0x3e16d88db000e 0x1e62d885af13b1 0x20b46f087690369 0x301403c8d450dea))) (q (q (w 0x15fc03288151b0e 0x8c33283a7023a 0x196018826f095a 0x16c40a8c050fe5) (w 0x152c2a48065128a 0x3c029891104de 0xe9c0a289570cca 0x1c16d88db023a)) (q (w 0x252c01884e10046 0x514285400f91f2 0x1e627080070ad6 0x3102032c06500cd) (w 0x5b2033cc310ec6 0x128c0c18cab0a3a 0x67c42082e10352 0xdb457380671522))))) (q (q (q (q (w 0x9bc2568a03000e 0x16c40a8c050eea 0x252c47c8065128a 0x14c488811d074e) (w 0x8c01880790cca 0xd1403382d280f7 0xc408e8665078e 0x1d3c03d874d074e)) (q (w 0x1dd440a8c051b0e 0x1524032894500b6 0x4741d3826f0a96 0x199447c894b0046) (w 0xc4029891100f2 0x4c40ef8ed480b7 0x19602e803d02fa 0x22402c801f1da9))) (q (q (w 0x72c02e8065007a 0x3b54226803c803f 0x61405a811502fa 0x236c0e5801f082e) (w 0x24442568a0300b6 0xc4007807900a6 0x7bc152814e801f 0x5b40a480b502d6)) (q (w 0x6a46e18cab0202 0x4200fc00304ba 0xb6422e82df0112 0x14f43028491003e) (w 0x9bc1fe8d451082 0x197c251803304da 0x19940ca84f91222 0xe9c6d8814512ae)))) (q (q (q (w 0x252c00784e1000e 0x4601888db023a 0x5e001801701f1 0x96c4b38a791a3d) (w 0x1ddc36e89791342 0x3d4075811b0eea 0xb44058826d079a 0x7e11d8665095a)) (q (w 0x2c8c62683990101 0x20a41b9870d14e2 0xbc4b38771105a 0x32aa017c23b0cca) (w 0x4cc0b68ed5092e 0x2241db87fc8067 0x296406f8ed480b3 0x26c131841700ae))) (q (q (w 0x14f402c803304ba 0x252c00f8841005e 0x280c0d4802b11f2 0x1c251823b095a) (w 0x7e4c8813c800f 0x1b6c1f28b5b1899 0x12b408d811716f2 0x371c0318b78805f)) (q (w 0xe645bc401f803e 0x378412d8b750e0a 0xe8c487802f003e 0x199425784ad0752) (w 0x1c01180310476 0x244411d8665095e 0x23e4008802b00a6 0xc4011800f1296)))))))) (q (q (q (q (q (q (q (w 0x157c23a40078012 0x8ac24780350016 0x86a004c99d0d76 0xb54147400f800e) (w 0x3fc4ac40118192 0x7e003892112ae 0x138423d800912b1 0x7e4ab801f000e)) (q (w 0x3a011c4ef1241 0x1d0437283510802 0x25ac4e789831856 0xf22017c57f139e) (w 0x3a018c3730742 0xbc37287cd045a 0x68c018857f01da 0x77c043803a801f))) (q (q (w 0xf84213848b065a 0x121c4dc8503103a 0x1f442b9860d090a 0x1f943f589cf08ae) (w 0xbe00383650346 0x109a007cc6b001d 0x37741f081cf1746 0x12144dc8667103a)) (q (w 0x30ac2b9860d045a 0x115c52a87d1075a 0x1de43be89cf1306 0x68c2bf800f0eee) (w 0x16243ed400f800e 0x260c4e789b9103a 0x1af2019c00708ae 0x121c0194035874a)))) (q (q (q (w 0x1f54019c5730c1a 0xd445ce81a10e1a 0x2c8c3a089cf12d6 0x31ac0d18031006a) (w 0xc845ce81a080a7 0x2c8c02987050f56 0x31ac01880350e82 0x1f4401940318346)) (q (w 0x3c01887770efa 0xa441b28841005e 0x24844a588c901c6 0x236c01189110346) (w 0x32aa007c00d003e 0x3c22140118022 0x11ac0d9400f9242 0x15cc13e80a70036))) (q (q (w 0x1f3459a813f1a1a 0x82408f80510e0a 0xe0c76d806b1296 0x110c00dc91110be) (w 0x3400f8023001e 0xffc062400f9242 0xf44598402f8a86 0x71c27487b51306)) (q (w 0x12b42bf81210806 0x150c2438eb68063 0x10c22785968067 0x228c37d896f05de) (w 0x61c24487d50f9a 0x27dc37b87210bd2 0xe041e08c2d0196 0x31aa021c3a50346))))) (q (q (q (q (w 0xb0c4fb85eb165a 0x24e41d280330086 0xce0d1811d0afe 0x1dc06480ad051d) (w 0xcc4208cef034e 0x68c681832f143a 0x3446484f9125e 0x4744ac894b003e)) (q (w 0x14e003800f11b6 0x261434484470bf5 0x17ac4c240578bd2 0x16e1c180cf0f3e) (w 0xf3c2cb8279147d 0x208440d877f0f76 0x17a44c28689088e 0x33541d2838300b6))) (q (q (w 0xbc681832f0066 0x1ac199811d0afe 0x34464805310be 0x3c46d894b003e) (w 0xc41618e068067 0x340c2bf89390086 0x2dd407580f5065e 0x32842a181a3023a)) (q (w 0x1dc0084031895a 0x33bc0d3804d0582 0x39429e80311082 0x23240d18b751942) (w 0x12b408e89591296 0xcc488822310be 0x3400f88db001e 0x62c4ac400d800e)))) (q (q (q (w 0x15640d480070006 0x88c42f800d125e 0x7c33f80331222 0x1c00788db12b2) (w 0x5fc114873c801b 0x72c1dc802c801f 0x54007401185b6 0x61412881ea801f)) (q (w 0xcec19b804f0132 0xfc121800f0422 0x3e00882db0396 0x5601e808902f9) (w 0x256416d82551241 0x3f200fc007001a 0x1c006895905b6 0x1acc315808e805b))) (q (q (w 0xb6c342866316e2 0x14f400389590776 0x1cc4e68113171a 0x8ec1c18edb0396) (w 0x217c5c18a29103e 0xb400281df002a 0x3c48882db0022 0x16ac2c1800d12b2)) (q (w 0x160018007003e 0x31dc600845104f5 0x83c0448176801b 0x54425d800d048a) (w 0x311a007c3670382 0xb3c01d83030536 0x5fc0ef83f3145e 0x7041b3800f06ca)))))) (q (q (q (q (q (w 0x91c006400f8006 0xd9c03784bb02b2 0x1540078007008a 0x9140bb400d943a) (w 0x1964044803d02ca 0x316c01b8367081e 0x248400289450c22 0x8c00d800712b2)) (q (w 0x184449780c112ae 0x144a2893b09e6 0xc003892112b2 0x2c18180e0801f) (w 0x12c3d7808b17f6 0x30441cf853d16fa 0x3442f838319aa 0x244ab81a3023a))) (q (q (w 0x144a2800f0c22 0x182c003895911b6 0xcac4a2400d801e 0x344978959000a) (w 0x9644a2400d800e 0x340e582db12b2 0x13f4002c007000a 0x10464b8007122a)) (q (w 0x1404f800d800a 0x211403a8060801f 0x2494111803110c6 0x3426288c909ee) (w 0x252449f8953001e 0xc46f80050002 0x140208c97000e 0xc02085de801f)))) (q (q (q (w 0x2e244994011800e 0x560208c97000e 0xf2007c005001e 0x3c02081fb077a) (w 0x77c0ff401b800a 0x6c0948539007a 0x6e003800f000a 0x232c05487f51721)) (q (w 0x1834225879f085e 0x136c4e7811f0f9a 0x3b9c5c18383005e 0x2494256801b10c6) (w 0x252448084f7004e 0x3c015800112a6 0x1c0028011001a 0x360028041192e))) (q (q (w 0x1600680150009 0x63a006c151002d 0x3e00283a503ea 0x199c008c42913ed) (w 0x1f442f483770d0a 0x1ddc3be839d1306 0xab41c1819b05a2 0x76a00ac005033a)) (q (w 0x2f6a00bc4a700da 0xb445b1401b800e 0xc014401f800a 0x17c0ed4023800a) (w 0x4743ae813d1082 0x31ac008402d800a 0x340c1978187006a 0x1c2c3be811d0346))))) (q (q (q (q (w 0x32008c70d0faa 0x9d40d38cab1842 0x2fec01680111082 0x68c4a581c1143a) (w 0x1427e800912ae 0x1c344bc8038801b 0x1a2441088150ed2 0x2c8c2a1805b0bd2)) (q (w 0xe0c1568c11002a 0x340c006885f001e 0x36c40048957065e 0x24ec4a588c90346) (w 0x6c011811d09fa 0x13f446d8003000a 0x62415783288013 0x1ffc4c6877512f6))) (q (q (w 0x36002800703fa 0x1192004c0090505 0xa3c22883eb0932 0x72c408804b018e) (w 0x35c4ab400f8776 0x174459e401589fa 0x7cc4a282390afe 0x35dc00781cd004a)) (q (w 0x2b545848113046a 0x23e449d81cb0732 0x5c420806902a6 0xc00284fd0d82) (w 0x70c1538238801f 0xdb41b98177075e 0x1df44aa81a518d6 0x3c384870b0e66)))) (q (q (q (w 0x5c420806905a2 0x72c18e81c10d82 0x13f44a580290346 0x1c002801b002a) (w 0x3864112400f8006 0x8e00282d10586 0x2fc01780570f2d 0xff406240258706)) (q (w 0x11141f58e19084e 0x18441308b7d0016 0x142e88024805b 0x1fc0a08048804b) (w 0x1b422282731852 0x9840168b7d0016 0x210401289450c22 0x1d5c3d286f30046))) (q (q (w 0x252c08981170fea 0x24ec1c182ad11f2 0x68c4e984fd0052 0x2512011c003000a) (w 0x17c3ab802d004a 0x4e409e884101ce 0x23e44a58023008e 0x68c014893b0706)) (q (w 0x8e001800509fa 0x30ac1e782191ae1 0x1c1438589830efa 0xab41dd80130046) (w 0x24ec007885f0706 0x68c18e84fd1296 0x1c002801b002a 0x13e414180090006))))))) (q (q (q (q (q (w 0x8cc36d800c8013 0x344400e8769019a 0x6245fa87030fda 0x20e425382810c0a) (w 0x23ac0d1801f07fe 0x244483811d03fa 0x81427f84e3119a 0x242447086bf0ba2)) (q (w 0x244448a863d121a 0x1400180070012 0xa4008875c8013 0x24ba006c003000a) (w 0x3e00280030052 0x2562008c4c50011 0x11840b64013800e 0x127c00740158332))) (q (q (w 0x32a4044400f8022 0x3b200ac085002a 0xdcc1d782a70a9a 0x1a416881a512aa) (w 0x6e0038005055a 0x25ac61581f9047d 0x273c4c18731133e 0xb4400d87770ef2)) (q (w 0x69c00a401d80d2 0x13cc0074015802e 0x9616080168047 0x9b442081ad0ab2) (w 0x474111885f0142 0x2400288db1242 0x198c5798b82805b 0x217c1c18e411db6)))) (q (q (q (w 0x35a44a2857f01aa 0x12b406e893b0d86 0x3c011802d1242 0xc00880090026) (w 0x9a009c4f7001f 0x24fc2e8890100e2 0x249400780011292 0x2400280070026)) (q (w 0x295c14b40238006 0x4c01380690036 0x3c15b802b0ba2 0x2bda00dc009000a) (w 0x40c14a81ef0532 0xadc0d3805903da 0xc0028007094e 0xe0c4e780e8805b))) (q (q (w 0x72c4318ee71706 0xbe00380090056 0x6401680e510e1 0x2114253802f034e) (w 0x237c01582b70036 0x252449289330046 0x9c0008953127e 0x14004800f0026)) (q (w 0x24d2003c003000e 0x24dc4938919043e 0x3c00980270002 0x660018009000a) (w 0x2400280710051 0x66400b401b8006 0x20f40418017834e 0x47400f81970362))))) (q (q (q (q (w 0x4c013801b122e 0x81446480190ba2 0x7f400780070d7e 0x92011c0050012) (w 0x4c1204025834e 0x126400a40298012 0x8c00f8ab3107a 0x6c48b8029023a)) (q (w 0x4c01385d103fa 0x1afc10288c90032 0x24002800f000e 0x14f4012885a802b) (w 0x346508223107e 0x24a401086af1756 0x4c0138001002a 0x1c35f82051192))) (q (q (w 0x360088009001e 0x1415685d10039 0x1446b840058012 0xe7c00b884f17c6) (w 0x2c14d81370d6a 0xb7c43586410b1a 0x2425388d311ae 0x2e04438400b8006)) (q (w 0x2c30c828f02de 0x1441a84a70502 0x234446788d50346 0x232400688d711a6) (w 0x9c33f8001040a 0x3c00386bf0026 0x3a000c0030012 0x109fe)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z953,Z1784,Z2799⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,Z1288,(R u108 (R Z2272 u76 76) 108),Z3427⟩,⟨(R u79 Z764 79),(R u32 Z1515 32),(R u121 Z2516 121),Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u108 (R u100 Z1855 100) 108),Z2852⟩,⟨⟨(R u79 Z346 79),Z4025,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R u120 Z2053 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z532,(R Z4130 u60 60),Z532,Z532⟩,Z1358,Z2362,Z3488⟩,⟨(R u12 Z795 12),(R u32 Z1554 32),(R (R Z2588 u116 116) u122 122),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3915 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z3296⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1422,Z2385,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1608 32),(R Z2620 u59 59),Z3735⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3959,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1057 21),(R u101 Z1940 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1227 120),Z2170,Z3331⟩,⟨Z703,(R u85 Z1482 85),Z2425,Z3574⟩,⟨Z924,Z1712,(R u101 (R u85 Z2742 85) 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u100 Z1796 100),Z2824⟩,⟨⟨Z293,(R Z4011 u60 60),Z293,Z293⟩,(R u21 Z1085 21),Z2026,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2296 37),Z3436⟩,⟨(R u79 Z771 79),Z1525,Z2553,Z3641⟩⟩,⟨⟨⟨Z61,Z3883,Z61,Z61⟩,Z990,(R u37 Z1873 37),(R u120 Z2893 120)⟩,⟨⟨Z366,(R Z4031 u60 60),Z366,Z366⟩,(R u21 Z1141 21),(R u120 Z2057 120),Z3245⟩,⟨⟨(R u79 Z555 79),Z4134,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1366 u28 28) u59 59),Z2369,Z3500⟩,⟨(R u79 Z807 79),(R u32 Z1562 32),(R (R Z2593 u116 116) u122 122),Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,(R u32 Z1187 32),(R (R Z2139 u44 44) u46 46),(R u120 Z3304 120)⟩,⟨⟨(R u79 Z645 79),Z4153,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1441 u76 76) u96 96),Z2394,Z3545⟩,⟨Z897,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3757⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3984,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z462 12),Z4085,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z718,(R u85 Z1493 85),Z2429,Z3579⟩,⟨Z929,(R Z1735 u36 36),Z2770,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u100 Z1800 100),(R u120 Z2837 120)⟩,⟨⟨Z306,Z4015,Z306,Z306⟩,(R u85 Z1106 85),(R u100 Z2044 100),Z3198⟩,⟨⟨(R Z508 u76 76),(R Z4121 u60 60),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1331,(R u101 Z2310 101),Z3445⟩,⟨(R u79 Z775 79),Z1543,(R Z2562 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3899,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,(R u101 Z1889 101),(R u120 Z2900 120)⟩,⟨⟨Z374,Z4036,Z374,Z374⟩,Z1154,(R u57 Z2074 57),(R Z3259 u123 123)⟩,⟨⟨(R Z562 u76 76),Z4139,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1372,Z2373,Z3510⟩,⟨Z830,(R u79 Z1591 79),Z2601,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u37 Z1915 37),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1199 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨(R Z669 u69 69),Z4159,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1449 21),(R u79 Z2412 79),Z3559⟩,⟨Z903,Z1659,Z2651,Z3762⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z472 12),Z4090,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1256,(R u108 Z2252 108),Z3359⟩,⟨Z722,(R u32 Z1503 32),(R (R Z2457 u44 44) u46 46),Z3610⟩,⟨Z934,(R u100 Z1752 100),(R u120 Z2790 120),Z3795⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z980,Z1817,(R u120 Z2841 120)⟩,⟨⟨(R u79 Z334 79),Z4020,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R u120 (R u100 Z2049 100) 120),(R Z3207 u122 122)⟩,⟨⟨(R u12 Z520 12),Z4125,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1339 u122 122),Z2325,Z3452⟩,⟨(R u12 Z790 12),(R Z1547 u96 96),(R Z2567 u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z391,Z4041,Z391,Z391⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3291⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4143,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R Z1390 u123 123),Z2377,Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,(R Z2615 u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u116 116),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1218 120),(R u108 Z2154 108),Z3323⟩,⟨⟨(R Z695 u46 46),(R Z4166 u60 60),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u21 Z1467 21),(R u79 Z2418 79),Z3568⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩,⟨⟨⟨Z258,Z3998,Z258,Z258⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨Z477,(R Z4097 u60 60),Z477,Z477⟩,(R u121 Z1274 121),(R u108 (R u100 Z2260 100) 108),Z3394⟩,⟨(R u79 Z754 79),(R u32 Z1511 32),(R u108 Z2462 108),Z3616⟩,⟨Z943,Z1758,(R u120 Z2794 120),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1785,Z2804⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,(R u21 Z1082 21),Z2009,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,(R Z1309 u28 28),Z2276,Z3432⟩,⟨(R u79 Z765 79),(R u32 Z1516 32),Z2537,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z986,(R u108 (R u100 Z1859 100) 108),Z2858⟩,⟨⟨(R Z349 u69 69),Z4026,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2054 100) 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4131,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1363 u28 28) u59 59),Z2365,Z3491⟩,⟨(R u32 (R u12 Z796 12) 32),(R u32 Z1557 32),(R (R Z2589 u116 116) u122 122),Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z402,(R Z4047 u60 60),Z402,Z402⟩,(R u85 Z1171 85),Z2112,(R u120 Z3298 120)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4149,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1424,Z2387,Z3525⟩,⟨Z883,(R u32 Z1609 32),Z2636,Z3752⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3960,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z3105⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,(R Z1229 u96 96),Z2188,Z3333⟩,⟨Z705,(R u85 Z1487 85),(R u79 Z2426 79),Z3575⟩,⟨Z925,Z1729,(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u100 Z1797 100),(R Z2827 u56 56)⟩,⟨⟨(R Z296 u69 69),(R Z4012 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1086 21),(R (R Z2034 u36 36) u56 56),Z3187⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,(R (R Z1314 u28 28) u58 58),(R Z2299 u46 46),Z3437⟩,⟨(R u79 Z772 79),Z1532,Z2554,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,(R u37 Z1875 37),(R u120 Z2894 120)⟩,⟨⟨Z369,Z4032,Z369,Z369⟩,(R u21 Z1142 21),Z2064,Z3246⟩,⟨⟨(R u79 Z556 79),Z4135,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1367 u59 59),Z2370,Z3505⟩,⟨(R u79 Z812 79),Z1566,Z2594,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u37 Z1909 37),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,(R u32 Z1190 32),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z3307 120)⟩,⟨⟨(R u79 Z647 79),(R Z4156 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1443 u76 76) u96 96),Z2399,Z3546⟩,⟨Z898,(R (R u32 Z1630 32) u64 64),(R (R Z2644 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3985,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z463 12),Z4086,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3340⟩,⟨Z719,Z1496,Z2435,Z3591⟩,⟨Z930,(R u100 Z1749 100),Z2771,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u100 Z1801 100),(R u120 Z2838 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4016,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1107 85),(R u120 Z2045 120),Z3204⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R Z1336 u122 122),(R u101 Z2313 101),Z3446⟩,⟨(R u79 Z776 79),Z1544,(R Z2563 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3900,(R u65 Z68 65),(R u65 Z68 65)⟩,Z999,(R u101 Z1890 101),(R u120 Z2901 120)⟩,⟨⟨Z377,Z4037,Z377,Z377⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R Z3260 u123 123)⟩,⟨⟨(R u12 Z566 12),Z4140,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1375,Z2374,Z3512⟩,⟨(R u21 (R u1 Z836 1) 21),Z1592,Z2604,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u116 116),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1205 u56 56),(R u108 Z2144 108),Z3319⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,(R u21 Z1455 21),Z2414,Z3563⟩,⟨Z904,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3763⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3995,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z473 12),Z4092,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1265 121),(R u108 (R u100 Z2254 100) 108),Z3375⟩,⟨Z723,(R u32 Z1504 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3613⟩,⟨Z936,(R u100 Z1753 100),(R u120 Z2791 120),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R u108 (R u100 Z1846 100) 108),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z335 79),Z4021,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),(R u100 Z2050 100),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z521 12),Z4126,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1340 u122 122),Z2358,Z3454⟩,⟨(R u32 Z791 32),(R Z1548 u96 96),Z2574,Z3668⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z393,Z4042,Z393,Z393⟩,(R u85 Z1167 85),(R u121 Z2100 121),(R u120 Z3292 120)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4145 u60 60),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R Z1391 u123 123),Z2379,Z3519⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1598 79),(R Z2616 u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u116 116),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),(R Z4062 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u108 Z2156 108),Z3325⟩,⟨⟨(R Z697 u46 46),Z4167,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1470,Z2420,Z3569⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3778⟩⟩,⟨⟨⟨Z261,Z3999,Z261,Z261⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨Z478,(R Z4098 u60 60),Z478,Z478⟩,(R u121 Z1277 121),(R u108 Z2261 108),Z3399⟩,⟨(R u79 Z756 79),(R u32 Z1512 32),Z2485,Z3617⟩,⟨Z944,Z1763,(R u120 Z2795 120),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R Z1787 u36 36),Z2806⟩,⟨⟨Z288,Z4007,Z288,Z288⟩,(R u21 Z1083 21),Z2011,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3433⟩,⟨(R u79 Z766 79),Z1518,Z2541,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,Z988,(R u108 (R u100 Z1862 100) 108),(R u120 Z2887 120)⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,(R u21 Z1133 21),(R u100 Z2055 100),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1364 u28 28) u59 59),Z2367,Z3495⟩,⟨(R u32 Z797 32),(R u32 Z1558 32),(R (R Z2591 u116 116) u122 122),Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3917,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1017,Z1905,(R u57 Z2924 57)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,Z1180,Z2117,(R u120 Z3301 120)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4151 u60 60),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1429,Z2388,Z3536⟩,⟨Z894,(R u32 (R Z1627 u28 28) 32),Z2639,Z3755⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3982,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1060 85),Z1957,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3334⟩,⟨Z707,(R u85 Z1488 85),(R u79 Z2427 79),Z3577⟩,⟨Z926,Z1732,(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u100 Z1798 100),(R Z2829 u56 56)⟩,⟨⟨(R Z297 u69 69),Z4013,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u100 Z2042 100),Z3192⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,Z1325,(R u101 Z2304 101),Z3439⟩,⟨(R u79 Z773 79),Z1533,Z2557,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,Z993,(R u37 Z1879 37),(R u120 Z2895 120)⟩,⟨⟨Z371,Z4033,Z371,Z371⟩,(R u21 Z1143 21),(R u57 Z2067 57),Z3257⟩,⟨⟨(R u79 Z557 79),Z4136,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1368,Z2371,Z3508⟩,⟨Z818,Z1571,Z2598,Z3712⟩⟩,⟨⟨⟨Z113,Z3944,Z113,Z113⟩,Z1026,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),(R (R Z2141 u44 44) u58 58),(R Z3313 u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z4157 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1445 u76 76) u96 96),(R Z2408 u15 15),Z3550⟩,⟨Z899,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2645 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3986,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z470 12),Z4087,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3341⟩,⟨Z720,Z1500,Z2444,Z3596⟩,⟨Z931,(R u100 Z1750 100),(R Z2776 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1808,(R u120 Z2839 120)⟩,⟨⟨(R u79 Z331 79),Z4017,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1108 85),Z2046,(R Z3205 u122 122)⟩,⟨⟨(R u12 Z515 12),Z4123,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1337 u122 122),(R u101 Z2316 101),Z3447⟩,⟨Z777,Z1545,(R Z2565 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u101 Z1891 101),(R u120 Z2905 120)⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R Z3262 u123 123)⟩,⟨⟨(R u12 Z567 12),Z4141,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1384,Z2375,Z3514⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1595 79),Z2606,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1038 u116 116),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u108 Z2145 108),Z3321⟩,⟨⟨(R Z693 u46 46),Z4161,(R Z693 u46 46),(R Z693 u46 46)⟩,(R u21 Z1458 21),Z2416,Z3564⟩,⟨Z906,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3764⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3996,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z474 12),Z4093,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u121 Z1268 121),(R u108 Z2255 108),Z3380⟩,⟨(R u79 Z752 79),Z1507,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z941,(R u100 Z1754 100),(R u120 Z2792 120),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u108 (R u100 Z1849 100) 108),Z2849⟩,⟨⟨(R u79 Z343 79),Z4023,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,(R u120 Z2051 120),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z522 12),Z4127,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1341,Z2359,Z3456⟩,⟨(R u32 Z793 32),(R Z1550 u96 96),Z2577,Z3670⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R u120 Z2909 120)⟩,⟨⟨Z396,Z4043,Z396,Z396⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z3293⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4146,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R Z1392 u123 123),Z2382,Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1599 79),(R Z2618 u59 59),Z3724⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1221 120),(R u108 Z2158 108),Z3327⟩,⟨Z698,(R u85 Z1475 85),(R u79 Z2421 79),Z3570⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3780⟩⟩,⟨⟨⟨Z262,Z4000,Z262,Z262⟩,(R u21 Z1079 21),(R u101 Z1997 101),Z3155⟩,⟨⟨Z479,Z4099,Z479,Z479⟩,(R u121 Z1280 121),(R u108 (R u100 Z2263 100) 108),Z3417⟩,⟨(R u79 Z759 79),(R u32 Z1513 32),Z2488,Z3618⟩,⟨Z945,Z1765,Z2796,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,(R Z1788 u36 36),Z2823⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,(R u21 Z1084 21),Z2020,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2291 37),Z3434⟩,⟨(R u79 Z767 79),Z1519,Z2547,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R (R u100 Z1867 100) u116 116),(R u120 Z2888 120)⟩,⟨⟨Z365,Z4028,Z365,Z365⟩,(R u21 Z1140 21),(R u120 (R u100 Z2056 100) 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4133,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1365 u28 28) u59 59),Z2368,Z3496⟩,⟨(R u79 Z805 79),(R u32 Z1560 32),(R Z2592 u122 122),Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1018,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,Z1182,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3302⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4152,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1435,Z2390,Z3540⟩,⟨Z896,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3983,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1062 85),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z460 12),Z4084,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z709,(R u85 Z1490 85),(R u79 Z2428 79),Z3578⟩,⟨Z927,(R Z1734 u36 36),Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u100 Z1799 100),(R Z2830 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),(R u120 (R u100 Z2043 100) 120),Z3194⟩,⟨⟨(R Z507 u76 76),Z4119,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1328,(R u101 Z2307 101),Z3443⟩,⟨(R u79 Z774 79),Z1536,Z2560,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120)⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R Z3258 u123 123)⟩,⟨⟨Z558,(R Z4138 u60 60),Z558,Z558⟩,Z1369,Z2372,Z3509⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1579 u15 15),Z2600,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R u37 Z1912 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1196 32),(R (R Z2142 u46 46) u58 58),Z3317⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R (R Z1446 u76 76) u96 96),Z2411,Z3557⟩,⟨Z901,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2646 u123 123),Z3760⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3991,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z471 12),Z4088,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1251 57),(R u108 (R u100 Z2251 100) 108),Z3351⟩,⟨Z721,(R u32 Z1501 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3602⟩,⟨Z932,(R u100 Z1751 100),(R Z2777 u56 56),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z979,Z1811,(R u120 Z2840 120)⟩,⟨⟨Z333,Z4018,Z333,Z333⟩,(R u85 Z1109 85),(R u120 Z2047 120),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z516 12),Z4124,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1338 u122 122),(R u101 Z2320 101),Z3449⟩,⟨(R u32 (R u12 Z789 12) 32),Z1546,(R Z2566 u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,(R u101 Z1892 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z379,Z4040,Z379,Z379⟩,(R u85 Z1159 85),(R u57 Z2083 57),(R Z3263 u123 123)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4142,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R Z1389 u123 123),Z2376,Z3515⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1596 79),Z2613,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u116 116),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),(R u108 Z2147 108),Z3322⟩,⟨⟨(R Z694 u46 46),(R Z4165 u60 60),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u21 Z1461 21),(R u79 Z2417 79),Z3566⟩,⟨Z908,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3997,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1076,(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨(R u12 Z475 12),Z4094,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u121 Z1271 121),(R u108 (R u100 Z2257 100) 108),Z3388⟩,⟨(R u79 Z753 79),Z1510,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3615⟩,⟨Z942,Z1755,(R u120 Z2793 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,(R u108 (R u100 Z1853 100) 108),Z2850⟩,⟨⟨(R u79 Z344 79),Z4024,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,Z2052,Z3211⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1352,Z2361,Z3458⟩,⟨(R u32 (R u12 Z794 12) 32),Z1553,Z2586,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u85 Z1169 85),(R u121 Z2106 121),(R u120 Z3295 120)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4147,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R Z1393 u123 123),Z2383,Z3522⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1601 u96 96),(R Z2619 u59 59),Z3733⟩⟩,⟨⟨⟨Z141,(R Z3958 u60 60),Z141,Z141⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R u108 Z3097 108)⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1224 120),(R Z2168 u122 122),Z3328⟩,⟨Z700,(R u85 Z1481 85),(R u79 Z2424 79),Z3572⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3158⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,Z1282,(R u108 (R u100 Z2266 100) 108),Z3425⟩,⟨(R u79 Z761 79),(R u32 Z1514 32),(R u57 Z2490 57),Z3619⟩,⟨Z946,Z1782,Z2797,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
