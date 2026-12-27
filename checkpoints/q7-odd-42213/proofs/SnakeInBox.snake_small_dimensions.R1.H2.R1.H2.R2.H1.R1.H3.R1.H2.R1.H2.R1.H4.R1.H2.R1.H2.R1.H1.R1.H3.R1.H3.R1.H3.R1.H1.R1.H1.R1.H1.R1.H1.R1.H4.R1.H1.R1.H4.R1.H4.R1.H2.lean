import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560312827956) (lf 57349) (lf 57349)) (lf 4058562945784431820814) (lf 14295916691) (lf 141303419363537)) (node (node (lf 112711552868493) (lf 125359358771296) (lf 112711552868493) (lf 112711552868493)) (lf 8254906427) (lf 68725987057755) (lf 16846119099)) (node (lf 14429642899) (lf 11953868503918561476612) (lf 123710025212121) (lf 3260681)) (node (lf 125905424130181) (lf 7315529805) (lf 1925347) (lf 10939924496))) (node (node (node (lf 872488965) (lf 15301640256) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 121510330671253) (lf 67076786634802)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362575925) (lf 139103053766869) (lf 9445872513900345000124)) (node (lf 6241394709) (lf 14430101703) (lf 6913040483) (lf 3326247)) (node (lf 11342766245) (lf 6376005711) (lf 132507057823917) (lf 1376419))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 12550824083) (lf 9076798002144061571270) (lf 16712114405)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 4362592315) (lf 69825364451415) (lf 9445881521099734106302)) (node (lf 1318945) (lf 14564335813) (lf 9003074083391570215076) (lf 3342661)) (node (lf 1532077) (lf 8781650092566125265038) (lf 69826572574799) (lf 15302156388))) (node (node (node (lf 7305658333200028598407) (lf 126458065109076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228276247) (lf 1794139) (lf 17249018103)) (node (lf 5704687637) (lf 292768064666468384) (lf 14967070935) (lf 1157564759124410608)) (node (lf 811043) (lf 745539) (lf 1108016365720846502) (lf 3277151)) (node (lf 11879686285) (lf 16174948557) (lf 9372026984762366017742) (lf 1376323)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 8043744303020015894674) (lf 1153054011731837136)) (node (node (lf 11745239183) (lf 131956428636256) (lf 11745239183) (lf 11745239183)) (lf 12819325083) (lf 53332555767885) (lf 68727664902236)) (node (lf 17593662603272) (lf 13758931077) (lf 141302345490593) (lf 3326221)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 62129722662989) (lf 9664225296))) (node (node (node (lf 2483200005) (lf 16107044928) (lf 2483200005) (lf 2483200005)) (lf 132503030849705) (lf 9002984002601856041108) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389140541) (lf 139103053717709) (lf 2089087)) (node (lf 414348759649124364) (lf 14430036103) (lf 59930430971973) (lf 3260715)) (node (lf 11879653541) (lf 5302181903) (lf 139104127590605) (lf 1335360))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 32988906012708) (lf 9076798002144061472918) (lf 16980549845)) (node (lf 172051) (lf 69823350956079) (lf 12913288357932669026382) (lf 9408965512754617893054)) (node (lf 4362346513) (lf 972891882010476680) (lf 57731273252903) (lf 3293511)) (node (lf 1925295) (lf 62128917192781) (lf 110620845065368920025317422) (lf 1335403))) (node (node (node (lf 1188959098322862084) (lf 136353669906516) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3355754518) (lf 8255168603) (lf 2056315)) (node (lf 98966046916740) (lf 565315) (lf 17114587351) (lf 1157563659344281824)) (node (lf 1859747) (lf 1679555) (lf 9076870067985174806694) (lf 3178861)) (node (lf 15906349229) (lf 15101206673) (lf 9372022478413690945710) (lf 15033761888)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 50583239802900) (lf 1153054011731607728)) (node (node (lf 13892968591) (lf 126459138850916) (lf 13892968591) (lf 13892968591)) (lf 1548349) (lf 6510321741) (lf 68726725247036)) (node (lf 2147647496) (lf 125908377247941) (lf 141302345375905) (lf 3178789)) (node (lf 6912598055) (lf 14832738501) (lf 62129722466349) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 52232641470535) (lf 2023603)) (node (node (lf 1812127763) (lf 16644923512) (lf 1812127763) (lf 1812127763)) (lf 8389107757) (lf 1135028616763703500) (lf 69827176546366)) (node (lf 10805797015) (lf 127007486173319) (lf 486445941139456036) (lf 3211569)) (node (lf 792726454291169416) (lf 14027448519) (lf 9298240007368016167116) (lf 1597603))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 12148170901) (lf 136903762043093) (lf 16443416757)) (node (lf 172037) (lf 17114325179) (lf 15101321435) (lf 141304358969585)) (node (lf 6510092321) (lf 118761216049288) (lf 495453140528414758) (lf 3244363)) (node (lf 1417261) (lf 12396644407632502292496) (lf 132507192058063) (lf 16643981347))) (node (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 2031796) (lf 14832853147) (lf 8523833435)) (node (lf 1237015) (lf 1614019) (lf 53332690051153) (lf 3227907)) (node (lf 55528894275589) (lf 1794255) (lf 66528037642341) (lf 3244399)) (node (lf 3288719399) (lf 1728595) (lf 62129856716849) (lf 1925288)))) (node (node (node (node (lf 1335443) (lf 1597504) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 121510330785989) (lf 1007667)) (node (node (lf 26940249612297) (lf 136354743648356) (lf 26940249612297) (lf 26940249612297)) (lf 4094124085) (lf 8389369941) (lf 141304224522429)) (node (lf 14698111123) (lf 56630687948871) (lf 9445746397716005126304) (lf 3162407)) (node (lf 127004935774343) (lf 14832738445) (lf 110016824881924623630434348) (lf 136349106503696))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (lf 483379) (lf 47834259308566) (lf 1859763)) (node (node (lf 14161191059) (lf 17047576702) (lf 14161191059) (lf 14161191059)) (lf 138551150198964) (lf 69825498701915) (lf 141304358953199)) (node (lf 999887088542466190) (lf 14564253893) (lf 1099008066820260036) (lf 3350935)) (node (lf 876591) (lf 16040714439) (lf 1957999) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (lf 12148056213) (lf 15101272277) (lf 17114783975)) (node (lf 5704425477) (lf 35738356260897) (lf 140202833862863) (lf 141304224751841)) (node (lf 1335331) (lf 876621) (lf 131407143526599) (lf 3211601)) (node (lf 4094009381) (lf 14027448465) (lf 132507191861423) (lf 17046683683))) (node (node (node (lf 756683911430455428) (lf 131955757547606) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228358203) (lf 16846119067) (lf 16980599003)) (node (lf 5838659591) (lf 1613893) (lf 53332622934096) (lf 3350935)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 876643) (lf 3187075)) (node (lf 3154436111) (lf 6107619411) (lf 508967238012370992) (lf 17047027838))))) (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (lf 11879702695) (lf 14698602707) (lf 141303419347153)) (node (node (lf 112161729912964) (lf 126458870415456) (lf 112161729912964) (lf 112161729912964)) (lf 12819341499) (lf 6510321755) (lf 9372081034554964132026)) (node (lf 14429642887) (lf 11953940561512599404548) (lf 141302345490653) (lf 3293449)) (node (lf 125906229502117) (lf 6241755205) (lf 2056427) (lf 11275468816))) (node (node (node (lf 1409359877) (lf 15435874368) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681342992) (lf 9003002018649834406084) (lf 2023669)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723839311925) (lf 123709890928845) (lf 9445872513899808129212)) (node (lf 6241624097) (lf 15503843527) (lf 15504023779) (lf 3162411)) (node (lf 92919941079177) (lf 7449747535) (lf 139104396091597) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 837768498751226002) (lf 8191327264458147414166) (lf 16712114389)) (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 69823350956091) (lf 69825364418639) (lf 9445881521099733975230)) (node (lf 270353) (lf 14027366537) (lf 1099008066820014244) (lf 3162439)) (node (lf 1925293) (lf 1712209) (lf 69826572574767) (lf 15435874339))) (node (node (node (lf 1122313) (lf 14227955796) (lf 1122313) (lf 1122313)) (lf 4228177943) (lf 6376104027) (lf 17249018101)) (node (lf 46732801122309) (lf 35738289045536) (lf 17114587355) (lf 1157564759124410592)) (node (lf 1351843) (lf 876635) (lf 1071983720075411622) (lf 3293535)) (node (lf 15906250925) (lf 14027432081) (lf 9372026984762366017710) (lf 1597608)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 1744981) (lf 1153054011731837104)) (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (lf 12550824091) (lf 68725987057749) (lf 68727664902204)) (node (lf 2147663892) (lf 15369674949) (lf 141302345474257) (lf 3293455)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 62129722662957) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 16643981376) (lf 4630683653) (lf 4630683653)) (lf 97318390276241) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 1204243) (lf 16107044971) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 1008927827197329612) (lf 69827243532351)) (node (lf 414364153214615572) (lf 15503777927) (lf 57731139018789) (lf 3309867)) (node (lf 97318121808009) (lf 7449862223) (lf 139104127590573) (lf 548899))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 32988906012692) (lf 9076798001593970114710) (lf 16980549813)) (node (lf 3556941843) (lf 8523341883) (lf 12913288357382577635406) (lf 141304359002361)) (node (lf 6510092321) (lf 114362498449544) (lf 56631493189671) (lf 3342663)) (node (lf 1532067) (lf 53331750395921) (lf 110621361578709332567638062) (lf 1925283))) (node (node (node (lf 92918464454791) (lf 138552693194836) (lf 92918464454791) (lf 92918464454791)) (lf 4161060886) (lf 6376087579) (lf 8523849851)) (node (lf 116558232961156) (lf 581699) (lf 17114587343) (lf 3162371)) (node (lf 1351717) (lf 1794253) (lf 62129454243941) (lf 3309933)) (node (lf 15906218125) (lf 16174948497) (lf 1974385) (lf 15302197348)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 46734747664404) (lf 1153054011597390000)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738222026805) (lf 8389402717) (lf 141304224768221)) (node (lf 1269787) (lf 125908377182341) (lf 9445746397716005191888) (lf 3227941)) (node (lf 6912532487) (lf 15906480325) (lf 68726792429645) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 434227) (lf 52232641372183) (lf 2056419)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 1135030266232471756) (lf 69827176415294)) (node (lf 10805797007) (lf 127008023044231) (lf 468429893160960036) (lf 3326257)) (node (lf 385069) (lf 14966989007) (lf 8855504637150434525356) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 99517816152213) (lf 15101272279) (lf 17114800375)) (node (lf 434197) (lf 17114325167) (lf 123710025162959) (lf 141304358969569)) (node (lf 53330676293649) (lf 647245) (lf 468430992672604198) (lf 3293515)) (node (lf 3288703013) (lf 12396716465226540220432) (lf 132507192058031) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 126458199326806) (lf 9731907717) (lf 9731907717)) (lf 2031784) (lf 16846151899) (lf 8523833403)) (node (lf 188435) (lf 1630403) (lf 53332690051105) (lf 3252619)) (node (lf 10773132750418740527108) (lf 1925327) (lf 1925227) (lf 3285391)) (node (lf 4228259887) (lf 5839167571) (lf 62129722499121) (lf 16107503728)))) (node (node (node (node (lf 1597587) (lf 14227767360) (lf 1597587) (lf 1597587)) (lf 35737416605713) (lf 117112149942421) (lf 811091)) (node (node (lf 114908697059469) (lf 138553766936676) (lf 114908697059469) (lf 114908697059469)) (lf 68723570860085) (lf 8389369933) (lf 139104127525053)) (node (lf 14698373275) (lf 56630687883271) (lf 9445746397715736690848) (lf 3211559)) (node (lf 127005338427527) (lf 15906480269) (lf 110016824868412175078228012) (lf 138548129792016))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 417811) (lf 51682885550102) (lf 1728691)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 138551150198956) (lf 53332690001999) (lf 141304358887647)) (node (lf 999903581619568790) (lf 13356277897) (lf 1099008066820260004) (lf 3178821)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 69826572574823) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 103915996881045) (lf 136904298930389) (lf 17114783959)) (node (lf 5704687637) (lf 35738221944865) (lf 15101321423) (lf 141304224686305)) (node (lf 303139) (lf 647235) (lf 127008828350631) (lf 3162463)) (node (lf 7315234853) (lf 132506252353743) (lf 140203773452495) (lf 17046986878))) (node (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (lf 8254890043) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 712727) (lf 55531042086981) (lf 53332622934048) (lf 3178761)) (node (lf 125905692598437) (lf 1679437) (lf 1007723) (lf 3219847)) (node (lf 7449468967) (lf 5839151123) (lf 508966138500743216) (lf 12080119860))))) (node (node (node (node (node (lf 155655) (lf 123157382692916) (lf 155655) (lf 155655)) (lf 12819243183) (lf 14430134419) (lf 141303419347121)) (node (node (lf 1215997189231337478) (lf 15033262176) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12685107355) (lf 68725718605909) (lf 2072701)) (node (lf 117657878806662) (lf 14295867589) (lf 123710025212065) (lf 3178765)) (node (lf 125906229436549) (lf 7315497029) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 876608) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126800) (lf 8117540287063797563540) (lf 2056437)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4362575917) (lf 139103322218709) (lf 9335178535360133824700)) (node (lf 6241624085) (lf 13893165191) (lf 8634112179769926238370) (lf 3195179)) (node (lf 11879653543) (lf 6375989319) (lf 139104396091565) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 876611) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 9076798002144061571222) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592303) (lf 12913153249393756520526) (lf 9445881521099197104318)) (node (lf 532513) (lf 14564335753) (lf 1892455) (lf 3211591)) (node (lf 1433763) (lf 62128917192783) (lf 69826438291535) (lf 15436374118))) (node (node (node (lf 1140924423) (lf 15772319828) (lf 1140924423) (lf 1140924423)) (lf 4161159206) (lf 8255152219) (lf 17249018073)) (node (lf 117110136283283) (lf 35738154827808) (lf 140202699579599) (lf 1157564759124345056)) (node (lf 1368227) (lf 12175328519692063703106) (lf 1108012517094375590) (lf 3318163)) (node (lf 12684992677) (lf 132506252353741) (lf 8855513644349823500462) (lf 14228455508)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 51132995510293) (lf 1085498367919390896)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 16845856923) (lf 6510321749) (lf 68727664771132)) (node (lf 1476558856) (lf 14295801989) (lf 123709890896033) (lf 3244315)) (node (lf 1368103) (lf 15906513101) (lf 68727060930637) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 16912449600) (lf 4630814725) (lf 4630814725)) (lf 132503030833321) (lf 9003002018649834291348) (lf 2023651)) (node (node (lf 1543675923) (lf 16108052592) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 1135030266232520916) (lf 69826438225983)) (node (lf 414364153214615564) (lf 127008023109831) (lf 59930162274341) (lf 3326251)) (node (lf 11342749833) (lf 7449731087) (lf 130307497500845) (lf 1597475))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 29140413874196) (lf 123709622509781) (lf 16443547861)) (node (lf 5704425491) (lf 8523341871) (lf 123710025195735) (lf 141304359002353)) (node (lf 4362346513) (lf 118760544960648) (lf 61029808136231) (lf 3162443)) (node (lf 1925307) (lf 62127843418129) (lf 110621361574202983892762670) (lf 16107044899))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 16711590057) (lf 14967087323) (lf 8389615707)) (node (lf 116560313360530) (lf 680003) (lf 9371954918371161194702) (lf 3187075)) (node (lf 55528894341157) (lf 1925325) (lf 66527500755045) (lf 3342701)) (node (lf 8707709976289488437388) (lf 132506252353681) (lf 62129856946257) (lf 15436415078)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 414377900465750036) (lf 1007715)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 4362575931) (lf 68725718556749) (lf 141304224653533)) (node (lf 1270064576834265106) (lf 8412670172895966150788) (lf 8302034753247350751392) (lf 3309861)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 68726792429613) (lf 9664552976))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (lf 3959857203) (lf 51682885648454) (lf 2056403)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 139100905971885) (lf 1826911) (lf 69826371108926)) (node (lf 12819112087) (lf 8486466157489704943750) (lf 486444291670442020) (lf 3211583)) (node (lf 876589) (lf 16040730831) (lf 9298240007368015970476) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 12685058213) (lf 136904298930391) (lf 16712130791)) (node (lf 696341) (lf 139650796044462) (lf 140202833862871) (lf 141304358904033)) (node (lf 15100813457) (lf 630851) (lf 495453140528185382) (lf 3342667)) (node (lf 4094042157) (lf 15101206735) (lf 140203907735759) (lf 16912449571))) (node (node (node (lf 11342520453) (lf 14362173526) (lf 11342520453) (lf 11342520453)) (lf 16644473000) (lf 14967070875) (lf 114248139091603012690067514)) (node (lf 5838659603) (lf 1728707) (lf 53332689952801) (lf 3293443)) (node (lf 10773348923200854310916) (lf 1794243) (lf 893035) (lf 3342703)) (node (lf 7449485359) (lf 6107603027) (lf 508967238281003088) (lf 16644374648)))) (node (node (node (node (lf 873787397950718084) (lf 14362001472) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 121510599237781) (lf 811059)) (node (node (lf 114909770817677) (lf 139653278580836) (lf 114909770817677) (lf 114909770817677)) (lf 8389107771) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 119859250946194) (lf 12027664488512300269574) (lf 9445746396616225063072) (lf 3227943)) (node (lf 783718705347707014) (lf 1695823) (lf 139104396091621) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550840499) (lf 122610110881991) (lf 9224480056518695862450)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 138551150149804) (lf 69825498701911) (lf 141304358887615)) (node (lf 999903581619536014) (lf 14027382921) (lf 1062975421309026468) (lf 3227973)) (node (lf 1433773) (lf 16040845519) (lf 62129856897103) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 9002857884217955877012) (lf 16711885013) (lf 16577781975)) (node (lf 3556941829) (lf 35738289143856) (lf 17114603743) (lf 141303956250849)) (node (lf 319523) (lf 745551) (lf 131407143297191) (lf 3211615)) (node (lf 7315365933) (lf 123709085573265) (lf 140203773452463) (lf 12080971828))) (node (node (node (lf 5167521805) (lf 138552827412566) (lf 5167521805) (lf 5167521805)) (lf 4228341811) (lf 1810525) (lf 17114816731)) (node (lf 5838659603) (lf 46734412128261) (lf 53332622835744) (lf 3211529)) (node (lf 99517145063557) (lf 5436448837) (lf 1941739) (lf 3277179)) (node (lf 4228243471) (lf 14430150867) (lf 141303419363565) (lf 12080144436))))) (node (node (node (node (node (lf 548871) (lf 125356405981236) (lf 548871) (lf 548871)) (lf 16040468655) (lf 14698569875) (lf 132507057660081)) (node (node (lf 9731956871) (lf 15772418144) (lf 9731956871) (lf 9731956871)) (lf 12819325107) (lf 8389369947) (lf 68727731888189)) (node (lf 2214780949) (lf 15369609413) (lf 141302345490641) (lf 3293453)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 68727060930661) (lf 9664200720))) (node (node (node (lf 4630585349) (lf 1925184) (lf 4630585349) (lf 4630585349)) (lf 97318524493969) (lf 9003002018649834406036) (lf 2007267)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311917) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 270233571573268492) (lf 15503909063) (lf 1876069) (lf 3244331)) (node (lf 11342766217) (lf 7449731143) (lf 132507057627309) (lf 524323))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 33538661720085) (lf 9076770979996205891734) (lf 16980549861)) (node (lf 1220629) (lf 8523358271) (lf 12913288357932669026390) (lf 9445881518900173848766)) (node (lf 794657) (lf 118761216065732) (lf 61029942616135) (lf 3227975)) (node (lf 1532079) (lf 62127843434513) (lf 69826438291503) (lf 1925155))) (node (node (node (lf 1140924421) (lf 131955623329876) (lf 1140924421) (lf 1140924421)) (lf 4161159190) (lf 6376087635) (lf 1153058410315284696)) (node (lf 117110136283269) (lf 1597507) (lf 14967038159) (lf 1157564758855909600)) (node (lf 1466531) (lf 1695949) (lf 1108016365720617126) (lf 3342687)) (node (lf 15906218149) (lf 16175079633) (lf 9372026984762365821102) (lf 14362673238)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 50583239802948) (lf 9445818464107209818288)) (node (node (lf 11745222791) (lf 139653010145376) (lf 11745222791) (lf 11745222791)) (lf 9224227824150620029082) (lf 68725987057741) (lf 563017030879117372)) (node (lf 2147663880) (lf 15369543813) (lf 141302345474209) (lf 3293467)) (node (lf 3154436103) (lf 14027432077) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 17046683712) (lf 10000343173) (lf 10000343173)) (lf 132503030800529) (lf 1761367) (lf 2023635)) (node (node (lf 5570207763) (lf 16643981419) (lf 5570207763) (lf 5570207763)) (lf 8389107765) (lf 1135030266232520908) (lf 69827176546398)) (node (lf 414364153214566412) (lf 118211393151111) (lf 486445941139456068) (lf 3178801)) (node (lf 11879653513) (lf 4058707078566841466894) (lf 139104127393965) (lf 1335363))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 32988905898004) (lf 14564384981) (lf 16443547829)) (node (lf 46732801122323) (lf 11732696719620923932718) (lf 140202833862875) (lf 141304359002337)) (node (lf 6509830161) (lf 118761216065672) (lf 495453140528414790) (lf 3195211)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 140203907735783) (lf 16107462768))) (node (node (node (lf 11342520455) (lf 123159664394326) (lf 11342520455) (lf 11342520455)) (lf 1474728) (lf 16846135515) (lf 8389615675)) (node (lf 116560313360516) (lf 811075) (lf 1843297) (lf 3195139)) (node (lf 55528357404677) (lf 1695939) (lf 66528037642343) (lf 3211631)) (node (lf 1433647) (lf 8855446076609906966672) (lf 62129856946225) (lf 1376363)))) (node (node (node (node (lf 1597575) (lf 548928) (lf 1597575) (lf 1597575)) (lf 62126769446959) (lf 50583239688212) (lf 1007699)) (node (node (lf 44533509398541) (lf 131956697071716) (lf 44533509398541) (lf 44533509398541)) (lf 68723839311931) (lf 6241820749) (lf 141304224653501)) (node (lf 12550627475) (lf 1630279) (lf 9445746397716005191840) (lf 3326245)) (node (lf 127005338443943) (lf 15906611405) (lf 110016382146554406048989228) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 51682885648406) (lf 1859795)) (node (node (lf 12013707411) (lf 17046683755) (lf 12013707411) (lf 12013707411)) (lf 103916332548268) (lf 53332690034775) (lf 141304358985967)) (node (lf 12819062935) (lf 14027382981) (lf 486445941139210276) (lf 3277119)) (node (lf 483375) (lf 14966972615) (lf 9298226494919463764140) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 12685058197) (lf 16711885015) (lf 16712130775)) (node (lf 3556941829) (lf 35738356260913) (lf 15101321431) (lf 141304224751857)) (node (lf 15033704592) (lf 745549) (lf 495452590436827174) (lf 3178833)) (node (lf 7315267629) (lf 16174948559) (lf 140203907735727) (lf 16912769148))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 1531963) (lf 14698569883) (lf 17114833147)) (node (lf 188423) (lf 1859779) (lf 53332555735073) (lf 3326211)) (node (lf 99517413531813) (lf 1925339) (lf 909419) (lf 3252619)) (node (lf 4228243495) (lf 5704933395) (lf 508967238281003056) (lf 16912810108)))) (node (node (node (node (lf 1089541) (lf 15033172032) (lf 1089541) (lf 1089541)) (lf 62125695672337) (lf 134705007206597) (lf 679987)) (node (node (lf 114910844690577) (lf 15435915366) (lf 114910844690577) (lf 114910844690577)) (lf 35738221977645) (lf 139103322218715) (lf 9445872513900345131196)) (node (lf 4093911061) (lf 12027736546106338197510) (lf 1859683) (lf 3309863)) (node (lf 1035923583015338118) (lf 5436465223) (lf 132507057823949) (lf 1376291))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 12148170899) (lf 119311441649815) (lf 16980582645)) (node (node (lf 14161207443) (lf 139654083887216) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 69825498701903) (lf 9445881521099734106334)) (node (lf 999903581216882830) (lf 14564253833) (lf 1099004218327990436) (lf 3293509)) (node (lf 1417379) (lf 16040714383) (lf 62129856897071) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (lf 4228276263) (lf 16711950553) (lf 2039929)) (node (lf 5704425477) (lf 35738289143840) (lf 140202699612375) (lf 9482770506747171700960)) (node (lf 417827) (lf 876623) (lf 1108016365720846534) (lf 3244383)) (node (lf 11879686309) (lf 15101206733) (lf 131407143362735) (lf 1376320))) (node (node (node (lf 9887797121270329483268) (lf 139652339056726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228341787) (lf 53332555817045) (lf 17114816699)) (node (lf 5838659591) (lf 55531042021381) (lf 53332488618016) (lf 3227913)) (node (lf 125906229469349) (lf 6241787981) (lf 1958123) (lf 9663963152)) (node (lf 7449600047) (lf 14698586323) (lf 132507192107217) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d233ac57b0ce9 0x1aca463c3190976 0xfcc21b48c98cd6 0x1a2430b840e9197) (w 0x233e30b86b2919b 0x234632786510629 0x1a8e35386250d45 0x8cc353c0db0495)) (q (w 0x196c272844091a7 0x235e06d810a91ab 0x14f629e86270a85 0x1bac376871102e9) (w 0x84404945438012 0x236607d810a8127 0x1afa46dc5bb0d61 0x99a46ec62f0c6a))) (q (q (w 0x13441bc48df8c32 0x187c21b48e189b6 0x10b4314842491c7 0x1a7431a8426884b) (w 0x8cc133442d8c92 0x192433b869c91cb 0x23a61f9841091cf 0x1122475c65b0889)) (q (w 0xc84221c4430c5e 0xc3421448ed89a6 0x92a478c0e711df 0x23d615088f381a6) (w 0x201a47bc209033d 0x23e640788130b3a 0x219c435859d10bd 0x23f636c881e91f7)))) (q (q (q (w 0x14842a748ff905a 0x204422e88009203 0x20ac22e881a9207 0x20bc365882c920b) (w 0x24263bd874e920f 0x199a485c6770d41 0x190c333490d8c7e 0x19dc15a86a0921f)) (q (w 0xb4c0e749118d9e 0x245636586669227 0x20aa48bc56f0bf1 0xc9c2b24907920e) (w 0x246e19384469233 0x1aba48ec66b0d5d 0x248621a891f8c2e 0x104a491c3050845))) (q (q (w 0x19ac358492587e6 0x24a633b869e924f 0x196c27483290891 0x5fc44a81ce8893) (w 0x110a495c16302ee 0xb1c359492d8652 0x24b2498c66b125f 0x664030493389aa)) (q (w 0x24d6367890a80c3 0x93249bc56d1101 0x7e413249398466 0xc1421241f983fa) (w 0x11f42c286a483fb 0x194c32b887e9277 0x191431f8812927b 0x25062ce86a2927f))))) (q (q (q (q (w 0x250e31f864910d1 0x251632586491001 0xd9439587650ea5 0x175c0e749478376) (w 0x192c31f88109293 0x2536072801c9297 0xea61d483ad1241 0x1cb21d6c3290039)) (q (w 0x1ad2396c1bb0df2 0xe241a749218b76 0x214400e494f869a 0xca422348518fa6) (w 0xeb617983ac92a3 0x1aca4a9c5090d41 0x19e423d49558ce2 0x2566253851292af))) (q (q (w 0x6ea4adc61f0825 0x137428d472b8e56 0x257e1dc85e892bb 0xde24b0c3930c11) (w 0x14741db846d0722 0x16e435a49638a36 0x259e31286c292cb 0x4ba4b4c8cf086d)) (q (w 0xb1c135496b8926 0x124c157868c92db 0x2536073894c92df 0x92a4b8c5870d21) (w 0xa8440e49738466 0x25de069897312eb 0xc412e49799006 0x12a41c582bb06a2)))) (q (q (q (w 0xde400e8305084a 0x25ee31d83ff0802 0x8fc4bec46f0c79 0xc34182801d06f2) (w 0x25344bd8429084e 0x9b40ce81bd038e 0x21dc0b28979129b 0xd424bcc6550c86)) (q (w 0x1a324bdc3c300c6 0xb1c132497f8cd6 0x18f434984269303 0x26163bc87229307) (w 0x1c124c3c30b0a7d 0x261603f81bb130a 0x2532340c6810c79 0x2536321845d02ca))) (q (q (w 0x724c4c61f0495 0x109c22280390166 0xff423784730846 0xd94484876e9317) (w 0x24ba4c6c5c90edf 0x12f44c0898f8c32 0x264e33b86be9323 0x1c9c4cac7770de1)) (q (w 0x79c2da49978012 0x73a4ccc5390a7e 0x1d424cdc2b3056a 0x26561b28009132a) (w 0x1d424cec2330491 0x1854298499f8eee 0x268e25e84349343 0xb8a4d2c5a90a71)))))) (q (q (q (q (q (w 0x19ec31e49a7858e 0x8cc13249a98482 0x26b60bf853a9357 0x4f409c828905a9) (w 0x1bde37c86f6935f 0x14ba37cc23f0189 0x14e24d8c40f0c36 0x19ac34449b385f2)) (q (w 0x26de16389aa936b 0x10424dcc6790c79 0x13ea4ddc48d01c2 0x26fe24589bd82a2) (w 0x92a4e0c2a30d19 0x271611989c38546 0x169c1bc49c781b6 0xbcc308860b0762))) (q (q (w 0x18440f186089393 0x273621e86be9397 0x1b0421e86250ccd 0x114433349cf8d8e) (w 0x54416f49d18c86 0x199a4eac2a313a7 0x276632189d788ba 0x9aa4edc2a305bd)) (q (w 0x9b43f249dd831a 0x10ea4f0c80113bf 0x272c2db49e3896a 0x6940ce49e58c12) (w 0x19fc0e749e78406 0x27ae22e885a93d3 0x10ea4f6c2a305c9 0x27c625e89ef81f6)))) (q (q (q (w 0x1a2a4f9c45d0fc9 0x17bc34549f58b1e 0x27de1e184fe8bdf 0x14ec4fcc5850d11) (w 0x1bcc378800893f7 0x1bce32085388de3 0x10e24fec9910fcd 0x28061f989ff81f6)) (q (w 0x42a501c4030d01 0xe143444a0581e2 0x28260638416940f 0x24e2505c197039d) (w 0x161c3444a0d81b6 0x265e4cb81ba941f 0x36c508c6190495 0x1f744e0c9c10546))) (q (q (w 0x1c9c0dd4a138fbe 0x104430b86888e4f 0x285e30a852e942b 0x1a323a8c75106c9) (w 0x286e2078a198c2e 0x287636586d11179 0x287446286d7117d 0x19dc4e68666943b)) (q (w 0x16b429d49cd8c7e 0x19fc0d08379039e 0x82435f819d0cfa 0xbcc33389cf087a) (w 0x10f6320805f02ca 0x9324e7c4051351 0x3041214a1f81b6 0x288e2d5853a9443))))) (q (q (q (q (w 0x22512c6190d65 0x1042375c6ed0dd6 0xc5c4ff46ed891a 0xc9c43e8a2787e6) (w 0x28ae24684fa9453 0x1234516c14709f5 0x122c06d88e8945f 0x28ce3358a0e9463)) (q (w 0x1b224f4c58313d1 0x28de33e8a3589c6 0x289c24589c11039 0x12d427d4a39864e) (w 0x28e413688029477 0x1f9c1938a29144e 0x1042514c327144e 0x289c40e4a3981aa))) (q (q (w 0x31c0854a27864e 0x54406a88d8947b 0x3543764a3f944e 0x290e30f89809483) (w 0x21fc513818d1482 0x28a41938a3f0d96 0x28fe33b86c0944f 0x67410489fd10fe)) (q (w 0x17c0c6816504da 0x290615088d293fb 0x157407d89fd1006 0xc9c32a8a29144e) (w 0x279e0b289e693fb 0x9aa4b6c18d12d9 0x21fc51f8a45857e 0x10e2523c18d0caa)))) (q (q (q (w 0x25b45238a4987e6 0x289c2ae831713fa 0x20724b6c3271452 0x9b43ef49fd9402) (w 0xc9c4b689fc944f 0x264c436496d862e 0x24144f78991096a 0x63418b865f08ba)) (q (w 0x1954333896d0aba 0xc9c4f549fd8c7e 0x19544b6866713fa 0x8cc13449eb8c7e) (w 0x2644193885a93fb 0x206c365886d031a 0x109a4c8c96d13d6 0x7341bc4a2988fa))) (q (q (w 0x2f42508a478486 0x10a44c184270722 0x1284523863c9307 0xe421186930952) (w 0x11144c180b3003a 0xbcc196845107fa 0x156c02f81650caa 0x11744bc46938c7e)) (q (w 0x17c17986930646 0x260e25e84b50ab6 0x27ba523c5f109f9 0xc9c1918979062e) (w 0x260c2ad805f05e6 0x264422e89eb1322 0x27bc193887e92f3 0x3ec1344983862e))))))) (q (q (q (q (q (q (w 0x1a4c526c87f1497 0x6341198983096a 0x25e436588151322 0xc8c4a6469393d6) (w 0x25e613687f8929b 0x17c32a82f31299 0x253613687f10ab6 0x9a2349c9910d26)) (q (w 0x14fa4c1c4390c3e 0x25344ef49918626 0x190429d494d92da 0x277e07d898292db) (w 0x277a4f5c0d70221 0x25ba527c18d062e 0x18643464a518cd6 0x270a52ac24b14a7))) (q (q (w 0x124c52989c381a6 0x8cc4e14a578546 0xc9c4ef887c9387 0x1a4c0c683171386) (w 0x27fc30b896e94b3 0x1a4e349882d062e 0x296434983271039 0x1f9c25e87f88d27)) (q (w 0x296616886c892df 0x63434989df1005 0x1a4e193894d062e 0x3844a6c48d11d1) (w 0x297615786a694b7 0x18f252fc3fd0889 0x1a2a530c28d0516 0x1d72531c58f055a)))) (q (q (q (w 0x132c484c3651212 0x296633f8a5894cb 0xae615c81c10579 0x1894333845f0fd1) (w 0x5940ce82090d82 0x277c437420980be 0x1894333831708be 0x137435f42bd831a)) (q (w 0x195434982bd14cf 0x27bc4374a698aba 0xaf435f84b514d2 0x19542ae8693062e) (w 0x161c151868a857b 0x207c446888113df 0x272422a8889100a 0x19f44f4843d0cce))) (q (q (w 0x1afc2c186250cd2 0xcb44e6816509d2 0x8241368197057a 0x156c02f865513ce) (w 0x21b2104c6930aba 0xc9c43f89d91402 0x82610483170caa 0x293215ec4d70a29)) (q (w 0x10f6119818d064e 0x156e29f83930a75 0x20524e6c5850bed 0x236221ec43d12f2) (w 0x293606a8979828a 0x10a2534c5850a75 0x5141724a6b87fa 0x8cc4794a6d8552))))) (q (q (q (q (w 0x1b2c4e1888c94df 0x10f43698693103e 0x9b44024a718412 0x1b4c34987e914e2) (w 0x1112104c209087a 0x1264346443d89d2 0x153a539c2af14e3 0x23a253ac4390c36)) (q (w 0x1aba53bc0d50932 0x12642084a798b76 0x1954291856494f7 0x29fe2ee81ce94fb) (w 0x1102540c4d30881 0x111a541c403099a 0x13743614a85880a 0x2a262908550950f))) (q (q (w 0x179a538c66b14e1 0x171c4a34a8b8772 0x186c2a94a8d8b8a 0x2a4630a854e951f) (w 0x2a4e25383df0a39 0x23863ff880d11c1 0x1a2a54ac25b0a81 0xc5c2b24a978b0e)) (q (w 0x2a3c21c4a99831a 0x297e2268a5e951f 0x1a7a54dc2f90a65 0x14c2b24a9d8b3a) (w 0x2a8632c8564953f 0x1842551c65d0ad1 0x1bdc0044aa587ce 0x2a9e32c85608def)))) (q (q (q (w 0x1592554c4d50885 0xf9c3094aab8cba 0x2abe24c8690955b 0x23aa558c32b069d) (w 0x16ec2fb4ab389aa 0x2ade2908552956b 0xd3a55cc08b0781 0x2c0754abb87ce)) (q (w 0x12942134abd8026 0x167c1838538957f 0x2b0e0708a7a9583 0x2aea562c5230abd) (w 0x175c4f44ac78656 0x229a564c6c70d86 0x267c39e4acb8552 0x2b224cfc30306ca))) (q (q (w 0x19642e78a591226 0x1a7431985409227 0x73c16886c2959b 0x18ac3634acf93d2) (w 0xefc04946c58d8a 0x90e0b382428127 0x17a2341c5830d05 0x15fc2f045e98afe)) (q (w 0xcd617983348bc3 0x178a2f2c57f0bc9 0xbdc29245e38afe 0x102617a84088a4b) (w 0x234218ac2f10629 0x114c47646c785e2 0x6760b2819c91a3 0x179a0cfc165033d)))))) (q (q (q (q (q (w 0x15f42d845e78afe 0x16ce2be85b28b63 0x16da2dac57d0b69 0x58c0c445b78afa) (w 0x61e0b181868313 0x23da0c5c1630315 0x15fc4af48ed82ca 0x257e32b89d091ef)) (q (w 0x2a2a4e8c28b1441 0x15d42cd4a218afe 0x16662ba85988b37 0x6522cbc5750b2d) (w 0xba4181419582ba 0xc76175831c8607 0x5ca18fc2eb063d 0x15dc2e5417382b6))) (q (q (w 0xc0617483008b97 0x17222e6c5770b99 0x56c0ba45c98aee 0x2446325891082eb) (w 0x1122499c4531265 0x19344c344498206 0x288e3238a22930f 0x2b324c8c64d1321)) (q (w 0xbc44b14a8b8c8e 0x27260e189c892c7 0x262a1d4c4c30751 0x15dc546498b86ea) (w 0x150e0ad8542951b 0x2237ac6f50011 0x1c8c0dd40098dde 0x1c8e39281ba8ddf)))) (q (q (q (w 0xd920ddc7290375 0x1d3c1b247258e9a 0x1d363a983648e53 0x19d21b2c75506c9) (w 0x1de438c46758efa 0x1d0e3bc87428e33 0x1bba3a7c7790eb5 0x1de439246ef8ef2)) (q (w 0x263bd80088e4b 0x1ca2391c77b0e45 0x1ddc37f47298ef6 0x1c4e3bb87128dff) (w 0x1cf238ec7770e39 0x1ddc3a3473d8eee 0x1c063b987008e8f 0x1c0a0ddc7730375))) (q (q (w 0x1d9438347038eca 0x1c2e3b2870a8e0f 0x1cfa387c7650e1d 0x1d943a4473f8eca) (w 0x1d4e3b287628e93 0x1d3237ac7650de9 0x1ce438b474d8eca 0x1c8639c87208e2f)) (q (w 0x1cca384c7390e11 0xdbc00e47338e72 0xbd617a801c86df 0x72178c2f10039) (w 0x212400e47398f5a 0xb9e173801c8eab 0x72179c2f30039 0xda400e42f785ee))))) (q (q (q (q (w 0xdd61ba801c86d3 0x723adc7e30039 0x20cc00e4763907e 0x1dce40c801c8ecb) (w 0x723bbc8550039 0x213400e477990b2 0x1df641b801c8ef7 0x723d6c8430039)) (q (w 0x1ffc00e47e39076 0x763c5801c8fff 0xde200dc01b06f1 0x441bc478b8f62) (w 0x5e00b83788023 0x14921bcc7cb0f15 0x59c4e8452582d2 0x1ce60ac87388f17))) (q (q (w 0xb9a3aac7c90ea9 0x5a417b42e78f5e 0x1d6e3d0875a85ef 0x1d923b1c7c10ec5) (w 0x1ea43b947658f6a 0x1dde3eb87768ee7 0x1dea3bcc7db0ef1 0x1ee43be477b8f9e)) (q (w 0x1eb63e287ac8efb 0x1ffa3d8c7bd0fc5 0x1e0400e47e38f4a 0x1e06315898a803b) (w 0x1094200830d05e9 0x1ffe32484a5084e 0x206611b8235132d 0x20ce1f3830b06a1)))) (q (q (q (w 0x4400b801b10a1 0xc3c1a848379162 0xa84172483b87ce 0x210e0f486a0907f) (w 0xe4c31a88498b66 0x10b43248427084a 0x16ec404442d894a 0x884171484d901e)) (q (w 0x203c2b8880690ab 0x22742b888be90b3 0x217c2b888669317 0x15b42b888a293a3) (w 0x2126424869c959b 0x1364568c3db0a25 0x108c1c9884895a7 0x129432488e70cee))) (q (q (w 0x2b5e227842895ab 0xc0256cc3c30151 0x18543444adb8e76 0xfd44ca4add8a62) (w 0x35420b499587ee 0x79c2d94adf891a 0x2b8e4ad824a95c3 0x1bc2572c6770d85)) (q (w 0x12e44aa4ae781e6 0xf141e4836492ab 0x2bae2c485f495d3 0x24ee27f893b0bf5) (w 0x2bb62ba85770bed 0x166a577c1010189 0x1bda578c74d0ed6 0x8ec1334af381ee)))))))) (q (q (q (q (q (q (q (w 0x104a57bc0f315eb 0x12e427d4af9818e 0x196c2748ae495f7 0x2bfe32d8ae495fb) (w 0x1a82580c61f04cd 0x120c57d4b038cf6 0x2c16227842695f7 0x42a583c4b50d65)) (q (w 0xb9a584c0f30192 0x1a82585c0e501ce 0xc8446a4b0d872e 0x2c462548922961f) (w 0x110405a80e70759 0x128426f847b084e 0x113c5878b11106e 0x19dc1fe87d30c96))) (q (q (w 0x39c2134b138cb6 0x139c2708836962b 0x2c6606486f4962f 0x148458dc5bb0a9d) (w 0x5c00d8772963b 0x18641324b1f8022 0x2c8e07884449643 0x22e400880170ef1)) (q (w 0x2c9e23e8410964b 0x2272594c3c909fd 0xeac2fa4b2b8a62 0x2b9e07b8ae6965b) (w 0x57c134844f1645 0x24b2591c3fd02ba 0x344579492d8206 0x2bce0888b09021e)))) (q (q (q (w 0x214c597c5870a5d 0x2cc617482ef107a 0x22ca599c48b09fd 0x2cd62ba857b0d16) (w 0x2b7259bc66b152d 0x1cda59cc5870916 0x1cde13c82cf0376 0x299259dc57b0d11)) (q (w 0x2cf64bf868d0cda 0x18824a8c10312a1 0x139c2214b3f8472 0x2d0e337868c9683) (w 0x196c3644b45853a 0x23c632888f0968f 0x2d26080810310a1 0x2d2e0f981f50d61))) (q (q (w 0x2d3617682e9081d 0x2d3e0f981f50d69 0x15d439287690b31 0x7c45908b4a96a3) (w 0x1c943ab4b2183e6 0x11021e9c3d316a7 0x16625aac65d064e 0x1bdc3a04b5783ae)) (q (w 0x2d66174802b0602 0x2d6e1fe844f0889 0x14c25aec6cd1325 0x8344cd4b5f8af2) (w 0x9aa5b0c1650afe 0x2cea5b1c1f303e2 0x7543484b3b8aea 0x164c17d89b096cb))))) (q (q (q (q (w 0x2d0e14b8b429363 0x164c1be8a170d11 0x2da6274882e96cf 0x2a225b5c0490aa5) (w 0x14c25b6c1f503e2 0xbec4ca4b6f8a42 0xbee5a68411082e 0x2dc61d283ab0a9d)) (q (w 0xc025b5c04716d5 0x13a44624b7386fa 0x2aae1938aaa96eb 0x14ba5bbc5cf0c21) (w 0xe1c29b4b798a42 0x3243784b7b8706 0xff45824b7d8ea2 0x2d5c396876c960b))) (q (q (w 0x15dc3574b578aea 0x19cc3594b7f8af6 0x1b344144b818586 0x10345ac4b83905e) (w 0x2e0e5c1882c970b 0x173c5c3c3270abd 0x2dae2908b6a9713 0x1a725c5c3eb0695)) (q (w 0xe8c3574b8d8b0a 0x2d7a5c7c4bf09fa 0x7543454b5f8aea 0xb0c16f4b918b2a) (w 0x2e5650b868a9727 0x2e425cbc03b05e1 0x9725c8c5951342 0x5c3b14b99818e)))) (q (q (q (w 0x2d925cdc0110036 0x173c3744b6583ae 0x246a5cec6c30d92 0x1dda5cfc3fd089e) (w 0x173c2b34ba181ce 0x58c5cb4ba38cb6 0x2e9625a8442972f 0x209c58f4ba781e2)) (q (w 0x2e9618b8ba4963f 0x2ea62ba85790a5d 0x20c2339c6730d61 0xe442574bab96b6) (w 0x17544c94bad8852 0xad42d28928975f 0xbc42144bb18c96 0x192c366890a9767))) (q (q (w 0x2ed600d82f29217 0x2ede1be83811199 0x2ee63a6876b0b2d 0x184a5ddc7750b91) (w 0x173c2b04bbd8b0a 0x2e4e14b8b92977f 0x2ec25e0c2c905c5 0x5c3be4bc38d9a)) (q (w 0x2f1643b801b0022 0x173c22586370abd 0x18cc3644bc7864e 0xf8418283489793) (w 0x111c26f804f106e 0xff432d8b0f0882 0xfd42074bcb8652 0x2f3e33d86a4979b)))))) (q (q (q (q (q (w 0x2f465a48b170885 0x1a3a4c7c98f04cd 0x74c0ea85310c2a 0xff45aa468f83ae) (w 0x1d2c18e4b55889e 0x2f56193834e97a7 0x2f5e1eb83e1106d 0x13ea5ecc371095d)) (q (w 0x83c5674bdb8742 0x2ec65d88aff1326 0x73c4cd85a50d3d 0x1afc319856097bb) (w 0x157a5efc6d10b9e 0x173c34986bf0c66 0x2b225efc6d117be 0xaa43464be185a6))) (q (q (w 0x1d325f2c49317c7 0x1d425f3c4bf0972 0x132a5f4c4bf0972 0x6c5924beb88c6) (w 0x13a44364b259172 0xff4228842697db 0x2fc6274885697df 0x2fce27084e7163d)) (q (w 0x13ea5fac6cb1251 0xf2c27f4bf78916 0x13ea5fdc48917f3 0xc5c2254bfd8926) (w 0x112c31b856497ff 0xc841948bb49803 0x6c00b877a976b 0x3941794c03915a)))) (q (q (q (w 0x301e1fe88f0980b 0xf8c604c30906a1 0x303633686889817 0x1102607c2a705c9) (w 0xd3a608c32109ce 0xc541a64c1380da 0x26e41bc4c15929e 0x305e17b82f302ce)) (q (w 0x6724c7c2c7131d 0x30662b2855f041a 0xfba605c0731815 0x149260dc34f129e) (w 0xcc1a34c1d8b02 0xc541a34c1f869e 0x308e07284289843 0x264c612c20f0bc9))) (q (q (w 0x2c345fa4c2795fe 0x30ae02783489853 0x1cc18483e30691 0x1a0e23786828613) (w 0x2792616c40505e9 0x12a44734c2f8baa 0xb4c3604c318b46 0x1b443334c338bae)) (q (w 0xed42f34c358ca6 0x1a3e3478c0e986f 0x183261cc0d514f5 0xc9c2e78ba3034a) (w 0x7a401c825c9877 0x18341c985b7062a 0xa445cc4c3d8696 0x3c415f82df0216))))) (q (q (q (q (w 0x173c32d8bc70d92 0xb145b682e29733 0x31065a68830987f 0x310e014871302e5) (w 0x29641168229039d 0x13a43644c458c1a 0x2dc65b884fc988f 0xc5c3ba85cb0a9d)) (q (w 0x113c59184410e5a 0x12c18e4b2387fa 0x172c2a78a891893 0x57c396874b0eea) (w 0x299433684670c42 0x148461f8b231882 0x1a3c25a8b431676 0x21045658b3c8d1f))) (q (q (w 0x18e45cc4b239676 0x2e8c2af81a10c66 0x2e6632d83270b9e 0x1daa347cb670d1d) (w 0x1dae2cb83030e7e 0x2d9c5914c4b8056 0xe0459e4b239122 0x1a3c41e82a90d22)) (q (w 0x196c35485eb1646 0x12d45cc84ff1676 0x774625468f89f6 0x164c5324b238822) (w 0x312e34686910cda 0x2cec44888411596 0x19b41c08a64989b 0x20f4154868d0d22)))) (q (q (q (w 0x2e643478c4d0ada 0x2cec27f84fb096a 0x19c378468f8d52 0x18e461e4b9980ca) (w 0x157c30281a1034e 0x173c5aa8c3b1746 0x1a42302c65b064e 0x19b43464ba38b26)) (q (w 0x22bc3548c4a9877 0x1a3c1548899109e 0x2e64579468f89f6 0x2c241b2875107a6) (w 0x64c3968bd295e7 0x16e4544854f0322 0x1a241588585188a 0x2d14579866d167a))) (q (q (w 0x208c2b6852116ce 0x13ec1e184b50c0a 0x20943d4882709fe 0x20ac41087a7102e) (w 0x1b8c32d85eb0d1e 0x181613984ef0dd2 0x6c2347cbdb09fd 0x6441324af380c6)) (q (w 0x64c1344b09858a 0x1cac39386f515ce 0x18163478604967b 0x2e662a781930639) (w 0x2f4e1d1839f0a9d 0x124c3024b7196e2 0x86c1724605828e 0x30f62c2869097b7))))))) (q (q (q (q (q (q (w 0x5ca622c4df0881 0x196c5c44c4b83b6 0xbfc06c84169713 0x313e2dc8550989b) (w 0x157c104c2090ac1 0x12b2628c6530d52 0x622256c4b306d6 0x52c51541898616)) (q (w 0xd41cc80828967 0xd605080a703c2 0x10a2041c3b70669 0x14144a940a18c86) (w 0x254e36d869c83c3 0x1a72629c4a50849 0x161c5ca4c558b3a 0x3166142811c98af))) (q (q (w 0x2a7a62dc5850a79 0x124c3fb4a9f80a2 0x315e1518c5698bb 0x317e3f585710fe5) (w 0x13fa630c3cf0bf5 0x12d44964c63879e 0x626186818898cb 0xc0a633c3c30695)) (q (w 0x1fca634c6eb0e76 0x31b63f68c6b8ade 0x31be2d081830a75 0x1a4e2af86930ac1) (w 0x1bca638c5230a75 0xaa44bf4c738a46 0x6260c4842498eb 0x31de07380e50eb5)))) (q (q (q (w 0x31e632a85230d25 0x12aa1d4c3a9075d 0xc9c1a34c7b86ce 0xff42114c7d88ae) (w 0x32063298ae498ff 0x1164641c30b0845 0x62622c8188990b 0x14c2643c4a50d45)) (q (w 0x13ea644c5210ad6 0xb92645c481096e 0x23425b2c2a716ca 0x128c00b83d51856) (w 0x30ae194849d0842 0x114c646c3e70a35 0x118c2338410991f 0x5740af826488cf))) (q (q (w 0xbb417589fe9923 0x20f42b88b309927 0x325606d84129663 0x104a64bc2e905da) (w 0xba41768c9981aa 0x327616388569937 0x34c64fc1450215 0x11dc23a844501e2)) (q (w 0x32544184ca18cae 0x325617482ed08a2 0xe42134ca19942 0x32963218ca38846) (w 0x1f82650cca1102d 0x32a63fe8ca784da 0x51c0854ca19942 0x13fa656c0d51957))))) (q (q (q (q (w 0x122c5a64caf828e 0x32ce069810a9963 0x5440854cb5828e 0x32e61638854996f) (w 0x20d265dcadf1061 0x32866508cbd9926 0x18822f7c5ef0d61 0xbbc1768cbf8466)) (q (w 0x31d2661c66b1983 0x12645a64cc58932 0x331e2eb86c4969b 0x33264188c970ff9) (w 0x173c420856d0a9d 0x19ac42b86bf0b72 0xbac598884b0c42 0x20f434282ef05da))) (q (q (w 0x33365a688309997 0x144a667c44d1979 0x3a2668c3e708a6 0x109c21180b50072) (w 0x20d2669c47108ee 0x26ec3fe4cd593fe 0xbb4324864b1062 0x123462049bb90a6)) (q (w 0x113c66a4cd79062 0x109c66cc2ed05d6 0x2c2c66c8cd299b7 0x11c423b8cd719b6) (w 0x327416f49bb9376 0x215c4898840993b 0xb7c29782c70ada 0xbbc17488470f5e)))) (q (q (q (w 0x7a42c2859d107a 0x1b6c350869d0522 0x244e238847508f2 0xbbc17485710a5d) (w 0x33760bf825c99af 0x1a7414886cf1939 0x132421a4c9d8d4a 0x1cb457f8767106a)) (q (w 0xb1c160821d10ae 0xb7c17282bf058a 0xd6c17582910d2e 0xd8442287ab05da) (w 0x114c0aa851486b7 0x1e24649883507d2 0x215c16382e30442 0x11e464e835b126a))) (q (q (w 0x244c425847108ea 0x51442989bb1072 0x19243258cc886b7 0x213c429835b06c3) (w 0x335a1adc8171942 0x297441849138b0e 0x11e466589bb8c9a 0x2bfe119862308ea)) (q (w 0x1b5442589bb1661 0x1884335885715fe 0x1a1417782ed0466 0x26ee650884f06b6) (w 0x26ec3fe86511999 0x2c5466949bb86b6 0x11dc5a68831199e 0xb9c4dd835b08e2)))))) (q (q (q (q (q (w 0x25c4c249bb8232 0xb7c17282c5012f 0x13fc0968b4316ca 0x20e40a584930552) (w 0x1eac40b835b1376 0x44c1aa8003108a 0x2d9404b82e486b7 0x52c15484ff025a)) (q (w 0xc42287ab0926 0xc8c2af409786aa 0x26ee32c85db130b 0x2bfe32c85cf0d7d) (w 0x2c5617682eb1345 0xbbc176827b167d 0x327632e8b86967f 0x1b12650c3db0035))) (q (q (w 0xb9a664c5d509b2 0xf6c666c01b0022 0x337e185842899a7 0x111a670c8eb10ad) (w 0x79c0c34ce38cba 0x246e32e891a99cb 0x1b12669c3e519a5 0xc9c1a64ce789ba)) (q (w 0x175427586c499d3 0x308660f8c2099d7 0xbbc17686690c41 0x33be389817499db) (w 0x21042dd856f0a9d 0x34c157824a99e3 0x2c2c53d883099e7 0xb9a53dc2ed018e)))) (q (q (q (w 0x2acc21480bb0626 0x25c1fe8839199e 0xb1c160883110ae 0x29ec16f8b4d058a) (w 0xaa44e187fd0c9e 0x324c41a8113028a 0x114c41a49c3902e 0x1b545434a7b9926)) (q (w 0x25c42b88390cb6 0xa2416f82c5058e 0x5141548277051a 0x20d4089800d023a) (w 0x20f4489884b1926 0x214c40b835b1386 0xb1c6678ce08513 0xaa45a682df1062))) (q (q (w 0x324c41a84d7028a 0x25a4e1c0bb0186 0x124c16f8b43058a 0x270c41c81510552) (w 0x205c089828905ce 0x15c45ab409790a6 0x14cc29a8b3f03aa 0xba43d582e305be)) (q (w 0x20f40f7835505de 0x2aca144c17f039e 0xd56649883508a6 0xbb42268c991061) (w 0x197467849c385d2 0x20d426b89c3088a 0x2cfe17782eb1926 0x1a7428985a31941))))) (q (q (q (q (w 0x12946204ca18db6 0x18ac6508ccf88fa 0x211c26b89c3088a 0x215c59f884b197a) (w 0x192c05d80c306aa 0xa221aac35b012e 0x974139816b02ee 0x211c3d782df0522)) (q (w 0x23aa0bbc8170cbe 0xb1c42b8bf119b2 0x20d456f883102ee 0x192c34282e91926) (w 0x261a0bbc817028a 0xc2c29e42898a46 0x20e408b81769387 0x30c05a809706aa))) (q (q (w 0x23d208bc0c10176 0x192455f43558466 0x32861aa87fc967f 0x328a08bc817022e) (w 0xff465e4ce188b2 0x19242528ce119e3 0x5f41394ce185ce 0x326c4184cf584ba)) (q (w 0x45c04b8ce119ef 0x33e61748ade99c3 0xa146508b0b19e9 0x197c1ad811d0516) (w 0x33e44188649102e 0x45c1738ce11072 0x13ac0084097812e 0x71c1428acf1852)))) (q (q (q (w 0x211c3d7811d0382 0x19dc36586530c7e 0x31c65b411785ce 0xcb429283130142) (w 0x139c222844101e2 0x12a408e801114c2 0x195c22883fd1946 0x18fc4238b15106a)) (q (w 0x45e08b885705ce 0x329431a8c590d41 0x18fc36c845b094a 0x45c41c41c185ce) (w 0x38420a41178382 0x70665482e905da 0x205c08b8831091a 0xa2e1ad8097109e))) (q (q (w 0xa34350847d0381 0x20e436c8c59023a 0xd6c08b88310516 0x205c04b884f0c7e) (w 0x11141db8446822f 0x195c22884448383 0xa362738c410517 0x2fbc20acc971061)) (q (w 0x32a431f828d08fa 0x6c05d80c3016a 0x246c60e428d908e 0x30431e86a50b52) (w 0x2ec06186570c7e 0x129c4de88388183 0x19940604a6188fa 0x1112060c63f0d42))))))))) (q (q (q (q (q (q (q (q (w 0x298434f84b50cca 0x195c14680c1072e 0x205c05d80c30c7e 0xa3632989148183) (w 0x32a2060c0c11979 0x30606086691982 0x199a48ac6cb1901 0xb1c16f4c298caa)) (q (w 0x11140a28bf118b3 0x195c14880bb0186 0x114465d88389903 0x32f41748c8108aa) (w 0x32860a388d89903 0x330631f845b157d 0x45c0608c81102d 0x30604b884f06b6))) (q (q (w 0x10a208bc23319e5 0x11445d64c818722 0x338632183fd17de 0x109a640cc81084d) (w 0x338465e4bad975a 0x214c08b87fd1616 0x30404b884f06b6 0x304658885286b7)) (q (w 0xd6e1ad88311072 0x153a670c327129d 0x211c6694cf58b72 0xbac22a8cd499a7) (w 0x329c4274cfb85da 0x330c3fe4cfd812e 0x306060885319fa 0x2acc26a81370d85)))) (q (q (q (w 0x199c3128629197a 0x30442b86d30ca6 0x33ec04b884f06b6 0x25e04b884f06b6) (w 0x1112060c1550a35 0x16ca09bc44100ba 0x9b43fe435b8726 0x115c3334cfb992e)) (q (w 0xff4228813699fb 0x33ec3f04cff8cae 0x2fc267dccff1062 0x33ec680c4b51262) (w 0x2c6c42b4cfb902e 0x2c6e36b86cb1096 0xbbc17584570cce 0xd32681c63f0cae))) (q (q (w 0x20c4194830b00de 0x9bc2b58c97107a 0x195c33386d71096 0x340c64a87fd0c7e) (w 0xbac58d4c958ffa 0x329c64a4b1b85de 0x325604b8cfb10a6 0xd3c4a783b3002d)) (q (w 0x11d43f0806f08ae 0x4da67dc333108e 0x340e32b863708ae 0x340c2b281990fc1) (w 0x100c00b4cfb99f6 0x253c22384430766 0x16c32b8457069e 0x40c2254d0380a2))))) (q (q (q (q (w 0x115436e86669a0b 0x167429d4d078cae 0x21041998cfa9a13 0x325632b8097192a) (w 0x20c267dc05b088d 0x2432685c6431962 0x19043334d0d8caa 0x325664a8cbc9a1f)) (q (w 0x342e31f8d0b10a5 0x32a2688cc37069d 0x14ea689c8531986 0x12d4289425584aa) (w 0x136c2894d158786 0x346631786669a2f 0x309635f8c250d85 0x344c42b4d1b8ca6))) (q (q (w 0x99a689c6d30db2 0xc2c29c4d1d81f6 0x348625e89309a3f 0x337a56bc3fd15ad) (w 0x32b44184cdf8c9a 0x348e2738016995b 0x113c588c6491621 0x5c6568d2587fa)) (q (w 0x349e423847509ce 0x349c4968cd91959 0x20c42278448995b 0x32b442986df1962) (w 0xd1a36fc4ef0bd6 0x139c00b83e1060a 0x20c4227892d08ea 0xca436f884b1936)))) (q (q (q (w 0x319446446df908e 0x20d436f8096995b 0x188236fcc951926 0x214c3358cad04c2) (w 0x11d427380171a4a 0xbb4423844f125a 0x11e408e426185de 0x98441844798cf6)) (q (w 0x324c41a86df19f2 0x196c5d54cad812e 0x3c467c8cad10ae 0x32b664988350dbe) (w 0x2fc41308a2b1061 0x205c0a88cad096a 0x324c41a80970dbe 0x110c23a8d2284c3))) (q (q (w 0x24b236fc3291a4a 0x113c2214bf189ce 0x3404665432f865e 0x194432687fd0466) (w 0xd844298cb11062 0x188c3128c93106a 0x324c5d58834995b 0x19ac5f24ccb9962)) (q (w 0x20d432d885719f3 0x340466588171926 0x214c64988350206 0x11e2665c097102e) (w 0x298435044798026 0x4742738285002e 0x4c42384b508ea 0x5c081832e88eb)))))) (q (q (q (q (q (w 0x1a7c23883970956 0xcbe27788470d42 0x5da36fc44f0dbd 0x1b7c22580eb0c62) (w 0x1a740f482b70652 0x47423b84710206 0x4c423832f050a 0x332c23c84750016)) (q (w 0x213c1308817195a 0x5de65e8097192a 0x2a82130c64718a9 0xa1619585230332) (w 0xcbe3158635026d 0xb7a23ac2a112e5 0x1b7e1548479828a 0x298626b84531259))) (q (q (w 0x5dc41c8c93106a 0x16ec4934097812e 0x2d344c3883082ef 0x5fc29d859d10a6) (w 0x334a550c64f0fc2 0xc2c2124c55802e 0x326c6428830992b 0x2a863278aa10c6e)) (q (w 0x73a656c4d50a25 0x8b411486ef04ee 0x7ec0b9860d0e22 0x154c2c281db0b72) (w 0x1f84299852f0a9e 0x20d45ea88410ada 0x211c3d782eb1926 0xba400188450f56)))) (q (q (q (w 0x9de1f3824505de 0x19445858401084d 0x1bc3d5c2e719ee 0x2a8441e82770066) (w 0x1eaa13bc7e114f6 0x1f841a8806f00ea 0x9de53d83e704ee 0x9da3d5cb551081)) (q (w 0x8545de4aa1999e 0x214c15482e50d22 0x14340a0847d1542 0x2a8640b82770a1e) (w 0xef45dec0171999 0x211c3098611072e 0x5241724ccb88da 0x215a667c291199b))) (q (q (w 0xafc163828f0cfe 0x333c0a682e3012e 0x8bc0e78789047a 0x1ebc10a822d0452) (w 0x332c28d4ccf908e 0xf6c4238c549997 0x11f424e8c4098ab 0x31561c58c5499a7)) (q (w 0x2a8453d8ccf1995 0x9dc40b8cd318aa 0x214c63a88569543 0x315623e86db0daa) (w 0x205c62a8aa10fc1 0x211c5de427784ee 0x2ef6102860e9543 0x337a62ac1eb0b69))))) (q (q (q (q (w 0x148c29f4ccb8802 0xff46158422999f 0x211c1758b0b19aa 0x18dc4cc4c2b85da) (w 0x109466f8c530946 0x326c418830b1856 0x9dc53d88470c9e 0x335626d851499a7)) (q (w 0x33c455f891310a5 0x33c6328883d1096 0x2102680c4cd12ad 0x2c3c5aa8857163a) (w 0x214c680801709a6 0x106c6498913106a 0x2c2c61583050842 0x211c175865119e2))) (q (q (w 0x20f42b88a7b012e 0x33dc13b884b19a6 0x244e3238a9c84ef 0x205a53dc2c705b9) (w 0x9dc3fe823311ea 0xa4467686a484ef 0x1a7247ac23312e6 0xe241c684230c6a)) (q (w 0xc9c2b34a9d8c92 0x330c4294c2b8cba 0xa9c4fa4cd390ae 0x33b6163826693eb) (w 0x348e07d8cf18466 0x1f8413687fd102e 0x194c32b8857106a 0x29761198a5c9a4f)))) (q (q (q (w 0x18fc3fe883110a6 0x349c33386450c86 0x302693c277109e 0x330c42b40c189ba) (w 0x34a60f485b49987 0x9dc4278d131a4d 0x9de13b884f08be 0x20d467ec65719f9)) (q (w 0x9dc41c8d0b1926 0x344e15182489a17 0x108c693c47d09fd 0x2d3441883fd0616) (w 0x115c13b883902a2 0x342c3318c93106a 0x124c3484d2b902e 0x34ac41e85870546))) (q (q (w 0x32a440b82771072 0x18f405e8baa9953 0x1494173878109be 0xc2c18683291542) (w 0xd441a78b0f060a 0x9bc418807707fa 0x195c42387af169a 0x198c1e787890786)) (q (w 0x324c41a84570dca 0x9dc34288391952 0x14966538d0b0bd6 0xc9c1a780770fc1) (w 0xf3c3c484570a4a 0x9dc41c8ca90786 0x263a292cc93106a 0x1e0648d84b501e2))))))) (q (q (q (q (q (q (w 0x325c41883fd16aa 0x1b2c42b8ca70ffa 0x20d422b8d0b102e 0x1e2629288531926) (w 0x195c60c8d030ac9 0x12d435a4b4d864e 0xff42dd82c70882 0x9b43fe8c971062)) (q (w 0x21043f0865708ae 0x1b2c42b88170f12 0x20d429288531a16 0x15ac58d4bab9926) (w 0x1284211830b107a 0xff45d583211542 0x1ff464b88311a4a 0x1e2442087e104da))) (q (q (w 0x18fc649883508ae 0x1496685852510a6 0x2d323c4c0f104cd 0x1b5c6694b1b8a46) (w 0x14944258667186a 0x32a63688cc29757 0x20e4661c48b1381 0x2eac31f885304ee)) (q (w 0x115c65387fd0cae 0x32a44294bab902e 0x2eac418895f0dae 0x14944258ca70ffa) (w 0x51c41c4525997a 0x33646034bab84ee 0x2ec63668bb0994f 0x329e64d8ca71061)))) (q (q (q (w 0x2bba654c29105bd 0x2c2c65382e7047e 0x326c41883fd012e 0x12d4197847a95df) (w 0x13fc27e8aa108fa 0x253c1a783c307ae 0x25c66c832900de 0x20c41fe82771072)) (q (w 0x20e440b81511936 0x32f43f08aef04ee 0x13fa04bc52504e2 0x51c197c11112f6) (w 0x108c063847d12f7 0x193418583fd19be 0x324c418883519b2 0x2bbe13b88391962))) (q (q (w 0x108c063847d065d 0x336418583fd0852 0x324c41a8bab19ee 0x20e4577885306c2) (w 0x12d427e432f84ee 0x3c40348443079e 0x1c5408581110e06 0x2c2c0b98329028e)) (q (w 0x23d441887fd19b2 0xc17680c70826 0x335c2c58585000e 0x2cc41b08c93106a) (w 0xbbc13b88390a66 0x25c425857105d2 0x1494427832f107a 0x20d41fe8cda8007))))) (q (q (q (q (w 0xcbc59883611926 0x149442780971096 0x9dc41c8cbb0006 0x12d43d5400385d2) (w 0x51c42b84fb163a 0xff42508aa1161e 0x11f46208cd91a4a 0x324c59888350006)) (q (w 0x212c197883d0ae2 0x9dc41c82eb012e 0xd1a001c525109e 0xc841eb80078616) (w 0x9de2ec860a812f 0x14ba197c323069d 0xbbe17782e90ada 0x11121b0c30b18fd))) (q (q (w 0x1112292c40309c2 0x18dc29c47038806 0x14fc67285388f57 0xd4247ac6290c6e) (w 0xa8416f4aa187ce 0x2c2e15f82dc95df 0x1a72598c6db1281 0x191c33b859d0d9a)) (q (w 0x172e0fd85ca9757 0x310625286490845 0x31fe25286cf11cd 0x1afa64dc47d0d49) (w 0x13645d74ca789aa 0x307c1c98314975f 0xf6c6174cb1868e 0x9a2617c6d506ce)))) (q (q (q (w 0x6c3b24cbb91c6 0x32f643280170022 0x110c22283331859 0x21c0304c2d8cba) (w 0x2b44cb40618666 0x99458482690582 0x265e10385e6810f 0xd441dc80530669)) (q (w 0x19642af4cd3868e 0xe1c231836499af 0x2e7e32e8b9e99b3 0x336e2e786590acd) (w 0x339616582cd128d 0x61a487c45b121d 0x1bcc0f28cf78076 0x250434e86330a76))) (q (q (w 0x2ae2681c6d70b3a 0x38c37b4ab987b2 0x122c50d4d0b819e 0x100407286f89a57) (w 0x127c2018d008df3 0x18bc3678a869a03 0xf7c00b4d2d8c6a 0x2a543524d2f87aa)) (q (w 0x2a5631b86290c6a 0x34c607d88e304cd 0x1a740f48283039d 0x446014d338d42) (w 0x9441214c03915a 0x20641254d35816e 0xd8632683609033 0x311632d84031889)))))) (q (q (q (q (q (w 0x1c40bc822b0361 0x8ae251892280e3 0x1a42491ccef0e4d 0xefc2f24cef83b6) (w 0x33bc1244d378422 0x12c21c4cef855a 0xc7a69cc0ff04d2 0x12f44b44d3b873e)) (q (w 0x9b43cf4969858e 0x34fe23e897e9a7b 0xb7a603c44f180d 0x161c56e4d418552) (w 0x351625a84369a87 0x10da3b8c7470ee1 0x1354572491f923e 0x32443ec82bf0cb6))) (q (q (w 0x351e0af815d1302 0x35260af815d04d1 0x1b3c3d389810fb1 0x1eda6a5c15f02ba) (w 0x5746a3826901f6 0x351e3d38d4b02be 0x352e64882c70f4d 0x35361fe844f19bd)) (q (w 0x1f6464882bf15f9 0x261a57ec7b71a96 0x292c57e4d4f8c6e 0x28fa57ec15f02ba) (w 0x26026a8c5cf0cb2 0x1a926a9c15f02ba 0xb9423e85850522 0xf3c0a984ff0bf6)))) (q (q (q (w 0x1ac0304d558442 0x18f42ac844a80c3 0xff437687b280d7 0x31c128806b07e2) (w 0x9466a387bb0c96 0x1ac0be84050e71 0x1574038406b84ba 0x8f42258739039e)) (q (w 0x944035863b047e 0x1f0c2ee80611336 0x13a436485b90aa2 0x1dfc07d87b70cb6) (w 0x324415f879f1aaa 0x1e9c3e68d4901e2 0x5640ae86cd0cee 0x1eec32581610f8e))) (q (q (w 0x2e1a030cafd1a8e 0x352c3ec406b8a46 0x354c3ec406180c2 0x94617c8ade80e3) (w 0x5fc4c3853f0f66 0x1e7c3e187bf0a46 0x1f343e8856f0ae2 0x1e9c03886cd0d96)) (q (w 0x351c3dd864b00c2 0x18d4225406195fa 0x29e2038c3170d92 0x5745254739896a) (w 0x12f4357477f82be 0x2ffc2ab47b38cd6 0x2a1c3e3c5b90c6a 0x196c0b0815d0d8a))))) (q (q (q (q (w 0x16e40384a4b89d2 0x1f342b785510aa6 0x5840ae8a4b0daa 0x13a432d8d3d0fa2) (w 0xc9c229844280e3 0x1edc03887c309d2 0x16844f440718efe 0x18940bf81970a76)) (q (w 0x18142b0879f0c66 0x1b2436286250c66 0x1843ea81590b9e 0x1dfc3db84e90cb6) (w 0x324415f80710f76 0x57c0ae826901e2 0x56669e8d530fb2 0x1b0c31a83270895))) (q (q (w 0x196c03081590dd2 0x1c43bf87b709d2 0x9a40788c91057e 0x354c3ec815f02ba) (w 0x313c36241599a7a 0x5743e686e90ade 0x34f43e8806102c2 0x1b143e386c28f9b)) (q (w 0x1f1e32d816102ba 0x1efc31486371359 0xc5c2b6844b0f3e 0x16e42fe85570aa2) (w 0x34f43e8816102ba 0x5fc19c853e82c3 0x1814222844b0f3e 0x1b2431286330c6a)))) (q (q (q (w 0x1f543e687c702c2 0x1edc274865b00c2 0xafc03887bb0efe 0x57413480f11922) (w 0x34f46a987d902be 0x1840ac87c280c3 0x50c08840618f4e 0x1934185842a80e3)) (q (w 0x664195856482b3 0x5861c6835082bb 0x31422abc38d0a71 0x117c33346058b9e) (w 0xe6c0f585b28eff 0x1e7e2448b2883d7 0x1e8c0ad815f0499 0x31c127415b80c2))) (q (q (w 0x12f44de415f8522 0x1e8c069815a8f4f 0x116428e406180c2 0x185c4d1415b87ce) (w 0x25fa3d1cb8f073e 0xf9430947b78916 0x113455f47bb8b46 0x1cea3dfc3fd0c92)) (q (w 0xe6c62a47438e86 0x1f0e31f8bf48737 0xa2a3e3c64317dd 0x1b346a8428b87fa) (w 0xd8622783608f9b 0x2b4a3e8c4591065 0x15b455b47d58daa 0x20ce2b68b6a8fb3)))))))) (q (q (q (q (q (q (q (w 0x1a4a4d6c65917bd 0x193464246938caa 0x2ade22b8ce09497 0x25a54ec38b1539) (w 0x15d466c4097889e 0x1ffe22c87fe957f 0x2f1a569c56b1639 0x15b45b74afd8cb6)) (q (w 0xdce1b98c2e963b 0x2bc256ac6cf15a9 0x113c5e54af18aea 0x2dae32d8c269653) (w 0x340a597c571165d 0x192c5ee4b6f8c82 0x2e460e98b90970f 0x303a5e3c36717b1))) (q (q (w 0x19645ce4bcb843a 0x3b400680ee973b 0x158c316856681db 0x158e24a89b081df) (w 0x2eda2b3c37f16cd 0x196c5d849b1892a 0x1fd403b879896cf 0x1fd403788509763)) (q (w 0x2a160598a84976f 0x2f6623f848906c9 0x2c6603080d11631 0x31a25eec1710499) (w 0x1b3c4c94bdf80c2 0x2fd6593869c97df 0x1a8a5ffc0fb1195 0x3d421c4c0f8726)))) (q (q (q (w 0x9e459e4c2787f6 0x18413482670322 0x313e07d810c985f 0x1a8a5cdc8951735) (w 0x144a2d2c5a5056a 0x10da62ac3e708b2 0x1d742644c6981ea 0x39c6024c858e52)) (q (w 0x10ac19c8426980b 0x8ec1344c91980a 0x281c2074cd981fa 0x1adc31e4ce1892a) (w 0x161c64446b98d72 0x26864d08a969a07 0x19642b4857f14fd 0x34f6365899294ff))) (q (q (w 0x351e0f881fb0bf1 0x1a326a4c44d1881 0x5345ed4d4b854e 0x13c029844297b7) (w 0x135c0808c2c9aa3 0x251a616c019001a 0x14cc29883850b16 0xc9c5414d5380c2)) (q (w 0x13043574a838cba 0x237c3584d578ce2 0x356e3a5831e9ab3 0x251a17ec2fd0825) (w 0x357603084c10986 0x357e42485ab0d39 0x358631386370855 0x358e27e837f09f5))))) (q (q (q (q (w 0x243632b86d71219 0x1baa546c0611519 0x18400446eb80c2 0x265603089948013) (w 0x1bc237bc0610ded 0x18437a46f180c2 0x1cae030872a8deb 0x1c9a396c0610e59)) (q (w 0x184377472780c2 0x1c8e03087228ddf 0xbea0ddc0610375 0x1844a342fb80c2) (w 0x2e160308b84928f 0x2d625bec06116f9 0x1845ab4b5980c2 0x1cde030873696af))) (q (q (w 0x2cf2573c06115cd 0x1840434b3d80c2 0x33960308ce4810f 0x342a40cc0611031) (w 0x1844914d0b80c2 0x248e186834c80c3 0x359637a871f0329 0x359e438828910e5)) (q (w 0x18326b4c6f50e55 0x1bea0efc1e703be 0x2f7437dc0690dd6 0x35b637a87149ad7) (w 0x287c6b580250a85 0x194c69e4a1f81b6 0x35be26186b49ad7 0x35c632986551151)))) (q (q (q (w 0x6c00880170f61 0xf843044d73910e 0x1bdc1b24d758b46 0x35e60a58bfc9aef) (w 0x35ee134861d0aa1 0x251a607c391181d 0x1a44337866d0b26 0x5945054d7d8d1a)) (q (w 0x30c23b811c9417 0x1abc1d085f4823b 0x71c15b4d7f8b82 0xccc2b241c7837a) (w 0x1d426c0c65d0332 0x10aa6c1c4bb096e 0x34726c2c65101ce 0x193468f4d878466))) (q (q (w 0x1a7a6c4c5810afa 0x362e2be85830c92 0x3ba6c6cd891129 0x1d1c18f4d8f862e) (w 0x192c34f4d918ea2 0x1a7a6c9c57d0b06 0x36562be85830c7e 0x4326cbc48d09fd)) (q (w 0xbe420b4d9981b6 0x2d4c1e84d9b8a7a 0x355c25e84c30702 0x16ec55a891f0bf2) (w 0x251a5a9c8470ae6 0x194c3604d9d8b1e 0xc5c6334d9f9172 0x368e356826a9b43)))))) (q (q (q (q (q (w 0x36964658d8910c9 0x36326d3c14f09fd 0x3ec65d4da98b0e 0x356e37b8d5a9b57) (w 0x293e2b08a4f0abd 0x15fc2c08c9d10ee 0x36be3498d729b5b 0x70c29d8cf70a71)) (q (w 0x25ca67bc5810afa 0x16c0ce4db1818e 0x192c25586a49b67 0xe405a82f29b6b) (w 0x12f407d898e8073 0x36de25e843a931f 0x1a726dcc3a11aed 0x36ee2be85830c92))) (q (q (w 0x72444a892b0a75 0x24ae2c0857d039a 0x1fc26deca2504c9 0x2c044ff4dbf834a) (w 0xb1c6e0c0fb1603 0x197418b88b910ee 0x36fc2b080ef0cb2 0x36fe41385810afe)) (q (w 0x1b226e1c2a105b9 0xafc16388b90cb2 0x35226e2c57f0b06 0x2c244a34d4987fa) (w 0x19c41c081dd17a6 0x17e433986190c2a 0x15bc2dd88db156a 0x228410a88470ae6)))) (q (q (q (w 0x371e41382c71b7e 0x22b411781490f2d 0xb1c53d82e31b8e 0x2d4a6e3c827042a) (w 0x1ad430a854f0866 0x22b42b785bb11b6 0x228410a8797045e 0x5144134b539b7e)) (q (w 0x31c0d4825c9b93 0xa4416c80fb0216 0x15344ff4dcb904e 0x17dc30c861704d2) (w 0x1b3c45a8587152e 0x137411786c5115a 0x5440a688870f2e 0x209c10a857f01f6))) (q (q (w 0x10aa6e6cdbf1142 0x37341724a9b9536 0x18c410a82bf1b96 0x371c45c865b10ee) (w 0x188c495856d104e 0xb8a6e6cdbf1142 0x8546e68dcf828a 0x13cc6be4dcd904e)) (q (w 0xc6423486750992 0xfec21c84370c42 0x211c13481930de2 0x1d740dd87270a42) (w 0x21a0ddc5730e46 0x5c40dd80ff04c6 0x92412582c102da 0x211c2b982dd05ca))))) (q (q (q (q (w 0x22841198b09042a 0x209c15088271b7e 0x5ac1508248810f 0x8cc04388950a76) (w 0x196c43b8dcd101a 0x15f43118dc71172 0x209a043c8270b02 0xb144a341bb8542)) (q (w 0xb1c62388b88ceb 0x160c26a86c8988f 0x29ec45c4d7d8afe 0x373616388269b8f) (w 0x373445c84dd0d91 0x370c2bf8583057e 0xb926e6c827042a 0x221c0dd8dd182a2))) (q (q (w 0x21c41382151b9a 0x209c10a8dd08377 0x160c36484dd110e 0x85458580870afe) (w 0x209c10a8dc7104e 0x2254327892a9617 0x192c15488b49257 0x2cba6e3c80d104e)) (q (w 0x22b41a588b505f2 0x1dc1f488b917de 0x1e5c5a98887045e 0x5340a88317096a) (w 0x372c1718dc11a62 0x24ac29082150afe 0x2d4e4138dbf1142 0x42a6e5c02902e5)))) (q (q (q (w 0xb0416c87271886 0x15cc0ec80fb04ce 0x137427e88869887 0xb6445c86c9096a) (w 0x15fc2c182bf058e 0x2d4c1188d1c9b9b 0x203443b8b0b1b8e 0x10d268ec0870376)) (q (w 0x1d3425a831707f2 0xf0c5e986c90696 0xb1c6e6872b1172 0x77468e82bf0582) (w 0x14cc29882f9070a 0x15cc2bf85831886 0x8c45848521108e 0x15b45858dc716a6))) (q (q (w 0x20346df88a11256 0x21dc41380870376 0xafc62341bb835e 0x14c2585c57f0b06) (w 0xb8a5a9c1d903ba 0x209c10a8b0b1b92 0x22e2043c1bb010e 0x6ee58582c70cb6)) (q (w 0x329a585c56d1b19 0x310e2bf85830cb6 0x70c3e1826d056d 0x20323e1c57d039a) (w 0x1f0c45a82a304da 0x8540a882e5104e 0x1f0e04388b1104e 0x1f0c44386d314cd))))))) (q (q (q (q (q (q (w 0x22c4329857f0b06 0x370c40647c3810e 0x9b441382c7042a 0x21c45887c31172) (w 0x1f0e37b874a810f 0x299e18d80ff151d 0xb8a043c0870fe1 0x1c4c3934a8f82a2)) (q (w 0x12143444c4782e6 0xafc6734ca78cda 0x17c67d4ce78afe 0x347626b844099f7) (w 0x2aea3bac72d0ee9 0x16fc4a34d8d88b2 0x16042be896c9b7f 0x221c4de882692db))) (q (q (w 0x34f433384b50a02 0x1a7423e857f0ca6 0x140631f85830afa 0x209c1638ca91b29) (w 0x51445a85011172 0xb1c6cf4501904e 0x32a62bf8583057e 0x361c432895f10ed)) (q (w 0xa8c1198ca90d4e 0x1404413826d101a 0x19ac34545018fe2 0x12f416386b49953) (w 0x15fc34988a10b76 0x22e436b88ad0b02 0x1b6444388270d96 0x9b43f84d3d8a02)))) (q (q (q (w 0xa8411888f29b2b 0x34f443b83fd0c7a 0x18fc33085810b06 0x14046ca880d104e) (w 0x11141f884109b3f 0x11f427d84b51b87 0x92c07882910d4a 0x203406d823311ae)) (q (w 0x18fc2be85831b2a 0x1994330882702a2 0x1b644438d9f10ca 0x34f669e88770a02) (w 0x10da6cfc2c702ed 0x34d42134dc781f6 0xfc427d863d08fa 0x371c2c081cd0b06))) (q (q (w 0x361c15f86c9096a 0x21940a8857f0b06 0x6ec16f4dcd9986 0x20341518dcd10ee) (w 0x198469e88b51b2a 0x221c0a886650cc6 0x373641385010da6 0x22d46e68d211171)) (q (w 0x25fa6e9c8271a7a 0x18f40e68d351452 0x21946e9887707fa 0x365440682a31986) (w 0x199433186610b06 0x22e42c08827116a 0x19962808dcd1a7a 0x2032514cd9f1141))))) (q (q (q (q (w 0x19ac4138d9513de 0x34f445a8dcd1172 0x199444386dd115a 0x158451449ef8a02) (w 0x25b46ca8cf70342 0x1b7445689ef112a 0x373445c8665110e 0x34f445a86610cc6)) (q (w 0x16042bf8501104e 0x19960b5824e8a03 0x25b62c58589128d 0x2cf24f7c2bf1b0d) (w 0x2b9c3934a298196 0x34f624984fe99ef 0x312e2998c4b0a5d 0x1da26cac4851799))) (q (q (w 0x54469e4dcd8dde 0x18341e183e7110e 0x22b4043857d0afe 0x20cc4954d3d904e) (w 0x36c06c880d16fa 0x140445888470ae6 0x2c163248b049ba7 0x2c1443284891ba5)) (q (w 0x22d40878111018e 0x160464e88a108fa 0x3cc0854dd38afe 0x15cc5f48b7d0de2) (w 0x375625f8463108e 0x21946c48b791129 0x37542448383070e 0x22846e9806700ca)))) (q (q (q (w 0x12fc25e8877193a 0x13fc27e879708c6 0x15fc30683c307d6 0x22e404385810afa) (w 0x1b6c44381510d9a 0x104a6eac8ad116a 0x2f644ca8d0b133e 0x24ac432880d0912)) (q (w 0x194450856d1616 0x374c64e879700ce 0x211c2c0857307d6 0x21c30685011162) (w 0x12f443b857d0afe 0x13fc27e8463097e 0x5446ea860d0786 0x1b3436d88b9110e))) (q (q (w 0x22b4043857d0afe 0x34f43f8860b116a 0x15f42bf88ad104e 0x36c5714489810e) (w 0x2b8e1618672915b 0x35f215ec4530579 0x118c3444b0b8cb6 0x12045744bd98cda)) (q (w 0x1bda685c4fb09fa 0x18f269ec0f501f2 0x1a2a6bec80d0ca2 0x339a6e9c66f0536) (w 0x339e16388b90d9e 0x36ea6eacd31110e 0x37544134dbb894a 0x6ec4134dd5916a)))))) (q (q (q (q (q (w 0x375c6e788269baf 0x34c26eacdd510ee 0x339e45a882719ce 0x652621c6cf1885) (w 0x1c6c6de88df008e 0x1ad45c085bb0e46 0x85c10e85730d66 0x310c45c81bb0912)) (q (w 0x37660ea89469b7b 0x339c43b8dbd104d 0x339e45a88871baa 0x22826dec66b14f1) (w 0x12242bf8a7901de 0x30ba6eac617031a 0x14c42fb81d5005a 0x22542c38a97165e))) (q (q (w 0x22842b78da50a9a 0xfec6ea88b914fe 0x63418b86170c36 0x32ec21d843711c6) (w 0x7343e581c301f6 0x339c42385810ae6 0x30be28088b10912 0x22846d2c65d1b59)) (q (w 0x21dc3358a791bab 0x22e46738489185e 0x21dc44382bf1616 0x8cc6be4b0b985e) (w 0x297c07882670462 0x35f62c0858307fa 0x234c54b892b1019 0x376e43284890fe2)))) (q (q (q (w 0x376a6eec64f0a81 0x209c26a8d7d0552 0x87416e4ddb8cb6 0x5fc6ee4ddf854e) (w 0xbfc5068895101a 0x36420982f9005a 0x185c3378b09167a 0x16042be85730c32)) (q (w 0x376e6ed87f1108e 0x21946d688a11bbe 0x135432d88271afa 0x221c57b88c91172) (w 0x30bc43b848919ce 0x32744504b0b9616 0x22c42c0857f0ade 0x2ba427e4c2f8a02))) (q (q (w 0x339e0eb85f4993b 0x2df26eec64b1019 0x43c1fc83c50046 0x12c27e8d630216) (w 0x32ec0a3843b086e 0x2c2c24488470ae6 0x5ac5064de181f6 0x362429d880d10ca)) (q (w 0x15c444a892b0c8e 0x1a437f87269bc7 0x375e6eb88769bcb 0xa4c6ee4de19bc2) (w 0xf1414889470d4a 0x87410b847d08fe 0x13ec27e8d6305be 0x15cc2c18151151e))))) (q (q (q (q (w 0x2c2c24488470afa 0x1a9223fcde1116a 0x219423e82910c92 0x54423f84fb05be) (w 0x22d4585857d0b06 0x209a23fc8271bc2 0x11fc5858bfd02a2 0x2c2e2498a2c88ff)) (q (w 0x1d4437f814300d1 0x9c022838317fb 0x313c49288e9074a 0x354524846711b2) (w 0x3ec23f88470ae6 0x209c16384789bbb 0x1b3c14888b91bc3 0x12943248dbb0d4a))) (q (q (w 0x15f42c18ddd10ca 0x2a26ddc887116a 0x11f4285812900f6 0x160c3258d930d4a) (w 0x287a043c0870afa 0x44c043880d0466 0xa943cb81550276 0xb5416f88550522)) (q (w 0x211c0e681c9058e 0x3c423f84b50912 0x44403180f701e6 0x209c45c80d50216) (w 0x36ec43b8c431b92 0x3782043c887116a 0x129432486a50522 0x310c45c808710ca)))) (q (q (q (w 0x15f42c18dbb10ee 0x1bc2043c887116a 0x43c06680d9008a 0x360c07d88d913fe) (w 0x11fc423857307e6 0xdb42c18db48393 0xa44277857d06ee 0xb560a881bb05be)) (q (w 0x235c0888047143d 0x203406d82331356 0x2bdc10e82d510aa 0x72443b81bb05c6) (w 0x122442381510f3e 0x21c45a88270816 0x11402189828393 0x1bfc03442d581f6))) (q (q (w 0x11fc42385731b06 0x124427f436d8046 0xdb237fc3c906ef 0x42c0878d5505aa) (w 0x1bfc2c180fb104e 0x7244328649028e 0xdb624488b5010e 0x18f4118878916b5)) (q (w 0xa446c586e70cb6 0x16042c181bb05be 0x13bc23f84b50bd6 0xff40a386490912) (w 0xdb443b88270a02 0x21c45a81c910ca 0x16042be88b51bc6 0x1fc424485011162)))))))))) (q (q (q (w 0x7261f48518810f 0xdb642385731909 0x1c6a28ccddd10ed 0x65411c87898e46) (w 0x9ac13385c30096 0x27d46e08177124e 0x21c2b9866b058e 0xafc16f47978912)) (q (w 0x11fc6d48bd8916b 0x29d24c1c489010e 0xdb445083a50756 0x1a21b6c4b51b8a) (w 0x1c8c38082a717b6 0xd4c264875d0ec2 0x350416082c506da 0x43c01182d51306))) (w 0x15cc07d87970216 0x21946e4808708fe 0xdb643b8519104e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1031443076219535558),(4,1769950938648330244),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(26,66800826099900788803485832),(28,7342691439533838475398),(48,32040223829836485148057604),(53,1108016365720871127),(56,1342316552),(65,1035950524204638342),(67,1925244),(73,131401304367238),(75,1085493418707820751),(80,9187451443338951557268),(96,9445881507353825247377),(118,14228553877),(119,130857387475110),(139,1024053),(142,14161494171),(155,9076798002144061571207),(172,1031445275242807444),(173,9445818456959310536864),(174,1108012517094137991),(175,103913848479780),(176,1067471872701530248),(185,1315079681447600132),(186,1315106069726666756),(187,572025879736934462),(195,810742502202318980),(196,68010194880076613185478804),(197,1026919682631049348),(202,1324114368627269638),(206,95668787273862),(207,126455515504774),(221,129207045201983),(224,9076770979996205965462),(227,12685050031),(228,9445746397716004733073),(239,1085498366040055973),(240,76473782561664169179316385),(245,131957302001805),(252,3355828239),(254,990910679573176468),(260,75264709141078651300274302),(277,9003024536647971258573),(289,102266662445202),(296,13221240917),(298,9003074083391570157749),(304,9445872513900143747292),(315,9445818463005751771311),(322,1148544913941799047),(324,127008962683044),(325,1121518367436087446),(326,1148557009912496344),(348,16912982196),(350,1013430876867526816),(362,5838544903),(371,80273342496835),(375,544994935452770371),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(381,262473817100029646078455365636),(382,382851053470777349),(384,1459212463857246212),(385,1459221259950268420),(388,972890232742617221),(394,1026937276964839556),(398,1468220762757849094),(399,1468229558850871302),(407,1040450275138723976),(410,1035945575865442438),(426,532533),(429,1080994217999245484),(432,125908847091925),(434,15053020595190753755202),(436,923326993851793540),(438,129206978412640),(439,932334193106534532),(441,9408974517204422500559),(442,986377388634980484),(443,53331683287072),(444,119860593524899),(461,138554573168781),(468,38387453479846891496267846),(470,968383332164452484),(489,277330608654923736974124138512),(516,981902380739747986),(522,14227628085),(530,990910679573102740),(534,633901773527669425848832401556),(542,9408947481861890392214),(545,999917878962077846),(548,140202229817479),(563,52232909922324),(570,4362510356),(572,4362584124),(575,1925214),(580,1925232),(598,138553499295956),(601,53332622876737),(640,2040043),(658,1108005919353659542),(670,129757741613220),(673,30225580658762184805892100),(683,9003042556543770403012),(685,1099004218328064164),(689,563007134804648013),(691,563007134804615245),(715,13429734148748914294828),(716,13429788193594314162220),(717,13429788191944442740780),(722,9445872508950931742893),(728,1135039063399366860),(729,1080994217999302828),(730,1135039063399170220),(731,1135037413527748780),(740,13503521126143398363182),(741,13503584177088541343783),(742,13503584176538181550126),(752,1144046262788341966),(753,1144046262788341934),(754,1080995317645164718),(755,1144046262788145326),(756,1144045712428351662),(759,38388007008284184792236081),(770,1148554810352263394),(818,90713736257556),(825,69826370846779),(826,2150158270771006118245676999983148),(832,74357940935341590908985522),(833,1144052860663341242),(839,53332488609824),(841,1121527164602957921),(849,1153060608667254972),(851,46733271146546),(860,77682892848727232232439986),(866,1153061708313116862),(867,1103494072113733764),(879,8389140542),(885,1751936540138848260),(886,53332018872340),(887,1751958533056086060),(888,1787965337157812228),(889,1121526064957112516),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(893,2435051291319650533380),(895,62128917159968),(897,9076798003793396162710),(899,3318029),(900,3350797),(901,3318031),(903,3318043),(905,3252517),(907,3350821),(908,3186983),(910,3252519),(912,3350823),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(921,3350833),(923,38085074315869460290191404),(924,1004372544080191591),(926,3252549),(927,3318085),(929,2679109),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,3187039),(936,14610298737421724516418),(937,3318111),(938,80273342496875),(941,92368775725188),(945,1026900988382969956),(946,954843394345042004),(949,33853944789819434383802372),(951,13540387581146570522690),(952,3006791),(953,80273342496832),(954,1652879341253935148),(955,1134987379439861884),(956,1143994578694602878),(957,1080944183911415920),(958,963850593599782998),(959,1153058410315284705),(960,69823694303497440405217345),(964,1328620168083259436),(965,12081062043),(975,508960089911697440),(977,4685909891720273322016),(979,572010485164728385),(981,1099008066820137156),(982,1035908187637710950),(984,1008886589873487968),(985,572025879535558743),(987,572025878663045180),(989,9445872508951267483824),(991,1139534415213011092),(993,1472713363241877508),(995,1121517267924459668),(998,1148557009375518910),(1000,1085493419378909320),(1002,9408924968811891458255),(1004,544992186539229222),(1009,810728206269186100),(1023,9335065928322052685958),(1036,2150098844208105591415719610859524),(1049,544992186538844167),(1051,1117012568181407864),(1053,8892362091552226476165),(1055,35737685065760),(1057,77380587633871627382128813),(1060,633901773896676373164203933900),(1062,8855473082259450224692),(1064,1116972980930379896),(1066,508942496181780497),(1068,8855464075059792781364),(1110,46733808074805),(1114,105007723020320),(1123,463924093772251215),(1124,69827377741886),(1125,51682885672982),(1126,563009333223923780),(1127,69825297276990),(1128,123709488226454),(1129,5704745013),(1130,9408812373322977894598),(1131,46732801212438),(1132,5838733332),(1133,572024230469492798),(1134,1153061708313116883),(1135,8254898198),(1136,1013432525396541492),(1137,51682885394454),(1138,4161183766),(1139,9445881522748330311893),(1140,50583374045204),(1141,9408839395470833500310),(1142,126456656355462),(1143,9002984002601855647877),(1144,972894631594729605),(1145,4026966066),(1146,8449559153044570308740),(1147,1144045712428294318),(1148,8744567407048492089396),(1149,8744711522236567945300),(1150,1157564209166024768),(1151,1157562001754161216),(1152,495453140528439366),(1153,977380083239649332),(1154,119305065365568),(1155,1157494381789249600),(1156,12950091770787864870978),(1157,9408979020803512697013),(1158,1139547611097399511),(1159,1153058410315129045),(1160,9408979012007419617453),(1161,9445872513900143747260),(1162,1148557009912316094),(1163,4464621033075656753200),(1164,1108012517094514854),(1165,1040450275608510614),(1166,69827377872990),(1167,572017632124526614),(1168,572019281996005438),(1169,972894630789054597),(1170,47834460618772),(1171,69827377872958),(1172,9445881522748867313852),(1173,129204764352612),(1174,122060287959175),(1175,69827176415297),(1176,69827377741889),(1177,1148541614467235975),(1178,9408979022453115945148),(1179,8412724170455587283040),(1180,3557064724),(1181,42041906573270440252408935167459459104),(1182,136905774579798),(1183,136905640345652),(1184,9445872508951536042172),(1185,139104663568468),(1186,139104663273524),(1187,262470492037476332793191841836),(1188,77077913407565104177053858),(1189,139104663568436),(1190,53332153114644),(1191,118761014739080),(1192,1108004270019068039),(1193,76473782561672966145056988),(1194,69825498669118),(1195,9335052421375286984858),(1196,77380587521269540660576461),(1197,46733808001044),(1198,9445881507353825247392),(1199,140754200223957),(1200,9445818464105330745541),(1201,633896030576569881606447734944),(1202,131400163115070),(1203,9445881518900643610814),(1204,572010484829003798),(1205,4612122900578739322892),(1206,2292182188181463838263381710028846),(1207,1144031964371361887),(1208,563012082607030332),(1209,4026966036),(1210,117653516034101),(1211,14362001461),(1212,5839003668),(1213,972885278161862676),(1214,74357940935342691024781490),(1215,69827377725500),(1216,69823350849574),(1218,1108016365720846543),(1219,125909249728676),(1220,45633759518740),(1221,9372026978707803414633),(1222,2271904730338006202848682145497134),(1223,69825498636353),(1224,1031448573777313925),(1225,9445881522749001547998),(1226,262468981064678267941168398340),(1227,1144046262788145329),(1228,623995533130319274531454812356),(1229,9335106447525834768546),(1230,4026966052),(1231,262473514794756239832709087236),(1232,37783101313563761207377956),(1233,572010484829143110),(1234,9335151505515361181892),(1235,69823350833184),(1236,76473634987712128386293907),(1237,4161183782),(1238,9408961006405741690977),(1239,9371945884229978734734),(1240,68725181653069),(1241,1099008066820259909),(1242,69827377856604),(1243,69823350874150),(1244,76473634987712128990462130),(1245,140203236540623),(1246,53332622934081),(1247,563003286044188737),(1248,563000536660975669),(1249,129757741752484),(1250,68723839246356),(1251,68725181521973),(1252,77380144857956366622785709),(1253,1153054011731607725),(1254,1067415241476603952),(1255,76473634987712128721838227),(1256,8855464092651978825812),(1257,53330676531260),(1258,563003284097843253),(1259,1153058410315284693),(1260,140754200477909),(1261,562985691710398496),(1262,11207688214),(1263,5839044646),(1264,136903425425460),(1265,122601385541654),(1266,633901471333153051283839123660),(1267,11879637126),(1268,1148555905367113890),(1269,29139205685253),(1270,562985691106377760),(1271,12818505781),(1272,69825498636358),(1273,136903761657940),(1274,563017031214440493),(1275,114905475416096),(1276,130300517498972),(1277,73752924623181822760534108),(1278,3557081110),(1279,5839142982),(1280,5839167558),(1281,74357940935341591244529842),(1282,10133700628),(1283,563017029805252677),(1284,81919790981188),(1285,8634116660276118233255),(1286,5704687652),(1287,563017031214735452),(1288,67623992074260),(1289,810740300292784213),(1290,563009333223923732),(1291,554002134774620228),(1292,68725651431484),(1293,563000536661000252),(1294,1157562001888608368),(1296,1144046262788087982),(1297,1139536614974136484),(1298,69825297104947),(1299,16711589952),(1300,17614360195764928003663795611616059396),(1301,53332622876704),(1302,6510329948),(1303,6510329941),(1304,563003285574426677),(1305,572025879736918108),(1306,9408965512754617868478),(1307,1148553160883396798),(1308,6174711890),(1309,122602056810528),(1310,9999482902),(1311,9445881522749001547966),(1312,5704785973),(1313,69824558932006),(1314,12818104342),(1315,4169464113549619372064),(1316,47834460635158),(1317,1031448024491663570),(1318,5839167553),(1319,1108016365720846423),(1320,69827377766453),(1321,68725651243059),(1322,563000534983155732),(1323,68725986828341),(1324,1148553160883421371),(1325,53332153114677),(1326,8389304373),(1327,9076811516241478590614),(1328,15101255815),(1329,563017031214342189),(1330,311992929939422362203222278210),(1331,468430991934144519),(1332,1099004218327728237),(1333,9002984003701568995476),(1334,8389140528),(1335,491573),(1336,69827377668156),(1337,68727664713781),(1338,4058752127208035762198),(1339,8389320789),(1340,572024230469492830),(1341,69823350931504),(1342,1121523316177813670),(1343,631419243840446821342454792354),(1344,74357239914028594649227462),(1345,1040455223679320279),(1346,9076770979995400183955),(1347,9445881521099733999806),(1348,495453140528439334),(1349,77380587570812985120686244),(1350,314470321470415540720478142508),(1351,53330676531248),(1352,554003234286264390),(1353,9445872500154570481824),(1354,626468994951359375908892221589),(1355,563017031214735420),(1356,1108012517093335079),(1357,4949452701291341344343972727504932),(1358,9445872495206566863053),(1359,1108012517093875847),(1360,1085491219751534728),(1361,8781690634858913120422),(1362,1153054011731746992),(1363,1148548762367180966),(1364,9408852906269715513494),(1365,127008761372838),(1366,1153054011597529264),(1367,68726725189692),(1368,1040450275138142343),(1369,9408852906269715611798),(1370,4685981960860727042096),(1371,1121523315238346888),(1372,1071978770998018193),(1373,1085491219751551112),(1374,14228299911),(1375,15053034108739421585474),(1376,1099010815599329485),(1377,68725181661237),(1378,1108016365720871110),(1379,8892371098751481217159),(1380,633902378211998707192077582498),(1381,1135033556780195901),(1382,1080990362527146085),(1383,633902378211967181993612247202),(1384,77380144799411771899838671),(1385,572019281996062790),(1386,631425893449098665299034153170),(1387,1098996520874180756),(1388,6493974569610130817105),(1389,1747442840008957956),(1390,4612172464368527310884),(1391,6510256196),(1392,1080994217999302821),(1393,69826370871355),(1394,9445881522749001416894),(1395,218257487486980),(1396,123314603042287727034376258),(1397,4169459613798752714829),(1398,62129588469808),(1399,35738289086496),(1400,307042076661112988414421516332),(1401,792726454291169289),(1402,4160929811),(1403,507923),(1404,81919321194564),(1405,69825498669088),(1406,9408924972110560551062),(1407,9445881521099398504670),(1408,47833453936662),(1409,9445872510600199241915),(1410,1139531666433941652),(1411,122604070322238),(1412,56629211316271),(1413,8389402718),(1414,77380587633871627382005948),(1415,1148536666665402575),(1416,1139529467276443853),(1417,77078356169944826304176248),(1418,69825498636355),(1419,1117015317564457080),(1420,222655533981702),(1421,9187532518029124100264),(1422,544994935452770340),(1423,119860593524800),(1424,8523227183),(1425,2271899776764091374508365482336317),(1426,1144034165945630846),(1427,121501739794452),(1428,77078171670978891816689784),(1429,76775201828339497806086180),(1430,4169450606599095320655),(1431,4612231016111485501508),(1432,9335137994716412084412),(1433,563003285440167968),(1434,16912310332),(1435,572025879736918076),(1436,37783101295547713162223652),(1437,8389484636),(1438,2150190453584585924434242635448324),(1439,9335065929974743187604),(1440,972895730905170070),(1441,68725651284027),(1442,8389361723),(1443,9408965508355497582782),(1444,1117010915222388856),(1445,69827176046639),(1446,9187532518028922773672),(1447,69825296998447),(1448,307042983687519092713074475052),(1449,468429893160902701),(1450,127008492937429),(1451,307042983687456031321362907180),(1452,3099395315889445421062),(1453,1108007568553975958),(1454,9408979023553701462238),(1455,58830852235300),(1456,1139542110049312935),(1457,3288719382),(1458,563000535318634528),(1459,631425893486019173394882666658),(1460,122609975935040),(1461,633902378470248625024578281678),(1462,468430992873758767),(1463,76473745654667421699965096),(1464,3837386691975785865248),(1465,1459212464192790532),(1466,1135029716073300092),(1467,9445881516150924902576),(1468,486445941273698372),(1469,468429892825489444),(1470,262470492037476332790708486148),(1471,8523702366),(1472,69825297129531),(1473,1157494381789184064),(1474,3431436709216217350150),(1475,5192923331761462141452026243301538),(1476,1148550411634622679),(1477,1085476375001964680),(1478,9445872513900345000045),(1479,572024229395554336),(1480,563007134804353069),(1481,572025876515348512),(1482,4612172464368527114300),(1483,108312969494662),(1484,807170154911494033511581073447),(1485,1026940575633997924),(1486,631425591586668718407550746814),(1487,127008023158934),(1488,76170185763930494244798588),(1489,563005484933161020),(1490,972895727079120967),(1491,972895730300346391),(1492,58830852235332),(1493,1148557009375502556),(1494,623995532539951399431013286036),(1495,77380661434359820882550991),(1496,136348636741648),(1497,4949442797771027124376360593703044),(1498,70730204196258027511496836),(1499,1116972981131706488),(1500,2271899778577775274351287710793772),(1501,15053047628335000698926),(1502,77380144857966262831538351),(1503,9408947495606859612326),(1504,571992890025566240),(1505,1148557009375109293),(1506,981902380337037398),(1507,138553499295951),(1508,9408947493957323702462),(1509,563012080190726176),(1510,50583642480708),(1511,9335151509363249086651),(1512,74961370777932934717407352),(1513,468430992672694351),(1514,1040450275608494216),(1515,1117025213370474616),(1516,68726725271643),(1517,35738154803217),(1518,454892702778163205),(1519,30225949706249592599789572),(1520,633902378211998707191070949538),(1521,68727664771137),(1522,68727664812097),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1525,12913288357382778961998),(1526,1004420928631717972),(1527,9408979023553500029150),(1528,118761685901447),(1529,122609976574016),(1530,633901773896676370955582980116),(1531,563003286044188704),(1532,436899746557460497),(1533,436895898266763281),(1534,2150158270771006118228081189634052),(1535,6308946005),(1536,74357461301979076122427542),(1537,1080983771162443888),(1538,7859209291242790887558),(1539,118211795656837),(1540,972891882479747205),(1541,118761014304901),(1542,68726725247067),(1543,1153060606586691772),(1544,1108004270019068111),(1545,972891882010058887),(1546,8412688191692588777604),(1547,42041825443638678169279933591151755396),(1548,9076838540037124849798),(1549,72543814291113554859917448),(1550,15436906723),(1551,118761216065669),(1552,8412688191693260423366),(1553,73752444949314404689027219),(1554,633902378359595187678180262094),(1555,5839044627),(1556,1153058410180960472),(1557,130857387614374),(1558,1040455223477985427),(1559,129207045595241),(1560,9445881522748665798861),(1561,9445881521099734130863),(1562,1148554810553671896),(1563,1144046262788169902),(1564,8389304402),(1565,68725651497020),(1566,130300517253180),(1567,3837386693622905561120),(1568,9335065929974743187652),(1570,1148538315999994054),(1571,32038674276312695781498884),(1572,1468220762757849127),(1573,88255422209552704338296836),(1574,55531511914501),(1575,5838635016),(1576,1148554810150936802),(1577,9335065929974743072916),(1578,9445818456959444811989),(1579,37783101295547711215902773),(1580,69823350931488),(1581,125907236061293),(1582,138549740183645),(1583,1080989266169765993),(1584,4169450606599229276177),(1585,508960090381090833),(1586,118761685311583),(1587,108864805601361),(1588,51682885648403),(1589,1080956277666685031),(1590,1080990365681393769),(1591,9003096601389706944685),(1592,1099008066954502308),(1593,1121526065091354820),(1594,69827377725505),(1595,959366237707739270),(1596,1121527164602982497),(1597,1008927827197329615),(1598,1121523315238371524),(1599,1148557009039925461),(1600,9002984002601856114836),(1601,9003042553245705347282),(1602,311992929976338370547801489474),(1603,9445872506202488479932),(1604,508966138433806372),(1605,563003285842878496),(1606,9445818456959444779168),(1607,9445818456959444770976),(1608,604181237950603219490953248902),(1609,712771),(1610,1031445275444158612),(1611,5704802357),(1612,5704925252),(1613,9335178535360133562461),(1614,1010193228122421062065237540896),(1615,4362256404),(1616,6510272532),(1617,9003002018649834406021),(1618,9187469459386929922181),(1619,68726725238869),(1620,69827377856572),(1621,6509740052),(1622,77380661308244735987212496),(1623,6510313552),(1624,8744783630414852522182),(1625,3557031958),(1626,6509994006),(1627,53330676203540),(1628,572019279445360657),(1629,51682885287958),(1630,981901280825409620),(1631,67076786634805),(1632,9335174021313602404500),(1633,563003285440045109),(1634,69827377668161),(1635,9445881516150320775343),(1636,9445881516150522241214),(1637,1031443076219043987),(1638,35738154827793),(1639,1099005318040944804),(1640,9445818456959444811991),(1641,8818579613909079687364),(1642,8302025743848535875744),(1643,1148548762367180998),(1644,5838782483),(1645,1148550411634393254),(1646,73752924452054386326446228),(1647,1031443076219551892),(1648,563017029335531597),(1649,8523368657784919343254),(1650,314468809833471633322033012780),(1651,4169459613797343174701),(1652,1040450275608395912),(1653,1153061708514320574),(1654,69823350849558),(1655,563000534513369133),(1656,69823350874134),(1657,8389042226),(1658,1076417492459208774),(1659,32038969451239472898433028),(1660,69827377766465),(1661,9076770979996205637767),(1662,140754200461527),(1663,1121518367436087431),(1664,1139534415481462938),(1665,563012082741321764),(1666,9076798001593970114695),(1667,1121530463808921815),(1668,9335151512112632447140),(1669,1010196855158174857030877593632),(1670,1153060609539760344),(1671,1153058410315161816),(1672,76775645059163404664946824),(1673,562985691106394148),(1674,9445746396616224137297),(1675,9445746396616225063119),(1676,1153058410180837587),(1677,633902378359608698477062373582),(1678,9076811512942943682758),(1679,1099008066820260053),(1680,572025878663061569),(1681,69824827367477),(1682,139102651064525),(1683,121502545084448),(1684,1135039063399170237),(1685,563003285440069692),(1686,1148557008301613246),(1687,1053966022494265479),(1688,6308945982),(1689,5192923331761572821935160869372066),(1690,12483715221),(1691,131957436235919),(1692,47834259144711),(1693,1468229559052197894),(1694,1842020080779714564),(1695,121504558719036),(1696,68723839320096),(1697,4612194982366664163364),(1698,122601385639958),(1699,508963937866604583),(1700,1139534415213011140),(1701,563017029805154349),(1702,125908511531156),(1703,125908377297060),(1704,999917878961578119),(1705,153825244228829027910474014717492913881124),(1706,626473226744648405331644784657),(1707,69826371084375),(1708,69826370846742),(1709,30830486412040401280090116),(1710,2576128491667288936085707345477676),(1711,633901773896676373163666931885),(1712,1022438075987951764),(1713,53332622811168),(1714,30830043577577798159613956),(1715,7896165820435117408342),(1716,262463237744553761983627837444),(1717,1148557009912447198),(1718,1319590975911280644),(1719,572017631654699070),(1720,136905774579814),(1721,1008926177124515936),(1722,1153060609002946765),(1723,262470492037476332790507159556),(1724,68725987065921),(1725,495453140527923222),(1726,74357608889446314112884798),(1727,4686022496006420889679),(1728,1040455773166313607),(1729,119687567288493311217205314),(1730,8117526774614708363397),(1731,5838979125),(1732,15772459221),(1734,1085491219550224520),(1735,130857387212871),(1736,262474119257666047147430658054),(1738,68725584339012),(1739,53332018855968),(1740,46732801130504),(1741,8707894617271704395796),(1742,20771479616327491572077834781940203566),(1743,572025879736934465),(1744,107761266991175),(1745,572018181947047958),(1746,15772475607),(1747,53332488618001),(1749,6308945958),(1750,16510705895),(1751,616566079173800146065191190732),(1752,9999712309),(1753,95668787273879),(1755,572010484829044758),(1756,2150170653798360943369593620054020),(1758,572025879736934494),(1759,18777597050402363529304283675741339692),(1760,5839044670),(1761,609133602681357503401523060756),(1763,6308946002),(1765,1315079681447600149),(1766,1643872141999194156),(1767,4362584112),(1768,53330676514864),(1769,68726724976693),(1770,15772344422),(1771,15771287615),(1772,2150158270771006118243477641109550),(1773,347127064895807927457659482897189966282770),(1775,563012080190865453),(1778,262460819450183652363227676676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1634344837f0be9 0x1466122827086ff 0x196c6be8ddb10c9 0x369445081771172) (w 0x12d40dd8ddf15ee 0x221c244808708fe 0x6520ddc82706da 0xdfc4a3436d8f12)) (q (w 0x11fc25e8dd68e03 0x1d840bb8dd48ec3 0x6ec23f84bd10ee 0x1b123b0c489010e) (w 0x12d43b088b90dd2 0x17ac280857f08fe 0x1a140dd84ef0912 0x1c023c4c2bf010e))) (q (q (w 0x209c2a6819113ea 0x8e40c68a7f1142 0x237c133826b062e 0x12dc07d87891b82) (w 0x7343e581c30976 0x11fc42385810ae6 0x22e424480870376 0x1ba435f41c38ec2)) (q (w 0x22e40e188770cb6 0x17ac2bf85830ec2 0x13bc342847f096a 0x140424480870376) (w 0xb24161872a810f 0x249431189b28377 0x21dc43280db1b5a 0x24ac4068c2f1b12)))) (q (q (q (w 0x15bc2b888a1112a 0x1fc42c0857d010e 0x21e28088b10912 0x33820e1ca9111b5) (w 0x18542a841cd87e6 0x12262478bf888ff 0x1542280c19314cd 0xd222b9c1f703fe)) (q (w 0x16409c457d8786 0xeac1d085f880b3 0x16060a688548aff 0x2b922c1c7c31a75) (w 0xc6c21c47018d9e 0x24723b0cd3d0dee 0x130c21a8789874e 0x1f0e36a87f88f2f))) (q (q (w 0x1a2a3e5c4851875 0x1cd416747f18b2a 0xbfc16a8bfc859f 0x236462784670706) (w 0x27fc1d284110826 0x1cd607d88cb07e6 0x22aa406c66f0d15 0xb1c35848278bea)) (q (w 0x21960138bde908f 0x4341d28027133d 0xe0c46584670872 0x21de1f984110826) (w 0x1534135488781f6 0xb1c450cd59112b 0x246ad875d0992 0xdf427f48b1874a))))) (q (q (q (q (w 0x24ae0a884fe9173 0xd1a3f8c2a70fe1 0x2594077498387ce 0x15ec2bc862092cb) (w 0x27d62ce853c9367 0x287e323869b0a81 0x1a22140c2810c41 0x2eac4074a678c32)) (q (w 0x2a4640a88071026 0x2f7e36786cd1111 0x2fe614886651515 0x2502332c2910cc9) (w 0x25225fcc59d17f2 0x18b456489930506 0x27d429c816303ca 0x19dc489859d0c8e))) (q (q (w 0x1b6c40f41e5810e 0x20bc367881e9293 0x19642918bbe97fb 0x19642ee8bee977f) (w 0x2bd607e8af4985f 0x73a61dc5230a71 0x21c4b141cf810e 0x2666043899892c7)) (q (w 0x266a4f2c08713c9 0x21c567499b810e 0x460438010959f 0x6a00bc087002d) (w 0x21c5b3401b810e 0x2e1e0438b8696cf 0x34ca5dac0871769 0x21c5a64c43810e)))) (q (q (q (w 0x2c6e0438b1a969b 0x282a670c0871a5d 0x97c3104087810e 0x282e59d88b284bf) (w 0x3212697c0110fc5 0xb143954d33874a 0xf9c1ef85b29a77 0x19dc48885130d3a)) (q (w 0x1dda488c64b0d9e 0xf545924d7d8036 0x5c3d64d8987be 0xd226c5c0110036) (w 0x5c6974d9380ee 0x168429d4d2f8036 0x168429e4da582f6 0x6c3ad4da982f6))) (q (q (w 0x1dc1a64dad8022 0x36ee1698cc69b6b 0xb4c0e74dc59336 0x37562ca86909b93) (w 0x35f26ebc6190491 0x1a326bec011002e 0xfcc51c4ddb9bae 0x378629085329bbb)) (q (w 0x1b120f2c6cd03c9 0x37144854de38b72 0x1cd443b490b8d9a 0x371614b82de90ef) (w 0x21da6f3c17f199d 0x43a43bc0fb01aa 0x8b40e7406580ca 0x37ae0d88de98452)))))) (q (q (q (q (q (w 0x15f239ac735110d 0x15f608884fd00c6 0x1a7c30982071335 0x192c2d183e11aea) (w 0x138c2758b1e8d3f 0x2db65b682e0910f 0xb8a6bac0171b59 0x6526d6c2c5042e)) (q (w 0x336457a8ded83ee 0x21de00188769bdf 0x37c606680d90ded 0x17da62dcc5b0d15) (w 0xfcc5614df38b86 0x37d60ec81749587 0x37de35882c71049 0x37e643b85770af6))) (q (q (w 0xf44264874f0ead 0x2bb42fa822109e2 0x1f242ba890b1156 0x15dc1b1835906be) (w 0x23a423e84b5116e 0x224c3278cdc8993 0x1036063840d1752 0x43416a80271161)) (q (w 0xa44245840d0826 0xd8c2ba868b0d12 0x280407d8825108a 0x8ec11887ef1016) (w 0x15e41f9857b0c42 0x354264440d90ee 0x20946fc840d1166 0x10365ff88771016)))) (q (q (q (w 0x15e42bd83f3197d 0x103620684c990ee 0xf23a7ca210ac1 0xc3c0c0853d0736) (w 0x1d5e0bd8a228737 0x20da474c5d30ac1 0x17643074a2389b6 0x183e4cd869b0452)) (q (w 0x98266ec4bd1195 0x8841704df98db6 0x285e50b8a0e85c3 0x37ca6fdc6f11b05) (w 0x12c6ad4dfd9696 0x380624584109bff 0x1542701c0fb19b9 0x381e2df8e058322))) (q (q (w 0x1626cec58d1b39 0x7ec358405980ba 0x3826013841280bb 0x199a705c0431ac9) (w 0x117c706c6530da6 0x12c2a68d5a9c1f 0x2b3a708c9ff0d62 0xf6c3074be197c2)) (q (w 0x176c32c8bee9c27 0x167c183853c9c2b 0x133c26c88369c2f 0x73c04388e89c33) (w 0x127c2538d2e9c37 0x37ce10b8df29c3b 0xd341a883b10669 0x38862dc80ee9c3f))))) (q (q (q (q (w 0x388e0c0830f0a79 0x14fa712c6371331 0x37fa713c6230c5a 0x10e44658269074a) (w 0x54c6314dff87e6 0x19d616086749c53 0x251a715c18d04d1 0x29ca716c495090a)) (q (w 0x7dc39b4a738cd6 0x165e6e685968e6f 0x184a631c14f18c5 0x117c6464dcd87c2) (w 0x38be6588aac991b 0x360a718c16d128d 0xc646bb471d8e3a 0xc5c7104d778636))) (q (q (w 0x21560a988549c43 0x20da719c08b014d 0x318271ac49f094e 0x17046b74e378442) (w 0x34ee1608d3a9adf 0x19642ee82d3147d 0x37e43198d089c73 0x16ac4944df98c8e)) (q (w 0x38f611082e49c77 0x941274e3f8f32 0x390e16389209c83 0x6bc68487bb0629) (w 0x2aec60f8347035a 0x117c6144e4587ce 0x58c68487ce9c8f 0x392e0a088d89c93)))) (q (q (q (w 0x232c25a8b270a2e 0x393606d83f308be 0x26ba727c3230ac9 0xefe2ef83bd077e) (w 0x19dc36083bd15c9 0x212433c8b1e9ca3 0x266c71d8ace9ca7 0x1fea567cae505a6)) (q (w 0x296e52d8e3b944e 0x23f4333845f103d 0x207a47ec63f14b6 0x9b43fd8e4d19ba) (w 0x3ec329882f0fbe 0x1842330c8fd0cc2 0x61429f48fd8ba2 0x16c2b24a5b861e))) (q (q (w 0x34263238d0899bb 0x393644485711101 0x160a72ac5dd0ac1 0x13e405680df0092) (w 0xfcc20889a31196 0x333a024c48d097a 0x1592056c30f0302 0xc8c07740df8e9e)) (q (w 0x1d3e1f98b268b07 0x234a593c56d0fd9 0x202a6faca0d1bea 0x1cd42bd8579197e) (w 0x1cd606d83f31926 0x32fe44b856f1121 0x1fea72bc7351029 0x21c72a47358e6a))))))) (q (q (q (q (q (q (w 0x269272ac659039e 0xf5c47e49a5860e 0xf842d1861291fb 0x19ec6f488fd163e) (w 0x1a8247ec7a90cf2 0x23f432580d50e9e 0x1cd43ef856d1046 0x1d3e330882b081a)) (q (w 0x8a45528049103d 0x205c3a7899b0ba6 0x208c3ef87350f52 0x1984415840d0ada) (w 0x20bc4438afe8093 0x208c47e869f0092 0x10343d4856d0fbe 0x12639a86611056))) (q (q (w 0x184c5b083431bd5 0x266c15982290c16 0x27d429d86331226 0x20842ce87df02fe) (w 0x1cd432587a90092 0x379c17c8c988093 0x15bc3ef88211046 0x192c02488290ae2)) (q (w 0x20ac20683f30e6a 0x380c4a440498cc2 0xfcc207474f9706 0x1242f5874e91fb) (w 0x8c46ff474f8d0a 0x31c06680d904ba 0xbe434b80fb124a 0x5fc2918de70a76)))) (q (q (q (w 0x15c42b788211046 0x192c3ef874f1052 0x205c20680490e6a 0x184a024c6611056) (w 0xb440e746619962 0x1d3e2e889848e6b 0x38822ecc5d90c11 0x168c5fa4925831a)) (q (w 0x1abc1618a8c930b 0xb446e446b38d66 0x28fe2f28a3e96c3 0x345a5c1c4d11ae9) (w 0x138c6ba4bf587aa 0x37263a681ba9933 0x362a6f3ce430fd9 0xe344244e2189c6))) (q (q (w 0x28fe7288a3e9cb3 0x1a72141c283056d 0x16f46df4e599cb2 0x30c23b84089b7f) (w 0x10262298a828187 0x30a2035c65d00d5 0xe0c5c244778c82 0x2e163678bae9507)) (q (w 0x1dfa3ddc6db0f75 0x5a47244baf8c82 0x323636e8c8c9c93 0x265252dc64f14b5) (w 0x13a45b3499585da 0x2d5e0eb8b5696cf 0x300255ac56f1569 0xbac6ad4c018cba))))) (q (q (q (q (w 0x219617588649ab7 0x32421cdc0750735 0xba44cf4c918ca2 0x36461758d90933f) (w 0x36721dfc5db077d 0x15d44b64d9d8aea 0x35de1758d7692db 0x37ba6dfc5771b7d)) (q (w 0x1b6c7094005800a 0x2d7e5af8d529bdf 0x37fa6a9c6db1c89 0xbac4584dff9926) (w 0x384e3238e489163 0x391a432c04510c9 0x310a722c63f0db2 0x383a617cae5185e))) (q (q (w 0xb445c34e0f8c7e 0x19dc3e082d31c93 0x134424f85129cb7 0x397e09184169cbb) (w 0xd2a6b6cd6d02e5 0x5fc6844e61864a 0x399670687f89cc7 0x122511c4d11445)) (q (w 0x1dc42e44049949a 0xf7c1ea80108b93 0x38e472487cc8ee3 0x24a2526c6cd0cee) (w 0x176c55c4b0d961a 0x1dd42e64e3989d6 0x1dd6187834c8b9b 0x399e08780630695)))) (q (q (q (w 0x12ac102846d0d89 0x9842ce869f0c16 0x19dc489899b0bae 0xc8c71c42058d9a) (w 0x182e36b8c288957 0x1faa146c63f0519 0x175c304469f964e 0x81448983e71336)) (q (w 0x8162ce86770d9a 0x3952593c3d519a9 0x22a24e4cde91392 0x202266ac89d0ada) (w 0x220a71cc8070ada 0x27dc3094937926e 0x356a72ac2e5042a 0x73a734c4bb05aa))) (q (q (w 0x2c0e325899b1606 0x39ae3e0856d0f89 0x5a43ed85cf154d 0x4417b4aa782ca) (w 0x32fa736c0170036 0x130c6ad4acd959a 0x1f3c2b887c0997f 0x203c2b788089cdf)) (q (w 0x3d607a810a9ce3 0x2382739c6d9121d 0x50428e8517153a 0x19e44244a9d894a) (w 0x39de1ee85149ceb 0x39e625084a91ae9 0x109273dc5d30c21 0xc4c4c88e7d806e)))))) (q (q (q (q (q (w 0x19dc42188e69cff 0x7fc37748438c92 0x1b6c366888e9d03 0x356e1d28d5a9d07) (w 0x3a1624f84a71979 0x3a1e0ed81d30bf5 0x3a2625084a9106d 0x6ea739c6551ce5)) (q (w 0x6044c84e8b843a 0xa54152872a9d1b 0xb7c74582e49d1f 0xa64155872a9d17) (w 0x2c4431a89529d23 0x13746174e938b46 0x30be33b86590d9e 0x35642dc8d8f1b81))) (q (q (w 0x277607d89dd01f6 0x27726c7c3e906a1 0x3a5e3fd8e95858e 0x359274cc65f04e1) (w 0x26cc3914e9b87f6 0x6546b2871b07f6 0x9416a81d904f2 0x9a4627897303ee)) (q (w 0xc11989391b0e 0x249448f4e9d81f6 0x3a7e4f88cbb124b 0x292c212840101d1) (w 0x3a861858459094a 0x39ce4158e731035 0x32ec21b82cd1d35 0x3a6e07d80031a62)))) (q (q (q (w 0xa7c12781d305c9 0x12f407d8e9e9d47 0x207c61489071d3f 0x25e44158e73120a) (w 0x12474c89430d0a 0x39ce32a89d6920f 0x10ea74cc29f12e5 0x1b2c7394ea58096)) (q (w 0x3a9e22c842c9ce7 0x3a9c64ac4591929 0x31c7534ea9894a 0x5c00d82f09d4f) (w 0xc46189831106f2 0xbae17582ed0869 0x3a5a176c3f1086d 0x241a189c90701a6))) (q (q (w 0x130c708443581a6 0x3704698843104d6 0x3a6a483c00301f6 0x384607d8cbb1d4a) (w 0x10041ff837905e5 0xc8c195830d060a 0x11741a78351084e 0x2a7c0b282f49d2f)) (q (w 0xcec31b84010aca 0x3a5c21384250066 0x2732019c65508ba 0xb546b249cd83fe) (w 0x3a5e0878269058a 0x39a621b8e690871 0x3a6e00182d50df5 0x34ba6b5c4eb1ad5))))) (q (q (q (q (w 0x2052752c4a10952 0x20044a282711ce6 0xc4e0248313086a 0x1304739c3f9086d) (w 0x31a61fd8c689d57 0x1e0a756c01f05e9 0xed400b4eaf8442 0x1cb45dd4eb18712)) (q (w 0xc2c3d58cde9777 0x2f723d5c6490b3a 0xffc21140dd81ba 0x2362759c6490942) (w 0x3ade0a38eb581a6 0x2eca75cce131cd5 0x2a6a5d9c2f501d2 0x184254dc3f10c36))) (q (q (w 0xb4467543418682 0x3af65c38b1f1d77 0xd062158341084d 0x5a41bc83ff0c79) (w 0x17546b54ebf82ce 0x19dc1698c429ad7 0x3b0e31989129d83 0x32da762c0d30221)) (q (w 0xe4c2124ec781a6 0x19dc32488e71092 0x3b2e31a84229d93 0x192421580c717f1) (w 0x3b362678afe97f3 0x3b3e15f84b51a61 0x28f2768c4eb1b75 0x56c59f8a3d8282)))) (q (q (q (w 0x2372769c4a508b2 0x31c1a083f11a8a 0x175c0a280fb0216 0x210c1388b030452) (w 0xd0640f87bd0c92 0x207c0a28eb51009 0x220c1d98afe9087 0x5ac0d48b1d0c22)) (q (w 0x24a411e858504ba 0x31c768899b170e 0x3ec0a286770216 0x35ca0d4c5d50f7a) (w 0x73a76ac4a10952 0x19ec3ab8de904ee 0x9a213bc59d0c66 0x14bc30e85211aca))) (q (q (w 0x32416a842b05f2 0x42c08780c701a2 0xcc42b44ed781f6 0x3b22198c5df0336) (w 0x3ec22c8a93147a 0x192433b84a51092 0x177e3a083008ad3 0x18bc1f88d4515c9)) (q (w 0x25cc15f80c70856 0x28f607d86491b0e 0x20a40a28ea70215 0xafc6f14ae581f6) (w 0x351607d8dc114ea 0x378e22c83d50a25 0x144a753c0b301d1 0x95276cc45907be)))))))) (q (q (q (q (q (q (q (w 0x9844a08b6f0c66 0xf6c68b42558b3a 0x192468c8cc096df 0xde417a4d1788b6) (w 0x136626c8e149db7 0x35122d2c5a51605 0x1cd24f1c0fb13c6 0x326239acceb1da2)) (q (w 0x1fb457f8c9989d6 0x38826a2cc310cee 0x3aec6c54e1589d6 0x242c6dd84a1170e) (w 0x19dc3e288091c2a 0x138c4854b879862 0x33ac5cd84a11c2b 0x221c4854e219cb6))) (q (q (w 0x3af272dcc310f52 0x396c25088871b76 0x221e3d48c310cee 0x274a01ac08b0069) (w 0x33ac150808b857e 0xbe451e4e5b9cf2 0x1a842c282910a5e 0x15b42908e5b11ce)) (q (w 0x19243fc86771a8a 0x3b4472448e78fbe 0x38526a2c67719d6 0x30c46a28d751cf2) (w 0x35163d087f90fba 0x351270ac52116e1 0x172418f48e791ce 0x268c2a681fb074e)))) (q (q (q (w 0x233c35a8a2504ca 0x12f44b482c701fe 0x2c745b88e3081ff 0xc4c34f87ed0a42) (w 0xb7c17282c916ae 0x2c5434282a115f6 0x17ac1228b8116fe 0x9960a584bd1ac6)) (q (w 0xf4c4a382a517b5 0x16940f783d38f46 0x13f427d8d6308fa 0x1e843ee814b15f6) (w 0x2e045bf8b150bd6 0x1f7c4738265097a 0x358c57d83d284cb 0xf4e25e8b8109fa))) (q (q (w 0x9963f482650fd5 0x98431a830b17f1 0x2a2c12d842a8b93 0x16743ee830b0c92) (w 0x17244a082610c6a 0x52c45a8cea84b7 0x96c14887f91cf2 0x10ac49487f88857)) (q (w 0x11f43d3859d0c92 0x1fa413287df04b6 0x21241bd867484b7 0xf14241867484cb) (w 0x1f843f787f3043a 0xb7c27d84fd1ac6 0x96c3ef829105ca 0x87433b82648857))))) (q (q (q (q (w 0x1f843f787f30ff2 0xb7c21584bb096e 0x96c3ef864905ca 0x9963ef814b0522) (w 0x8741e482c1128d 0x7cc3f087ef0fe6 0x13fc25d84b70857 0xa4417282df09f6)) (q (w 0x1f7c132847d0296 0x355c3a6426584b6 0x1fcc1728e8b0be2 0x2c5427e8d630f46) (w 0x9940a584bd16fe 0x99612d87df0522 0xb8c16f82171d1d 0x12dc1e4874d1a76))) (q (q (w 0x7440a584fb09fe 0x11f473c85b3073a 0x19dc49486a1072e 0x1fcc3f787e10c92) (w 0x1a84334892e8b93 0x52c2f8c4fb08fa 0x10bc2e487f912de 0x7fc2fb45c98c92)) (q (w 0x1f7c13285c88ceb 0xbdc50f426584b6 0x5c00883110036 0x2e322e4c4a90942) (w 0x3b2c350469f8cd2 0xcc400b47a38c92 0x22d612d87f28663 0x328421d804b1631)))) (q (q (q (w 0xb7c10e8d3b1976 0x1f8414880fb05ca 0x87459e48cf8fde 0x35c06582c50582) (w 0x8cc6c387ed05ca 0x1f843ee83130216 0x251a473c0fb0fde 0x87421582c106ee)) (q (w 0x266c0f782e505be 0x233c25d84b711ce 0x96c3f087a10fde 0x52c45a82910fbe) (w 0x32474d442b8fbe 0x3ec650810f01a2 0x1fe433b8d550296 0x22d645a87df0c92))) (q (q (w 0x1a8429189bb1cf1 0x1fe463586770fda 0x99412d8649116a 0x19242f8425b8856) (w 0x10ac12d814b097a 0x1a7c55a425b8fbe 0xc941a6426594f2 0x96e12d87e88857)) (q (w 0x17c62dd80fb123d 0xb9416f821d1a75 0xb245a78a8e8d3f 0x1b343fc896f07a6) (w 0x1fbc3f0842f0bd6 0x273435243d38296 0xb9454782911d1e 0x8409348b58296)))))) (q (q (q (q (q (w 0x14da093c0d10222 0x23cc093817316e6 0x1cac16f827d04fe 0x85c10e85f31d1e) (w 0x1d4438b873d116a 0x120c1e28ae90e9a 0x1246b184fb09fa 0x1fcc0a587ef0fc2)) (q (w 0x1d341e4893a84fb 0x52c17288b50522 0x197c12282748be7 0x11454d843884eb) (w 0x327c08780c716fa 0x9fc0938d3d02e6 0x360c1b289470e26 0x12dc25d814b0922))) (q (q (w 0x4b4093807e8e27 0x1c24467c27f0e2f 0x13fc1e48ae9128e 0x1f8416f82750e26) (w 0x12ec3f9814b0fde 0x11f413e4275896e 0x9d213ec14b09f6 0x17cc10b821d1d1e)) (q (w 0x1f8425d874d1aaa 0x12dc0a587f30dfe 0x197c373867704fa 0x1924277825b07a6) (w 0xa9469d42758fde 0x52c3f782e5151e 0x3a3c46782de8e27 0x1c4c10b821d128e)))) (q (q (q (w 0xd94384827508fa 0x9f425d84b70e9a 0x1fcc33b8d550dfe 0x52c1e986e718be) (w 0x13bc12d865f0c92 0x1f7c3f587ef0fc2 0x16f418c890084eb 0x1c265bf88b684fb)) (q (w 0x17ce23e84830be5 0x13ea389c5b90c19 0x19d2473c4b70906 0x19d61528e8f15e2) (w 0x13bc12d83d30fe5 0x10cc73348f38fbe 0x1145be4929862e 0x34f464f810f0876))) (q (q (w 0x251c4e9827f024e 0x22d410b821d1d1e 0x239c3f78ae90e9a 0x13ec23e82eb0dfe) (w 0x1a7a13fc4fd078a 0x17cc10b82eb9d1e 0x1fbc3a6867709fe 0x274a2f9c6ff0fc2)) (q (w 0x8747478947119e 0x1c94382874d042e 0x19d454747058dfe 0x17cc278870505ca) (w 0x1a143f087ef0e9a 0x12ec33b8d550dfe 0x17ac373867704fe 0x197c32488e711e6))))) (q (q (q (q (w 0x9d429384ef04b6 0x9fe3ef814b0fbe 0x13bc12d83d30fbd 0x18f4129815887a7) (w 0xffc00b82f484a7 0x296c34a82530802 0xc4c4d285391376 0x19dc29186590512)) (q (w 0x31ac37387ed0616 0x96c32f864907a6 0x9fc3d0827509de 0x13ec2418ae884a7) (w 0x36b4747425b89fa 0x9fe3a682758d3e 0xf4e2ba8577104d 0x244c23e82911ca9))) (q (q (w 0x167433b8bab0d9a 0xcbe1ec832e8be7 0x371a33ac6ff04fd 0x120c5be470587f2) (w 0x13ec6b1843b073e 0xf2c1bb482789fa 0x1bf403488271b06 0x8c06486f10012)) (q (w 0x43c16a882500d3 0x51c07d80030216 0xf2e0a58eb486ef 0x224a37ec3d91c65) (w 0x17cc0b98b87163a 0x22ac38a86cd149a 0x15d43e481b51016 0x43c01180691632)))) (q (q (q (w 0x32dc08782d50006 0x17ce1bb8eb701f6 0x355401180c90df5 0x32dc08782d50be6) (w 0x19dc001864901f6 0xdde1bb815106ee 0x1a22f9c709104d 0x8c2f984bd116e)) (q (w 0x3ec085810f05aa 0x1c7a1bbc3770006 0x51c1bb45f38e92 0x1c26185834a86ef) (w 0x1c7e01280270a6d 0x3a72413c17f0511 0x3adc3fd48b581a6 0xe341c48538919f))) (q (q (w 0x151407f8cd48713 0x18b472840ff8ade 0x36a429c8d2f0506 0x2a44489830b0942) (w 0x30c475a8e3911f2 0x1a1435486770d9a 0x17ac18982530c92 0x2052141c3770ada)) (q (w 0x233c1418eb5131e 0x35c0658e968507 0x3ec1198e9d11ca 0x203a479c0031012) (w 0x23cc2b782830796 0xa0e1bb88cf0626 0x27d21e5c6cd110d 0x2084443c17f0616))))))) (q (q (q (q (q (q (w 0x233e1bb856d04a6 0x1b3461887c11c41 0x17541d9899291e7 0x244c2e4862d0c1e) (w 0x5fc7318e131756 0x172636686770bd6 0xddc2b6825311e6 0x94c44380fe8c1f)) (q (w 0xa0c30788cf06ee 0x208c74f882e81ff 0xf2e07f82830796 0x183e12286cd170d) (w 0x3ec30789691151 0x1f347678afe8c1f 0x1a23e6c6770d9a 0x3ec085810f05aa))) (q (q (w 0x1f3474f88b700d3 0xc07f83cb0c1e 0x15bc41440ff8506 0x15c441443cb9046) (w 0x1f361bb860f9042 0x94c3e688270795 0x1f3607f828306ee 0x3272034c8ab00d1)) (q (w 0x12c0ca83f90e42 0x32ec21d8437058a 0x15140cac0fb1a62 0x1c861bb85711126) (w 0xddc2b888930ce9 0x1a439084bb096e 0x10ea034c377159a 0x3ec390ccbb0a92)))) (q (q (q (w 0x2b3c34b825c904f 0x32dc45f8697818e 0x15bc41384b5097a 0xc2c713853d0c92) (w 0x261c0b480fb0c72 0xdde1bb825302fe 0x12f465b86971151 0x227c4518195096a)) (q (w 0x18e40b480fb06ee 0xc2c4c3853d1c4e 0x94c034817f0c92 0x94c034817f0512) (w 0xc14180ff0f9a 0x208c2b6882080d3 0x1a60a3806881ff 0x6562d282291cf5))) (q (q (w 0x1a92129c01105e9 0x18cc3248d6102be 0x58c0b4898682bf 0x1bac42286ee8507) (w 0x8dc07c81750e22 0x3a8c12781f3046a 0xb9416f824b0216 0x4420bac2a101a6)) (q (w 0x34c0ba82379c82 0x5fc18941758542 0x1a43f443778512 0x12d41768ed28b4b) (w 0x1b6c07d84a518aa 0xb242e386b085db 0x12943248e928d2f 0x39746ba47cd88b2))))) (q (q (q (q (w 0xf9c3e686db16de 0x209e2d284a508b2 0x1fcc3f58ad30ff1 0x221e58c8e8e908b) (w 0x396418b841b068d 0x1b3c4f18ad51d92 0x116425286490cee 0x1d642c083d08837)) (q (w 0x16243a687290376 0xf462fb85f90b16 0x145459383051705 0x3abc1f48155068e) (w 0x16ec18b8d5707a2 0x9f420d87f9108a 0x1fcc3f787e10fd6 0x1a43f48459094a))) (q (q (w 0xf4641387df18d6 0x106e3678ec11a59 0x150435286650fb9 0x31c31b8635152a) (w 0x3abc0aa8b268ccb 0x16142d48ab51aea 0x3acc20d87f90cca 0xf441858a4b192a)) (q (w 0x1fcc25284590fbe 0x1a432487e90f42 0x34542fc43d1904e 0xd1a132c5bb04ca) (w 0x1fb2332c35100a6 0x1a440f43d187a2 0x39745fa8b1e8eb3 0x12943e683e708b2)))) (q (q (q (w 0x209e3ac80691292 0x1aae6ac86ab04bd 0x207a422c1430f21 0x394a2b4c0690ad2) (w 0x17c425a8de31db2 0x20a43248569105e 0x15a6034881f094a 0x2a2421984310d55)) (q (w 0x2ff42dd85f115a6 0x20a441085210ad2 0x15a60348827159a 0xb740e9802d1ad9) (w 0x16141488c8916f2 0x12943248c7f126a 0x1aae10e8ab48be3 0xd0476a81a91085))) (q (q (w 0x197c3248e83111e 0x37020d4c0691102 0xd0607d82c71142 0x42413c14d0221) (w 0x2bba421c3d707c2 0xd040d448a1828a 0xbb62b483d105da 0x51464f8b1905d5)) (q (w 0x23ce07d8501119f 0x221441c85211c0e 0x23e6034888900d2 0x1a445f8bdf15c9) (w 0x321423486209277 0xfec634823b1366 0xb4180873b0dd6 0x21246448b7906f6)))))) (q (q (q (q (q (w 0x12463f86cf0b0a 0x129429080690c92 0xfee13e85011926 0xfec4a0c8b711e5) (w 0x22fa1fdcc931276 0x324c1fd86771282 0x15a4290857311f2 0x31fa1fdc2ed159a)) (q (w 0xbbe42b82ef0b0a 0x22861fd88a10ad1 0x140417785f11275 0x22dc46745f195ee) (w 0x9ac0c885f1117e 0x228417780fb0a02 0x2b342b488f907f6 0x1b3c51e42ef85da))) (q (q (w 0x192444e89350522 0xfee0348881094a 0x201c58181ef11e5 0x7a42d9839307f6) (w 0x129463f86cf126a 0x1f044498897113a 0x19241778881107a 0x15a41768acd00d2)) (q (w 0x5d60a2817485db 0xbb62b4834105d9 0x1552177c0c71929 0x292a1fdca7504c6) (w 0x15a60bf85559a9e 0x361c4b982d911b1 0x17c6293817485b3 0x381c46748a18eb2)))) (q (q (q (w 0x3ec28089870a3e 0x221441c85c91112 0x2284402817f0eb2 0xd0444745c980d2) (w 0x172603487590b92 0x27d40bf81751009 0x15bc444881f0616 0x172629380690b92)) (q (w 0x129475081810aa9 0x1fea450c5c9048a 0x1ab421d48f38ad2 0x23e607d8dc114ea) (w 0x172425288a111e5 0xb62450c3d105da 0xd42177c4a505de 0xbbc2e448f3835a))) (q (q (w 0xbbe1e888a105da 0x236440a86cf1539 0x32542aa80c702fe 0xd042e484a508b2) (w 0x22841e882ed05de 0xbbe670835085db 0x3b5a1a0c2ed1169 0x266c0a281ef0836)) (q (w 0x24d42c283411012 0x210432488a918fe 0x1a444184a50f8a 0xd0617688231122) (w 0xfc421c8cbf086d 0x3243ff8b3f007e 0x327c08780c70046 0xd0407d8459028a))))) (q (q (q (q (w 0xbb444187c51046 0x208c2f8834180d2 0x15a440445c985da 0x12941e883410b92) (w 0xd0603482ed1106 0x1f345b784d11b15 0x2b3436d845918aa 0xd040348883094a)) (q (w 0x1bc177434185da 0x3acc20081810f5a 0x11641858a4b0aaa 0xbb444184a50682) (w 0xc4c176c06907a2 0xd0616a88ce85df 0x3ec444810f1b5a 0x221441c81450352))) (q (q (w 0x1a603485a50eb2 0x236446f80d1120d 0xb1c57a814501f6 0x572034c75900d2) (w 0x9720aec6370c5e 0x266a0d4c6a515c2 0x9ca198c7ff0662 0xcc40d443d18cbe)) (q (w 0x18dc1ff83050f52 0x314c31786350c76 0x11642528649167e 0xcc606389788353) (w 0x65636d83e70329 0x19e42c282570d49 0x16e41e18eb10bea 0x1bc1a680ef069e)))) (q (q (q (w 0x39c3b9832b0332 0x6540d4882901ca 0xbb432484590f52 0xf441778069094a) (w 0x6a612c81b0832b 0x1ffc0b28e4f1d7d 0x18d431b815d060a 0x192459f8c530c5e)) (q (w 0x654198815d88b2 0x65603482ed07a2 0x129436d8e4b02b5 0x1a41e8815d018e) (w 0xcc4307415b85da 0x6541e8815d02b6 0x1692034c2ed00d2 0x56e03482ed06ee))) (q (q (w 0xbd4670832b068d 0x6245258eb301ca 0x6140ad84a508b2 0x14e41bb85ab05de) (w 0x148c144830b02c6 0x1a632482ed00d2 0x16ca0adc2c70ff1 0x114c220415d981e)) (q (w 0x1154706418989aa 0xff42268440832b 0xbbe2e88ac485db 0x10421bbc6290881) (w 0x17a40ef43d19312 0x15560de836707c2 0x15a6268849d0a29 0x2daa2d2c4db1ced))))))))) (q (q (q (q (q (q (q (q (w 0x296c42845b38d9e 0x17261f38a611cb2 0x19e41f38a4b1cb1 0x172415b45d1893e) (w 0x188c31686a11abe 0x4c408c811b0e06 0x145c33c836b1a02 0x172624f851307ce)) (q (w 0x21a44a183ff0ba1 0x1242e4887a8be3 0x172624f85130be2 0x207443c8cb90f1d) (w 0x39645d78657127a 0x19e424f863f07ce 0x21b416382e08be3 0x174440d878d10ce))) (q (q (w 0x346c72c8baf0c5e 0x17c40248e4707ce 0x172431f86a10522 0x144c0a0867906e2) (w 0x172624f851702aa 0x1a842e8c29105c9 0x17c441f89448be3 0x1e341f388670442)) (q (w 0x19e402480691036 0x38f443c45f1893e 0x58c0c283748eb3 0x110c19b87031c4e) (w 0x1d643c7483f94c2 0xf9c72c883f103a 0x5540a085c90be2 0x4c408c82910a26)))) (q (q (q (w 0x7a428b811b056e 0x19e424f86a10d3a 0x1d661f3875883d3 0x7a4680881d0f1e) (w 0x17c433c86a10522 0x145c0aa81410b92 0x1d620f4c49f0a26 0x20743c788030542)) (q (w 0x192c23d8131088a 0x17c40f486230c52 0x144c33c81550b92 0x7a624f85170282) (w 0x172640d80691039 0x18f20e4c1550391 0x200a2f8c16702d2 0x250a3acc8010092))) (q (q (w 0x1f9241fc87b0092 0x1243b248a180d2 0x543dc88df80d2 0x1102483c019001e) (w 0x1243f349358642 0x134c22989349277 0x24f660f82f4926b 0x300c1788bb51305)) (q (w 0x114c00b801b0022 0x24ee49d87e49283 0x250e5e280491979 0x14fc71386370881) (w 0x196c5f749458c8e 0x25a626681e89293 0x6221bbc62306ed 0x170435a41898cb6))))) (q (q (q (q (w 0x8c0854979897e 0xc6c4ef4023821e 0x5bc29849898326 0x2d945a1872682df) (w 0x26ce57688aa9347 0x1c0632d84d50e01 0x42c088804105f5 0x19dc37342fb989a)) (q (w 0x2b12351c6a30d4a 0x2c1c22249cd8caa 0x277e31586350cd2 0x104402080271329) (w 0x26560858111082e 0x43c02180450aa5 0x2d8c17140459066 0x8e40218d689067))) (q (q (w 0x99c1358023021e 0x11024f1caf71066 0x1de250fc2f305ea 0x28f615f82c70e02) (w 0x166a545c40d1039 0x2baa2cdc72d0eda 0x1a442e476d8792 0x5a42b24a918092)) (q (w 0x19741938a9582ca 0x34ba54ec7b91537 0x30a2562c4e509be 0x5945514acf8dba) (w 0x1b2c51f4aa382d2 0x643ad4a3f8ca6 0x17c2570c015001e 0x2b9633b83fd0c92)))) (q (q (q (w 0x2522484c9090989 0xb1c6ac494989aa 0x2bb633e8ebe95d7 0x1a42551c3271545) (w 0xbe4296842508fa 0x2c0e27383788a5b 0xde2572c65b15c9 0x244a583c4df09ca)) (q (w 0x150258ac6770d9a 0x5a40b186470b3a 0x2d5e1d28946969f 0x33e06783f70821) (w 0x1042581c4e11605 0x58c2ad4b639432 0x156e29d85b502d2 0x645b9c26d0eb5))) (q (q (w 0x156a5c1c015001e 0x156e0b48163037e 0x7d439187310445 0x161c14d85fb0bea) (w 0xdc41b58aec970f 0x2e36165867295db 0x2a8e55183bd16a9 0x1d8c25c858916f9)) (q (w 0x42c01184fd0bea 0x64c1e7814f0506 0x3c455c8d7b003a 0x15bc2dd8b030886) (w 0xc8455187ad0bc6 0x1ebc0e285eb073a 0x1f6c2278d250f92 0x3c46f877d15ca)))))) (q (q (q (q (q (w 0x21222c4c0150032 0x128433c83610dce 0x1924572858906f2 0x1df427785eb1a4a) (w 0x64007885111be 0xe844ca4589802a 0x123437f8a2b09fe 0x178e3e4814701aa)) (q (w 0x1ed22a8cb990aa1 0x177a2c4c5890bc6 0x2034245848f0e5a 0x7cc10e802b0d22) (w 0x5444e982e5172a 0x21442b887c90ee6 0x161c00a8019001e 0x36b22efc5890fae))) (q (q (w 0x1dcc37785e382a2 0x1a240b9866f0e22 0x122c06c8b3903b2 0xa4412e86510f6a) (w 0x58c0b387a50bbe 0x21442b880c70f92 0x161c00a8019001e 0x10da2efc5890fae)) (q (w 0x1ee469e86e79b06 0xc0422787410e7a 0x123c17c861b084a 0x2b7429b853108fa) (w 0x3c3b287c90f5e 0x1b9a29bc0150032 0xc043dc873d01f2 0x185c2478a83089e)))) (q (q (q (w 0x2e5454b86910a5a 0x32c3b28537048e 0x161c2ef80db01ae 0x1f5c3e487af0ae2) (w 0x6400788510b12 0x303229bc0c7002a 0x1d841b285df8902 0xe5c0ac83f1118e)) (q (w 0x15042c285b506f6 0x193418587b90f5a 0x32c3b28d4d0512 0x640df80db01ae) (w 0x5a40b18015001e 0x31c3eb87c90f5e 0x1e94327855a8a83 0x17ac29b87c10a82))) (q (q (w 0x1a1c12545378b12 0x58c6cd45418c32 0x1ed42458a150b0a 0x1f5c29b87c10506) (w 0x3cc37d46878b12 0x444020871f1c6e 0x161c3d781510216 0x1f5c29b86870ae2)) (q (w 0x6400788510b12 0x2e0c29bc7a9002a 0x1a1e32b86668b13 0x1ed40248cfd0ef9) (w 0x2e0c3d246e7930e 0x1d861898a9c8e83 0x5400780190dcd 0x1b9e31f816902c6))))) (q (q (q (q (w 0x8840d880770039 0x540078019042a 0xb943d7c16502c6 0x3c3b981510f42) (w 0x1d023e0c019002a 0x14dc3eb87c10546 0x5400780190ee6 0xb1c51f87da8e83)) (q (w 0x1e823e0c1c5057e 0x16243b047af8f5e 0x14dc3e08a8e8b13 0x1d042c487af0bd6) (w 0x5400780190ee6 0x1b4c5108a948a6f 0x14dc3de81c50bd6 0x29043da45898caa))) (q (q (w 0x2b84136890f0fc6 0x1ef42c486550ee6 0x5400780190a6e 0x5a40b286550ac2) (w 0x16246cf87ac8b13 0x5400780190ee6 0x271c48787648b13 0x16243ed86d30ca6)) (q (w 0x3c3b985370f7a 0x2e0c3f18019002a 0x5400780190fae 0x321c0ae87a28b13) (w 0x95c15b415d894a 0x116c373842d02ba 0x1b640e581bf0bd6 0xade29b87bd0b12)))) (q (q (q (w 0x1ed4216ca410ee5 0x3c00a87e3056e 0x3c00c8b730032 0x9943ed42b7802a) (w 0x3ac22684a515ca 0x59c172829104ba 0x192c29b87bd02c6 0x15bc0a288df0efa)) (q (w 0x6400782b710a2 0xf742894265802a 0x5744b4831109ae 0x3ac22684a51a92) (w 0x59c00c81bf04ba 0x5763258163001e 0x16261488a3d05bd 0x994110801d02ba))) (q (q (w 0x1df429b87bd0bd6 0x51415b885111be 0x5760078019002a 0x214446f8a9b0ef9) (w 0x5400c800f056e 0x5763d4815d0f8a 0x214446f83610ef9 0x5400c800f056e)) (q (w 0x99629b87bd094a 0x1a9450282c713bd 0x12946a4826506b6 0x97406380eb089a) (w 0x58c0b381bf0bd6 0x1f6c46f877d0c96 0x51415b88510d9e 0x14dc3de815d0ee6))))))) (q (q (q (q (q (q (w 0x16240078019002a 0x237c3be8773028a 0xadc42885370f7a 0x3ae0078019002a) (w 0x3ac0df81cb0575 0x193c2ad8e6e82bb 0xcc412e42659cde 0x19440ae816302ce)) (q (w 0x3ac132840d0eca 0x3c15b88510bd6 0x9963d480150032 0x35412e86510ec9) (w 0x3c0b38019018e 0x1f6a15dc163002a 0x35040788ab3058e 0x1ef422683fd0216))) (q (q (w 0x51407587d70a6e 0x1df40ae82bb0ee6 0x3c00c801504ca 0x1ed424c8b6284cb) (w 0x1dcc15482bb04ca 0x3c07587d702ba 0x3332075c0150032 0x17bc53d415d8442)) (q (w 0x1f5a132c66b058e 0x6400a88df022e 0x214407587e3001e 0x5400c800f056e) (w 0x128c24e8378856f 0x3ac08b87e28577 0xcc600a8019001e 0x3ac3f18aef0ee5)))) (q (q (q (w 0x3ae00a8019001e 0x5400780191479 0xd6c0a280ea86b7 0x1df43b983310fae) (w 0x5429b87bd056e 0xaf2075c019001e 0x13a422542b787d2 0x1a7c1538d3a8663)) (q (w 0xbd4179818886b7 0x115c146453781d6 0xb9c3aa89e28ab7 0x162407883308b13) (w 0x87432d82f505e6 0x1626075814505c6 0x3ac2748457143d 0x2f3457445ef8cb6))) (q (q (w 0x283c27f879f0606 0x113c39f87650046 0x2f2c1ad86690e5a 0x124c2f786e90d86) (w 0x51417387550d0a 0xda41b785371ae6 0xb1415f85eb06ea 0x112c50f80f10582)) (q (w 0x3ac17a82f309d2 0x1eb21adc5890cb6 0x77453f85f70ade 0x1cac34f81d1043a) (w 0x63402180cd0dea 0x9a40118cb7021e 0xbcc173875505ee 0x113c3b245ef81d6))))) (q (q (q (q (w 0x8c411e85b90bde 0x245431e86c910a2 0xd6c3bb86770c96 0x13a42258a1f01e2) (w 0xbcc17b82c50582 0x35cc32d814505ea 0xdd41b4836f0a6e 0xd6e2c482bf01d6)) (q (w 0x3ac32d844f143d 0x14dc46b87648a6f 0x13a41ad87e3028a 0xbd4179833101e2) (w 0x36d2198c0eb0cb6 0x269c110801d08ae 0x3ac17982f10eb6 0xd6e1988779028a))) (q (q (w 0x35ca29bc3e91b25 0x12d426b86b5148e 0x1d241d2831c8b13 0x19cc30a872b0a9e) (w 0x15bc2dd892111b6 0x1624225865d0f5a 0x85c4f180f101ee 0x1d5416382e3043a)) (q (w 0xdbc179837505ce 0x10bc07582f506d2 0x21441988779028a 0x36437a431d86b6) (w 0xbc41a64331819a 0xc7458f435b85e6 0x3ac1b4836f06ea 0x157c10685e68b13)))) (q (q (q (w 0x114405045ef8aca 0x1d063a385508dcf 0x194421147518ea2 0x15c44cc8b9a8ec3) (w 0x193c5cd47a38bd6 0x24223d1c5710f46 0x21423d7c463092a 0x108c4cc845d11be)) (q (w 0x4423e0c2f70c9a 0xfbc0a7834b00c6 0xb6411147c5803a 0x2e440fa87230e62) (w 0xd2c1e185f50bf6 0x17ac3e2809500ee 0x1d6c17982f10eaa 0x161c2b88dd31ae6))) (q (q (w 0x16245e288df0eee 0x3ac1ba836906de 0x12ec4a342d990a2 0x120410c821f0f8b) (w 0x318c24485fb09fa 0x1f1210fc14f079e 0x13f40fa848f0902 0x7d62fa85fb09fe)) (q (w 0x1dc17982f118cd 0x161c6e9821f003a 0x2f142b888df0eee 0xdd43aa82e70b12) (w 0x1d6c075836906de 0x17ec5c881f48f8b 0x374c17387550f8a 0x237c3bb85870ae2)))))) (q (q (q (q (q (w 0xda41b78589178a 0x375a0fac0eb06ea 0x5b653182ad02da 0x13dc30e8b870491) (w 0x5b42c38add0a62 0x13cc083843682db 0x2a5c34886170a82 0x91c16c41078b0e)) (q (w 0x7d40a8816d020e 0x1ddc2c38dd3043e 0x21446b988df0ae2 0xb9c3aa845d08b2) (w 0xdbc1ba8589178a 0x2c7a083c0eb06d2 0xdd41b4836f0546 0x284454b416d81d6))) (q (q (w 0x19243bb80c702da 0x1d8c0838423084a 0xbd417885eb0f82 0xdbc1ba8589178a) (w 0x1a420b6c0eb06d2 0x1ddc2c3847d055e 0x5b432686490ec6 0x5b41228bb282db)) (q (w 0x237c4cc41f581d6 0x117408388511736 0xbdc2f5816d03ea 0xdd42c48bc505e2) (w 0x41e075836906de 0x250c3bb8a5d0ec9 0xda41ba8589020e 0x1f8a083c0eb06de)))) (q (q (q (w 0x1c420b6c10704da 0x5cc13385f51d02 0xd2c01680fb0786 0x9ec0ec8615165e) (w 0x2b743488a0f14ce 0x17ac4cc87630b0e 0x7403b865105e6 0x11646b9849318c6)) (q (w 0x1e8c3aa840d0eca 0xbdc17881070fc6 0x16245e288df0eee 0xdbc1ba816d10a2) (w 0x23620fac0eb06d2 0x12bc29b801d0286 0x7d42118429018e 0x1e8c20687650ca2))) (q (q (w 0xbdc0b6885111be 0x2f1417a82f305e2 0xda41b783750b12 0x41e08387e301d6) (w 0x108a0b6c6551831 0x41c3ad41f588ba 0x87e0698a54820f 0xa741588dfd128d)) (q (w 0x4da123c49b090e 0x133409b427b89a6 0x19fc4e48cd6853b 0x2bfc2e786330cfa) (w 0x185c21c42ad8daa 0x13de36781e885b3 0x14de1a385571331 0x1cb46ce82b10d15))))) (q (q (q (q (w 0x35fc1238a968a83 0x91e2c3866b136a 0x2db22abc0cb0011 0x41a33fc5210ae6) (w 0x6c3d1cc030022 0x30823e0c3df19c2 0x193463847c58646 0x1438e8c688f93)) (q (w 0x192468c8426800b 0x230c13688148e3b 0x231e24784fe901b 0x1fe2177c32d05dd) (w 0xec73e480d901a 0x337c18588f4922b 0x1b9e1fe86e69393 0x277e08081030ef1))) (q (q (w 0x5ac06982a1049d 0x2342406c80d105e 0x8ac24e8b2513be 0x42a508c44f07fa) (w 0x15f60a3857d174e 0x15f250ac0c71271 0x205407287790652 0x5ac508888f142a)) (q (w 0xd84185844f0c9a 0x21b46a68037018e 0x157c1de84409423 0xef42214a158cba) (w 0x337460c4a1f8772 0x19741968a809443 0x18c40628778947b 0x11c422184450652)))) (q (q (q (w 0x33546f040c588da 0x5ac48d86319152 0x277c17c889d07fa 0x21b4508844f0076) (w 0x18c444e403b901a 0x11b40598d608c63 0x68c59287791232 0xf5c1f08031009e)) (q (w 0xc9c5aa8347069a 0x3354227865d173e 0x31421241a39316 0x43c08880f1018e) (w 0xf84592888f029e 0xff41a383d707ce 0x6f447b81de818b 0x28fe3288c229317))) (q (q (w 0xc9c19e898b0316 0x1bc3ce8779018a 0xff4031803100ee 0x64c54184fe818b) (w 0x28fc40a814f1272 0x22a40b587790156 0x3a446ed40ab911e 0xc0440a847d0e7e)) (q (w 0x2ac00f817d122a 0x154c480838503f6 0x3acc46285330a62 0x22a43ce8b250a42) (w 0xca41e183eb07c2 0x2a8418b8321064e 0x22dc062834d06a2 0x68c44e83fd02d6)))))))) (q (q (q (q (q (q (q (w 0x203450887f90076 0x350c46240ab90da 0x316214847d0c92 0xff40b58037122a) (w 0x2a14214417d917e 0x1bc2f787790c4e 0x2d541a3834d0766 0x62e1fe865d064e)) (q (w 0x31645f80c50849 0x154e45f8d031189 0x2c444478bb50af9 0x31c2a98d491d66) (w 0x5f40c588a9018a 0xff40b587db0156 0x1fe401d81a3113a 0x113c436880d1422))) (q (q (w 0x75c172403b90da 0xabc12740ab83ba 0x100451f40c581a6 0x62e1d28d9082fb) (w 0x68e158858f0d21 0x205430a817f1655 0x93e0b5899d0d16 0x62a2a9c2331a25)) (q (w 0x119416c84371a72 0x1a4434583830c2e 0x185429a44658a52 0x51408745358d16) (w 0x1c8c38d8ded05aa 0x99c16282c104d2 0x119429a457d81f6 0x3ec2be82a70b2a)))) (q (q (q (w 0x51c41944658ada 0x1864154868a8a6b 0x21fc4368069118a 0x163e406882f0076) (w 0x1c6e41782a91189 0x1cb464282c50a69 0x1c6c3468abf08c6 0xe942c785950b26)) (q (w 0x187c11c88e30872 0x215c45b84650c32 0x20540bf889d01f6 0x1a4462882f0aa6) (w 0x203401d887f10da 0x2d62232c7f902d6 0x8ec2c785330b26 0x20540bf889d0c3a))) (q (q (w 0x51c08782d5196e 0x3ec0b585530ff2 0x21b403488c508ca 0x2034417803b10fe) (w 0x2dec0028d648a6b 0x251a002cadd163a 0x16542c9857d1c2a 0x9a416082c5000a)) (q (w 0x8c16a853504ce 0x22dc0a38c8b021e 0x5fc44e80fb10ae 0x23144178553102a) (w 0xec43f886d00d2 0x11943fc816b101a 0x334c0d5860c800b 0x151431882f91542))))) (q (q (q (q (w 0x165445f857d07ce 0x227445b85850b0e 0x20bc2a9881502fe 0xec43f8069118a) (w 0x11643fc816b101a 0x14d64368005111e 0x93c58e82a70af9 0x5fc44e88b70a6a)) (q (w 0x23144178553102a 0xec43f886d00d2 0x11943fc816b101a 0xc5c4c188be849f) (w 0x14cc21c858705f2 0x93c30e861f0b1e 0x1194002888f08b2 0x154c40a817f113a))) (q (q (w 0x23140b580fb0ff2 0xec43f886d00d2 0x892002c80d105e 0x1bd439880f900ca) (w 0xb7c0f9872b0e46 0xaa4666403b85ca 0x3e6266870280cb 0x260a127c641199d)) (q (w 0x180c1a84465864e 0x100407284268a67 0x115c48645358ca2 0x35c410489cc8afb) (w 0xaa462c42098a46 0x18c636a8b768b1f 0x1c6e24589b109fd 0x13ea406c5a71b99)))) (q (q (q (w 0x40448d4857897a 0x2ed4190801091c7 0x1f8c4e78086922b 0x360432e87571232) (w 0x39c43238523015a 0x24f23abc8590fba 0x28541da805b017e 0x148c53e85ef143e)) (q (w 0xc9c22b865718f2 0xd9c1da87c4817f 0x11023e2c55f0bde 0x2fc3e286370f02) (w 0x195c2f587a5064e 0x1e0640a881108ae 0x123401e807b0251 0x255c07680d50226))) (q (q (w 0x6042d48695122a 0x162418780751c46 0x110422281370202 0xf640087590f4a) (w 0xc3c0c089151289 0x100c20282f5134a 0x12d401e892d0c6e 0x201c0a882c70d6a)) (q (w 0x2024426856b0fba 0x205440287fb0f02 0x115c333828d0db2 0x1d5c408894b0cae) (w 0xf62f587a50eb2 0x11b41d9838b1a5d 0x36ac54c843a80f7 0x3abc032411381f6)))))) (q (q (q (q (q (w 0x240c14688128767 0x146a34ac40b0cbe 0x1d623abca1f026a 0x156e34a88130ab6) (w 0x1ca45f4867114f1 0x1ac234ac7450e8e 0x1d423c0c2c70c2a 0x1c9a3a8c79f16e2)) (q (w 0x25543a847418e82 0x20244268781058e 0xf4024880b0ffa 0x156c40a857d101e) (w 0xf6409840b0eb2 0x34bc2c483090f09 0x3044270810110aa 0x18dc220844712a2))) (q (q (w 0xf419380bf0f8a 0x156c40a87a5058e 0x15f440784570cae 0x544409840b0eb2) (w 0x1b64333403d8ff6 0x115c01e8805017f 0x204c20587590cae 0x2454223403d927e)) (q (w 0xff46928b5b09c2 0x162636b89d68613 0x4047528ca50fc5 0x1e9418489511822) (w 0x200440983fd0cae 0xc2632f803d1206 0x292c4708c551091 0x243c315862f1622)))) (q (q (q (w 0x24fc40986d9094a 0x197c01e89031002 0x20544c787fa807b 0x201418488030ab6) (w 0x2c074403d807a 0xf6c1f28d2e8613 0x145c28e84cd0ab7 0x30a431386048ea3)) (q (w 0xc841938c248c0b 0x13540ca83770c4a 0x1d6632b84530da6 0xff411589351a5d) (w 0x1e0632b845f0c86 0x149c3e286371a39 0xc9c32b845f0bd6 0x34423c0c4090f02))) (q (q (w 0x29f40358197034e 0x117c2f58781100e 0x32223c0c26f064e 0x162e2c58ab503a6) (w 0x23862c3856b16f1 0x200249ec4571869 0x15424a5c8031bba 0x12f446446958d2a)) (q (w 0x1114239863c92af 0xbba05bc0b3016e 0x167c61d42ef8cba 0x262e10a860c88e7) (w 0x10924d8c3e71ce1 0x53c69343438686 0xf541ec88050f0a 0x369c3c249cf8786))))) (q (q (q (q (w 0x32bc40249d787d6 0xf0c4e78e1d1423 0x285625689cf88fa 0x200a51fc22100c9) (w 0x20044e7881314ee 0xf542048d2e948f 0x28544d88a4714c7 0xf5469749b18716)) (q (w 0x26c41c5849d148f 0x1934291899894f7 0xe2c4eb88590616 0x20144e783c308fa) (w 0x39c242cc9b114f6 0x11f41e1885913ae 0x12ba42cca7b100a 0x273c1c58d2f07aa))) (q (q (w 0x26c424e8a109363 0x28524d8c47d0786 0x2004206880314c6 0x26c61c588591362) (w 0x275e23e83c3195d 0x36fc2a788650221 0xfdc3448a0f0b1a 0x104420b86170c36)) (q (w 0x3545a281a30286 0x1e14230849d1002 0x20141ea83e91a5e 0x11f43fe880f13ae) (w 0x21644e788130716 0x201242cc9b11012 0xfac1f387851b4e 0x216623e83c310b2)))) (q (q (q (w 0x24aa432c8dd11a9 0x2f8a46ac47d0786 0x204401e866b08fa 0x1e1246ec8590ff6) (w 0x32341f4880f05c2 0xafc01e82a90a1a 0x2054329846f0d86 0x514285807b11ba)) (q (w 0x201442c88110ff6 0x1ee402838b148e 0xb861da83b110c9 0x1ee03d88d50ff5) (w 0x195c22883fd0881 0x70e2dd81c28763 0x1264285c0d516c5 0x2812408c2a90a1b))) (q (q (w 0x1f8a42cc0d5028e 0xac4cf48658202 0x2376080810691ab 0x110a495c78b0c79) (w 0xc5c2a7499f922a 0xfc430d84411363 0x275e23e8a38939f 0xc9c291820d0ac9)) (q (w 0x17862f085e70cba 0x16ca060c3e90181 0x13a440a45b389aa 0x284632d8b5c941f) (w 0x2856221892d10c9 0x13945084a39896a 0x1ec28b4a118baa 0xccc67145178a36))))))) (q (q (q (w 0x291e0a88c588667 0x298e03783250e11 0xd4253dc66b108d 0x2cc1794a7f80f6) (w 0x2a061d88cff0516 0x2192199c1030665 0x4c18448658206 0x108c01c847a8613)) (q (w 0x13342698d2e9507 0x2a66312847a952f 0x291c54dc1d505c5 0x2a8e0a882c713c6) (w 0x7d255fc67d1849 0x1b3461841f58c86 0x310c107899295c3 0x1f1a107c6770d86))) (q (q (w 0xff42288ca51502 0x1924366820e9327 0xe3c1cc851495ff 0x159419d824e871f) (w 0x195429181a7035a 0xcee06b8556849f 0x27ac06b80251271 0x155e01383008733)) (w 0x27ae209861f0499 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,139649050722388),(3,1031443076219535558),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,2147663877),(25,75264635322571110884180116),(26,66800826311576018872311944),(28,7342691439533838475398),(29,152464114416257645017047235912217445679108),(30,136901278269492),(34,36573843430036157654892551),(36,16979255381),(44,999908529421893767),(46,572024227046481959),(48,32040223829836485148057604),(50,68723839205393),(52,139102516093015),(53,130857387729111),(56,1342316552),(61,121510062096436),(65,1035950524204638342),(67,1040433780048076967),(69,105009870544956),(73,131401304367238),(75,1085493418707820751),(80,9187451443338951557268),(85,59927746158624),(86,1099005318040723589),(91,4990076945549871644891738849583251),(95,9335174032860554993880),(96,1153061707440652433),(97,117661972979867),(98,8389042212),(103,50583239565331),(110,55528894382085),(111,76775866424604137023193254),(117,1335409),(118,14228553877),(119,130857387475110),(122,47830903455763),(124,9076811514592278274198),(127,1035953266741813312),(131,80273342496881),(137,1108012517093523543),(139,1024053),(142,14161494171),(147,32987496529925),(155,9076798002144061571207),(172,1031445275242807444),(173,139649251549247),(174,62126769537041),(175,626468994877572400713564594212),(176,1067471872701530248),(182,9187519004479382159494),(183,3984965149814423920645),(185,1315079681447600132),(186,54981420392501),(187,572025879736934462),(190,972894630655205523),(195,810742502202318980),(196,1148541614467727558),(197,32040297783470157602545670),(202,1148554810553540823),(206,95668787273862),(207,126455515504774),(209,68727060791341),(212,6678514081137148731528),(221,14905541226988472623148),(224,9076770979996205965462),(225,4685981958661636407358),(227,12685050031),(228,1153045214564941969),(230,563017029469773901),(231,102266259734690),(239,1085498366040055973),(240,76473782561664169179316385),(242,9408979020804116955332),(244,9445872500154973249752),(245,131957302001805),(250,1121517267790217412),(252,3355828239),(254,990910679573176468),(258,77078356138427325426868386),(260,9187550532427632853094),(263,633902378470275654318923940002),(271,68725651243061),(277,9003024536647971258573),(283,270245116848013317),(289,102266662445202),(291,38388006967747942674112578),(295,1121523316177576073),(296,13221240917),(297,65894242622850079749456006),(298,633901773859782885566607753384),(301,123314603042287727302688800),(303,549493036112404519),(304,9445872513900143747292),(306,572025879736623164),(314,1819516378978721824),(315,633901773933556344464017268898),(317,74357239914028594649227399),(318,4169432591651232735311),(319,279806488733480985624857550880),(320,441397847687389234),(321,15369674915),(322,1148544913941799047),(324,127008962683044),(325,1121518367436087446),(326,140204713124056),(334,74357239927539943622721671),(342,77077913371531361771659426),(347,1013430876867133585),(348,16912982196),(349,1013431426489106595),(350,1013430876867526816),(359,14462814842529937571886),(362,5838544903),(364,67625804152854),(368,77380661294731738014687439),(371,80273342496835),(373,14905478176593689296928),(374,9076811516241478590662),(375,1085494519158989007),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(381,32040260876468462656159764),(382,382851053470777349),(384,1459212463857246212),(385,1459221259950268420),(388,12080816263),(392,1031444175731146949),(393,139103724535895),(394,1026937276964839556),(398,7932757550916841644097),(399,1468229558850871302),(407,1040450275071107208),(408,1824004582758588422),(409,1040450275608510599),(410,1035945575865442438),(413,1769950940997263366),(416,279806488622746471938415312905),(417,8117540287063730061449),(426,532533),(429,7969723103255637049476),(432,125908847091925),(434,15053020595190753755202),(436,923326993851793540),(438,32040297616812779986280454),(439,932334193106534532),(441,9408974517204422500559),(442,986377388634980484),(443,1103503968993730758),(444,119860593524899),(447,4612235519711716900941),(452,1099004218328096973),(455,8302034751047588905101),(460,3557031941),(461,9298240002965606924421),(468,38387453479846891496267846),(470,968383332164452484),(472,1121518367436087494),(473,6198754595839811264529),(479,1076487318427402390),(485,1080990362527146048),(488,414377898989232148),(489,131948576833616),(509,4058752127208035762239),(516,127008694296791),(518,6980034645),(522,14227628085),(525,77078356151935925822840994),(530,990910679573102740),(533,972891332119953543),(534,657599221734219829),(538,1139537711398051893),(542,9408947481861890392214),(545,999917878962077846),(548,140202229817479),(562,8892371098751481864388),(563,52232909922324),(569,9003096602489420095684),(570,4362510356),(571,1153058409308528856),(572,4362584124),(575,554003234286264358),(580,563003284902903825),(597,140203236384913),(598,138553499295956),(601,53332622876737),(612,5839167541),(620,1148557008704381135),(635,9408979012007554146520),(640,57181517570055),(645,68725651447868),(646,8389304380),(651,77379554490087313092378676),(652,2031669),(658,1108005919353659542),(662,534854477731978009061391564837),(665,9482711951703530832008),(666,990910679572979859),(667,623995533130296754883379380420),(670,129757741613220),(672,67959316887795806112162140191086559278),(673,30225580658762184805892100),(680,98531513050719486512644174),(681,68723839246372),(682,9372031483412244439205),(683,1459212463857246217),(685,8892344073304956895284),(689,563007134804648013),(691,563007134804615245),(692,8302021240249244057760),(697,468430992672546863),(702,139104932995287),(703,508963938873499696),(704,62126769553425),(705,130857387548838),(708,9335174032860555124949),(709,4686017992406457950253),(711,69827377504288),(715,277331515939669825596911108140),(716,13429788193594314162220),(717,307042076882518952194490089516),(722,8302025743848468381841),(728,1135039063399366860),(729,77078356133924276428005582),(730,1135039063399170220),(731,1135037413527748780),(740,1139528361589768256),(741,13503584177088541343783),(742,311994441502579288907440308268),(744,103908211294240),(748,9445818463005819134127),(751,68726725288027),(752,9372026984762030350542),(753,62128917061679),(754,1080995317645164718),(755,1144046262788145326),(756,1144045712428351662),(759,76775866424604137023455430),(760,1126035163149123747),(761,2679079),(770,9445881520549642690776),(773,9335174031760842088664),(775,1080989263015518272),(792,9408924972110761820336),(816,633898146307434673849388023984),(818,118761216049287),(825,69826370846779),(826,279806488991789446951831347232),(831,31435871794158843229233184),(832,74357940935341590908985522),(833,1144052860663341242),(835,1153058410180837591),(839,53332488609824),(841,1121527164602957921),(842,1416251146015577968656245512340924377781076034),(843,572024229798092847),(847,14905478176593689411616),(849,626472622282310627746025013436),(851,46733271146546),(853,38387859393796452441923629),(857,2576168108166656024956687278940204),(860,77682892848727232232439986),(866,1153061708313116862),(867,1103494072113733764),(879,8389140542),(883,1121514519011033236),(885,1751936540138848260),(886,53332018872340),(887,1751958533056086060),(888,1787965337157812228),(889,1121526064957112516),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(893,2435051291319650533380),(894,932341890627543176),(895,62128917159968),(896,1148557008301646014),(897,9076798003793396162710),(898,6308978775),(899,3318029),(900,1031441426616467592),(901,3318031),(903,3318043),(905,1085497266528452719),(907,663563669154990303189846409232),(908,3186983),(909,563003285440143392),(910,77380587629354832205881492),(911,486445941138726917),(912,472934592031678486),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(921,3350833),(922,9445881516149313994914),(923,38085074315869460290175015),(924,1004372544080191591),(926,3252549),(927,3318085),(928,18279035134983241956655650267629731884),(929,2679109),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,1108018014988288207),(936,5192893613643958075434050079948852),(937,3318111),(938,80273342496875),(939,5192888661883874720889247201091775),(940,1148554810285105367),(941,92368775725188),(944,8117540287063797563573),(945,1026900988382969956),(946,954843394345042004),(949,33853944789819434383802372),(950,4169459613798752854093),(951,13540387581146570522690),(952,123709689569413),(953,80273342496832),(954,1031443075212312709),(955,1134987379439861884),(956,1143994578694602878),(957,1080944183911415920),(958,963850593599782998),(959,1153058410315284705),(960,628948804112653380494432280628),(964,572025878461669447),(965,12081062043),(971,572025877991931983),(975,508960089911697440),(977,8855419053362740609158),(979,572010485164728385),(981,9335137994715808047252),(982,1035908187637710950),(983,2535563672762512274618840083185730),(984,1008886589873487968),(985,572025879535558743),(987,572025878663045180),(989,1139543211977056432),(991,1139534415213011092),(992,1080987620258488526),(993,1157557610486235262),(994,5152341178370925294362630842646726),(995,1121517267924459668),(996,1062976521022120100),(997,68725584339004),(998,1139543211977121997),(1000,1085493419378909320),(1002,9408924968811891458255),(1004,544992186539229222),(1009,810728206269186100),(1016,563017030409134125),(1023,9335065928322052685958),(1030,1153054009516753069),(1032,8389304385),(1036,2150098844208105591415719610859524),(1043,35735470219272),(1049,292768063793922070),(1051,1117012568181407864),(1053,8892362091552226476165),(1055,1139547061610004600),(1057,132505782591621),(1058,123154966773793),(1059,69827176546369),(1060,633901773896676373164203933900),(1062,8855473082259450224692),(1064,1116972980930379896),(1066,508960088569397265),(1067,572010485164728352),(1068,10134233173),(1074,968372886065676340),(1083,7114252373),(1091,32038969482772916761436166),(1098,499956188252192790),(1104,1139503072822354004),(1110,46733808074805),(1112,1947346557761475254684861759275012),(1114,6845816885),(1116,436899746557763616),(1123,563003285104599072),(1124,69827377741886),(1125,51682885672982),(1126,563009333223923780),(1127,34156065411130213231935494),(1128,123709488226454),(1129,5704745013),(1130,32040223973969267557703701),(1131,46732801212438),(1132,5838733332),(1133,572024230469492798),(1134,968356942006222961),(1135,9334710100518767632471),(1136,563012082741321796),(1137,1040450275608510611),(1138,4161183766),(1139,53332421566496),(1140,9076883578784056729766),(1141,9408839395470833500310),(1142,126456656355462),(1143,9002984002601855647877),(1144,972894631594729605),(1145,972891881876037797),(1146,8449559153044570308740),(1147,1144045712428294318),(1148,572014334193623110),(1149,8744711522236567945300),(1150,50583374045252),(1151,1157562001754161216),(1152,495453140528439366),(1153,977380083239649332),(1154,119305065365568),(1155,139102583545977),(1156,262472306053458114634320543810),(1157,77078356138423477673042082),(1158,1139547611097399511),(1159,1153058410315129045),(1160,631425893006363295082123821237),(1161,9445872513900143747260),(1162,981902929958592674),(1163,4464621033075656753200),(1164,1108012517094514854),(1165,1040450275608510614),(1166,69827377872990),(1167,572017632124526614),(1168,572019281996005438),(1169,972894630789054597),(1170,69820151979125755559075862),(1171,69827377872958),(1172,7674728292422779461664),(1173,75566940623001156505206939),(1174,122060287959175),(1175,69827176415297),(1176,69827377741889),(1177,1148541614467235975),(1178,1108009217821393103),(1179,8486529217774857560160),(1180,3557064724),(1181,139102583947432),(1182,1148554810553671895),(1183,136905640345652),(1184,68010121102126211715580016),(1185,9335034403677772824780),(1186,626466879072902621076550877348),(1187,262470492037476332793191841836),(1188,1148557009174143191),(1189,963886880570179636),(1190,53332153114644),(1191,118761014739080),(1192,1108004270019068039),(1193,76473782561672966145056988),(1194,69825498669118),(1195,572025878663061566),(1196,77380587521269540660576461),(1197,46733808001044),(1198,9445881507353825247392),(1199,140754200223957),(1200,9445818464105330745541),(1201,77379554463061318557016224),(1202,8523287566048020906046),(1203,9445881518900643610814),(1204,9445872500154771898583),(1205,4612122900578739322892),(1206,279807395833728110513388732462),(1207,1144031964371361887),(1208,563012082607030332),(1209,4026966036),(1210,117653516034101),(1211,14362001461),(1212,572019281593229374),(1213,972885278161862676),(1214,74357940935342691024781490),(1215,69827377725500),(1216,69823350849574),(1217,1085491219751551172),(1218,5192923331761572853452104809463828),(1219,125909249728676),(1220,6912925703),(1221,1085498367919390769),(1222,2271904730338006202848682145497134),(1223,69825498636353),(1224,1031448573777313925),(1225,9187478468785342161058),(1226,32039928803546090067722260),(1227,1144046262788145329),(1228,76171329727819428086251716),(1229,1139514621721690274),(1230,4026966052),(1231,67103426741923787264245910),(1232,37783101313563761207377956),(1233,119688268305298858082418720),(1234,1139544861513105613),(1235,69823350833184),(1236,76473634987712128386293907),(1237,4161183782),(1238,9408961006405741690977),(1239,9371945884229978734734),(1240,896276805966422114),(1241,131948576833584),(1242,69827377856604),(1243,69823350874150),(1244,76473634987712128990462130),(1245,140203236540623),(1246,53332622934081),(1247,563003286044188737),(1248,563000536660975669),(1249,129757741752484),(1250,68723839246356),(1251,68725181521973),(1252,69218973125743050730143876),(1253,1153054011731607725),(1254,1121527164602982598),(1255,609133602681357481412095959123),(1256,8855464092651978825812),(1257,53330676531260),(1258,563003284097843253),(1259,14831755346),(1260,140754200477909),(1261,562985691710398496),(1262,127002116546622),(1263,1144032512986611838),(1264,136903425425460),(1265,32038969482773466383122454),(1266,77380550699847784177729740),(1267,11879637126),(1268,1148555905367113890),(1269,382843355278901268),(1270,562985691106377760),(1271,12818505781),(1272,69825498636358),(1273,136903761657940),(1274,1139543212245418148),(1275,114905475416096),(1276,130300517498972),(1277,73752924623181822760534108),(1278,3557081110),(1279,5839142982),(1280,5839167558),(1281,74357940935341591244529842),(1282,10133700628),(1283,563017029805252677),(1284,81919790981188),(1285,16912310364),(1286,5704687652),(1287,1004420926484234292),(1288,1148557009375387855),(1289,810740300292784213),(1290,67103352950434545338974260),(1291,37783101313563761207640132),(1292,68725651431484),(1293,563000536661000252),(1294,1157562001888608368),(1295,1076479072627450006),(1296,9076838540037124849815),(1297,1117016417612955768),(1298,69825297104947),(1299,16711589952),(1300,17614360195764928003663795611616059396),(1301,53332622876704),(1302,6510329948),(1303,6510329941),(1304,563003285574426677),(1305,572025879736918108),(1306,9408965512754617868478),(1307,1148553160883396798),(1308,65289927250953361666334772),(1309,122602056810528),(1310,8523409190731657134287),(1311,68727060570129),(1312,5704785973),(1313,69824558932006),(1314,12818104342),(1315,69825498456124),(1316,47834460635158),(1317,1031448024491663570),(1318,9408979020804250837154),(1319,1108016365720846423),(1320,69827377766453),(1321,68725651243059),(1322,563000534983155732),(1323,68725986828341),(1324,1148553160883421371),(1325,125909249466501),(1326,8389304373),(1327,9076811516241478590614),(1328,15101255815),(1329,8449568166842706763911),(1330,311992929939422362203222278210),(1331,68726725247027),(1332,1099004218327728237),(1333,9002984003701568995476),(1334,8389140528),(1335,491573),(1336,69827377668156),(1337,69827377668149),(1338,4058752127208035762198),(1339,8389320789),(1340,572024230469492830),(1341,69827377872961),(1342,1121523316177813670),(1343,8154433765863354073140),(1344,75263823593770421912248452),(1345,2787925302296982284059550938786404027631575174),(1346,9076770979995400183955),(1347,9445881521099733999806),(1348,495453140528439334),(1349,117654724190272),(1350,314470321470415540720478142508),(1351,53330676531248),(1352,1139533859148005463),(1353,9445872500154570481824),(1354,135255433986211),(1355,8302039254097393516596),(1356,9039904516195934159002),(1357,292768064733552672),(1358,15503482966),(1359,1108012517093875847),(1360,1085491219751534728),(1361,4685950429613471047702),(1362,1153054011731746992),(1363,132506654630014),(1364,9408852906269715513494),(1365,127008761372838),(1366,1153054011597529264),(1367,68726725189692),(1368,1040450275138142343),(1369,9408852906269715611798),(1370,4686017992406793510960),(1371,1121523315238346888),(1372,1071978770998018193),(1373,1085491219751551112),(1374,14228299911),(1375,633902378211994207992644591822),(1376,1099010815599329485),(1377,68725315903541),(1378,9408843898519966613556),(1379,8892371098751481217159),(1380,633902378211998707192077582498),(1381,1135033556780195901),(1382,1080990369707925609),(1383,9187577559523090243800),(1384,77380144799411771899838671),(1385,572019281996062790),(1386,631425893449098665299034153170),(1387,1098996520874180756),(1388,6493974569610130817105),(1389,1747442840008957956),(1390,4612172464368527310884),(1391,6510256196),(1392,1148557009375371469),(1393,69826370871355),(1394,1148557007630540963),(1395,218257487486980),(1396,123314603042287727034376258),(1397,69826370871318),(1398,9408947497255321641123),(1399,35738289086496),(1400,307042076661112988414421516332),(1401,792726454291169289),(1402,5838979091),(1403,507923),(1404,81919321194564),(1405,69825498669088),(1406,9408924972110560551062),(1407,631425893670518139329705582754),(1408,47833453936662),(1410,1139531666433941652),(1411,1148540514956050595),(1412,56629211316271),(1413,8389402718),(1414,77380661434362020106969276),(1415,1148536666665402575),(1416,1139529467276443853),(1417,77078356169944826304176248),(1418,1148557009375502524),(1419,1117015317564457080),(1420,222655533981702),(1421,1121523316177952936),(1422,544994935452770340),(1424,8523227183),(1425,2271899776764091374508365482336317),(1426,1144034165945630846),(1427,1013430876934627488),(1428,77078171670978891816689784),(1430,4169450606599095320655),(1432,9335137994716412084412),(1433,563003285440167968),(1434,16912310332),(1435,572025879736918076),(1437,8389484636),(1438,2150190453584585924434242635448324),(1439,9335065929974743187604),(1440,972895730905170070),(1441,68725651284027),(1442,8389361723),(1443,9408965508355497582782),(1444,1117010915222388856),(1445,69827176046639),(1446,1121523315976626344),(1447,1139543212245418147),(1448,307042983687519092713074475052),(1449,468429893160902701),(1450,127008492937429),(1451,2150170653798176453410861072367660),(1453,1108007568553975958),(1455,18777455061154226417482989511427604516),(1456,140200551743650),(1458,563000535318634528),(1459,9408979020803177095330),(1460,122609975935040),(1461,633902378470248625024578281678),(1463,9445818456959310561487),(1464,3837386691975785865248),(1466,1135029716073300092),(1468,486445941273698372),(1469,468429892825489444),(1471,8523702366),(1472,69825297129531),(1474,9408979023553701355727),(1476,1148550411634622679),(1477,1085476375001964680),(1478,8523726907),(1479,572024229395554336),(1480,563007134804353069),(1481,572025876515348512),(1482,4612172464368527114300),(1483,108312969494662),(1486,631425591586668718407550746814),(1487,127008023158934),(1488,76170185763930494244798588),(1489,563005484933161020),(1490,972895727079120967),(1492,58830852235332),(1493,1148557009375502556),(1494,623995532539951399431013286036),(1495,1153058410315161825),(1496,136348636741648),(1499,1116972981131706488),(1500,2271899778577775274351287710793772),(1501,277332120402588641210264829996),(1502,77380144857966262831538351),(1503,1148550411634647206),(1504,571992890025566240),(1505,1148557009375109293),(1506,981902380337037398),(1507,138553499295951),(1508,9408947493957323702462),(1509,563012080190726176),(1510,50583642480708),(1511,9335151509363249086651),(1512,74961370777932934717407352),(1513,468430992672694351),(1514,1040450275608494216),(1515,1117025213370474616),(1516,68726725271643),(1517,35738154803217),(1518,454892702778163205),(1520,77380661402831873436385442),(1522,68727664812097),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1525,12913288357382778961998),(1526,1004420928631717972),(1528,118761685901447),(1529,122609976574016),(1531,563003286044188704),(1533,436895898266763281),(1535,6308946005),(1536,8523395679381877997718),(1538,7859209291242790887558),(1539,118211795656837),(1540,972891882479747205),(1541,118761014304901),(1544,1108004270019068111),(1545,972891882010058887),(1546,8412688191692588777604),(1547,42041825443638678169279933591151755396),(1548,9076838540037124849798),(1549,72543814291113554859917448),(1550,15436906723),(1551,118761216065669),(1552,8412688191693260423366),(1555,5839044627),(1556,1153058410180960472),(1557,130857387614374),(1558,1040455223477985427),(1559,77078356151939224693342370),(1561,9445881521099734130863),(1562,1148554810553671896),(1563,1144046262788169902),(1564,8389304402),(1565,1099008066954502340),(1566,130300517253180),(1567,3837386693622905561120),(1568,9335065929974743187652),(1570,1148538315999994054),(1571,32038674276312695781498884),(1572,1468220762757849127),(1573,88255422209552704338296836),(1574,55531511914501),(1575,5838635016),(1576,1148554810150936802),(1578,9445818456959444811989),(1579,37783101295547711215902773),(1580,69823350931488),(1581,8449491581454282342460),(1582,138549740183645),(1583,1080989266169765993),(1584,4169450606599229276177),(1585,62128917282833),(1586,118761685311583),(1590,1080990365681393769),(1591,9003096601389706944685),(1592,1099008066954502308),(1593,1121526065091354820),(1594,69827377725505),(1595,959366237707739270),(1596,1121527164602982497),(1597,1008927827197329615),(1598,1121523315238371524),(1600,9002984002601856114836),(1601,9003042553245705347282),(1604,508966138433806372),(1605,563003285842878496),(1607,9445818456959444770976),(1608,66498779337645340180627590),(1610,1031448024491663508),(1611,5704802357),(1612,140202699489448),(1613,9335178535360133562461),(1615,4362256404),(1616,6510272532),(1617,9003002018649834406021),(1618,9187469459386929922181),(1619,68726725238869),(1620,69827377856572),(1621,6509740052),(1622,77380661308244735987212496),(1623,6510313552),(1624,8744783630414852522182),(1625,3557031958),(1626,6509994006),(1627,53330676203540),(1628,572019279445360657),(1629,51682885287958),(1632,9335174021313602404500),(1633,563003285440045109),(1634,69827377668161),(1635,9445881516150320775343),(1636,9445881516150522241214),(1637,1031443076219043987),(1640,9445818456959444811991),(1641,8818579613909079687364),(1642,9371981942711529709673),(1644,5838782483),(1645,1148550411634393254),(1647,1031443076219551892),(1648,123709689569415),(1650,314468809833471633322033012780),(1651,4169459613797343174701),(1652,1040450275608395912),(1653,1153061708514320574),(1654,69823350849558),(1655,563000534513369133),(1656,69823350874134),(1657,8389042226),(1658,1076417492459208774),(1659,32038969451239472898433028),(1660,69827377766465),(1661,9076770979996205637767),(1663,1121518367436087431),(1666,9076798001593970114695),(1667,1121530463808921815),(1668,1139543212245663908),(1669,1010196855158174857030877593632),(1670,1153060609539760344),(1671,1153058410315161816),(1675,9445872513349314060436),(1677,633902378359608698477062373582),(1679,1099008066820260053),(1680,572025878663061569),(1681,69824827367477),(1682,139102651064525),(1684,1135039063399170237),(1685,563003285440069692),(1687,981897982156111924),(1689,311992929976338370547667230786),(1690,12483715221),(1691,131957436235919),(1692,47834259144711),(1693,1819512527936544812),(1695,121504558719036),(1696,68723839320096),(1699,508963937866604583),(1700,1139534415213011140),(1701,563017029805154349),(1702,125908511531156),(1704,999917878961578119),(1705,5132053817309163456364207484223657),(1706,626473226744648405331644784657),(1707,69826371084375),(1708,69826370846742),(1709,3763563672035219521540),(1710,2576128491667288936085707345477676),(1712,1022438075987951764),(1714,30830043577577798159613956),(1715,7896165820435117408342),(1716,262463237744553761983627837444),(1717,1148557009912471759),(1719,572019280922140734),(1721,1008926177124515936),(1722,119860593524904),(1723,262474421489161483201370275844),(1724,68725987065921),(1726,1135026966690889852),(1727,4686022496006420889679),(1729,119687567288493311217205314),(1730,8117526774614708363397),(1731,5838979125),(1732,1144038015041675390),(1734,1085491219550224520),(1735,1013428676568686728),(1736,32040297760945562395926534),(1738,68725584339012),(1739,53332018855968),(1740,46732801130504),(1742,309519165997544756919495245870),(1743,572025879736934465),(1744,107761266991175),(1745,572018181947047958),(1746,9003096601389706879145),(1748,1085493417432424617),(1749,6308945958),(1750,62126769430560),(1751,616566079173800146065191190732),(1752,9999712309),(1753,95668787273879),(1755,572010484829044758),(1756,2150170653798360943369593620054020),(1757,1153061708514443439),(1758,572025879736934494),(1759,279808000370424893023302664236),(1760,5839044670),(1761,609133602681357503401523060756),(1762,562985691710447648),(1763,6308946002),(1764,2576128490155799620174094575067180),(1765,1315079681447600149),(1767,4362584112),(1768,53330676514864),(1770,563005484933021741),(1772,2150158270771006118243477641109550),(1775,563012080190865453),(1776,468430992873914404),(1777,9445746397716005167311),(1778,262460819450183652363227676676),(1779,8486258948470364422209),(1780,1085469776657326242),(1781,72844643581776435227148424),(1782,1324114369768120326),(1783,5132046384833039917103665514881186),(1784,1842018981268070406),(1785,4685981960860726730799),(1786,1315106072478261252),(1787,69827176546411),(1788,9335137994716412084388),(1789,2150175607069896720337864199553028),(1791,30830818516475327010717700),(1792,563003285440184340),(1793,69825498636373),(1794,495453140528414767),(1795,508963939410526255),(1796,382851049645481989),(1797,30830043577577798159638532),(1798,1148554810553540824),(1799,140204713124065),(1800,572013234078015492),(1801,139103590178928),(1803,132506520756388),(1804,9408956494009484279928),(1805,609139345632452554493869236386),(1807,8486475169086804394118),(1809,129757741392005),(1810,76171329727819427079618756),(1811,135805055565988),(1812,508960090381361169),(1813,11207589910),(1814,2535563671855448907461402672087084),(1815,5192893614550836907584111668412592),(1818,9335169517714511872120),(1819,4169450606599229415441),(1821,16710631476),(1823,74958714018894319236644896),(1825,572019281996005441),(1826,139104932913377),(1829,10805239828),(1830,8855464099249048592480),(1835,1144013269855035477),(1838,9445872500154771898576),(1839,382843355815747604),(1840,936862535100989575),(1842,9187577550725990121598),(1844,252569087675446006927650267140),(1845,1035953269560516713),(1846,124809201172684),(1849,51683154124822),(1850,633901773675297423283573186764),(1852,1139532216055480488),(1855,8449626720235536687237),(1858,9335065932723455115348),(1859,508963937866588197),(1860,9335169515514951745656),(1862,1031448573777354885),(1863,1819512527936528430),(1866,127002116546625),(1868,35737685041172),(1870,56080931921940),(1871,127002116628567),(1873,292763115857379348),(1875,98966181159044),(1876,9445872508401511735444),(1877,69825095983126),(1878,950348591616016389),(1880,1076480171736342663),(1881,1139531116745236676),(1882,5838905376),(1883,6510272565),(1884,9335088418829647085673),(1889,9445872508951536099516),(1890,3557031944),(1891,53330676457494),(1894,77380661420846272550281435),(1898,9335061429123894853728),(1900,9445746397716005167309),(1901,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0e42980691061 0x1a0258fc40712f9 0xaa440d4681880e 0x2cbe3278c6e9657) (w 0x264629f899105e1 0x6143bdc1070ef5 0x1f3a0c2c64f1322 0x100c4dc499181d6)) (q (w 0x2ce603487e69373 0xc4632683110a71 0x2d66434804910f5 0x2d761ff83090851) (w 0x2d8e24e84a31ae9 0x1a440f98381128d 0x2d945a182e505be 0xc7c2f98dec96db))) (q (q (w 0xb7c15289e2863f 0x2dce06980708be7 0x2a9e0758aa70f9d 0xf9c36a82bb0a25) (w 0x2c3c07587cf09aa 0x274a5bbc44f07fa 0x2ddc3de8b7d8552 0x25725bbcae50fae)) (q (w 0x1ea415f82df0282 0xaa407587cf0daa 0x2df43de83e708b2 0x2ddc3dc88df0fae) (w 0x540078019057e 0x237e3d480eb0f9e 0x25763d482bf0dbd 0x384a5bbc0eb1d71)))) (q (q (q (w 0x26141bc4b7d81d6 0x59c2f889b907e2 0x1df407587cf02d2 0x6400780150092) (w 0x192c23a87a482cf 0x1df432d8a1102ce 0x12433b80d50d9a 0x237c3da895d0fae)) (q (w 0x1f3c00a800f0032 0x2402075c7a901d6 0x9a20b3c7d90b96 0x1b220b4c2671bda) (w 0x11d6334861519ea 0xa9c16e81d70d15 0x23240ff891c85bb 0x127425188368b97))) (q (q (w 0x1f3e07d826a8cd3 0x20fa3eccb4f1321 0x18fc305483f8c7e 0x237e2528e848c17) (w 0x8224aec4a51da9 0x1b4430242098a8a 0x13de26784f68c0b 0x3b624c2c6471349)) (q (w 0x116411549a58946 0x26e632a855e8457 0xada14ec4030539 0x1b6468b42b782aa) (w 0x1e22e8006969f 0x1622232c45308c9 0x139417045898c7e 0x9de5be827685c3))))) (q (q (q (q (w 0x952019c6430065 0x18a420d42558c82 0x166e2ba859a8837 0x2eea18fc04b063d) (w 0xde44a04b838aee 0x20ce16288329283 0x268a123c571048d 0x19543e249a39676)) (q (w 0x1162b680448f8b 0x2db233ac14b0ce9 0x2b41ad4b6d9676 0x15bc4534285850a) (w 0x2cec46a4b87917a 0x11ca46ac40f0822 0x2c8c5e64473860e 0xd5c24287cb194e))) (q (q (w 0x19f476647cb87e6 0x22cc43b4b238daa 0x29de53b88778092 0x2f3259dc2a717b5) (w 0x121465387cb0a52 0x25844f247cb881a 0x27a4101856092c3 0xf02101c6590c66)) (q (w 0x19ac2a0456187b6 0xc1c4a0454186ca 0x17ac23282ef0812 0x19b4231868c9733) (w 0x1b3c1bb820e9737 0x12442f4ba789aa 0x74e0e985309767 0xb1c4d3821d13c5)))) (q (q (q (w 0x206c53b881c8a63 0x2eee187853e976b 0x246632e85231231 0x3ec4ff818b086d) (w 0x2f362a48dfe8317 0x21825efc54913fd 0x17d25f1c04900d2 0x119c4844bef8b36)) (q (w 0x1e261d2878897eb 0x47e08f812112fd 0x4861d183a11239 0x17a21d1c8a10fed) (w 0x2ab41de85b7037a 0x363400381af13ca 0x8ac1f3845b1852 0x1e487862f0c86))) (q (q (w 0x2aca450c1350d85 0x3e42584bf9826a 0x2ff622a86570516 0x24fc601c3551059) (w 0x30360a68cb8927f 0x9b44098aef1059 0x20b416381450fee 0x194c49f877e9027)) (q (w 0x1dfe40988c50da6 0x204e1a383911841 0x30622f86d30181 0x8e4057828115ed) (w 0x312c38886ef0dd6 0x37845bc802903b6 0x127452540af8a42 0x53c3cd428187fe)))))) (q (q (q (q (q (w 0x2bbe2a6891e927f 0x303e07d88f9097a 0xc7a611ce69021d 0x336457a8a490a92) (w 0x1b0a07ec40d01fa 0x96a612c67d09c6 0x30c637886f71b06 0x19d2621c14105c9)) (q (w 0x444033822512f2 0x1bbc37a8b190e5e 0x269c4aa8b211d1e 0xa5415280f701e6) (w 0xb1c0a88a471546 0x25e600188b30ceb 0x1a2233ac0030ce9 0x2b8c3a04c53891e))) (q (q (w 0x31a62b68b7898cf 0x12dc1b28ae9118d 0x32a2463cd0b0976 0x172a2cac59516a6) (w 0x1b5462a45cb897a 0x2b6e3928ada98d7 0x2cca609c32b1825 0x177c5744b3382a2)) (q (w 0x203469745df8b0e 0x33ac5648c25045a 0x31be32987a50da2 0x2f2c63fc72d118d) (w 0xb041628c6f101e 0x1f746908815057e 0xf40a88bf7096a 0x32163fe880b0ff6)))) (q (q (q (w 0x31fa643c217151d 0x321c0a88dc51bbe 0x202c3fe803d0ff6 0x43c02187ce98ff) (w 0x85c6f24c8781f6 0x43c6e282e30442 0x3ec4058c870046 0xb7c01e87fb054e)) (q (w 0x321e3fd81450ff6 0x323670682c71029 0x3232649c6410ff6 0x15ac20688010c86) (w 0x202422f8c93100e 0x3832646cc870ff6 0x205426e86d312ce 0xafc3fd845f058e))) (q (q (w 0x259e6468655190e 0x12d428b81411a81 0x30d440a82c71262 0x1fec01e864308b6) (w 0x321e4b3880f0dba 0x3ec1f98bdf04d5 0x7346c84bdf858e 0xb1c07d826b0096)) (q (w 0x2f7c49884c10986 0x202c206803d0cd6 0x20041f984390ff6 0x20025efc0fb190e) (w 0x2ab2646cc871402 0x2aec6588c93835e 0x1b7422f8baf07ce 0xc5c6438967101e))))) (q (q (q (q (w 0x2f7c40a8c8d0ca6 0x276425849678fba 0x195c01e868506e2 0x115436e8a970a26) (w 0x20525efc9671006 0x34bc237897f1142 0x11f41548bfd17be 0x1a1454b85170a26)) (q (w 0x115432b87fb007a 0x145e36e89671006 0xe441cb8c931541 0x228426b85129143) (w 0x200c28b86dd08aa 0x1904683451792ce 0x145e28b87dc9143 0x341c312813108f5))) (q (q (w 0x2a5c3a880f90806 0x145c1f2807b0ab6 0x200c22a86570dba 0x2cdc40a413192ce) (w 0x195c5d788070eb2 0x259c401803d0552 0x145e098880f0ff6 0x11122adc3310e55)) (q (w 0x2134423475190ca 0x1b4c40a866b0f02 0x200c098880f0a2e 0x4c63fd803d12ce) (w 0x2ec18e80ed0735 0x100c2f5899308f6 0xc3c03a835081db 0x3b403d88650737)))) (q (q (q (w 0xca448a87030cfa 0x1b9456287fb0f4a 0x17ac32b86410cce 0x3b6098803d0d0a) (w 0x18dc4cc830f1429 0x1b9456280ed0882 0xf434285eb0cce 0x3b609886570c82)) (q (w 0xd1c0d6838d0a79 0xe6a0d6c307129e 0x21941c6ce23071a 0xc74202843d01da) (w 0x3b40d68329071a 0x1a1432086670dca 0x195c09887fb007a 0x101422240ed8bd6))) (q (q (w 0x30221c6c865063a 0x283c1c6439b80ea 0x1fec18b832915a6 0x1b94333438d8cae) (w 0x110c22384e90c52 0xe34404443d8cae 0xe36432843d064e 0x4c401e86850736)) (q (w 0x10f607688070bd6 0x4c401e86850719 0x3b4403838d8bd6 0x20242b58c608a2f) (w 0x88428b8075156e 0x201421e83e30f0a 0x201c2c387fb0262 0x18f221ec03d01da))))))) (q (q (q (q (q (q (w 0x1ec23d878b0cc6 0x205433e84030cae 0x2de203dc80915a6 0x346c03d835105f2) (w 0x2b4c40a8ac50cfa 0x24544048c1d0ad6 0x1e9418b8321064e 0x3b440385870bd6)) (q (w 0x1ee03a843d007a 0x1b9228bc8e10079 0x18dc3338441158a 0x4c401e86850c4e) (w 0x311400846278cae 0x189c34987c50bb6 0xbe418685171012 0x201403a807b069a))) (q (q (w 0x3b440385eb0262 0x3b4403838d087a 0x111425a893080f7 0x1fec01e881510ca) (w 0xca43f184050cae 0x3b4274875081db 0x195c19487e3080a 0x6bc1f0866081db)) (q (w 0x19041bb8c15158a 0x195c3688c3513b2 0x19ac51c892e871b 0xf4076838d102a) (w 0x3b603d880f0ff6 0x201401e8cf90ff5 0x210c1cd438d8262 0x5e46f5439b8022)))) (q (q (q (w 0x1b0c16888ed16c2 0x18a4587839b09be 0x1b443028c350c4a 0x2c03a838d102a) (w 0x1e9403d880f01da 0x261a03dc7dd0cae 0x3b631b88f50062 0x31c0318a7f0849)) (q (w 0x1fec0a88cb7021e 0x200c07d8131100a 0x2f2c39642d180f6 0xb4617c82d0871b) (w 0xb44400848b1295 0x1ec0988805007a 0xb04162838c85a3 0x202c40788c718fe))) (q (q (w 0x1ec401803d0ffa 0x1fec098880502a2 0xe6e24588fc871b 0x205461a86431002) (w 0x4c440287fb1a42 0xe34168807b1006 0x30c495407b807a 0xb462d3860c8187)) (q (w 0x1fea1c6c4bd17ed 0x4c4402803d137e 0x10f603d865f1206 0x380228bc1510f3d) (w 0xfcc28b83651be2 0xafc3e74517896e 0x12d428b880f18de 0xc6c18c8549087a))))) (q (q (q (q (w 0x10341c688150ffa 0x200c0a8880b0fba 0x201403d890308ae 0xf432f87fb0262) (w 0x197c48183f313fe 0xc6e03d84571006 0x4c44028c8518fd 0x115c401865f1206)) (q (w 0x12d44d6438d80f6 0x34844de880f102a 0xf424587fb071a 0x197c4818131100a) (w 0x202403d84571006 0x2ac654403d8636 0x2ae2498cae80f7 0x13fa098c6770dd1))) (q (q (w 0x124c154831b96da 0x10f60118d76871b 0x123c27c83810d11 0xfac03b870889f3) (w 0x152601583028a2f 0x169e3908c0f1975 0x9c2313c14b0719 0xdc455f403d807a)) (q (w 0x198606a8c9e84e3 0x198e07d8da31b55 0x26608680990215 0x1ba624f84a71789) (w 0xd32384c383140d 0x3945d0475180be 0xa7413d80168f03 0xa760158ada84f7)))) (q (q (q (w 0x21aa3c2c523165d 0x1b6c4ac479f891a 0x1f3e0348bb28f4b 0x1f764a382171771) (w 0x194429a8ca30ee5 0x21f443b886a8fc7 0x1ff626f82708ff7 0x200611980d30499)) (q (w 0x258c04180531541 0x29843bd480387ce 0x201e1cc8ae6900b 0x644100cb210401) (w 0x171e16681f90b8e 0x2026034804910cd 0x1c0a405ca7710cd 0x7f2407c65b09be))) (q (q (w 0x40446841fd8946 0xc961928346902b 0x9c1be80f71b71 0x13fc08883f707ea) (w 0x1bb456f8a2b0216 0x1bb60a3848d01aa 0xbea426c3a109fd 0x124c52942fb8d1e)) (q (w 0x22f2347ccf3055e 0xbc1a848099012 0x23f61578ca890cb 0x1f92481c0d30079) (w 0x29dc436492b94ee 0x29dc3dc492f90fe 0xbc41a3494b8f6a 0x258e07c837892b3)))))) (q (q (q (q (q (w 0x21820fec45903f9 0x112a4b3c87314ee 0xbc1b74a07922a 0x28565f18872941f) (w 0x21c251cca9110dd 0xe142ab4a538f9e 0x6a1c2cb1d1bc2 0x115c67445578d02)) (q (w 0x1b6422a89688d03 0x2a5e36987e894ff 0x21ba55fc77f1119 0x9b401e4ac58092) (w 0x110c31b8a20965f 0x288619684d3147a 0x231a51ec2a70e59 0xc9c3e246f78dee))) (q (q (w 0x161c4d047c588ae 0x2cde31b891a9343 0x21fa5b6c9c710ed 0x30da5d0c26d1cae) (w 0x1445d7c34f0c02 0x148c53e816d041a 0x2e865d087f89767 0x20ba5dccb9b0719)) (q (w 0x28762f58a1d1986 0x246c0a880f111ad 0x28743e28637105e 0x115c136803d0816) (w 0x330c4624a1d9742 0x2874614882f0c7e 0x2e8422b826d007a 0x1bc6168778943b)))) (q (q (q (w 0x10246c48c1f069e 0xc9c22b8a1d111e 0x2eba50ec7f91742 0x2c6c48c824f032e) (w 0xc9c50e82091a1e 0x82632a8ba108ae 0x2e7c340830d13bd 0x2c9250ec20910da)) (q (w 0xef42138c8108da 0x69c3bc80ef150a 0xc9c50e806f00ea 0x19543218b5507fa) (w 0x826104886d08ba 0x2876182838b068d 0x21fc1898cf31189 0x9b401e82330412))) (q (q (w 0x8fc072825c8413 0x1094073826e8627 0x82610487f8950b 0xec225bc4b71ce5) (w 0x285a592c32d09ce 0x11442114a178b0e 0xf25d0c64307fa 0x1cb25d7c26d1d6e)) (q (w 0x54400188c70bc6 0x231e1608dc48bc7 0x1f722f1c1510bc6 0x1a445a185870b1a) (w 0x3ac41a7458d843a 0x2f7e1a680ef0fbb 0x3c45f1c18d1801 0x21725feccf1136e))))) (q (q (q (q (w 0xc744a14ac5958a 0x129400880170036 0x14b44d0431d894e 0x2ac2296c587172a) (w 0x2cdc5a64ab1953e 0x1b2c1074c0988ae 0x1fa451787e4981f 0xc9c31b8441096a)) (q (w 0x1b6432a826d169a 0x9b449d86451852 0x3640668c2298c3 0xfcc71d81510822) (w 0x1f9407d85450916 0x9b43f3803d04da 0x308e01e8c610ff6 0x1f9a5d9cbb31399))) (q (q (w 0x1dc460f4c6f84da 0x1f7c66287e48ee3 0x31843fd826d18ff 0x3082642c209007a) (w 0x2a5c6424bb39766 0x1914614826d1846 0x26fc3f24a97807a 0x12d463087df0fee)) (q (w 0x9b45a686370882 0x2924dfc655064e 0x8464cb85e70422 0x36cc4f3820b0149) (w 0x13c03c821101de 0x31f41a78bb3072a 0x288428385090ee2 0x1fa456781950812)))) (q (q (q (w 0x302431b8441137e 0x9b454b8b4d064e 0xf432a86451852 0x84626b8b54814b) (w 0x14d43bd8569002d 0x8ac28185070a12 0x14444d7439591e2 0x1440cd8057069e)) (q (w 0x1f7a02bc32b00b6 0x16e40cdc66b108e 0xcac02b80ef0a0f 0x3834104826d072a) (w 0x2945678e450efe 0x15e01e86451852 0x1dec29a849d0035 0x19141158acf00ae))) (q (q (w 0x15e01e80a511e2 0x3bc1e0808d0339 0x1e429a85030a0e 0x1dfc614826d0ef6) (w 0x38341048acf1c8a 0xc8c1ea834f0c8a 0x23628783be80f3 0x42407d8a7b1039)) (q (w 0x109c28a80c70282 0x3bc2dc83bd011a 0x18c03c804f00a2 0x15c1ea8323069e) (w 0x39143bf8c2911e2 0x8443228e0d0412 0xbd202bc03d014a 0x1954558803301ce)))))))) (q (q (q (q (q (q (q (w 0x94a03cc4010c6e 0x2361ef83d519c2 0x5b425183230021 0x234558807905ea) (w 0x15c31b83ff0802 0x191432a8acf1322 0x15e052803d04da 0x1af435d80930279)) (q (w 0x302c372815718a2 0x41419180110952 0x30a413682f502da 0xff41ff86370c8a) (w 0xd3203cc9910802 0x36ba084c32b153e 0x3b6a09ec3e10c02 0x24c4d7419d8022))) (q (q (w 0x1df2039c07302ae 0x1cc3bb87731a42 0x82408286930ba6 0x2afc63a881e80e7) (w 0x4f41a880730127 0x182c368820909da 0x4240b680790646 0xffc1fe84010832)) (q (w 0x1914614826d0c6e 0x2a9a039c47d0caa 0x1e63d8877d13e2 0xc5c214817d180a) (w 0xc5c03c82f2827b 0x1b2415f8b0080f3 0x3c432a8db70412 0x1be43f4826d0fce)))) (q (q (q (w 0x11b423784710ab2 0x1e411f801b163e 0xc9c195813d060a 0x191413683170646) (w 0x4f603988f10caa 0x3022108c26d0fd1 0x94e13687e70202 0x1fca1cac2a90fed)) (q (w 0x178a1dfc7ef0d3e 0x1fbc3f987f71796 0x215c10486cb02a2 0x215c104860502a2) (w 0x11f43228c2902a2 0x8441298a2704da 0x10664fb834e84a7 0x1462ed80ef00a2))) (q (q (w 0xd3c0ab804d0271 0x11c427f83c31826 0x144640801708da 0x55e23e8e9f0412) (w 0xd341c5806d07dd 0x13c20c406d868e 0x144036842102ae 0x3a7c10486050ef6)) (q (w 0x1cc478847d0c8a 0x29402b8253027a 0x1f743404051807a 0x33ec027846d01de) (w 0x1f9c3ad8c0916aa 0x1b632a88f104da 0x1cc036814700a1 0x29402b8253027a))))) (q (q (q (q (w 0xf413687e9007a 0x16c5ef405180ae 0xc34542405b809e 0xffc758855e80db) (w 0x1ce21384250c6e 0x32843f383fd12a1 0x19141368073018e 0x32843f340738caa)) (q (w 0x13c0638c0904da 0x9b4039834f0066 0xbdc0b640338422 0x9b403685350066) (w 0xc9c19580788067 0x14429a806d0066 0xf413680a500ae 0x1fcc2f187f68067))) (q (q (w 0x1f7a028c7ef0fce 0xaa440e4057872a 0x6c00b87a280db 0x206c024881c80e7) (w 0x4f659787e8814b 0x55e40f84551039 0x4f6019845f0279 0x6720b6caf70de1)) (q (w 0x33e440e419d802e 0x11744f0421190fa 0x115c3f342538066 0x12413680330833) (w 0x13b6129803d08df 0xf2281c4570ff5 0x141e019845718de 0x2ebc25a89ad0fe5)))) (q (q (q (w 0x122c70189bd0412 0x94c20584ed0a06 0x94e283813d0066 0x115c40e8baf0279) (w 0x94c3ef82530066 0x5445e5805084a7 0x94c34285eb0fbe 0xf4136842f027a)) (q (w 0x115c42d40518a0e 0x11bc281425388ba 0x144019803d0816 0x4f45d789f280a3) (w 0xce019805104a6 0xca028c45d0a05 0x91421a881d1482 0x94c22b813d8066))) (q (q (w 0x94e0198245086a 0x30ba237c36d1301 0x3432276c4d90dd2 0x12a4039450384a6) (w 0xd5401945078942 0x264c5888bf28a13 0xff42848b250a0e 0x2644122843512ee)) (q (w 0x142601982530c16 0xcc28483551035 0x14461aa88fe8a13 0x287c53e80f11c55) (w 0x94c0198233065a 0x182c1468c790bc2 0x7bc06f432d84a6 0x26ac2a2818d06da)))))) (q (q (q (q (q (w 0x1a9c46b829301ee 0x20740a882c71d32 0xa34104832d10ea 0x10d411986550a46) (w 0x36c129860b048a 0x142206fc5090066 0x2cdc3e2413d827a 0x37c20582530c16)) (q (w 0x1b2c46b80f1027a 0x142401981510a06 0x2fcc03a894e83df 0xccc22081010ef6) (w 0xc9c31b826f088e 0xcc12286550f8a 0x142420582530c16 0xa340f7813d01be))) (q (q (w 0x1a1428840df84a6 0xcc129863f1852 0x311403940df81be 0xd3c30083b5186e) (w 0x24640d6824f032e 0x11dc1938b1b00d6 0x30c256847a827b 0x2664039830b080e)) (q (w 0x26ec09e80df0caa 0x148c62886bb0d6e 0x9bc320824f050a 0x2644019824508ee) (w 0xc1c0b08c728187 0x914137824f0186 0x11dc06f86e50066 0x11dc2998c728187)))) (q (q (q (w 0xcc122826f049e 0xcdc30089cc835b 0x906120855683df 0xd3c03c80191c36) (w 0x36940d681ef1562 0x1d3c137824f015a 0x11dc09e80c308e6 0x91432a86410a46)) (q (w 0x3a7c10840ad8066 0x37c213847d0126 0x842061c6050412 0x5142c7413d9942) (w 0x4f455f881f035b 0x37c19380c3018e 0x30e3028209080e 0x15940d38601069d))) (q (q (w 0x91413780c31372 0x30e32a8c290066 0x7b404e809b0271 0x306c3c580bd0572) (w 0x69404386b9069e 0x306435d81a1034e 0x9144dc85650bde 0x30a432a80df0066)) (q (w 0x21e06184070026 0x2afa04dccf310f9 0x9bc04d8baf19e6 0x37c0198233048a) (w 0x30c2d88087064e 0x3405680df062a 0x3600d86550482 0x7d42148d35163d))))) (q (q (q (q (w 0x207a043c4070caa 0x26e42e886f16da 0x27640e8cc310b5 0x37c01987fb175e) (w 0x2aac0d386808187 0x26e061809a827b 0xcc122826f027a 0x90400680870187)) (q (w 0x3292006c6550036 0xca043c3ff12fa 0xc9c622413d8136 0x180461041a1827a) (w 0xc9c04d41a59372 0x440d086e5034a 0x2b406f80c3062a 0xcc122826f1852))) (q (q (w 0x6c404f813a8137 0x27e300855d07de 0x314434980930411 0x11f42368037013e) (w 0x10a43c58243050e 0x21c1a883ff03ea 0x1e403a8011061a 0x37c193832b020a)) (q (w 0x914137800d1852 0x1e604d86550066 0x6640d3892306b5 0x26c03c8a950aca) (w 0xcc122800d04de 0x2ac460c400d8caa 0x1d3c4dd86e480f3 0x37c32a8c29001a)))) (q (q (q (w 0x2c18a8108801b 0x30640d38564810f 0x2b40068643010e 0x138422040938caa) (w 0x24c60a8011027a 0x26e461083b51832 0x3432180870c52 0x2172043c655015a)) (q (w 0x1f92049c86f1402 0x1fec0498a31027a 0xcc18b832701be 0xc9c3fd8093013a) (w 0x343218087062e 0x21ba006c0df0066 0x2ebc1374087813a 0x26e2708d728127))) (q (q (w 0x39b204ec6551821 0xc9c220809d09c2 0xca04ec6370caa 0x24c43e409f822e) (w 0x3404e809f157e 0x3606f8033048a 0xc9c049cbaf10f9 0x37c55f81f5143a)) (q (w 0x24a04ec00d060a 0x37c55f809d07fa 0xda431b88e28127 0x69c03a806f1556) (w 0x3404987fb156e 0x91413780df0fae 0x1dfa006c09f0066 0x3606f800d013e))))))) (q (q (q (q (q (q (w 0x99a049cd5b086d 0x10e421b83a5063e 0x3ec01982330a8a 0x117422f8086813b) (w 0x37c006805108ae 0x27413440518066 0xcc119805101f6 0x21745d787e48067)) (q (w 0x117c019805107e6 0x336a006c00d08ba 0xa8c62c4033831a 0x21e065810a80a3) (w 0x2a1a04ec2af0d15 0x117c61a862513de 0x1b4c329826d007a 0x18a45fc86c2813f))) (q (q (w 0x13540ca8c8f0c4a 0x194c277881d02ae 0x240c12540ad8da6 0x383c3bf80ad0546) (w 0x9b401e8233013e 0x216c4e3881c813f 0x27c3ac8b6d015b 0x194c136803d121e)) (q (w 0x117c146877f0da6 0xafc0a689da8187 0x30c0608a870f1a 0xa343bf8e0d0c4a) (w 0x243c136803d08be 0x206a061c6d30ca6 0x243c05680c31586 0x1d64329826d007a)))) (q (q (q (w 0xa343bf86d3013e 0xb843ab409f88be 0x2b626a85b31292 0x30e13681170079) (w 0x390c43940df8efe 0x12d440e887910fe 0x292c5888848820b 0x348c4364109894a)) (q (w 0x41402481091036 0xf4315862f0cae 0x1b6422f826d0cce 0x27c00680df0c7e) (w 0x2a9426d85e881bf 0x71c0418d8d035e 0x129421386a10612 0x2a842d18314820b))) (q (q (w 0x2c037895304c2 0xedc40183350a0a 0x18b431781051aa6 0x18fc48686670c56) (w 0x1b7422f826d001a 0x4ee2688016820b 0x2584309820711ed 0x2aec09d83070726)) (q (w 0x1b74006806f1542 0x37c08283e708be 0x134400d413b813e 0x17a41c981c505e2) (w 0x307c0d78aa5155a 0x4ec0418abb068e 0x341c1f3809f001a 0x4ee22f80df0dba))))) (q (q (q (q (w 0xef455d81af1549 0x117c09d813d876e 0x2ab209dc0df0dba 0x55e10381bd0b6e) (w 0xf9c61089e511ee 0xe4c26b8cd2832b 0x65447b8207155a 0x1b74082813b0c82)) (q (w 0xf9c22f800d013e 0x6bc550419581be 0x6861f3861112c2 0x17a410381951c5d) (w 0x4f409d86410342 0xf9c22f86dd001a 0x4ee04f80df020a 0x1f440d081570bd1))) (q (q (w 0x20c1db822b00de 0x27644af80070c5e 0x117c082813b0c86 0x37c36e809f001a) (w 0x27e36c81e8800f 0x37e20281010889 0x18fc36c86870149 0x41408b877e820b)) (q (w 0x416597835508be 0x23205fc63f017d 0xa0452583510802 0x3154039408d8616) (w 0x129404f89a51bc6 0x4140618abf0db2 0x1e22f800709de 0x30e08081030ee5)))) (q (q (q (w 0xf8418388f31c2d 0x1e0c51f87f2820b 0x9c209dc3e907ce 0x2a0c213413d8cb6) (w 0x55e33c84a10c92 0x9ac10b8193119d 0x1f840a8815b05c6 0x1fa43ef80f10fde)) (q (w 0x1fb436b87f30db2 0x6563fb86cb001a 0xcd20d0cb670079 0xdac73a405980b2) (w 0x320c42441a58942 0x6be0638ca0834f 0x1f943f787e10dd9 0x71e6778736837b))) (q (q (w 0x734344852911a9 0x2f3413441cd87e6 0x292401581cd0c32 0x10341cd894d01fa) (w 0x2c6439540fd8916 0xf541408d74839b 0x7a63fa8c5f07be 0x7b60c881930ab5)) (q (w 0x2b7c24688b91329 0x15020f7c7ef01aa 0x2e341bf84c3059a 0x19ac6ab891d124e) (w 0x1d6c29a818683eb 0x266401885ad0946 0xa2429183510a72 0x31b40f4864d0616)))))) (q (q (q (q (q (w 0x82622c87f518be 0x6ea108c1010885 0x1f84313407b80f6 0x90e15482e48377) (w 0xf140a88c8b0375 0x1fb400687f48377 0x94e0a887de849f 0xc5c19b87131201)) (q (w 0x19342918d1e84db 0x9c62c285870fd6 0x29c2142cc7704dd 0xae6342828780ae) (w 0x1e92170c68500ad 0x2ef4360431f87ca 0x1914509432d8bae 0x2f82199c48b127a))) (q (q (w 0xccc3f2433789d2 0xcce32b86d113b2 0x31c3ef89c50fed 0x114432183fd1902) (w 0xdac3db87e486d7 0xccc3fc87df0546 0x5f43ad436b8fee 0xff41828c0712a2)) (q (w 0xccc3fc865718fe 0x1fdc1b58419007a 0x2ccc3ef4333885e 0x1bea1b5c7f70fca) (w 0x44405880410042 0x3544b5812b0216 0x1fdc24587e100ae 0xdac1e787df02a2)))) (q (q (q (w 0x2c63f283330fe6 0xc145d0847d14a9 0xff464082e1018e 0x56a095c4510c86) (w 0x2a043ef82df09d2 0x544095803d01ce 0x11441fe8c8105c2 0x1fdc3d080b10c86)) (q (w 0x6bc3f340b18fbe 0x1b440e88ac88257 0x11e41df82bf1a76 0x12ec329874d00ae) (w 0x322c58584b512de 0x1e843f787e102a2 0xdec05887e70fbe 0x124c10f40b18fee))) (q (q (w 0x87e1518a5483a3 0xcce0e084e11ae9 0x203c6ba84e5133d 0x1f7c0a88a050f42) (w 0xdac15c87f886d7 0xdae06380b10fee 0xff432b83330515 0x31dc028803c8667)) (q (w 0x1f7c0a883330206 0x13a467f828480a3 0x1f9405880510ff2 0x10bc20c87f706d6) (w 0x10bc20c40518256 0x35d448a8b408257 0x35450287a10a4a 0x4ae058812b0cae))))) (q (q (q (q (w 0xcce6758c251ae9 0x4ae129812b0fc9 0x11b41b5c4e71ae9 0x245405e8b1e8737) (w 0xa2c67f83b10eb6 0xe6c32186570f42 0x1f1c6a6830d183a 0x2c4006812b0dce)) (q (w 0x215c3fc405180a2 0x4ae11f803c817b 0x276211fc48109f5 0xcca1cdc6530da2) (w 0x1f7c32986d10116 0x22e3f387f3017a 0x15c04581bb09fd 0x1443f38c5d04a6))) (q (q (w 0x22e3ef87f70162 0x2c62e18b4b0bf1 0x2f6459806910c5 0x294575854d0cc5) (w 0x218407d842f11f2 0x16e457541bb8092 0x28e436d83e70c12 0x29407d842f131e)) (q (w 0x15bc2b6886711f6 0x10bc34288610376 0x3a5405241bb8092 0x3a8a052c1bb085e) (w 0x1bd20ddc14501a6 0x4bc07b80f30042 0x51434f810b0222 0x97401e412f8552)))) (q (q (q (w 0x3a612280e884bb 0xf2199c6c70079 0x95c01e40e581ca 0x39e073803c84af) (w 0xf212cc2590079 0x192c01e43b18c8a 0xfbe328803c877f 0xf2203c64f0079)) (q (w 0xacc01e423d847a 0x5fe0bf803c8567 0x9ba0c1c1830079 0x9140c3426f848a) (w 0xad615a803c830f 0xf221cc99b0079 0x2f0c01e44479626 0x12b6478803c88ef))) (q (q (w 0xf2268c24511e9 0x324401e4503980e 0x1426602803c8a0b 0xf2288cd850079) (w 0x244401e45299216 0x155e6f7803c8a67 0xf22acca4d0079 0x91421a455b94b6)) (q (w 0x816102803c886b 0xf22aec2451d4d 0x1d8401e45358a6a 0x5f60be803c8acb) (w 0x2d720c2c1850079 0x91418445ad848a 0x3b612280ec8613 0xf22d8c7e30079))))))))) (q (q (q (q (q (q (q (q (w 0x1e0401e43138626 0x91612289c88b67 0xf22e9c7850079 0x256c5ee403d8352) (w 0x3443041a985fe 0x148c5dd45d790d2 0x14842dd85508bc7 0x23241d589088bcf)) (q (w 0x43a2f7c66b0d62 0x2d2c6ec411f823e 0x35fc2fb8bd904f2 0xdfc48e89271952) (w 0x4c4362437f8cd6 0x109a098c6590d92 0x100424e81191532 0x2d3c003893a8233))) (q (q (w 0x2b438046018efe 0x1b4c22f877f0c02 0x38d45d34601801a 0x196c22985db064e) (w 0x114c05646059292 0x2b2305c7010d9e 0x2d6438084530c0a 0x1b3c75486cf1322)) (q (w 0x337a056c6011182 0x1a14185864d1c4a 0x18060fe8459015a 0x181641582a90a59) (w 0xcac1ad8119106d 0xd3c452830d0646 0x1164302856b06a2 0x22ec4c881fd1c32)))) (q (q (q (w 0x46605686011132 0x1e6204ac0951761 0x2564158095147e 0x25408c83e91c7d) (w 0x2b445d82a9028a 0xecc3ef40959056 0x30400387f30f06 0x1f0204ac0ad012a)) (q (w 0xa4412e40ad87aa 0x4662298bd48183 0x323c05684090279 0x337a09ec4d50a36) (w 0x14c28481850c6e 0xc8e0be834706a2 0x1821adc2971479 0x9a41268191004a))) (q (q (w 0x113c58740618466 0x32407a43b387fa 0xf5626a8c6a81eb 0x18064a085eb00e5) (w 0x135c52f88650ab9 0xff411586230aca 0x7f422983df060a 0x64541801a8457)) (q (w 0x157407488d10886 0x114c311862b1946 0x14621efc22b07fa 0x297c2ae8605994a) (w 0x12d41fe845307be 0x163c2d9464594c2 0x31543bc86db0b62 0x743bd814307aa))))) (q (q (q (q (w 0xadc32285030a6a 0x12d41fe845314c2 0x192e2dd8aea8c8b 0x6c26683df0e05) (w 0x4c29a80b311a2 0x16ca327c22b08a6 0x16c436d82c71192 0x328c3bd877918aa)) (q (w 0x114c311865b07be 0x135c530864507fa 0x163c2d843df8c9e 0x16cc1ea814313be) (w 0x140c60b877b003a 0x2984115845307de 0x297c1fe8935056e 0x3a2176c4d705da))) (q (q (w 0x193c1ef82ed0c0a 0x1dda176c3fd08a6 0x10941868b05022e 0x109c311827b07de) (w 0x114c11583fd05da 0x1c0c05d847a84f7 0x24d413d801b099a 0xbb421386230c4a)) (q (w 0x2ee1fe84530456 0x22a44488a331145 0x205400d422b914e 0x9ee05d84a3093a) (w 0x10841a48d51141d 0x10a4186880485db 0x2454269837705da 0x114c4c88073015a)))) (q (q (q (w 0x2ec251849d07fa 0x23bc1b743d584f6 0xc841bb83fd05da 0x249c16387a885db) (w 0x298417684a50fae 0x2ec13d83e709a6 0xbb43ed83d508a6 0x9ec05d845314c2)) (q (w 0x134c1d983d507ce 0x50c2c780c286ef 0x3c3ed87d7003a 0x158402a82ed1572) (w 0x2ec25283770b72 0x23441d983e704f6 0xf54190845309a6 0x44179895880ab))) (q (q (w 0xf9c02a80170576 0x1274251827b07aa 0x245202ac4530176 0x206a05dc49f094e) (w 0x2cac23c40c3858e 0x34ea061c0c304f7 0xb1437a888717b6 0x10ea176cdc1184e)) (q (w 0x206a1bbccbb124a 0x216c052886b0186 0x150424d89b487ab 0xb2c26184c11b3a) (w 0xf7e4ee8377059a 0x74a210c3b11a0d 0xb462341d383ae 0x161c56e8a17168a)))))) (q (q (q (q (q (w 0x19f426f86be899b 0x79c0c345418cb6 0x389c37980a1006e 0x1aca2b0c62d0c5e) (w 0x5fc29e458f9212 0xd5c3b58ca68b63 0x181642183508b67 0x7fe0fd81ff1355)) (q (w 0xa440368b1510f9 0xa641558cf68c8b 0x13ec25d8bb88557 0x193e3f387e900ae) (w 0x162328c38b095d 0x1663f484ff0282 0x12bc736859d0621 0x19565b9879a8623))) (q (q (w 0x1952331cb730f21 0x128433180630d1e 0xf9c1f583d70622 0xd341a380630716) (w 0x3acc18846558616 0x25e04b830b1a4a 0x11f418580d312f5 0x199e2528a388cc7)) (q (w 0xa24340c16b0189 0x19544468bc7066a 0x4e2343c6630cce 0xee4308850f8a1e) (w 0x6c0d583b70776 0x3a42ae8187016a 0x14e466f803103ce 0x1934316862f1c4e)))) (q (q (q (w 0x128c14083e70616 0x6c17941e78fa2 0x148c144874f0062 0x50408843b78506) (w 0xf9c287851b0d17 0x2d405980c700c6 0x20c14182f31996 0x79c1db83350776)) (q (w 0x1a1c3e882810946 0x3b466f41e78caa 0x3b61858075005e 0x79e34387d103ce) (w 0x14e433585850139 0x2d6c475862d111e 0x1541fe830b0c9a 0x6ae0d58186813b))) (q (q (w 0x11b425786811c2d 0x3b42ae809d076f 0x15404b888d1a9a 0x272343c66303ce) (w 0x223a04ecd4d0166 0x17fc301854111fa 0xdd401b853d0b0a 0xd44328846d013a)) (q (w 0x15404b888d0d0e 0xa0c33181e71a9a 0x23f4461409d8616 0x180c4af85411182) (w 0xd4429e85850bfe 0xc2c01780370c0a 0x2944461402f9a9a 0x2a0447588c11116))))) (q (q (q (q (w 0x3534141802f0aba 0xeda017c3fd00aa 0x61a059c055012e 0x385c61a8555020a) (w 0x41405988c0820b 0x194470b83510062 0x25c017846d095e 0xc2c3268055064e)) (q (w 0x2302017c09d0caa 0x183204bc09d0d02 0xee470f81df0356 0x3a2421a8bd7006e) (w 0x25c75987ab0b3a 0x27443d86550616 0x8544f64037805e 0x20ac0a2850f0c22))) (q (q (w 0x337c179855d016a 0x3b41dd8bc70772 0xcd44608637067a 0x27d44c38e1f0106) (w 0xc2c14180370512 0xde017809d0caa 0x1c36e856113b1 0x1b5c30440978616)) (q (w 0xee404b8bc70b3a 0x3470f8335067a 0xc2c32a802f006e 0x2b043e884ae805f) (w 0x1eac122863700de 0x2c18485ad19be 0xbe185864d005e 0x18dc2008e7f01d1)))) (q (q (q (w 0x19340178423084a 0xf5c531402f8616 0x10040ce84d105ea 0xc9201bc30b0506) (w 0xc4204bc01707ae 0xbd41a3856507ce 0xa0c179836906de 0x276185802f02fa)) (q (w 0x25e04b83e10cc9 0x2ce2ad86370959 0x2cc18580970139 0xf0c02c4097805e) (w 0x11c423e828106e2 0x18b409b85230cca 0x5f414180b306ea 0xc2c017856508da))) (q (q (w 0xf202cc09707fe 0x17c02c85b10c0e 0x2cc1ba866500a6 0xffc66f817d0506) (w 0x14e185802f012e 0x13408881410271 0x14c1a68063009e 0x11c42368cdf018e)) (q (w 0x25c1ba83ff0aca 0xbc0be82830166 0x9644c3404d8616 0x25c1ff8cdf009a) (w 0x94c27f402f805e 0x113c59c83c318ba 0x53c3ce404d805e 0x2aa027c9b509fe))))))) (q (q (q (q (q (q (w 0x128418840538786 0x1a40a7878e80b3 0x5ac0af4097927e 0x16744fa85b10a72) (w 0x16c204ec30b0c9a 0x73c0ba8cc70c06 0x2d8423d811b105a 0x35f425e88c50cfa)) (q (w 0x11f425a809d10fa 0xa0c29384ff09fa 0x36a41eb83e10786 0x14c04b830b009a) (w 0x136017844f07d6 0x14e20083ff0339 0x313c0ec829b00c1 0x3ec74e89731272))) (q (q (w 0x2234442852701a6 0x14c026886f1472 0x116422783e107ae 0x22c41764061805e) (w 0x2364087802305aa 0x63466c8dab01f6 0x207c303814d0362 0xc2c030817f0b62)) (q (w 0x1e444428839068a 0x35cc230886f07d6 0xf5c029804d089e 0x186017845907c2) (w 0xf5c029804d0fd1 0x184017845907c2 0x18640b58c5a809b 0xc2c1578cf3018a)))) (q (q (q (w 0x11642278a39111a 0x8545364061805e 0xd2c02f881f007a 0x144407287b100de) (w 0xbc22c830b02b2 0x1074060869080bf 0x134326805f08fa 0x11642278a39111a)) (q (w 0xc2c2d88585005e 0x1840bf89870c72 0xdbc0378e6080bf 0x3a3401b817e80c3) (w 0x18dc1ff89871582 0x28d202fc64d00be 0x1fa204bcc250bfa 0x17e017845900be))) (q (q (w 0xf0452c8091039d 0x18f2048c5d509d6 0x60c29e409d8256 0x15344c640b38b42) (w 0x27c45bf891f0f12 0xb3424784811b56 0x12f40018957136a 0x124c4da40b581f6)) (q (w 0x17c017844f10fa 0x2d2060c59d0b0a 0x17c06085850bd6 0x247c2a688a6816b) (w 0x3ec74f8dab13e2 0x167406084bd016a 0x2bbc70840b580be 0x12f407d8dab13e2))))) (q (q (q (q (w 0x24e4124897501ae 0xbc22785b10466 0x2d429e816b00be 0x263c3ef40b58616) (w 0xbc22780b50fce 0x2dc41c640b580be 0x94c3f687f70fbe 0x1a4001805f096e)) (q (w 0x12ec1c640c181f6 0x94c3f687df0e42 0x1a43fb84b70006 0x30602f80c101f6) (w 0x152c0c58c53114d 0x3ec4ff8269096e 0x15e430d86150c3a 0x147c69c85390b0a))) (q (q (w 0x1934060861d0c36 0x306034805f0616 0x299c4ff84f31251 0x3ec6d582690c3e) (w 0x142c28bbf031a 0x3041448c3b0fee 0x134185864d0816 0x30603480b500be)) (q (w 0x2eac30483bd00b1 0x167457081e50d9a 0x16601784590616 0xbc22780c10fcd) (w 0x3163168bc88183 0x3b60b5855302fd 0x1754082c4eb0189 0x18cc04b8bc50237)))) (q (q (q (w 0x389c70b89870a7a 0x16443e8b6101da 0x113c141887f103a 0x36a405a804d005e) (w 0x2d8202cc30b0182 0xc2c0608da90506 0x25c736411b8236 0x18b470b853d0236)) (q (w 0x3046d48b610c66 0x71a08dc2830616 0x8cc0b5824901da 0x5ac40040ed82fe) (w 0x46e060811b02fe 0x24a427a8517009d 0x185c16c8437062e 0x3ec02f804d0d12))) (q (q (w 0x102c002853d0b0a 0x1a405a88c50616 0x231424980c100b2 0x1a405a805f0236) (w 0xffc01b404d80b2 0xa7c19d82ce806f 0x3b44538b3d0326 0x2efc0ac847d1416)) (q (w 0x9240fb8279031a 0x32c06b8d8713fa 0x1a40018939018e 0x102c05a800502d6) (w 0x261c0bf80370466 0x13456080c11d1a 0x1602c80fb0c9a 0x262a01bcc3d0a79)))))) (q (q (q (q (q (w 0x1754062404d8b72 0x230a027c3350106 0x20ac02ccd2116c2 0x2cc22c888b0506) (w 0x113c22e887b0616 0x5a02fc02f000a 0x230c1398061012e 0x2c02f89051a42)) (q (w 0x222c20582830026 0x1174002887b08b2 0x385c713802f089e 0x261c319830b0a7a) (w 0x25c048883680c3 0x348402c88c3009e 0xa0c482863310f6 0x389c059844f0816))) (q (q (w 0x18429e8e170512 0x116422e80051116 0x13e4c3830b005e 0x1b044618d211055) (w 0x113c43d8e2700be 0x14f430185ff0c66 0x116422e80051116 0xbc1858987009e)) (q (w 0x13c0bf87f4809f 0x13e002802f08ba 0x16634c85d90871 0x23042ce85b10fe9) (w 0x1174002830b009e 0x3adc445404f805e 0x13c227887b08b2 0x16017845d000a)))) (q (q (q (w 0x3b14017c1451055 0x1744189404f80c6 0x1d40bf8221176e 0x22ec32687f51762) (w 0x13c415802f000a 0x140c072877a809f 0xc8a02fc0051a9a 0x11641408061815a)) (q (w 0x2142041c30b0506 0xf4073841d0ea2 0x34a40f1825d0626 0x214201ec3970b6a) (w 0xc4c073841d0856 0xf434d8e8904ba 0x5fc2d889870c72 0x13c002830b0c9a))) (q (q (w 0x6bc43d403d8fea 0x261a048c03d06c2 0x2446b087f502fe 0x232048c03d0616) (w 0xf4048888b08b2 0xd4201ec04f0506 0x222c22c8281015a 0x23602780050616)) (q (w 0x230404681d10079 0x23601e88c1055e 0x1bda048c3210699 0x3ad401e40978046) (w 0x244744402f805e 0x13c1858361089e 0xbc43d404f811a 0x1184039402f809e))))) (q (q (q (q (w 0x1f8432787f6809f 0x124c3f487df0296 0x3262046c4ef0fee 0x21dc1d1409195c2) (w 0x1ee03d82de816b 0x29b4346866d0b19 0x1f843f787df00ae 0x1f0c3f940c18fee)) (q (w 0x11f402b80c112fe 0x55426d85a50a36 0x2d41ce806907ba 0x3322060c0550fce) (w 0x121c6e440cb8daa 0x32c3fc897f0936 0xb7c3f9821b057e 0x15c51f814900ca))) (q (q (w 0xe743f087ef0fbe 0x1543f380b500d2 0x1992032c0c10f06 0x82462f81e90616) (w 0x1543f380690cbe 0xec08a81268183 0xb94387821b1726 0x5543c180f500f6)) (q (w 0x1f843f784610ad2 0x1a402b85eb016a 0x3b63ef80550fce 0x187c1f8824b0ac9) (w 0x1ec243874d0f2e 0xc14063866b0d1a 0x3b46ba837b03fa 0x2d8c05a87e10fde)))) (q (q (q (w 0x1f9c034805700ca 0x3b61f387df00aa 0x3b607681450fbd 0x3b43fc84dd18d5) (w 0xfba076c06516c6 0xbe43f5842718ae 0x7f42128c9500a6 0x392a08dc7df16c6)) (q (w 0x1fcc060811b018e 0x1f9c05a806501da 0x137428a40c180aa 0x3060328b630182) (w 0x9c425a8dbd0fd9 0x1fe43708ca90a26 0x2d8c034865f0182 0x19407687f305c2))) (q (q (w 0x4ec02a87e7016a 0x1543f380b50fbe 0x2d6382898c80cb 0x232032c45900c9) (w 0x1943f48069085e 0x30625c823e811b 0x35e2076c4e106d5 0x19b427f86270742)) (q (w 0x4e6249811b8d1a 0x1f843ef815100ae 0x4ee34280650fd2 0x1943f487ef0ce9) (w 0x39e41d987f90fbe 0x2343f3813b0fee 0x3b4496828480cb 0x113c5888065160a)))))))) (q (q (q (q (q (q (w 0x1f9c1fe813b0fee 0x55c2204065811a 0x30444a880ed00e6 0xff43d085891622) (w 0x1943fa865708a2 0x14402a87e8811b 0x23603287f5011a 0x1fb4076c5bb0335)) (q (w 0x4ee03287f5001a 0x1943fa86dd18a9 0x4ec3f98d3f02b3 0x399209dc68500ae) (w 0x1943fa845b0c86 0x2b4289413b8276 0x129404f815902bf 0x116c09d877f0db2))) (q (q (w 0x22a04fc0650fea 0x1fd404f87e9051a 0x1943fa845d00ca 0x2344c787e68277) (w 0x1fa409d87f90fbe 0x194c607409f813e 0x348c03087e88277 0xa3475987f9131e)) (q (w 0x1f9c3ef87a10616 0x1fd422e85eb011a 0x18ac05f406180ca 0x1474137825703c2) (w 0x12945a781a5015a 0x17ac04f86430db2 0x18403287f508ba 0x1f7c0068de680c3)))) (q (q (q (w 0x1943fa809f096a 0x1bec23e8e2882b3 0x6bc08780230e3a 0x54407d898901ea) (w 0x2343f387df0fc2 0x1fa400687ed08ba 0x5643fc86cb00c2 0x1fe2030c0650fea)) (q (w 0x1f9c3ef898f0122 0x1843f9809f011a 0x1a8412b8cc0811b 0x1624137862b0c5e) (w 0x190c04687e9094a 0x1fd403087f30dae 0x56c464406180ca 0x27c25a87f9011b))) (q (q (w 0x137403087f70fbe 0x18404587e9013e 0x1ad2030c0650fea 0x1962dd86a902b6) (w 0x1b5c12a40918fbe 0x18425987e4813f 0x228402887e881eb 0x1f9c046887680a3)) (q (w 0x23635480610fca 0x1fbc716805712fd 0x1fdc03087e50fc2 0x56424c8d4a82b3) (w 0xb0c16487f70cd6 0x24742e280610fca 0x33420acc7f71192 0x3d43f486db09ae))))) (q (q (q (q (w 0x2443f9808d02b2 0x3d43ef408d8fbe 0x196c26a820e8123 0x1e8449d86470d9e) (w 0x15c28640f580c2 0x5663fb80610fca 0x1fe404887e901ea 0x29dc3f3408d811a)) (q (w 0x5d603087e50123 0x1843f284b30fd1 0x2b403c41838fbe 0x148c20484531732) (w 0x60c03cc3270cba 0x23604687ed02ea 0x6f20bac15103dd 0x1e43f4818780c2))) (q (q (w 0xbe40b589ea80f3 0x5ae06d85390a76 0x62e354815b0385 0x16ec0588d4708fd) (w 0x14604f80508163 0x1f9204fca9b05bd 0x1f7a0c9c0610932 0x2ccc262419b82b6)) (q (w 0xd4c1ab83810eba 0x10bc3f785970e46 0x1843f287df1686 0x77407687df0d2e) (w 0x19ac0c9868d136a 0x1e43f6808d0a4e 0x281c0788aa281db 0x18cc31a86791582)))) (q (q (q (w 0x1f7c35287e90c56 0x1e843f7859d1662 0x191c04684b50fc2 0x62a0c9c0ed0fee) (w 0x18d42298441062e 0x1fcc35286a30c56 0x1d14624847e8317 0xe8439186b10386)) (q (w 0x17d46f986ab05ae 0x2b8c0c58585156a 0x197c21784b50fde 0x62e3f985bb0522) (w 0x1c8c30a87450aa1 0x11fa0cec6730d62 0x1f7a0d2cb4b03e2 0x23414881930316))) (q (q (w 0x1fdc32380790fda 0x66c0ce418b81da 0x16ec354842f0fde 0x17d45c6859a8327) (w 0x16ec0c983530742 0xe84673857e8327 0x103c2a484108337 0x2fa434a873d0c36)) (q (w 0x1f7a0cec5bb09e2 0x6743f482bd1886 0x16440eb89170786 0x66c21787e10fde) (w 0x67603087e50b76 0x6760ce86ab0fbd 0x2bc423482cd0d61 0x6941d08ab50702)))))) (q (q (q (q (q (w 0x16ec0ce81930162 0x1b6c66840b18fc2 0x13d40ad82de8327 0x365a0adc7df0d52) (w 0x64c3f4815b0296 0x62c05887f30fbe 0x1fb404684b50a4e 0x1fdc03087e500f2)) (q (w 0xa1c3fb40b181da 0x3b603087e50326 0x136171804d0d61 0x3b43f484bf02e9) (w 0x1f943ef808d096a 0x1e40588c6d00c2 0x195c0ca844480f3 0x1843f286370572))) (q (q (w 0x1064687808d096a 0x1e43fa8657085e 0x9bc2ad88dc8163 0x23425a8445026e) (w 0x10bc20c80510fe6 0x2c403c87f50cae 0x14dc018894481db 0x56e18786410eea)) (q (w 0x14fc48a803102c1 0xbd418786f302b6 0x3b4202840318ca 0x190402884190162) (w 0x12d43d080790fea 0x2452028c42f011a 0xc41a683510712 0x100c31b86290a7e)))) (q (q (q (w 0xbd2018c7a1061e 0x1e842028031125a 0x32da018c08d096a 0x56407a87e901aa) (w 0x1843f280f10fbe 0x23425a803111d6 0x2132018c0510ff2 0x1843f281ef091a)) (q (w 0x1fa43ef815100a3 0x244046803108a6 0x26aa018c0610fca 0x239203cc2cd031e) (w 0x28aa023c9ab008e 0x1f94028c15100a2 0xdf44ca408d80c2 0x282412e4091882e))) (q (q (w 0x185c39c89ce8163 0x18449540ed8b76 0x1f941ca850a81eb 0x35d20adc68500c2) (w 0x3c4253849f11a2 0x1f7c0ad8c9f0fee 0x1f94018847d01aa 0x1fa407a87e700c2)) (q (w 0x15f40454031830e 0xc40308c2082b7 0x93a0b0c32106ce 0xc43f58c5f0ad6) (w 0x38c0d441758fe6 0x232c25d80fc81c7 0x3a3a07ec87701f6 0x31642f38e070e92))))) (q (w 0x1484289831d073a 0x29fc05684d7028a 0x1fe415c87f70db2 0x1f9401887eb0fde) (w 0x1fcc00687ed00c2 0x3d43f3845702ea 0x1878fbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,16175112405),(3,16711950505),(4,1769950938648330244),(6,2040039),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,2147663877),(23,136354811519096),(24,1876136),(25,1148550411634393127),(26,66800826311576018872311944),(27,8449491581454282096700),(28,7342691439533838475398),(29,152464114416257645017047235912217445679108),(30,1117018615964434484),(34,4464575992131244785671),(35,4161183751),(36,16979255381),(38,596758433233328114513106944032),(39,131955221430363),(40,92365486989377),(41,117112150016204),(42,15101255893),(43,16912810045),(44,5132046388157585925557391514157108),(45,8523377665533124206727),(46,572024227046481959),(47,1031442526463115316),(48,1745064),(50,6198678028048405348417),(52,139102516093015),(53,130857387729111),(54,117656133484605),(56,1342316552),(57,131956026753228),(60,69822545518599),(61,122106193817080500771586080),(65,1080989819751538740),(67,29139205799955),(69,138555176583265),(70,11275083841),(72,32039928803547739469381652),(73,252566065176379990021716885508),(74,9408920465211793768568),(75,20771479608897131142536888386907684870),(76,26939511439377),(77,8265145765950108827744),(78,75566940623001156504936500),(79,35738289020960),(80,9187451443338951557268),(82,1139527262481096791),(85,8389402704),(86,131956496613585),(87,17614380569795091068487600269024206854),(88,604171565252566992884712636468),(89,1085493417432424500),(90,18611443550928946961350890222418149422),(91,4990076945549871644891738849583251),(93,9335065932723656384674),(94,558512881428783188),(95,1139547611433017560),(96,572025878663094304),(97,954832948380205121),(98,1148548762098712766),(101,1148550411231813822),(103,50583239565331),(110,55528894382085),(111,1108007568621101203),(113,55531041890309),(114,117107988783156),(115,117107988668468),(116,81923415244853),(117,140200551669881),(118,609131789255338256202973634643),(119,130857387475110),(122,1376343),(124,9076811514592278274198),(126,53332354457685),(127,1035953266741813312),(130,1148548762098589886),(131,80273342496881),(132,5192923331761572848959509090705618),(137,1108012517093523543),(139,1024053),(140,1040455223410819208),(141,37782510945674915326951456),(142,14161494171),(143,572025873629356040),(144,69827377635407),(147,32987496529925),(149,12013690932),(151,37783101304549962534101012),(152,631424382291869186307911303358),(155,9076798002144061571207),(156,4612122903879489126432),(157,77078356174464369454448802),(158,9445881507353825304736),(171,5131999341297973902823682334802054),(172,2064552),(173,1121528812796182625),(174,62126769537041),(175,77380107905923624480751832),(176,972895730972352680),(179,7423673912400549873440004898406470),(180,1324114368895565830),(181,9003074083391569305653),(182,1787965340110602244),(183,3984965149814423920645),(185,1315079681447600132),(186,16107503721),(187,572025879736934462),(190,972894630654926900),(191,125905424130100),(193,15033761886),(194,594280438199043146579419643956),(195,1144051210657734824),(196,1148541614467727558),(205,4169459613798350053421),(207,126455515504774),(208,9408979020803176939572),(209,68727060791341),(211,42540427933790804778653780472923570380),(214,8523849793),(221,4362510381),(224,9076770979996205965462),(225,4685981958661636407358),(228,1153045214564941969),(230,32038969451239472898416646),(231,102266259734690),(233,468429893160804397),(245,131957302001805),(246,262474421304599456974683562005),(247,756658069417082912),(250,314474553079809161884552847426),(252,3355828239),(255,7449518127),(256,4685968424769251753998),(257,77078282337941328869294242),(258,77078356138427325426712628),(264,999917878962077843),(271,563000535318700052),(277,76776087785532471915626588),(283,270245116848013317),(286,12550823988),(287,563003286044237856),(288,74357940935334443680751763),(289,68723839205408),(291,38388007003780588117991490),(296,13221240917),(299,12684795956),(300,11074183220),(301,123314603042287727302688800),(302,9002857882567748780084),(303,549493036112404519),(304,9445872513900143747292),(306,572025879736623164),(310,596758432901602002849682481253),(311,1376309),(314,1819516378978721824),(315,77380587638373577205080233),(317,954831846116958270),(318,4169432591651232735311),(319,279806488733480985624857550880),(321,15369674915),(324,127008962683044),(325,1121518367436087446),(326,140204713124056),(334,262470492258846274375257702421),(341,32038969464754120205459460),(342,77077913371531361771659426),(345,139100906020916),(346,139100905906228),(347,123709823836305),(349,1013431426489106595),(360,8892402614602286104749),(362,5838544903),(364,67625804152854),(366,563017027993190445),(371,80273342496835),(373,14905478176593689296928),(375,1085494519158989007),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(381,32040260898990309553471508),(382,382851053470777349),(384,1459212463857246212),(385,1459221259950268420),(393,9002970478055991173172),(394,1026937276964839556),(397,2535541388632694783153534759567392),(398,76472860120873842840051777),(399,9335137992517187469517),(406,633902378359595188228338614447),(407,1040450275071107208),(408,1824004582758588422),(409,1103494072113332276),(411,77380661402831872966623394),(416,279806488622746471938415312905),(417,8117540287063730061449),(426,532533),(429,15089999660526313381934),(432,125908847091925),(434,15053020595190753755202),(436,923326993851793540),(438,32040297616812779986280454),(439,932334193106534532),(441,9408974517204422500559),(442,986377388634980484),(443,1040401339219894294),(444,119860593524899),(447,314474553079809162984198832194),(450,802221719300356454291347898377),(455,8302034751047588905101),(458,138549739921469),(460,3557031941),(461,140204444623061),(468,38387453479846891496267846),(470,968383332164452484),(472,16712114228),(473,140202162692303),(479,16980549684),(485,1080990362527146048),(488,414377898989232148),(489,131948576833616),(490,963886877013647444),(495,571966686156813434944928366614),(503,16443416628),(509,4058752127208035762239),(515,16443547700),(516,127008694296791),(518,6980034645),(522,14227628085),(525,9408979012007419863202),(528,1121528813467656244),(530,990910679573102740),(534,657599221734219829),(540,1139514621251829812),(542,2150190460839210870385626239385618),(545,999917878962077846),(547,77078356169944826303676468),(548,140202229817479),(562,1085494518890553540),(563,52232909922324),(567,2576128493782097382598474989928454),(569,1099010815733571789),(570,631423777164660360175984369734),(571,1148557009375043636),(572,4362584124),(580,563003284902903825),(597,140203236384913),(601,53332622876737),(603,53332421566486),(612,5839167541),(614,2535581006945708896404681718612012),(620,1148557008704381135),(630,631425893596686128687458041942),(635,1148557008301678808),(636,563017030140936269),(640,57181517570055),(641,118211795263540),(642,66498779337645338905329716),(643,1139542661952872654),(644,7859209280796557885492),(652,2031669),(658,1108005919353659542),(660,77078356138423477672886324),(662,534854477731978015660810477628),(664,38387564214342983402913814),(665,631425893006363295082123821108),(666,990910679572701236),(670,129757741613220),(672,1153061708313092311),(673,30225580658762184805892100),(680,98531513050719486512644174),(683,5132046384833039917103664709517364),(684,9408979020804250681396),(685,125909249073204),(686,83023128199221),(689,563007134804648013),(690,8117540287063797563444),(691,563007134804615245),(692,8302021240249244057760),(697,468430992672546863),(702,139104932995287),(704,62126769553425),(705,130857387548838),(708,1139547611433148629),(709,4686017992406457950253),(711,1416263395516112257508691222076352946026061868),(714,4686036001857030864941),(716,13429788193594314162220),(717,37480722248663321169739820),(723,4685936918816468164630),(729,309518863434052967383548919812),(730,1135039063399170220),(731,1135037413527748780),(739,69825900986415),(740,1139528361589768256),(741,572025878663061551),(742,311994441502579288907440308268),(745,1085494519158644788),(747,116556286443604),(751,1010196855158174859230102298690),(752,9372026984762030350542),(753,1099005318040682629),(754,1080995317645164718),(756,1144045712428351662),(759,2576175536713659888931101622157374),(760,1126035163149123747),(761,3911007016940120309782),(768,1013429777355882700),(773,9408979020254428274903),(775,1080989263015518272),(792,9408924972110761820336),(802,9408924971010510995517),(805,572019281995767830),(808,1135030266232520913),(816,5704785942),(819,9335047914476721348704),(820,9150598491986426708088),(826,69826102698049),(831,31435871794158843229233184),(833,1144052860663341242),(837,10804690952),(839,8389402677),(849,626472622282310627746025013436),(879,8389140542),(883,1121514519011033236),(884,9335065932723589333078),(885,1751936540138848260),(886,58280626528322),(887,1751958533056086060),(888,1787965337157812228),(890,1823994134176776196),(893,2435051291319650533380),(894,932341890627543176),(895,62128917159968),(899,3318029),(900,68727664648261),(901,3318031),(907,663563669154990303189846409232),(908,3186983),(909,563003285440143392),(911,486445941138726917),(913,1769972931565568044),(914,14352044320389790793794),(915,1783483730447679532),(916,14499618272979467206722),(917,1819512527466643500),(918,1842030525603495980),(921,3350833),(922,9445881516149313994914),(926,3252549),(927,3318085),(928,18279035134983241956655650267629731884),(929,2679109),(931,3252551),(932,3318087),(934,14942340130748496445506),(937,3318111),(938,80273342496875),(940,1148554810285105367),(945,1026900988382969956),(946,954843394345042004),(950,4169459613798752854093),(951,13540387581146570522690),(952,1013429777422925957),(953,80273342496832),(955,1134987379439861884),(956,1143994578694602878),(957,131951194325124),(958,963850593599782998),(959,138555177050236),(964,69827377619015),(975,1135023662652203101),(978,76473450434700799750308045),(979,572010485164728385),(982,1035908187637710950),(983,2535563672762512274618840083185730),(984,1008886589873487968),(985,572025879535558743),(989,1139543211977056432),(991,1139534415213011092),(995,1121517267924459668),(996,1062976521022120100),(997,563011532180086869),(998,1139543211977121997),(999,1139536058171293783),(1002,9408924968811891458255),(1004,139103590449315),(1016,563017030409134125),(1021,138552828133500),(1022,77380661402831324217827543),(1023,9335065928322052685958),(1027,1787965339506835479),(1028,1080932088410931287),(1029,131955623329879),(1030,1153054009516753069),(1032,8389304385),(1033,8412710711890688999622),(1036,2150098844208105591415719610859524),(1043,35735470219272),(1049,35737282281494),(1051,1117012568181407864),(1053,8892362091552226476165),(1055,139104664338552),(1058,123154966773793),(1059,69827176546369),(1064,1116972980930379896),(1066,508960088569397265),(1068,10134233173),(1083,8322211925),(1091,32038969482772916761436166),(1098,499956188252192790),(1104,1121528813736173783),(1110,46733808074805),(1114,6845816885),(1123,68723839295520),(1124,69827377741886),(1126,563009333223923780),(1127,34156065411130213231935494),(1128,123709488226454),(1129,5704745013),(1131,46732801212438),(1132,5838733332),(1133,572024230469492798),(1135,1139534415615606868),(1136,563012082741321796),(1139,53332421566496),(1140,9076883578784056729766),(1141,9408839395470833500310),(1142,126456656355462),(1152,495453140528439366),(1154,119305065365568),(1155,139102583545977),(1156,262472306053458114634320543810),(1158,1139547611097399511),(1159,1153058410315129045),(1161,9445872513900143747260),(1162,981902929958592674),(1163,4464621033075656753200),(1164,127008962699430),(1165,1040450275608510614),(1166,69827377872990),(1167,572017632124526614),(1168,572019281996005438),(1171,69827377872958),(1174,122060287959175),(1175,139652339761278),(1176,69827377741889),(1177,1148541614467235975),(1179,8486529217774857560160),(1180,3557064724),(1185,9335034403677772824780),(1186,626466879072902621076550877348),(1187,262470492037476332793191841836),(1188,1148557009174143191),(1189,14363033763),(1191,118761014739080),(1192,1108004270019068039),(1194,69825498669118),(1198,1139532216055480416),(1199,140754200223957),(1200,77380550699847784177729733),(1201,609134509375722245167246499990),(1202,8523287566048020906046),(1203,126458200227942),(1204,9445872500154771898583),(1206,279807395833728110513388732462),(1208,563012082607030332),(1209,4026966036),(1211,14362001461),(1212,1134976933408022593),(1215,69827377725500),(1216,69823350849574),(1217,1085491219751551172),(1218,139103590695117),(1219,125909249728676),(1220,6912925703),(1223,69825498636353),(1224,1966243),(1225,9187478468785342161058),(1227,1144046262788145329),(1230,4026966052),(1232,4612194982366663901220),(1233,14610384306913283522592),(1235,69823350833184),(1236,76473634987712128386293907),(1237,4161183782),(1240,896276805966422114),(1241,131948576833584),(1242,69827377856604),(1243,69823350874150),(1245,140203236540623),(1248,563000536660975669),(1249,129757741752484),(1250,68723839246356),(1253,1153054011731607725),(1255,609133602681357481412095959123),(1256,8855464092651978825812),(1257,53330676531260),(1258,563003284097843253),(1259,14831755346),(1260,140754200477909),(1262,127002116546622),(1263,1144032512986611838),(1265,32038969482773466383122454),(1268,1148555905367113890),(1272,69825498636358),(1276,130300517498972),(1277,73752924623181822760534108),(1278,3557081110),(1279,5839142982),(1280,5839167558),(1281,74357940935341591244529842),(1282,10133700628),(1285,16912310364),(1286,5704687652),(1288,1148557009375387855),(1290,1139537163924217958),(1292,68725651431484),(1293,563000536661000252),(1297,1117016417612955768),(1298,69825297104947),(1300,17614360195764928003663795611616059396),(1302,6510329948),(1303,6510329941),(1305,572025879736918108),(1306,9408965512754617868478),(1307,1148553160883396798),(1308,1139533865389334624),(1309,122602056810528),(1311,68727060570129),(1313,69824558932006),(1314,12818104342),(1315,69825498456124),(1319,1108016365720846423),(1320,69827377766453),(1321,1139536064412590180),(1323,68725986828341),(1324,1148553160883421371),(1326,8389304373),(1328,15101255815),(1330,311992929939422362203222278210),(1332,1099004218327728237),(1333,9002984003701568995476),(1334,8389140528),(1335,491573),(1336,69827377668156),(1337,69827377668149),(1338,4058752127208035762198),(1339,712789),(1340,572024230469492830),(1348,495453140528439334),(1349,117654724190272),(1350,314470321470415540720478142508),(1351,53330676531248),(1352,1139533859148005463),(1353,9445872500154570481824),(1358,15503482966),(1359,1108012517093875847),(1360,1085491219751534728),(1363,15503483006),(1364,9408852906269715513494),(1367,68726725189692),(1368,9076838540038333137031),(1369,9408852906269715611798),(1374,14228299911),(1375,138555176222816),(1376,1099010815599329485),(1378,1139533865390080096),(1379,8892371098751481217159),(1381,1135033556780195901),(1382,1080990369707925609),(1384,77380144799411771899838671),(1385,572019281996062790),(1386,631425893449098665299034153170),(1387,1098996520874180756),(1388,6493974569610130817105),(1389,262470492258846274375257702404),(1390,4612172464368527310884),(1391,6510256196),(1392,1148557009375371469),(1394,1148557007630540963),(1395,218257487486980),(1396,123314603042287727034376258),(1397,69826370871318),(1398,9408947497255321641123),(1400,307042076661112988414421516332),(1401,792726454291169289),(1402,5838979091),(1403,507923),(1404,81919321194564),(1405,69825498669088),(1406,9408924972110560551062),(1407,631425893670518139329705582754),(1408,47833453936662),(1409,558512880086581315),(1410,1139531666433941652),(1411,1148540514956050595),(1412,56629211316271),(1413,8389402718),(1414,77380661434362020106969276),(1416,1139529467276443853),(1419,1117015317564457080),(1420,222655533981702),(1422,544994935452770340),(1423,74357940935342691024519315),(1424,8523227183),(1425,1148550411634614491),(1427,1013430876934627488),(1428,77078171670978891816689784),(1429,116556621840445),(1430,4169450606599095320655),(1431,16711491636),(1432,9335137994716412084412),(1433,563003285440168001),(1434,16912310332),(1437,68723839180817),(1438,2150190453584585924434242635448324),(1439,9335065929974743187604),(1441,68725651284027),(1442,8389361723),(1443,9408965508355497582782),(1444,1117010915222388856),(1445,69827176046639),(1448,307042983687519092713074475052),(1449,468429893160902701),(1450,127008492937429),(1451,2150170653798176453410861072367660),(1452,1139547059529613432),(1453,1108007568553975958),(1455,18777455061154226417482989511427604516),(1456,140200551743650),(1458,563000535318634528),(1460,122609975935040),(1461,633902378470248625024578281678),(1463,9445818456959310561487),(1464,3837386691975785865248),(1466,1135029716073300092),(1467,1139537160501665897),(1468,486445941273698372),(1469,468429892825489444),(1470,16980418723),(1472,69825297129531),(1473,33854018585804027250196524),(1474,9408979023553701355727),(1475,9298240003512342618217),(1476,1148550411634622679),(1477,1085476375001964680),(1478,8523726907),(1479,572024229395554336),(1480,563007134804353069),(1481,572025876515348512),(1482,4612172464368527114300),(1483,108312969494662),(1485,68725852823612),(1486,631425591586668718407550746814),(1487,127008023158934),(1488,1121517267924459716),(1489,563005484933161020),(1490,972895727079120967),(1492,58830852235332),(1494,623995532539951399431013286036),(1496,136348636741648),(1498,14363033664),(1504,571992890025566240),(1506,981902380337037398),(1511,9335151509363249086651),(1512,74961370777932934717407352),(1513,468430992672694351),(1515,1117025213370474616),(1517,35738154803217),(1518,454892702778163205),(1521,8523395679381877866535),(1522,68727664812097),(1523,122408425186410819356295234),(1524,119688342092277903713206338),(1525,12913288357382778961998),(1526,1004420928631717972),(1527,20605326119329653072569700807524859948),(1528,118761685901447),(1529,122609976574016),(1530,2150173131189781296628164591108116),(1531,563003286044188704),(1533,436895898266763281),(1534,69823657405496341939363893),(1535,6308946005),(1536,8523395679381877997718),(1537,16912449589),(1542,69826572197905),(1544,1108004270019068111),(1550,15436906723),(1551,118761216065669),(1554,1153061708849963198),(1557,130857387614374),(1558,1040455223477985427),(1559,77078356151939224693342370),(1560,18777495616066588343973959022728495108),(1561,9445881521099734130863),(1562,1148554810553671896),(1564,8389304402),(1567,3837386693622905561120),(1568,9335065929974743187652),(1570,1148538315999994054),(1573,88255422209552704338296836),(1574,55531511914501),(1575,5838635016),(1578,9445818456959444811989),(1580,69823350931488),(1585,62128917282833),(1587,172881721430971722681350956225606350913580),(1588,544994935452770372),(1589,9408924968812025708757),(1592,1099008066954502308),(1597,1008927827197329615),(1604,508966138433806372),(1605,563003285842878496),(1607,9445818456959444770976),(1611,5704802357),(1613,9335178535360133562461),(1615,4362256404),(1616,6510272532),(1617,9003002018649834406021),(1618,9187469459386929922181),(1619,68726725238869),(1620,69827377856572),(1621,6509740052),(1622,77380661308244735987212496),(1625,3557031958),(1626,6509994006),(1627,53330676203540),(1633,563003285440045109),(1634,69827377668161),(1640,9445818456959444811991),(1642,9371981942711529709673),(1650,314468809833471633322033012780),(1654,69823350849558),(1657,8389042226),(1659,32038969451239472898433028),(1660,69827377766465),(1661,9076770979996205637767),(1666,9076798001593970114695),(1667,1121530463808921815),(1668,1139543212245663908),(1671,1153058410315161816),(1681,69824827367477),(1682,139102651064525),(1684,1135039063399170237),(1685,563003285440069692),(1689,311992929976338370547667230786),(1691,131957436235919),(1693,1819512527936544812),(1696,68723839320096),(1699,508963937866604583),(1700,1139534415213011140),(1706,626473226744648405331644784657),(1708,69826370846742),(1710,2576128491667288936085707345477676),(1714,30830043577577798159613956),(1715,7896165820435117408342),(1716,262463237744553761983627837444),(1717,1148557009912471759),(1719,572019280922140734),(1722,119860593524904),(1724,68725987065921),(1726,1135026966690889852),(1734,1085491219550224520),(1735,1013428676568686728),(1738,68725584339012),(1740,46732801130504),(1743,572025879736934465),(1744,107761266991175),(1749,6308945958),(1750,62126769430560),(1752,9999712309),(1757,1153061708514443439),(1759,279808000370424893023302664236),(1760,5839044670),(1761,609133602681357503401523060756),(1763,6308946002),(1765,1315079681447600149),(1767,4362584112),(1768,53330676514864),(1770,563005484933021741),(1776,468430992873914404),(1780,1085469776657326242),(1784,1842018981268070406),(1786,1315106072478261252),(1787,69827176546411),(1788,9335137994716412084388),(1789,2150175607069896720337864199553028),(1792,563003285440184340),(1794,495453140528414767),(1795,508963939410526255),(1796,382851049645481989),(1797,30830043577577798159638532),(1798,1148554810553540824),(1803,132506520756388),(1811,135805055565988),(1814,2535563671855448907461402672087084),(1819,4169450606599229415441),(1823,74958714018894319236644896),(1830,8855464099249048592480),(1838,9445872500154771898576),(1839,382843355815747604),(1845,1035953269560516713),(1859,508963937866588197),(1863,1819512527936528430),(1866,127002116546625),(1877,69825095983126),(1878,950348591616016389),(1881,1139531116745236676),(1882,5838905376),(1883,6510272565),(1889,9445872508951536099516),(1891,53330676457494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc02b849912e1 0x1843f281870c16 0x3d43f380310fd6 0x4ea02bc7f3001a) (w 0x1ff431f8b6b18f6 0x13a432b800d0d96 0x22c07a87e70f42 0x1f92045c7e900c2)) (q (w 0x1f7c0a5806103de 0x1fe43f48183097e 0x108202bc0570116 0x15f43f487f714ba) (w 0x1843f2805702b6 0x1e9202bc0f50fce 0x5644b48d7509ae 0x51408580f111a2))) (q (q (w 0x114c03087e501aa 0x1f7c1f380f50fce 0x22c04687e88117 0x29c43fc408b8fbe) (w 0x1b6c36a87f7072a 0x1f7c04580610fca 0x22c02887e88117 0x1463ef80610fca)) (q (w 0x2b4c2dd83a518cd 0x1484032858b187e 0x3d401887eb0fde 0x1fd402881750fe6) (w 0x246c3f6405780ae 0x104402b80f107e2 0x1f9406a8145193e 0x2343f4845300c2)))) (q (q (q (w 0x25c2032c0f50fce 0xc43f587f7072a 0x582018c0510fe6 0x22e07a87e7076a) (w 0x22c056831d0a25 0xc44a486cf09ee 0x1fcc03287f909aa 0x1f9c04687e908a6)) (q (w 0x57a018c05101ea 0x114c26a86cf09ee 0x52402b87ec80cb 0xfa405687830812) (w 0x12643fb80650ff2 0xc423e80610fca 0x1f9c028808d0fd2 0x3c4330408b81ea))) (q (q (w 0x15c3f683270886 0x1fe422985150282 0x1f9424c87f700ca 0x1fa4018847d00c2) (w 0x3d43f38051011a 0x3d43f384d70116 0xc72018c08d0fd2 0xc43ef4051893e)) (q (w 0x11e023836c8063 0x26aa02bc65b066d 0xea202ec2cd00ba 0x18609085c50986) (w 0xc2032c17b0061 0x1baa045c4d5055a 0x5a2046c0f301ee 0x2344fe8d990086))))) (q (q (q (q (w 0x10e6fa87110e32 0x21fa046c4930f3d 0x62207ac86d0092 0x8cc0214121864e) (w 0x1e34024878e8087 0x56659780308293 0x56e0188977165d 0x28d436484eb1789)) (q (w 0x1f9c1e8855682bf 0x11f414887b901aa 0x586252885b0dd2 0x9dc6f487bb1789) (w 0x98433c867b0fce 0x58636d87b902c2 0x244c37482770061 0x58636d81611662))) (q (q (w 0x1ec1ad8b4b1781 0x1224060874d06ca 0xc203dc66b02a6 0x5fc01840c18332) (w 0x5a611e828e82a7 0x22620bac1970061 0xc5c019402f805e 0xafc6e0826b0067)) (q (w 0x173c07d8a4f018a 0x139c04d417b8cb2 0x34940ab89148137 0x1bea0abc32907fa) (w 0x42c08880f301ee 0x211c1d58b8282ff 0x17a20c1c619144a 0x61e30486130452)))) (q (q (q (w 0xb7c0dd81f31031 0x44408582e50082 0x20b20c4c0d30542 0x29dc3c6418b993e) (w 0x1c24634418f8f1e 0x19dc58641938b26 0x137c2728072832b 0x3543458a92832f)) (q (w 0x1dec36d8d250eca 0x114c46889628333 0x1e9426a8186833b 0x24020c3c3670db6) (w 0x2e4c2c78a8d0f12 0x1b540a087790cd6 0x365426b8cd10a2a 0x14bc0ed81870eee))) (q (q (w 0xb9c3aa87a91bc2 0xf9c22984ef05f2 0xe441bd87630a42 0x1d943d683150726) (w 0x1dec54e8e6b00aa 0x61e01882f1085e 0x258428984d50bd1 0x61c3e986dd0afa)) (q (w 0x71418a83670722 0x154178842f153a 0x61e3bd83e708a6 0x6740a080d51409) (w 0x114c32d86d5027a 0x1614199853a833b 0x1ea424c89b51382 0xc1c3bb819d0ef2)))))) (q (q (q (q (q (w 0x1543b2818716fa 0xbc45cb82f70ef6 0x67636a8cac830f 0xde20d2c1b10061) (w 0x6a622c8569164e 0x6a40a082c70099 0xf9c335897f08fa 0x16dc3d482a90ef6)) (q (w 0xc1417881bf0d0a 0x32c0758850809b 0x1dec20f82bb186a 0xde2075c45905e2) (w 0x3ac63587d5099e 0x116418282f10ef6 0x1a8412b8b3e81d7 0x1c315862f04de))) (q (q (w 0x129432487d30b12 0x1343eb86db00d2 0x1dec22c80eb0ef2 0xa0c17881870efa) (w 0x29dc3b2404d85e2 0x1360c3877d009a 0x1d9402682510f61 0x12e45c086ee81d7)) (q (w 0x61e2cc8b510ed2 0x61c1c0838709fd 0x1ea40a88c3f16e2 0x14846348de103b6) (w 0xb9c3aa81070f5a 0x2b943bc876305f2 0x1343d8877d01d6 0xbc454e82f10fae)))) (q (q (q (w 0x61c54e8b76830f 0x39aa0c3c2f10fae 0x2a7417841a9953a 0x1ca45cd823e8357) (w 0xaa417282250e62 0x11020d7c151187e 0x9b43ed865b160e 0xb940d7821500f6)) (q (w 0x1ea40a882a916e2 0x16142c98305089e 0x14846f08b7903b6 0x61c0d481ab0f5a) (w 0xb9c3aa81070ef6 0x1343d882f105f2 0x3ac3be83fd0ec6 0xa8c6d8842680f7))) (q (q (w 0x30d459786830f52 0x17c422881cb0ef6 0xbc432b83fd0c86 0x1f4c07580310d0a) (w 0x61e178877d00f6 0x1dec0c3890d0fad 0xbc403d87d308a2 0x43a03dc77d01d6)) (q (w 0x374410a80fb15e6 0x1ddc3d481510552 0xbc40b28b9700d2 0x1ec02687b101d6) (w 0xe6c3ed41878062 0x61c3e9877b01d6 0x263c3d4418785e2 0xbc403d804d0f62))))) (q (q (q (q (w 0xa44058404d830e 0x34aa0c3ca1b00f7 0x3aa03dc48b00f6 0x136178804d0506) (w 0x2d4c13c806719ed 0x8bc1728a8f003a 0x44403181b1042a 0xb9c3aa877b0216)) (q (w 0x192456b40eb82a2 0x6ae06380d50f6a 0x14840a88c3f01d5 0xc840cc837881d7) (w 0x2a844b4834700c6 0x1ec436d845307ce 0x21440d481ab01d6 0x1dec54e857d0f5a))) (q (q (w 0x1f643b1816502c6 0x1ea43bb842f009a 0x35ac1bc40eb8062 0x58e3298ae115da) (w 0x1de44c780070f61 0x1f4c41f87b502c6 0x3ac3be89070092 0x1ddc3bd87a90062)) (q (w 0x3ae0748ad6800f 0xdd4034845d106d 0x1ddc003836906de 0x1624329877882c7) (w 0x159423e895d0f4e 0xbd4026877b02c6 0x1ddc03488370ee6 0x1c1b7837506d2)))) (q (q (q (w 0x28607480a082c7 0x28422d8ec70f61 0x1a441b816301f6 0xdd41b782f5009a) (w 0x1dcc3bb800706d2 0x3c451d84428143 0x1594063847d1956 0x54432482f314d6)) (q (w 0x35243d8800705ea 0x1df43bb804d0ee6 0x2843be844f0142 0x1924050877d01d6) (w 0x1ec2050c777009a 0xb9c3aa86010dda 0x1ddc05089430eca 0x1c1ba836906de))) (q (q (w 0x3ae43b8b028143 0x2b205ec8770179 0x6400340ad87ce 0x58e1f78312800f) (w 0x9f204dc4d70135 0x114c09e41658ad6 0x4ee31f813a827b 0x2920ccc0050409)) (q (w 0x15dc2e641a980d2 0x6be0068b9c8357 0x61205bc0b9016d 0x1f2c43b40b99322) (w 0x6c61748ada830b 0x4c20ddc2e90539 0x15b40b34131801a 0x426324810882cf))))))) (q (q (q (q (q (q (w 0x18202cc69b00b1 0x148402240618632 0x6f61168030808b 0xc20bcc1790061) (w 0x89c01841bf8452 0x1de03b8030838b 0xc2037c06f0061 0x1d401841818302)) (q (w 0x1d607980868063 0x21e22980ad068d 0x71e20381530a7d 0x38120e5c0771715) (w 0xbcc2af41d183fe 0xbdc3bd85cf154e 0x3a437341d78ef2 0x76e2168765009a))) (q (q (w 0x87a0efc68f0141 0x3a421280d308fa 0x11643b9804d0142 0x7840ef87b083c3) (w 0x75e32c81d683bf 0x1d920f0ca770ef9 0x5640efc1df085a 0x35408841e590a2)) (q (w 0xd420f3c0550eca 0x1343bd83e708a6 0xd420f3c1e700c6 0xfb4026845300ee) (w 0x79c3bd814d003a 0x8e40fd818283cf 0x1dca0c1c26704d6 0x2e6c18d41e783ce)))) (q (q (q (w 0xaa40f4c4ff0742 0x28424982e709f6 0x79c3d8877302a2 0x30fc37889a283df) (w 0x75c3bc41f1808a 0x7860f781e083af 0x7bc3be8e950ee5 0x15b43d681f383ae)) (q (w 0x6c462541f783ca 0x372c0128c4e83f7 0x7f60f7877d03be 0x37841c281bb189d) (w 0x1c5439d81fb03fa 0x1d54173874d0e4a 0x14842ca81e103be 0x1eb4030866b0326))) (q (q (w 0x1df405081f703e6 0x371a030c1e503de 0x1df403083f90982 0x11644c1406183de) (w 0x12dc18b87b103f7 0x1341fc80fb13fe 0x7843b281ef0efa 0x64c21e41fd8ef6)) (q (w 0x740fd87b1029e 0x8ec4ff83170396 0x1343aa86190c3e 0x7f43bd81e10eca) (w 0x79405081f30f5a 0x8160f7877d01f6 0x236424481bb015d 0x7ec00e87b1029e))))) (q (q (q (q (w 0xb9c18b83190396 0x1d940ef804d0eaa 0x14040fe877b03c2 0x3ec10282690322) (w 0x2840fb81f30f5a 0x59a00ec1ef0efa 0x10ec1d581930ede 0x3ec00e8a7505b2)) (q (w 0x7f4083875505ce 0x7dc0f987ad00c2 0x7940f7877d0142 0x13e41d380b4803b) (w 0x12f42e587b313e2 0x1fc40c140618cd6 0x28633582c7108e 0x77c0e3801d0ec5))) (q (q (w 0x93200ec04d05ee 0x13606b810d004a 0x622038c0d500e1 0x51406982a1046e) (w 0x22bc06a812e815f 0xb4c2ee8130816b 0x112c19c844481af 0xc1c3168b17020f)) (q (w 0x41a086c53d0a76 0x2d240868b170c46 0x43629e8307061e 0x20a4416857d1039) (w 0x6f40df81ce829f 0x213c24c80b482cf 0x18544d88442816b 0x720c1c0f1096a)))) (q (q (q (w 0x17841da8ab1183e 0xc9c32e806b0a46 0x626274828a80d7 0x6ba0c8c2a1103d) (w 0x3040774193857e 0x33ec0cf40ef8656 0x34c0c889728377 0x24845d281c28323)) (q (w 0x79623a868c83bf 0x7ce016802b1271 0x240448e857316ad 0x19ac2908a8d0d62) (w 0x7ee002888883ef 0x1a7421c838b0659 0xefc33b85a3032a 0x3c00a8006832b))) (q (q (w 0x5e60bc81a4800f 0x23a20fec5cf01dd 0x127c300420582ea 0x134c5684209894e) (w 0x86e7618d08841f 0x1a14003815300b2 0x16840de8612843f 0x8a60a9853c844f)) (q (w 0x173c31889cb0405 0x5c008801c8407 0x19429d40118036 0x206a00bc6470b56) (w 0x3cc378401b9516 0x3641818d9480cb 0x8b60ca801081b3 0x15c5b085fd168d)))))) (q (q (q (q (q (w 0x71c11480b30c66 0x2cac08d40b389d2 0x97208dc8310926 0x309400842298c76) (w 0x79a117c6d50196 0x79e00c800f002a 0x42a11bc65f0a31 0x15a11fc003100e)) (q (w 0x52c08d4227844e 0x1bea122c81b0237 0x914435424997b6 0x444012817e848b) (w 0x40c083424d8006 0x4ac0e3855b03c2 0x1bb2127c6390c76 0x132c25942518006))) (q (q (w 0x15e42a887470ebe 0x10341af83630aee 0x94e00186a90dda 0x17dc1e681dd0b35) (w 0xb045a385b9122e 0x16041108dad057e 0xeba12ac14d02ba 0x131c18b85bd17a6)) (q (w 0xfd424b844b0e9a 0x104c20b83f10c36 0x3c407b8027010a 0x42c0bf870b0ea6) (w 0x3546d682eb0222 0x10343548255028a 0x223433b80030cb6 0x192042c88509d2)))) (q (q (q (w 0x1c4467872700ce 0x5740228b53052a 0x14847038003029a 0x9340138de080cb) (w 0xc06a811102fe 0x22140428065028a 0x227c376406584a6 0xc032888300e3)) (q (w 0x22ac37640659022 0x53600181a1010b 0x5340aec8b30dd9 0x16ca003c0070006) (w 0x29940488d950056 0x2fdc38d8b650742 0x1aa40a8802b9666 0x122c5058003081a))) (q (q (w 0x7c4565414d8d0a 0x313417d81e9019a 0x282c0a6815117ee 0xc00386850916) (w 0xbe424c8186800f 0x101c27480b3049e 0x3363de865b02a6 0x42c112806715cd)) (q (w 0x1bbc198872f0222 0xb040e9872b0e4e 0x53600182df05ca 0x2b9c01380251bc1) (w 0x1c9c19881110216 0x53415382970e56 0x14840018c3f008a 0x22340668881028a))))) (q (q (q (q (w 0x1ef444188890342 0x8dc0328007110a 0x93c17c807a800f 0x196c0a984070166) (w 0x2094376881e80cb 0x1e001800700f7 0x2ce41a88750dd9 0x1c206886f081a)) (q (w 0xbe431c80b0800f 0x2c6203853d0a76 0x2acc37a83f11c11 0xbac07880f701e6) (w 0x3546d6818b0222 0x114c4598003028a 0x61e2c280b0829b 0x17ac30588110299))) (q (q (w 0x1c246df414d800e 0xfd44e78b450346 0x30e424c84170c2e 0x20b440b882301aa) (w 0x196c2f5860b029a 0x536003845309aa 0x79c11b81a10c15 0x20a440888bc8317)) (q (w 0x354502844483cf 0x4f40a089d707e2 0x62c0f386d519a2 0x196c26a8453029a) (w 0x1b4557414d800e 0x105c23e81c883cf 0x1bd40338027031e 0x137417580f701e6)))) (q (q (q (w 0x3546d68c9f0222 0x20d443a86cf028a 0x20443fd418f881a 0x1cd4374418f831e) (w 0x1fec23b84dd0a52 0x63c43c86d51022 0x1c0a6894b0036 0x1bb2003c237081a)) (q (w 0x15bc441889f1082 0xe84048414d800e 0x35424684b309fe 0xf2c44488ab02a2) (w 0x13a403280cc831f 0x544245802a819b 0x1aa406689371126 0x540f0402b885e))) (q (q (w 0x2232066c019001e 0x24da0aec00302ba 0xac293856d00e2 0x684066800302ba) (w 0x334003814d031e 0x2da4032402b846e 0x3802032c0cd0d52 0x3fa038c48b1432)) (q (w 0xac40f882d00ca 0x8dc0a6818f0342 0x2e1a015c0cd000e 0xf9c11340659022) (w 0x4d4292414d8daa 0x6f440684b1045e 0x1b54668813d00ae 0x196c066800700ca)))))))) (q (q (q (q (q (q (q (w 0xac0c5845309aa 0x3fc0a683ca80cb 0x334003802b00ca 0x286c17c80368057) (w 0x19624c82a9006f 0x3f20c7c56d10e1 0x6640c740fd830a 0x6160668049142a)) (q (w 0x1fec3228499006d 0x21e4438818502a6 0x29dc4b3856f0ada 0x1e11b80070056) (w 0x2dc42fa851f14d1 0x1fa015c3c50b7a 0x3744093812d043a 0x112a03fc14b0dfe))) (q (q (w 0xca40818abd0452 0x5fc0108128824f 0x8c459e40218222 0x31c06480d104ba) (w 0xa4415282950042 0x36b4175870700fe 0x120c27d846b0296 0x1bfc6aa802b04fe)) (q (w 0x15bc418886302a6 0x861df814b10ce 0x2c64088824d0709 0xbac39f8d55008a) (w 0xefc010885f187e 0x20c443182370cee 0x52c43088670ade 0x914003881b10ba)))) (q (q (q (w 0x12c2010c00710ba 0x29c1c78d37146e 0x196c0aa82b70152 0x1dc1f4845309aa) (w 0xb7c10a878d057e 0x2cac0a28a6d147e 0x219c010818b10d6 0x2172010c0071036)) (q (w 0x684435881b0236 0x1c11b87b50042 0xb7c15f81e48057 0x217c409856d062e) (w 0x2cac23e8141029a 0xf9c36a819d027a 0x21ac01584d508a6 0x8dc32d80210342))) (q (q (w 0x1c430881b0f6a 0xae0a588e68043 0x278a08dc49b0361 0x140446781b3058a) (w 0x4b60a2856f01f6 0x1bec69d8e8f17b5 0x2c64419810f0be6 0x51464f80c901a2)) (q (w 0x218c40d80fb1312 0x2184010885b1062 0xa440c34007800e 0x4f60a386fe8043) (w 0x178a066c0cd0f69 0x100c4d481d70302 0x191c00b8011039e 0x5d40608523130a))))) (q (q (q (q (w 0x16c17a40179232 0x4845548771080a 0x16e2298409064e 0x80c4e58b610d81) (w 0x1b542e7865907ce 0x536066805a8243 0x1aa429189bb002d 0x204440f40178cb2)) (q (w 0x161417c88cc82ff 0x54c203853b0a7e 0x150400841818a46 0x61650886cd032a) (w 0x61e00188930dd9 0xd2a0c5c0c10349 0x1e541e182f900ee 0x61c12883d31752))) (q (q (w 0xefc33b83271aaa 0x3340038017046e 0x63c2b88186831f 0x2140668007002e) (w 0x209437640858006 0x2160018085030f 0x1bd406084051d59 0x3dc0798c010896)) (q (w 0x36b4175810b01e2 0x2224274814501aa 0x3340428885103e 0x1c19380030cb2) (w 0x177c06c408582ba 0x1cb404889470e7a 0x1c6c5b283c51346 0xc0a88b331b5a)))) (q (q (q (w 0x1a142458a0b1686 0xc50586ec8123 0x5fc042848b0d0a 0x27a40c94085810a) (w 0x8540de81bf151e 0x299465385850c1a 0x1c6c1e184b50742 0x1aa40a88b3309f6)) (q (w 0x122c50585cf0006 0x3140788a4481b3 0x2e240c684e915fa 0x1c04285cf1856) (w 0x21443b80b2810b 0x24407e88788167 0x6c0c0860e8123 0x1c059848b0122))) (q (q (w 0x44a00dc085046e 0x121424a89ff1a66 0xfcc72685230302 0x21bc51c888d081a) (w 0x1aa400d8839110a 0x21411b80070cb2 0x3342ac87fa8037 0x1c00d8085046e)) (q (w 0x73c12081d68123 0x11cc2f182051376 0x148c2e98153080e 0x2ce0fe86590d52) (w 0x17ac06680fd01b1 0x24434280070036 0x24407e881c8123 0x24600d85eb010a)))))) (q (q (q (q (q (w 0x21bc5ff84b502f5 0x1c042801b0122 0x6c0a680068037 0x3341df84ec810b) (w 0x6c53b8237000e 0x1c24c81808123 0x36604887fb046e 0x364438858703cd)) (q (w 0x21404887fb10f2 0x2e14116408594ee 0x33405940918daa 0x161453b81e68167) (w 0x4436a83e50c12 0x2443fd80b306e6 0x2142e78b230116 0x8dc0038659019a))) (q (q (w 0x12ec27e401b8036 0xac37f827f078a 0x85456c402b8296 0x13a042c5f70bea) (w 0xf141a58a650722 0x11f427f84fb0786 0x2ba4235807e809f 0x16e412d85f509e2)) (q (w 0xafc16081310e5a 0x36b46e889d3043a 0xe4c008407f82a2 0xf0c574834b08c2) (w 0x17d41d58bea8123 0x1cb412d809109fe 0x161403f82a5052a 0x1c1c3a9804f0d46)))) (q (q (q (w 0x1dc21c86ff05d6 0x2fb43c680d70956 0x5c4e88dad1aaa 0x197c33b83bf064e) (w 0x218c00380cd0d52 0x10bc43382371062 0x91400d885d02a2 0x6c40d801b10ba)) (q (w 0x1fe431802a809f 0x13c42d801b1062 0x13e00d886710ba 0xb4c04481c50425) (w 0x206a048c5dd02ea 0x534027c01b009e 0x14461740b3800e 0x1c06683bf09b2))) (q (q (w 0x6c0278867046e 0xb141a0810e809f 0x21ac07d827b028a 0x219c4188863009e) (w 0x206c00d80b310b6 0x1564122404f8036 0x1c11b804f10ba 0x13c090801b019a)) (q (w 0x2fba003c0cd000e 0xeb4682401b9b7e 0x8f4501404f8ef6 0x8ec1fb86208167) (w 0x1a340ee8688819b 0x1b0c33e801081af 0x135432d86d50196 0xcc40798cb68197))))) (q (q (q (q (w 0x110206cc0030dea 0x196c692819702ae 0x3f6227899107fa 0xeb43bd806f0691) (w 0x140c2b2817d0ca2 0xc14227899107fa 0x1284008411380e6 0x2b845088aff0263)) (q (w 0xaa409c414d8cb6 0x5760a981a48273 0x6400780150039 0x3c465a8190801f) (w 0x1c02a865b16b6 0x19f460e809c802b 0x140c089805f075a 0x4dc220801507de))) (q (q (w 0x15422783b301fa 0x3c00383fd0cb6 0x2760a581388033 0x660038b550031) (w 0x2eb2089cae713f9 0x1424282812b163e 0x4dc2208c1d075a 0x196c22780050a06)) (q (w 0x3c1f7814d07fa 0x5600a80070032 0x6bc062820513d1 0x5200cc00f0b9e) (w 0x22a00ac00716aa 0x15400a408b801e 0xd0a00ac4e9000e 0xd1c018838b0aba)))) (q (q (q (w 0x113c1938b9f069a 0x15dc42340c5860a 0x7fc35a41378af6 0x55c5e84139859a) (w 0x113c6928ca3162e 0x15ac017414b87fa 0x307405b402f914a 0x34941b080b78022)) (q (w 0xff42ae80e90382 0xff422887c7194a 0x5f624988c0829b 0xb0410e80291451) (w 0xb94584899d138a 0xa611982a313aa 0x5aa0bfc4e10021 0x5320b5c5230b3a))) (q (q (w 0x53631f8657001a 0x7041b08305016d 0x3294321855d01d2 0xff45d084510f8e) (w 0x2afa05bc657001a 0x83c00840e9817e 0x60636d831f12d2 0x21720c7c3e70339)) (q (w 0x243423e80b7011a 0x207c245882c8323 0xd5448681910327 0x10bc342814e8323) (w 0x206a0cac3550bd6 0x126455f41938326 0x11440ca808d10ba 0x11f40a6408d8322))))))) (q (q (q (q (q (q (w 0x206c246881e829b 0x257a0a6c355029a 0x1aa41aa81930dca 0x17e2046c08d029a) (w 0x2da409d414d8432 0xd5423e800f105e 0x64c5b489928277 0xd5409d800f08fa)) (q (w 0x19240a5408d811a 0x4ee046847d001e 0x222c09d848d10d1 0x234445817d011a) (w 0x4ee1aa882a811b 0x2dc40d849901d1 0x11f422a865709de 0x236046813b06aa))) (q (q (w 0xb340fc8d470401 0x3a67038740816f 0x52e20281010895 0x420bcc03102f1) (w 0x3e622988d101f2 0x10e20bec00f039d 0x3c3ff4191801e 0x65600782f48327)) (q (w 0x24520cbc00f0341 0x3c01c419d801e 0x68600785288073 0x30ba0ccc00f0331) (w 0x3c20d41af801e 0x6fe0078b608367 0x15a0e0c00f1325 0x3c05d4057801e)))) (q (q (q (w 0x16600780588177 0x1cd20e2c00f0759 0x3c0ab41c9801e 0x59e007816682af) (w 0x5a02dc00f00b5 0x3c0c24017801e 0x4860078120830b 0x204a007c00f009d)) (q (w 0x270442e404f8176 0x73e25180108177 0x30445f985070381 0x115c32b83fd1622) (w 0x115c32b8dc28383 0x70440d80db10b2 0x70425a8a2c8383 0x343c41041c1903e))) (q (q (w 0x20b441786e51466 0x7060e084570cae 0x2afc02a8a731035 0x115c32b80bf09de) (w 0x4ec1aa81c1105e 0x1dc6c741c1811a 0x7041aa882883af 0xa34679882c8383)) (q (w 0x8cc09d84570382 0x42c078818883bb 0x1bea0c4c14501a6 0x1dec07b80f3003e) (w 0x112406f88d70222 0x21ac0708c6316ea 0x3860a880030d52 0x330c43088630051))))) (q (q (q (q (w 0x195c006815101c2 0x6240018457051a 0xa405d888c8053 0x62422b828d0eb2) (w 0x4ec0e0808d03ba 0x222452b88bc8053 0x1d6414680291052 0xa609d84570382)) (q (w 0x53a046c4050329 0x17ac417842f14a2 0x53a05dc13b0052 0x15440d842f14ba) (w 0xa405d881f0bd6 0x5e205dc3550276 0x37c0dd81db037a 0x15c27484491866))) (q (q (w 0x18943688657001a 0x2ec22b8c350c52 0x19a2014c0290276 0x13740aa8515006a) (w 0x129436d8c54806b 0x1f3451140bb96b2 0x2f9205dcb590176 0x160a070c9470cde)) (q (w 0x82c09f414f8bb6 0x4ec014815a8313 0x18bc58881a6832b 0x69e31f89d90c56) (w 0x21ba0ddceb70329 0x207c0a280291d6a 0xfec0bb41bb8376 0x12940d341c18b76)))) (q (q (q (w 0x56c024845f1036 0x13bc55f86d90052 0x3d2024c1bb0276 0x18ac31781091a46) (w 0x56c22f80bf1c1a 0x4ec36c863f0052 0x4ec0dd84ef157e 0x42014c1170092)) (q (w 0x1bc00e404987b2 0x1b5c41640bf8062 0x69e25e85a68213 0x208c14680fb105e) (w 0x34482881f105a 0x420ddc13b032a 0x2c441f38b6f1cba 0x116c48784a50c5e))) (q (q (w 0x4240dd877f1036 0xa608b813b0052 0xa601484c90329 0xa40a28eb50329) (w 0x7e00f801c8053 0x44a084c0051139 0x44e001872706da 0x2de11981ff016d)) (q (w 0x4dc4d38b21008d 0x11e0a882c7136e 0x4ee11187330e95 0x6560698e5f1159) (w 0x22da0ddca15114d 0x76e2bd85771bee 0x31c06d87bf10d9 0x22a400a887283bb)))))) (q (q (q (q (q (w 0x5ae323816a83c3 0x796462801510f9 0x79e2bb87b31109 0x7a641780151039) (w 0x7c64378015111d 0x60622684a50301 0x7e643a8015116d 0x776014801503b9)) (q (w 0x20b20feca911119 0x19c426241ff8b92 0x25cc0ec89388403 0x4c6254813083b3) (w 0x12fc2fb83c915e1 0x4e459080b70ce2 0x25ca05bc5c300ba 0x34c65a80dd0556))) (q (q (w 0xa6412540dd8466 0x2f9c12d4203846a 0x4f4101872d0e56 0x442105c0d3028e) (w 0x1060698cb30082 0x1e45ee816d17d1 0x5b61198139059a 0x5b20a6c3cf0299)) (q (w 0x5b606985c30eda 0x83e08883990df5 0x82e014820b03d1 0x11041a78405017d) (w 0x114c20480ad09ae 0x2da109c3270cba 0x84c40f820b02da 0xa4411881d03d2)))) (q (q (q (w 0x227400a8870816f 0x2de1aa80b682db 0x1041cc80750a85 0x1d649c814701ba) (w 0x454248807d0251 0x8fc107870d17d2 0x1e43388af7028e 0x6dc02e8139059a)) (q (w 0x32d203ac0d300ea 0x26aa03ccb9f01e2 0x26a03ec4b517c6 0x1e4208acb551a4a) (w 0x65417c84650396 0x4e2094c3270286 0x1c9c07882cd00fa 0x206c094823f0216))) (q (q (w 0xc9c0698203022a 0x1d440e882d1046 0xa40f480b71052 0x5445f407586aa) (w 0x134705407d90f2 0x3c406689fd1b32 0x12d45aa844b10c6 0x197431083f10d5e)) (q (w 0x21d40fc8233064e 0x6e42bb8579113e 0x13601480750af6 0x1d600180af1045) (w 0x206a05bc6ed1035 0x1e405b40cd82d6 0x1384062801080f3 0x1e205bcb5509ce))))) (q (q (q (q (w 0x29ba03cc0750006 0x11e03c80470526 0x10c0f98e5f0731 0x45440d80db11a6) (w 0x10e01480030ae2 0x48c08580f70225 0x105c30b805d0406 0x2084071852b0826)) (q (w 0x33406d88d3141a 0x10c41481151036 0x3664078891a8087 0x464209806307e2) (w 0x21c05680db05f2 0x114c02a84091036 0x10e1938043111a 0x2ff40c684b512c9))) (q (q (w 0xc9c02182c7136e 0xc0268075008e 0x10e014801503b6 0x2dc023c6ed10d9) (w 0x78400a81f90006 0x1e72026c0290086 0x4640318077104e 0x77420481e9015a)) (q (w 0x7840f2804d111e 0x10e01480150086 0x21d400180af103a 0x412021c8b50086) (w 0x762026c9bb0bb6 0x122021c04301a6 0x16fc0a6404987c6 0x3cc1cc86fb0e4e)))) (q (q (q (w 0x80c0ec8111047e 0x34c65a81470082 0x106014856f0006 0x26cc2a883cf0275) (w 0x6e42bb857907a6 0x15bc020835f036a 0x35a2020c0290bd6 0x76407b80f30732)) (q (w 0x34c65a81470406 0x17611985c70006 0x42429081d101b9 0xa42a2805d19aa) (w 0x1d0c2a840758006 0x31a42b681710602 0x15dc2bc8893163a 0x1d42ba835f06b2))) (q (q (w 0x540208829000a 0x106021840b0052 0x176412805d0085 0x5402e81f9008d) (w 0x20740148041082a 0x1c0d480f48083 0xa4020842f00d2 0x2f443a404186aa)) (q (w 0x17600380f4808f 0x3acc02488451965 0x2fc0f7830d0692 0x24b422180f10202) (w 0x3494227809b02ae 0x33c59e407580aa 0x8fc0ca812303e6 0x80c39388d30466))))))))) (q (q (q (q (q (q (q (q (w 0x8cc0ec85c701b6 0x76c03a881b01b6 0x1a440d40798d52 0x206a043c81d14ee) (w 0x21c03a8079192e 0x21c21781e90052 0x10c02083550052 0x139c0bf40299806)) (q (w 0x10e003886c8083 0x1aa014c1170051 0x15440d406b985a 0x208c109881c80eb) (w 0x21e182801080f3 0x31ac1b9849d039d 0x84400e409b800a 0xc340ce84e717e2))) (q (q (w 0x2c1421484a10262 0x2b632483fd089e 0x2a84563830d0039 0x1aa057c459017e) (w 0x10cc0e1406b88a6 0x12142f740b79242 0x82415b40c5892a 0x2b669280ac819b)) (q (w 0x2ca067c97903c9 0x214c09640b38052 0x1445e80d39166 0xa240dd40db819e) (w 0x10bc0a980db01bb 0x21f2067c029019e 0x33e067888d00aa 0x1445e864b01b9)))) (q (q (q (w 0x54c06780fb085e 0x2a7c0d240db8052 0x78c0b180b90182 0x71c1c985b51a52) (w 0x6ec29187c90cb2 0x231400288bd01a6 0x33c217815301b6 0x389c4a840b98052)) (q (w 0xff4185805f089e 0x20b202fc02902a6 0x3c40ef40b98172 0x33e2dd82c715d6) (w 0x17d206dc4591881 0x57c2dc854f1b42 0x38dc3c781bf00ee 0x15bc023867510fe))) (q (q (w 0x21bc2e4806910f2 0x18cc31b851f01b6 0x261c2c285ab0b52 0xc2c4e18e271ace) (w 0x54c2058527000a 0xa405c806900be 0x2e60148158808f 0x36e01481531bf1)) (q (w 0x2e401480470079 0x20e0148082808f 0x376002805f10f1 0x17c2c2887506fd) (w 0xc02385bb1386 0x359a071c02902a6 0x149c071805f80be 0x38e01480dd02a6))))) (q (q (q (q (w 0x149c071856f00bd 0x17e01480dd02a6 0x7c40f4809d008d 0x18202fc00300be) (w 0x18607d8003034e 0x11c06ec0030139 0x38c002882881c7 0x32404b40e383f6)) (q (w 0x208c28081471956 0xc41282890796 0x3742f580fb02a6 0x30c2023c029008e) (w 0x43c50580c905aa 0x124c09e8ca101a2 0x3ec0018685028e 0x38c023805e812f))) (q (q (w 0x220c096881e808f 0x22140a980030512 0x17c07180470052 0x1cac59d86fa808f) (w 0x14041405f8dea 0x16ec0fa4005808e 0xf2023c0030ade 0x313a002c029000a)) (q (w 0x18201ec0fb023e 0x12030c4ef03ce 0x326c05840058172 0x26d2041c029080e) (w 0x8601480370042 0x1bb201bcbcf02f9 0x218c33a40d1916e 0x14003886d01c7)))) (q (q (q (w 0x41609b86ec81eb 0x1407a800701a2 0x1440d40d18006 0x344001818701a2) (w 0xa44fc80b081a3 0x19ac0a9897f0522 0x18dc08640b18052 0x2c4460859d1a12)) (q (w 0x21ec002886902a6 0x123401488bb0f4e 0x1c2058c00510d2 0x21a40cc88c10552) (w 0x2c44618029000a 0x21a406a882b1176 0x2b7a058c0d1000a 0x3cc07b86fb004e))) (q (q (w 0x3d60a88c9f0222 0x20ac16380d510aa 0x14fa084c00510d2 0x101c31c863b020e) (w 0x18f2083c02902a6 0xa4203855b011a 0x81c19f81a4811b 0x6fc51b85e5041a)) (q (w 0x16ac2d48321033a 0x18dc08688eb0896 0x19dc0a98107011a 0x13a432d88c1002e) (w 0x14434887710f6 0x10fc1a540178052 0xc418783c306a2 0x4fa018cb4909fe)))))) (q (q (q (q (q (w 0xacc08e81bf011e 0x49c00782b50322 0xc400b80130016 0x230443d865b09d2) (w 0x12340a9840710ee 0x4bc014800510d2 0x54446180d5091a 0x21a4001882b0212)) (q (w 0x17ac06888af000a 0x5fa007c0b90162 0x156c00e892d17e2 0x4e01484071582) (w 0x97200bc87702b5 0xa407240318052 0x2c601480e6811f 0x4aa068c02904b1))) (q (q (w 0xa40b940e58052 0x42601483b081cf 0xfba086c029077d 0xa420341138052) (w 0x45e0148190822b 0x11da08cc029088d 0xa40cb411d8052 0x48e0148502823f)) (q (w 0x14d2093c0290341 0xa42e941298052 0x4be01485328257 0x16209cc0290999) (w 0xa40e340598052 0x4fe01481528277 0x372a0a6c02902d1 0xa410f41538052)))) (q (q (q (w 0x566014818482af 0x4a014c02902b9 0x4e229863901ca 0x18cc23c82910105) (w 0x167442e813f1a12 0x14003888f058e 0x20e007881f001e 0x4fc1d587af0041)) (q (w 0x22140018931108e 0x20c446866b10ba 0x1c4478889085e 0x3c40f800f000a) (w 0x151c423881e8107 0x1fec2068a010cd6 0x223c0418ac510de 0x14007885d000e))) (q (q (w 0x21bc74a881e82b7 0x223c0ad88830106 0x20e0078005000e 0x20c0adc0b91115) (w 0xf6c0ab4083801e 0x21ac36d80db11be 0x20ec00e4157800a 0x67a0aeca61017e)) (q (w 0xa401c88ed0312 0x85401884431542 0xb8c14880f100c6 0x51423c810b0222) (w 0x45426b8a6101aa 0x4fc00984530a8a 0x162009c2c702ae 0x36c10d820907b6))))) (q (q (q (q (w 0x792014c13f0db6 0xa4460842f0026 0x35f2009c0831142 0x31c40be859f0166) (w 0x4ac177865d040a 0x45400988a70a46 0x4e0418029027e 0x249c2bb80c50041)) (q (w 0x3c00180050186 0x33144344039858e 0x4fc217803880b3 0x114c0ae40b38026) (w 0x140328042818b 0x4d40654065827e 0x1b5470b8c8f01f2 0x19446184d50cb6))) (q (q (w 0x4fc04188a10166 0x2940b040138026 0x1960028007125e 0xf5453b813f0071) (w 0x1c49780650ff6 0x1960098083000a 0x2e44348a7710f5 0x4e0098065000a)) (q (w 0x37c24c862d13f5 0x114c09f8115018a 0xa441680051036 0x20b40f4866b09ae) (w 0x20c0098029085e 0x20c45080131056 0xa40028bb48053 0x19c11240138026)))) (q (q (q (w 0x1cac39186f50e62 0xa9414a80f71642 0x11e464f82e30222 0xc57b80d5028a) (w 0x1400988671156 0x2e445d4029858e 0x4c014882880cb 0xa403e80648053)) (q (w 0x202a014c013085e 0x4c0148879000a 0xa652184128027 0x1bec0d28027031a) (w 0x269c08880f7042a 0x1dc06a8145193e 0xc6068af70f22 0x4c09f800510ba))) (q (q (w 0x3c40f800f058e 0x1ac40c18d58804f 0x15bc06740838d6a 0x23440668792814b) (w 0x42c17180f10442 0x229c43080d5028a 0x29622982c7014a 0x104c18b82f91289)) (q (w 0x2ce30a86170a9e 0x1e1c1e3819b0035 0x11f424b82b717ea 0x3b200dc467085e) (w 0x105c20882f91c4e 0x3540598a790036 0x114c0018527105a 0x3c0ed80051036))))))) (q (q (q (q (q (q (w 0x135c00985bb0d52 0x15bc5c68083059a 0x294229813f0b76 0x208c0028013004e) (w 0x9c0098005014a 0x206c24c80208037 0x4fc00d8039000a 0x1bf4028401b885e)) (q (w 0x1e6410a82b702aa 0x51460689a71762 0x20aa010c8c11056 0x21a40108051998a) (w 0x2e400980050036 0x37c417e401b804e 0x13143ae87670012 0x19c42a783a51212))) (q (q (w 0x248407b86150c2e 0x16ec6ac86b115ee 0x17ac035801a8013 0x6e01386a90026) (w 0xf52013cabf1181 0x8546e7406b800a 0x1dc163813f034a 0x29dc40e8c0d0292)) (q (w 0x2be40184083800a 0x5d409d811705f2 0x187c46d88730a46 0x6344c082310c32) (w 0xb1c01c87fb0106 0x4540358a77103a 0x4fc00d8013000a 0x1405c88688063)))) (q (q (q (w 0x1fec00b8b588073 0x1400d8051002f 0x6e05c80310072 0x222a018c04310d1) (w 0xadc3ce403983e2 0x234437a820900ce 0x3cc07b82750222 0x35464f814501e2)) (q (w 0x10e0fc81e903ca 0x1c0218811105d 0x6c0098003000a 0x18d431b808c80a3) (w 0x114c4998ab3020e 0x38fa035c4d50cb6 0xaa45a4830f03ae 0x182c0138453028a))) (q (q (w 0x16c00780130bd6 0x20ac00d88c300d6 0xe4002803100a2 0x21fa007c01b001e) (w 0x14007887b000e 0x6c0188a770036 0x5a002c0b9000a 0x62a007c7fb00ba)) (q (w 0x109c00e80bf01a2 0x72009c1130252 0x104091844f125a 0x5e0568d25011e) (w 0x221c11280670221 0x1bbc07b8ae70e5e 0x75414a89e30e4e 0x269c16f8b21026e))))) (q (q (q (q (w 0x33e4460401b858e 0xc00d4041802e 0x5c40d405182a2 0x249c2dc860880bb) (w 0xf0c2c2859319ca 0x2bec05580d7136a 0x20b43358b8f0926 0x2084412805d0dc6)) (q (w 0x20a40a380050d52 0x1460018051103a 0xaa442e80171119 0x207c0a282c705be) (w 0x72028c05110de 0x2b2a02ec08f0162 0x2e7c56682df019e 0xb1c2f5844f002e))) (q (q (w 0x72033c151000a 0x19c08181010246 0x106071804100a2 0x10602088750ce9) (w 0xb1c00b86df1119 0x106020885d10de 0x208400b82471059 0x20ac40e8005104a)) (q (w 0x14400180411036 0x14600181048083 0xc00dc1450035 0xdb417f802880cf) (w 0x35413a82950dea 0x1416382df1102 0x36b4298809f01ee 0x2bdc0018145058e)))) (q (q (q (w 0x39341638009058e 0x4dc03385eb00a2 0x2600280030082 0x54414a8bfb128d) (w 0xb8c59080f5054a 0x35451784bf148e 0x222c163815112aa 0xc0208009115e)) (q (w 0x2e4020800300f6 0x10bc4c781fe8013 0x263c415402990ee 0x10403080288083) (w 0x20b2014c0b90012 0x22ea020c82b00d2 0x12f458540519012 0x1044c7800880c3))) (q (q (w 0x1fc40d406b8012 0x21dc014800300d6 0x294c44d40298012 0x22035c0051132) (w 0xa605c802900c2 0x56a01bc117006d 0x186014800903fa 0x2bac58088950141)) (q (w 0x220403dc0fb058e 0x140048029103e 0x20e4123407f80c2 0x2204030807f110a) (w 0x97a041c0050052 0x247c54481770862 0x1484030866b0382 0x34441856b0b76)))))) (q (q (q (q (q (w 0x1fc44080831116 0x14004802901f6 0xf9c0278cd08013 0x140c086db08a6) (w 0x1441e801a8053 0x1860848d06809f 0x13e002804f1041 0xa203fc0b91131)) (q (w 0xa4416408389ae 0xa6004806709ae 0x7da046c0750011 0x30e45a283f5104a) (w 0x1e429085950932 0xc04685630012 0xa602780670052 0x24014856d00f1))) (q (q (w 0x6a014c067009e 0xa440e8029106a 0x19e02e81928053 0xa4414884b0035) (w 0x13bc04180268037 0x21ea014c0090036 0x6c014808d8172 0x2402a80588053)) (q (w 0x184014801b1056 0x6c04640298012 0x6c03240298052 0x3a540dd401b8052) (w 0x35641358dc10a9a 0xa621780fb058e 0x166027807b0035 0xdb2014c01b0052)))) (q (q (q (w 0x1ab4134859507f6 0xb34165861f0c36 0x13c6e089ff0876 0x3632030c01b01f6) (w 0x18c16a8061062e 0x2ed44128041007a 0x6c21780090052 0x35c2c98ce4807b)) (q (w 0x4a4261847d136a 0x27743358eab06ee 0x10407d8459015e 0xa45da80ff104a) (w 0x10bc0048003007a 0xa6002804f0036 0xf653b80411035 0x10bc05d81ad1181))) (q (q (w 0xa441580090036 0x16402840298172 0xa441480290036 0x84c052401b8172) (w 0xa6004801b00aa 0xa400d80210011 0x38b4109822a8043 0x170416e8265052e)) (q (w 0x30c49385770b86 0x17ac00486a900aa 0xb1c33586850006 0x84002801b1b3e) (w 0x20403940218172 0x22435280370cf2 0x2a405386e903d6 0xb8c14882150dfa))))) (q (q (q (q (w 0xfa408685eb05be 0xb1c2c0878f02aa 0x1400480210036 0x16043c78077028a) (w 0xb1c010801b10fa 0x54c16d81108053 0x1c442fd80e7004a 0x251c377856716f6)) (q (w 0x170c2e08297054e 0x249c4da8ca908c6 0x20d443d85711192 0xa42c382c710ea) (w 0x1401088710036 0xde1cf80e8804b 0x94006817710e5 0xb1c010801b0052))) (q (q (w 0x860028820801b 0x248435883a50401 0x6c2dd800909de 0x1d40f68098804b) (w 0xa639187310446 0x20740148037122d 0x14847038ad30b76 0x8400d858b0ad6)) (q (w 0x941318009001a 0x381c5c6872b0ea6 0x1aa40ed858b0a42 0x842b58a8915a6) (w 0xc00d85bb001a 0x2400680788043 0x1bbc38880e6804b 0x20ac01080248053)))) (q (q (q (w 0xa2006c0b9001a 0xb1c05b4021805a 0x16ec2b8800d15d6 0x10bc035803d0036) (w 0x6a012c65f001a 0x5ba01bc00d1ade 0x8e41b68d6512da 0x9ac02585c30c3a)) (q (w 0x37047558aeb19da 0x9405e80eb01f6 0x6c2b8803715ea 0x197c006842f00d6) (w 0x197c006803d058e 0x1874000846e804b 0x1c245bd852f0052 0xa9c2bb85c31aba))) (q (q (w 0x32a449388c9052e 0x342c38571136a 0x9400d8d9f0cd6 0x27744484001858e) (w 0x6c6cf800d0002 0xc00282c7004a 0x11c1ef88908003 0x3400d889301f6)) (q (w 0xde0028003004a 0x209400d82470049 0x60018001006e 0x42a012c00500fe) (w 0xc2908e07110e 0x51407d88af004a 0x34033803f0036 0x4a012c0090002)))))))) (q (q (q (q (q (q (w 0x253c1da8053132e 0x1aa419580ef069e 0x2422c801b0bd6 0x3162005c06f0016) (w 0x2c452802f004a 0x405c8067028a 0x2e00484a50036 0x400581ad004d)) (q (w 0x9a005c00909de 0x13bc5ac8869198a 0x4006842f0012 0x20aa004c0b90016) (w 0x605c80090002 0x2204004c4dd0135 0x1f3c44e8007013a 0x2e000800502da))) (q (q (w 0x1ac005812d112d 0x226444e816d002a 0x400280031126 0x4427181268017) (w 0x1b3408e81c90262 0x17b438f400d95c2 0x1bd427f85510222 0x3cc24187491632)) (q (w 0x233c37f827f04ea 0x2dc40228c3f03f2 0x3403e852102a2 0x5c51c887f0ada) (w 0x4ba009c0030002 0x4c26e84a508b2 0x140f2801710fe 0x92401d40138002)))) (q (q (q (w 0x8c65b80c9110e 0x5e16080fb02a2 0x31a4743837d0361 0x5c5af896d0052) (w 0x17cc08780230582 0x54425b8c3f16e2 0x262405e840b0a42 0x22f200bc0fb0ada)) (q (w 0x5c06981fd0012 0x4c0008069118a 0xe2009c00b0006 0x22dc00180178dda) (w 0x10c45f401b8002 0x3c001801b0106 0x1c462803110ee 0x2302007c0010026))) (q (q (w 0x3c461887b0232 0x313406c40138002 0x123413a8c9f01ee 0x54401888af01aa) (w 0x22ec2a2860b0072 0x23040058013023e 0x4007887b1186 0x2d6400688c28027)) (q (w 0x328200dc001085e 0x26240a882751632 0x6c02888af0006 0x96009800f1182) (w 0x129422c81b315a9 0x230c00d80251116 0x2304009842f16b2 0x3e0008005001e))))) (q (q (q (q (w 0xb4180401381ba 0x238464481390706 0x1cfc04d807d0b0e 0x19fc0e98d3b09ba) (w 0x1b40a28a6d08f2 0x1484205805510fe 0x42b681f90d0a 0x6c40880308037)) (q (w 0x4c0f8800b001e 0x39458f40138002 0x17400e8427175a 0x48c1fe84490226) (w 0x196c3428055089e 0x6e00088c310f6 0xc415480d500e1 0x67c0bc401d8002))) (q (q (w 0x15c6dd81c5037a 0x63c409832901be 0x135432d86d507ce 0x22ea012c00508a6) (w 0x7401c8025016a 0x151460e801b0062 0x4c43d88c3001e 0x732009c0050002)) (q (w 0x2cd433f88c703a6 0xaa40a28a6d193e 0x26242b686850a42 0x2c007800301f6) (w 0x12ec6bc401b8026 0x1e641f48034804b 0x25402e806f147e 0x9e26e809b1176)))) (q (q (q (w 0x124c1548dd501c1 0xb1424982a91746 0x960128c8b1a82 0x944458459004d) (w 0x1a140058003028a 0x6c46188af001e 0xc2005c0010026 0x4009800b14ee)) (q (w 0x22dc10980168017 0x2c454800110fe 0x48c4ef8b9e801f 0x443f800b1152) (w 0x4c00780308027 0x17a007c0030002 0x20cc01180c905aa 0x51464f88c7021e))) (q (q (w 0x1a446280fb116e 0x3c53b80310002 0x2cb2007c0010006 0x532009c27f15d2) (w 0x5f40df80a30266 0x2142fb85af042a 0x11840d580490022 0x1cb412d801306ba)) (q (w 0x45c33b82a5052a 0x1c00681eb0b0a 0x1c5a00bc0050002 0x96c009848308d6) (w 0x3744160821d0e5a 0x1a8c2c2801713a6 0x12ac0488131022e 0x3554383878f00ee)))))) (q (q (q (w 0x15c409e8dad04ea 0x79433b800d00fa 0x542778151013a 0x7840fc80070226) (w 0x14000816d0016 0x26840108b948027 0x161c1548b91042e 0x5e0a28a6d118e)) (q (w 0x5c0f28667035d 0x7c4090807d0ae2 0x1c08980030026 0x7840fc800f002a) (w 0x14000816d0016 0x36ac019843a801f 0x4e07d817b096a 0x27fa00bc569010d))) (q (q (w 0x3594134861f0126 0x20cc01180c905aa 0x3ec0a28c9f021e 0x3e007800b0006) (w 0x2ca4622805d1759 0x173c0ac844f064e 0xff408988c30cb2 0x230c43d808b0002)) (q (w 0x4005800f114a 0xe40ac88c1003a 0x229432c808b0b9e 0x3c43d88c30016) (w 0x1b8002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,67),(2,229),(3,17114497145),(4,1148556459619655893),(5,16643842113),(6,140204713058517),(7,16643989569),(8,14631420108),(9,140203907670103),(10,17114521721),(11,68010047306143817268764832),(12,5172638445068806067162994609471660),(13,136355615785025),(14,1117009264209829953),(15,9798991877),(17,2147663877),(21,4169441595551012896833),(24,136353669955668),(28,1117015861346697302),(32,1117009813898453056),(38,140203236384958),(41,117112150016204),(45,140203236532439),(46,14295408774),(52,139102516093015),(55,1122439),(59,1187977),(74,9408920465211793768568),(75,68727060832343),(85,8389402704),(92,249),(96,15503515783),(108,14942299595602198052868),(115,160531650748420),(126,1148557009308278997),(127,1035953266741813312),(141,309517049787064624259074138116),(144,140203907670241),(156,309519165886927355518149574700),(165,1108007568553853075),(167,140203236384934),(178,508963389520404559),(179,16174760113),(209,68727060791341),(235,123709555245201),(289,68723839205408),(314,1819516378978721824),(360,8892402614602286104749),(362,5838544903),(407,1040450275071107208),(640,57181517570055),(662,534854477731978015660810477628),(691,563007134804615245),(747,116556286443604),(775,1080989263015518272),(885,1751936540138848260),(1132,5838733332),(1136,563012082741321796),(1191,118761014739080),(1307,1148553160883396798),(1324,1148553160883421371),(1339,712789),(1386,631425893449098665299034153170),(1390,4612172464368527310884),(1413,8389402718),(1422,544994935452770340),(1450,127008492937429),(1515,1117025213370474616),(1536,8523395679381877997718),(1615,4362256404),(1621,6509740052),(1696,68723839320096),(1789,2150175607069896720337864199553028),(1795,508963939410526255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x7a010c05b0071 0x3dc60080d90182 0x13a40a58c9f01e2 0x175c01c80d504ea) (w 0x22bc19380fd00b6 0x230c00588a50cb2 0x51400d88bb10f6 0x3c4608001001e)) (q (w 0x13a45aa801c8037 0x6c01080011186 0x3c45288c310f6 0xb4200dc0010016) (w 0x645eb801102ce 0x12d451b804d14b2 0x124c6a084fb057e 0x23040a884ef0cb2))) (q (q (w 0x2c45285cf001a 0x36000800f1186 0x3445d88af0055 0x3600780030036) (w 0x34008ca770bad 0x36005800f0036 0x230c00581211149 0x4007800d1116)) (q (w 0x230411082428033 0x14c1f48ad50f32 0x1bc0a7894f069e 0x51402e80c10656) (w 0x2294461809508b2 0x22ec006888b0016 0x4002800f0032 0x3c00d800b0022)))) (q (q (q (w 0x4417800b8172 0x3242b38dfa801b 0x32ac0558b0b0046 0x208c07f8501028e) (w 0x209441080fb0026 0x2c02080050016 0x4018800d0006 0x20a40068015103a)) (q (w 0x3e005882b0016 0x2c00a80971039 0xc4005881d0082 0x40068015001e) (w 0x207a007c00b1056 0x3c414800b0012 0x3400a881d00d2 0x20ac00080310016))) (q (q (w 0x68c09c40098016 0x44243811a8023 0x23847038b1d005a 0x462c3852102ca) (w 0x49438880e715b9 0xb5429686eb0562 0x43c01180c70192 0x4e07d858711b2)) (q (w 0xfa40eb832f002d 0x5040a1878700ee 0x208400888230026 0x11642f5860f104a) (w 0x207402080050016 0xc018800b103e 0x3400a8009001e 0x2c41540018002))))) (q (w 0x1c41540018002 0x2c00680010816 0x172 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  intro h12 h14 h20 h27 h28 h44 h58 h59 h64 h78 h79 h92 h96 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4039,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1154 u151 151),(R u121 Z2100 121),Z2893⟩,⟨⟨Z289,Z4133,Z289,Z289⟩,(R u21 Z1462 21),Z2332,(R u121 Z3150 121)⟩,⟨(R u79 Z551 79),(R Z1734 u36 36),Z2462,Z3355⟩,⟨Z925,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4071 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u14 Z1512 14),Z2361,Z3207⟩,⟨(R u14 Z684 14),(R u100 Z1796 100),(R u57 Z2490 57),Z3506⟩,⟨(R u92 Z1017 92),(R u37 Z1960 37),Z2792,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1280 121),Z2217,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1554 27),Z2394,Z3259⟩,⟨Z777,(R u100 Z1855 100),Z2592,Z3641⟩,⟨(R u85 Z1062 85),Z2009,Z2814,Z4002⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,(R u27 Z1353 27),Z2276,(R u92 Z3085 92)⟩,⟨(R u14 Z478 14),(R (R Z1630 u64 64) u160 160),(R u79 Z2421 79),(R Z3312 u96 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1882 37),(R Z2642 u116 116),Z3754⟩,⟨(R u85 Z1105 85),(R u100 Z2049 100),Z2853,(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2112,(R Z2906 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4137,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1487 85),Z2340,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u100 Z1751 100),Z2471,Z3380⟩,⟨Z932,(R u101 Z1932 101),Z2765,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4075 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1215,Z2167,(R u121 Z2933 121)⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,(R u14 Z1516 14),Z2372,Z3211⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z1800 100),Z2553,Z3522⟩,⟨(R u92 Z1026 92),(R u37 Z1971 37),Z2796,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,(R u121 Z2978 121)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1562,(R Z2406 u15 15),Z3263⟩,⟨(R u14 Z791 14),(R u100 Z1866 100),Z2604,Z3649⟩,⟨(R u85 Z1068 85),Z2025,Z2829,Z4007⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4121,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3105⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1666 1) 37),(R u79 Z2427 79),(R Z3316 u96 96)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2646,Z3810⟩,⟨(R u85 Z1111 85),(R u100 Z2055 100),Z2858,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2910 u116 116)⟩,⟨⟨(R u79 Z346 79),Z4141,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1500,(R u14 Z2344 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1755,Z2481,Z3488⟩,⟨(R u27 Z954 27),(R u101 Z1936 101),Z2769,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4081,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2181,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u14 Z1520 14),(R Z2380 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1810,(R (R Z2563 u58 58) u178 178),Z3546⟩,⟨(R Z1038 u116 116),(R u101 Z1985 101),Z2800,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1317 92),Z2252,(R u121 Z2982 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u79 Z1595 79),(R u79 Z2412 79),Z3295⟩,⟨(R u12 Z796 12),(R (R u100 Z1870 100) u116 116),(R (R Z2616 u59 59) u179 179),Z3665⟩,⟨Z1076,(R Z2033 u36 36),Z2838,Z4011⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z2437,Z3321⟩,⟨Z903,(R u101 Z1895 101),Z2658,Z3821⟩,⟨(R u21 Z1130 21),Z2064,Z2869,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4066 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,Z2148,(R u57 Z2925 57)⟩,⟨⟨Z370,Z4145,Z370,Z370⟩,(R u14 Z1506 14),(R u14 Z2348 14),Z3200⟩,⟨(R u79 Z657 79),Z1782,Z2485,Z3498⟩,⟨Z972,(R u101 Z1940 101),Z2777,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1549 u78 78) u96 96),Z2385,Z3242⟩,⟨(R u79 Z772 79),(R u100 Z1846 100),(R Z2588 u116 116),Z3613⟩,⟨(R u21 Z1052 21),(R u101 Z1996 101),Z2806,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1328 92),(R u100 Z2260 100),(R u121 Z3036 121)⟩,⟨(R u12 Z474 12),Z1609,Z2416,Z3302⟩,⟨Z830,(R u37 Z1876 37),Z2632,Z3690⟩,⟨(R u21 Z1081 21),(R u100 Z2044 100),Z2842,Z4015⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4129,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1449 21),(R u101 Z2322 101),(R u121 Z3137 121)⟩,⟨(R u12 Z521 12),Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨(R u21 Z1141 21),(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184),(R Z4033 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4040,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z2899⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4134,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1475 85),(R u14 Z2333 14),Z3155⟩,⟨(R u79 Z556 79),(R Z1735 u36 36),Z2464,Z3357⟩,⟨Z927,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4072 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1203 u20 20),Z2164,(R u121 Z2930 121)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,Z1513,Z2366,Z3208⟩,⟨(R u14 Z687 14),(R u100 Z1797 100),(R u121 Z2516 121),Z3517⟩,⟨Z1018,(R u37 Z1961 37),Z2793,Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1282 u91 91),Z2218,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1557,Z2399,Z3260⟩,⟨(R u14 (R u12 Z788 12) 14),(R u100 Z1857 100),(R Z2593 u116 116),Z3642⟩,⟨(R u85 Z1064 85),Z2011,Z2815,Z4003⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u27 Z1358 27),(R u37 Z2278 37),(R u92 Z3091 92)⟩,⟨Z479,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2424 79),(R Z3313 u96 96)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),(R Z2643 u116 116),Z3755⟩,⟨(R u85 Z1106 85),(R u100 Z2050 100),Z2854,(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),Z2117,(R Z2907 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4138,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1490 85),Z2341,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1752 100),Z2475,Z3388⟩,⟨Z934,(R u101 Z1933 101),Z2766,Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1220,Z2168,(R u121 Z2935 121)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R u14 Z1517 14),(R Z2377 u78 78),Z3227⟩,⟨(R (R u14 Z694 14) u142 142),(R u100 Z1801 100),Z2557,Z3524⟩,⟨Z1027,(R u37 Z1972 37),Z2797,Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,(R u121 Z2979 121)⟩,⟨(R u12 Z462 12),(R u27 Z1566 27),(R Z2408 u15 15),Z3291⟩,⟨(R u14 Z793 14),(R (R u100 Z1867 100) u116 116),Z2610,Z3651⟩,⟨(R u85 Z1069 85),Z2026,Z2830,Z4008⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨(R (R Z507 u76 76) u78 78),(R u37 (R u1 Z1672 1) 37),(R u79 Z2428 79),Z3317⟩,⟨Z883,(R u101 Z1891 101),Z2648,Z3816⟩,⟨(R u85 Z1112 85),(R u100 Z2056 100),Z2859,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2911 u116 116)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1501,(R u14 Z2345 14),Z3187⟩,⟨Z618,Z1758,Z2482,Z3491⟩,⟨(R u27 Z956 27),(R u101 Z1937 101),Z2770,Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,(R Z2381 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z752 79),Z1811,(R (R Z2565 u58 58) u178 178),Z3551⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),Z2802,Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1322,(R u100 Z2254 100),(R u121 Z3026 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u79 Z1599 79),Z2413,Z3296⟩,⟨Z797,(R u37 Z1873 37),(R (R Z2618 u59 59) u179 179),Z3668⟩,⟨(R u21 Z1077 21),(R Z2034 u36 36),Z2839,Z4012⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4126,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 (R u65 Z1698 65) 101),Z2439,Z3322⟩,⟨(R Z904 u20 20),(R u101 Z1896 101),Z2700,Z3823⟩,⟨(R u21 Z1131 21),(R u57 Z2067 57),Z2875,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4068 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,Z2152,(R u57 Z2926 57)⟩,⟨⟨Z383,Z4146,Z383,Z383⟩,Z1507,(R u14 Z2349 14),Z3204⟩,⟨(R u79 Z660 79),Z1785,Z2486,Z3500⟩,⟨Z981,(R u101 Z1941 101),Z2778,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1550 u78 78) u96 96),Z2387,Z3245⟩,⟨(R u79 Z773 79),(R u100 Z1848 100),(R Z2589 u116 116),Z3632⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z2811,Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1331,Z2261,(R u121 Z3037 121)⟩,⟨(R u12 Z475 12),Z1620,(R u79 Z2417 79),Z3304⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),Z2636,Z3750⟩,⟨(R u21 Z1083 21),Z2045,Z2849,Z4016⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,(R u21 Z1456 21),Z2325,(R u121 Z3138 121)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1729,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3351⟩,⟨Z922,Z1905,(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184),(R Z4035 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z2900⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4135,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1481 85),Z2335,Z3158⟩,⟨(R (R Z562 u76 76) u91 91),(R u100 Z1749 100),Z2465,Z3372⟩,⟨Z929,(R u37 Z1911 37),Z2753,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4073 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u20 20),Z2165,(R u121 Z2931 121)⟩,⟨⟨Z403,Z4151,Z403,Z403⟩,(R u14 Z1514 14),Z2367,Z3209⟩,⟨(R u14 Z690 14),(R u100 Z1798 100),Z2537,Z3519⟩,⟨(R u92 Z1020 92),(R u37 Z1969 37),Z2794,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,Z2219,(R u121 Z2976 121)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u27 Z1558 27),(R Z2404 u15 15),Z3261⟩,⟨(R u14 (R u12 Z789 12) 14),(R u100 Z1862 100),Z2594,Z3644⟩,⟨(R u85 Z1065 85),Z2019,Z2823,Z4004⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4119,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u92 Z3097 92)⟩,⟨Z495,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,(R Z3314 u96 96)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2644 u116 116),Z3756⟩,⟨(R u85 Z1107 85),Z2051,Z2855,(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2135,(R Z2908 u116 116)⟩,⟨⟨Z336,Z4139,Z336,Z336⟩,(R u85 Z1493 85),(R u14 Z2342 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1753 100),Z2476,Z3445⟩,⟨Z936,(R u101 Z1934 101),Z2767,Z3907⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4077 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1221,Z2169,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1518,(R Z2378 u78 78),Z3231⟩,⟨(R (R u14 Z695 14) u142 142),Z1808,Z2560,Z3525⟩,⟨(R u92 Z1029 92),(R u37 Z1974 37),Z2798,Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,(R u121 Z2980 121)⟩,⟨(R u12 Z463 12),(R u27 Z1571 27),Z2409,Z3292⟩,⟨(R u12 Z794 12),(R (R u100 Z1868 100) u116 116),Z2613,Z3661⟩,⟨(R u85 Z1073 85),Z2027,Z2832,Z4009⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4123,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 Z1435 92),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨(R (R Z508 u76 76) u78 78),(R u37 (R u1 Z1677 1) 37),Z2429,Z3318⟩,⟨Z901,(R u101 Z1892 101),Z2649,Z3817⟩,⟨Z1128,Z2057,Z2862,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R (R Z2142 u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u14 Z1503 14),Z2346,Z3198⟩,⟨(R (R Z644 u5 5) u15 15),Z1763,Z2483,Z3495⟩,⟨(R Z959 u20 20),(R u101 Z1938 101),Z2771,Z3912⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1544,Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z756 79),Z1817,(R (R Z2566 u58 58) u178 178),Z3608⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),Z2803,Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1325 92),Z2255,(R u121 Z3027 121)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1601 u91 91) u96 96),Z2414,Z3298⟩,⟨(R u79 Z812 79),(R u37 Z1874 37),(R (R Z2619 u59 59) u179 179),Z3670⟩,⟨(R u21 Z1078 21),(R u100 Z2042 100),Z2840,Z4013⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4127,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u101 Z2317 101),Z3129⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1703 65) 101),Z2444,Z3325⟩,⟨(R Z906 u20 20),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4069 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1197,Z2156,(R u57 Z2927 57)⟩,⟨⟨Z394,Z4147,Z394,Z394⟩,(R u14 Z1510 14),Z2356,Z3205⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1787 u36 36),Z2487,Z3501⟩,⟨(R Z983 u91 91),Z1958,Z2790,Z3917⟩⟩,⟨⟨⟨Z87,Z4087,Z87,Z87⟩,(R u121 Z1268 121),Z2201,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1552 u78 78) u96 96),Z2388,Z3246⟩,⟨(R u79 Z775 79),(R u100 Z1851 100),(R Z2590 u116 116),Z3635⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),Z2812,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1339,(R u100 Z2263 100),(R u121 Z3039 121)⟩,⟨(R u14 Z476 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3307⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),Z2639,Z3752⟩,⟨(R u21 Z1085 21),Z2046,Z2850,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4131,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u21 Z1458 21),Z2329,(R u121 Z3143 121)⟩,⟨(R u27 Z528 27),Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3352⟩,⟨Z923,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3870⟩,⟨(R u21 Z1143 21),(R u121 Z2093 121),Z2887,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z2901⟩,⟨⟨(R u79 Z331 79),Z4136,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1484 85),(R u14 Z2339 14),Z3168⟩,⟨(R u12 Z566 12),(R u100 Z1750 100),Z2469,Z3378⟩,⟨Z930,(R u37 Z1913 37),Z2764,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4074 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1214,Z2166,(R u121 Z2932 121)⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,Z1515,Z2369,Z3210⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1799 100),Z2541,Z3521⟩,⟨(R u92 Z1023 92),(R u37 Z1970 37),Z2795,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1305,Z2220,(R u121 Z2977 121)⟩,⟨Z459,(R u27 Z1560 27),(R Z2405 u15 15),Z3262⟩,⟨(R u14 (R u12 Z790 12) 14),(R (R u100 Z1865 100) u116 116),Z2600,Z3645⟩,⟨(R u85 Z1066 85),Z2021,Z2824,Z4006⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4120,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),(R Z3099 u116 116)⟩,⟨Z505,Z1659,(R u79 Z2426 79),(R Z3315 u96 96)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R Z2645 u116 116),Z3757⟩,⟨(R u85 Z1109 85),(R u100 Z2054 100),Z2856,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2909⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1496,Z2343,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1754 100),Z2477,Z3447⟩,⟨(R u27 Z953 27),(R u101 Z1935 101),Z2768,Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4078 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1227,Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u14 Z1519 14),(R Z2379 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z697 14) u142 142),Z1809,(R (R Z2562 u58 58) u178 178),Z3545⟩,⟨(R u92 Z1032 92),(R Z1983 u167 167),Z2799,Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2251 100),(R u121 Z2981 121)⟩,⟨Z469,(R Z1577 u15 15),Z2411,Z3293⟩,⟨(R u12 Z795 12),(R (R u100 Z1869 100) u116 116),(R (R Z2615 u59 59) u179 179),Z3663⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,Z2837,Z4010⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4124,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨(R (R Z511 u76 76) u78 78),(R u37 (R u1 Z1678 1) 37),Z2435,Z3319⟩,⟨Z902,(R u101 Z1894 101),Z2652,Z3820⟩,⟨Z1129,Z2061,Z2863,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4065 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1191,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z369,Z4144,Z369,Z369⟩,Z1504,(R u14 Z2347 14),Z3199⟩,⟨(R u79 Z656 79),Z1765,Z2484,Z3496⟩,⟨Z969,(R u101 Z1939 101),Z2776,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1547 u78 78) u96 96),Z2383,Z3239⟩,⟨(R u79 Z762 79),(R u100 Z1845 100),(R (R Z2567 u58 58) u178 178),Z3610⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),Z2804,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1326 92),(R u100 Z2257 100),(R u121 Z3028 121)⟩,⟨(R u12 Z473 12),Z1608,(R u79 Z2415 79),Z3301⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 Z1875 37),(R (R Z2620 u59 59) u179 179),Z3689⟩,⟨(R u21 Z1080 21),(R u100 Z2043 100),Z2841,Z4014⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1447,(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1704 65) 101),Z2450,Z3327⟩,⟨Z920,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u21 Z1140 21),(R u57 Z2074 57),(R (R Z2881 u64 64) u184 184),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u96 96),Z35,Z35⟩,Z1198,Z2160,(R u57 Z2928 57)⟩,⟨⟨Z399,Z4148,Z399,Z399⟩,Z1511,Z2358,Z3206⟩,⟨(R u14 Z683 14),(R Z1788 u36 36),Z2488,Z3505⟩,⟨(R Z988 u91 91),(R u37 Z1959 37),Z2791,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u121 Z1271 121),Z2205,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1553,Z2390,Z3258⟩,⟨(R u79 Z776 79),(R u100 Z1853 100),(R Z2591 u116 116),Z3639⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),Z2813,Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1352 27),(R u100 Z2266 100),Z3052⟩,⟨(R u14 Z477 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2420,Z3311⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),(R Z2641 u116 116),Z3753⟩,⟨(R u85 Z1103 85),(R u100 Z2048 100),Z2851,(R (R Z4019 u20 20) u96 96)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4132,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1461 21),Z2330,(R u121 Z3144 121)⟩,⟨(R u27 Z532 27),Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3353⟩,⟨Z924,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨(R u21 Z1144 21),(R u121 Z2096 121),Z2888,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
