import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886278208) (lf 57349) (lf 57349)) (lf 1532077) (lf 1695949) (lf 1007723)) (node (node (lf 918828892453707908) (lf 17046683715) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607889) (lf 16174948497) (lf 811059)) (node (lf 47832446984199) (lf 4362575931) (lf 14698569883) (lf 141303352131776)) (node (lf 12953329809) (lf 106115557105825) (lf 53332622934048) (lf 85771570872336))) (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 7315628109) (lf 132507057627309)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 8043744303020015894674) (lf 1859763)) (node (lf 10067542152) (lf 106115557187741) (lf 6241820749) (lf 3227943)) (node (lf 55528894275589) (lf 1630403) (lf 6913040483) (lf 10469269532))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 6375989319) (lf 132507192058031)) (node (node (lf 46731190509587) (lf 16107044971) (lf 46731190509587) (lf 46731190509587)) (lf 1098977826827436180) (lf 1098999269653250196) (lf 8523833435)) (node (lf 103914386186381) (lf 4362592303) (lf 1008927826794610844) (lf 3342661)) (node (lf 1368103) (lf 125907840311429) (lf 1099008066820260004) (lf 139648446742556))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 62128917192781) (lf 508967238012370992)) (node (lf 14295474325) (lf 1107989974220062870) (lf 1108003719927611542) (lf 69827176415294)) (node (lf 2214830097) (lf 140200551833775) (lf 8523604055) (lf 3293523)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 131407143297191) (lf 14362632278)))) (node (node (node (node (lf 548871) (lf 14362673238) (lf 548871) (lf 548871)) (lf 1925307) (lf 1695939) (lf 2056427)) (node (node (lf 113261375783055) (lf 125358553464916) (lf 113261375783055) (lf 113261375783055)) (lf 1466419) (lf 5839167571) (lf 2056437)) (node (lf 14429642887) (lf 35738221977645) (lf 53332555817045) (lf 3252619)) (node (lf 1008911880453062800) (lf 869299194305052832) (lf 123710025212065) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 14027432077) (lf 1957999)) (node (node (lf 3025491222364862709779) (lf 15772418144) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33538661720085) (lf 50583239802948) (lf 16443547829)) (node (lf 102814874558611) (lf 106115557073053) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 95119098552453) (lf 55531042086981) (lf 1876069) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 139650191573046) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 14966989007) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 34638307680279) (lf 51682885648406) (lf 16846119099)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 6510338139) (lf 3342663)) (node (lf 10847144907794593103878) (lf 56630687948871) (lf 1099008066820014244) (lf 12080930868))) (node (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 97318524493969) (lf 15101206735) (lf 141303419347153)) (node (lf 99516339626117) (lf 4228341811) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 6509830161) (lf 1581121) (lf 123710025162959) (lf 3342691)) (node (lf 97318121808009) (lf 14027382921) (lf 1108012517094375590) (lf 15435874339)))) (node (node (node (node (lf 1204357) (lf 1376363) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 1925339) (lf 62129722662957)) (node (node (lf 114910844690577) (lf 131955623329876) (lf 114910844690577) (lf 114910844690577)) (lf 3959873587) (lf 5839151123) (lf 2056439)) (node (lf 963870385950048390) (lf 4362575917) (lf 51133398294557) (lf 3211535)) (node (lf 417827) (lf 1153027620231053472) (lf 123709890896033) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 15906611405) (lf 69826572574799)) (node (node (lf 14161191059) (lf 15301697636) (lf 14161191059) (lf 14161191059)) (lf 270245118056103956) (lf 50583239688212) (lf 17114783927)) (node (lf 119859250954395) (lf 851282596235411612) (lf 123709890928845) (lf 3244337)) (node (lf 125905424130181) (lf 14295867589) (lf 59930430971973) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 16040714439) (lf 9372022478413690945710)) (node (lf 10537312403) (lf 34088551759894) (lf 122609976631447) (lf 8188166236)) (node (lf 4228128795) (lf 8523341879) (lf 69825498701903) (lf 3260747)) (node (lf 100616656707719) (lf 14430101703) (lf 61029808365639) (lf 12886237248))) (node (node (node (lf 1187977) (lf 15435874371) (lf 1187977) (lf 1187977)) (lf 106114751766697) (lf 123709085573265) (lf 1085498367919390896)) (node (lf 7822230220957683957892) (lf 12685107355) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 35738289045536) (lf 140202699579599) (lf 3309933)) (node (lf 92919873962120) (lf 114362498449544) (lf 7047274597) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 100067638165556) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 6241787981) (lf 7315693613)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 14295916691) (lf 2056419)) (node (lf 10805747849) (lf 4094074909) (lf 53332555767837) (lf 3178789)) (node (lf 1466531) (lf 581699) (lf 1153045214564941984) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 15435915366) (lf 14161240211) (lf 14161240211)) (lf 134702859460757) (lf 990909030104334484) (lf 2056315)) (node (lf 51129505521685) (lf 69823350956091) (lf 1008927827197329612) (lf 3350935)) (node (lf 125906229436549) (lf 14295801989) (lf 468429893160960036) (lf 126454307012636))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 8781650092566125265038) (lf 62129856946225)) (node (lf 117108525670547) (lf 855784546461073558) (lf 135804116066455) (lf 2089087)) (node (lf 6375858209) (lf 106115691372719) (lf 6376087639) (lf 3293521)) (node (lf 127005875364007) (lf 14430036103) (lf 495453140528414758) (lf 1597603))) (node (node (node (lf 112710479126669) (lf 1597547) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 132506252353741) (lf 1007715)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 14832853147) (lf 141304358772929)) (node (lf 15100813469) (lf 141300197744829) (lf 1843297) (lf 3342703)) (node (lf 385059) (lf 745549) (lf 1925227) (lf 17046683683))))) (node (node (node (node (node (lf 548869) (lf 1376323) (lf 548869) (lf 548869)) (lf 1925293) (lf 1679555) (lf 1941739)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 132506252353681) (lf 679987)) (node (lf 12282159251) (lf 33539064504349) (lf 16846119067) (lf 3162371)) (node (lf 15100813457) (lf 141300197728433) (lf 436900847076114464) (lf 10939924496))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 14027432133) (lf 130307497500845)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 6863008549520194945170) (lf 1744981) (lf 1728691)) (node (lf 10738647176) (lf 103916399665309) (lf 51132995575837) (lf 3309863)) (node (lf 10773132750418740527108) (lf 1728707) (lf 106993846205060452603936802) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 7449731143) (lf 140203907735759)) (node (node (lf 46732801122323) (lf 16108052592) (lf 46732801122323) (lf 46732801122323)) (lf 9002857884217955877012) (lf 1761367) (lf 8523833403)) (node (lf 121508719763613) (lf 69823350956079) (lf 1826911) (lf 3211591)) (node (lf 56628540203047) (lf 125908377182341) (lf 1062975421309026468) (lf 1376291))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 62126769446929) (lf 62128917192721) (lf 508966138500743216)) (node (lf 12147925125) (lf 9076653868811560468630) (lf 1108007568553853078) (lf 69826371108926)) (node (lf 4362346525) (lf 864796144299327662) (lf 8523604047) (lf 3178845)) (node (lf 97318121824421) (lf 8486466157489704943750) (lf 1108016365720846534) (lf 15033720928)))) (node (node (node (node (lf 548883) (lf 15033761888) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 1794255) (lf 1941613)) (node (node (lf 113261375774854) (lf 126458065109076) (lf 113261375774854) (lf 113261375774854)) (lf 3691421747) (lf 6107603027) (lf 2007267)) (node (lf 14429905047) (lf 35738221977629) (lf 6510321755) (lf 3293443)) (node (lf 1335331) (lf 1153027620231151792) (lf 141302345490641) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 14832738501) (lf 69826572574823)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 50583239802900) (lf 16443416757)) (node (lf 120407060603027) (lf 103915996946589) (lf 123709890978005) (lf 3309867)) (node (lf 125905692598437) (lf 55531042021381) (lf 59930162520133) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 16040730831) (lf 9372026984762366017742)) (node (lf 46732801122309) (lf 34088551858214) (lf 47834259308566) (lf 8255283293)) (node (lf 8117414157133615939724) (lf 8523341883) (lf 53332690001999) (lf 3162443)) (node (lf 100617059377319) (lf 56630687883271) (lf 1892455) (lf 12214255651))) (node (node (node (lf 1122437) (lf 15033983072) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 16174948559) (lf 141303419117745)) (node (lf 117108525670533) (lf 4501284810151336230938) (lf 6241869907) (lf 9445881521099734106302)) (node (lf 6510092321) (lf 35738289143856) (lf 140202833862871) (lf 3228009)) (node (lf 792726454291169416) (lf 14027366537) (lf 1108016365720617126) (lf 15436374118)))) (node (node (node (node (lf 1335429) (lf 1925288) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1053962173398220994) (lf 7584194637)) (node (node (lf 6493974569610265067656) (lf 139652204838996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 102157552558725185994768402) (lf 2023651)) (node (lf 10805764245) (lf 4362575901) (lf 6241869853) (lf 3178773)) (node (lf 811043) (lf 1153027620096835744) (lf 141302345474209) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 14832738445) (lf 69826572574767)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 32988905898004) (lf 117112149942421) (lf 16577781975)) (node (lf 981886983818403986) (lf 1564735) (lf 123709890928797) (lf 3309875)) (node (lf 99517413499013) (lf 15369609413) (lf 59930162274341) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 13893165199) (lf 1974385)) (node (lf 12147925139) (lf 279253416822489110) (lf 118211661586583) (lf 8188166204)) (node (lf 6375612443) (lf 8523341871) (lf 6510338127) (lf 3293515)) (node (lf 127005875314855) (lf 15503843527) (lf 61029808365607) (lf 548899))) (node (node (node (lf 11342585993) (lf 15436636262) (lf 11342585993) (lf 11342585993)) (lf 97318390276241) (lf 15101206733) (lf 9445818464107209818288)) (node (lf 1237015) (lf 16845873339) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 35738154827808) (lf 1008928926708973774) (lf 3342701)) (node (lf 96768366002312) (lf 13289160840) (lf 7584161895) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 105565196386356) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 7315529805) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850312) (lf 14362173526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 14698602707) (lf 2056403)) (node (lf 87970997764232) (lf 4094009373) (lf 6510321741) (lf 3227941)) (node (lf 1859747) (lf 680003) (lf 9445746397716005126304) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 5436465223) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 1098999269653364884) (lf 1040507)) (node (lf 88521223397525) (lf 35738356211759) (lf 1008927827197329564) (lf 3178821)) (node (lf 6641602578041397330052) (lf 15369543813) (lf 486445941139210276) (lf 10469859356))) (node (node (node (lf 9731907719) (lf 15772155968) (lf 9731907719) (lf 9731907719)) (lf 35737416622097) (lf 1712209) (lf 62129722695729)) (node (lf 117110136283283) (lf 1107989974220161190) (lf 1108007568553951430) (lf 69826438225983)) (node (lf 6375858199) (lf 140200686117047) (lf 8523604059) (lf 3162451)) (node (lf 127005875298439) (lf 15503777927) (lf 468430992672604198) (lf 14227767331))) (node (node (node (lf 112710479093893) (lf 1925315) (lf 112710479093893) (lf 112710479093893)) (lf 106114751733905) (lf 123709085556881) (lf 1007699)) (node (lf 3691175943) (lf 1548349) (lf 14967070931) (lf 141303419248833)) (node (lf 106113677893777) (lf 106115691323553) (lf 53332690051105) (lf 3252619)) (node (lf 876591) (lf 647235) (lf 893035) (lf 17046986878))))) (node (node (node (node (node (lf 155655) (lf 1597608) (lf 155655) (lf 155655)) (lf 1532079) (lf 1794253) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 117661971955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 67076786634802)) (node (lf 14429642899) (lf 4094124085) (lf 9224371956933029675162) (lf 3187075)) (node (lf 15101075617) (lf 141300197728417) (lf 53332622835744) (lf 11275468816))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 14832771277) (lf 1080994218401956012)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 51132995624981) (lf 9224480056518695862450)) (node (lf 10738630792) (lf 106115557138605) (lf 6241820701) (lf 3162411)) (node (lf 10773348923200854310916) (lf 1859779) (lf 15504023779) (lf 11275567132))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 7449862223) (lf 140203907735727)) (node (node (lf 29139004465157) (lf 17046683755) (lf 29139004465157) (lf 29139004465157)) (lf 1098981675319459988) (lf 52232641372183) (lf 17114816731)) (node (lf 6936696433977169445004) (lf 8523358271) (lf 53332690034775) (lf 3227975)) (node (lf 56628540137479) (lf 8412670172895966150788) (lf 1099004218327990436) (lf 1376419))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 11216124826914795126800) (lf 12396644407632502292496) (lf 132507192107217)) (node (lf 14295408773) (lf 1531963) (lf 9076798001593970114710) (lf 141304358756543)) (node (lf 6509830173) (lf 1144019871287689390) (lf 123710025195735) (lf 3318163)) (node (lf 92919941079177) (lf 14027382981) (lf 1108016365720846502) (lf 15301640227)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302197348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 1925327) (lf 7584194661)) (node (node (lf 44533509398543) (lf 14227955796) (lf 44533509398543) (lf 44533509398543)) (lf 3959857203) (lf 5704933395) (lf 2007251)) (node (lf 118209782145171) (lf 4362575925) (lf 53332555816989) (lf 3326211)) (node (lf 303139) (lf 1153027620231151776) (lf 141302345490593) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 15906480325) (lf 62129856897103)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 32988906012692) (lf 46734747664404) (lf 17114783975)) (node (lf 120409073885339) (lf 864795044787683500) (lf 123709890977949) (lf 3326251)) (node (lf 99517145063557) (lf 11953868503918561476612) (lf 59930162520101) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14027448463) (lf 8855513644349823500462)) (node (lf 10182836931262867980292) (lf 34088551858198) (lf 51682885550102) (lf 8255152189)) (node (lf 8117414157133615890572) (lf 4228309039) (lf 69825498701911) (lf 3195211)) (node (lf 96218610196615) (lf 12027664488512300269574) (lf 61029942616135) (lf 12215148598))) (node (node (node (lf 11342520453) (lf 15301640259) (lf 11342520453) (lf 11342520453)) (lf 106114751783057) (lf 14027448465) (lf 1153054011731837136)) (node (lf 117110136348821) (lf 12819341499) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 35736342732817) (lf 35738289143840) (lf 140202833862863) (lf 3342697)) (node (lf 96768366002340) (lf 13960265924) (lf 9076870067985174806694) (lf 876579)))) (node (node (node (node (lf 1597573) (lf 16107503728) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1679437) (lf 7584194605)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 14430150867) (lf 2023635)) (node (lf 10134659209) (lf 33538661785629) (lf 53332555767885) (lf 3227925)) (node (lf 1351843) (lf 1597507) (lf 1153045214564942032) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (lf 3288719375) (lf 15906480269) (lf 69826438291535)) (node (node (lf 12013723795) (lf 131956697071716) (lf 12013723795) (lf 12013723795)) (lf 103915996995733) (lf 121510330671253) (lf 16577781943)) (node (lf 119859250946194) (lf 35738356244535) (lf 123709890863261) (lf 3178813)) (node (lf 125906229502117) (lf 13758931077) (lf 486445941139456068) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 16040845519) (lf 62129856946281)) (node (lf 14295408787) (lf 105015642841239) (lf 122609976533143) (lf 8188035132)) (node (lf 4228128791) (lf 106115691405495) (lf 8523620447) (lf 3342667)) (node (lf 127004935774343) (lf 13893165191) (lf 56631493189671) (lf 1597475))) (node (node (node (lf 1384585) (lf 876611) (lf 1384585) (lf 1384585)) (lf 132503030833321) (lf 16174948557) (lf 1153054011731607728)) (node (lf 3691175955) (lf 12819325083) (lf 14832853203) (lf 141304358904033)) (node (lf 10805813393) (lf 106115691421873) (lf 1144037465621479630) (lf 3211631)) (node (lf 96768365985928) (lf 13960265864) (lf 7584161893) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 6241755205) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 15772336214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 14430134419) (lf 2056371)) (node (lf 87970997764232) (lf 95507501207548606221221916) (lf 53332555702301) (lf 3309861)) (node (lf 1351717) (lf 811075) (lf 1153045214564843680) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 6376005711) (lf 140203907735783)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 1098981675319574692) (lf 1098995421161226388) (lf 1007707)) (node (lf 88521223397517) (lf 4362592311) (lf 1008927827197264028) (lf 3227973)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 130307497435301) (lf 15771861020))) (node (node (node (lf 9731907719) (lf 131954281152576) (lf 9731907719) (lf 9731907719)) (lf 62126769446959) (lf 62128917192783) (lf 508967238281003088)) (node (lf 10537312389) (lf 1107989974220161174) (lf 999917328870719638) (lf 69827176546398)) (node (lf 423372451980984334) (lf 140200686117039) (lf 69825364418639) (lf 3227987)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 495453140528185382) (lf 14228414548))) (node (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607913) (lf 16175079633) (lf 1007667)) (node (lf 5838659591) (lf 35738222026805) (lf 16846151899) (lf 141304291786976)) (node (lf 123705863938193) (lf 141300197744817) (lf 53332689952801) (lf 3187075)) (node (lf 10994736881380318609442) (lf 876635) (lf 909419) (lf 12080971828))))) (node (node (node (node (node (lf 286727) (lf 14228455508) (lf 286727) (lf 286727)) (lf 1925295) (lf 1925325) (lf 1925347)) (node (node (lf 113809185431687) (lf 123159530176596) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 1728595) (lf 2023669)) (node (lf 12282159239) (lf 4094124061) (lf 1810525) (lf 3227907)) (node (lf 123708011454609) (lf 141300197630113) (lf 53332488618016) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 3422740499) (lf 15033262176) (lf 3422740499) (lf 3422740499)) (lf 29140480991253) (lf 51132995510293) (lf 16443547861)) (node (lf 1269787) (lf 106115557138589) (lf 6241755165) (lf 3195179)) (node (lf 99517413531813) (lf 1613893) (lf 8634112179769926238370) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 14027448519) (lf 140203773452495)) (node (node (lf 46731190509573) (lf 17047576702) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 51682885648454) (lf 17114816699)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 69825498701915) (lf 3293511)) (node (lf 10846928735012479320070) (lf 1630279) (lf 9003074083391570215076) (lf 12080021539))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 12396716465226540220432) (lf 132507192107185)) (node (lf 14295670933) (lf 4228358203) (lf 1794139) (lf 140204310257855)) (node (lf 4362346513) (lf 1144019321196298414) (lf 140202833862875) (lf 3162467)) (node (lf 97318121824393) (lf 13356277897) (lf 1071983720075411622) (lf 15302156388)))) (node (node (node (node (lf 1106053) (lf 15436415078) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 1794243) (lf 62129722662989)) (node (node (lf 114910844559501) (lf 15772319828) (lf 114910844559501) (lf 114910844559501)) (lf 3557187603) (lf 6107619411) (lf 2007219)) (node (lf 118209782145159) (lf 35738221912093) (lf 6241869909) (lf 3350935)) (node (lf 319523) (lf 9445602264933595480224) (lf 141302345474257) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 13758931085) (lf 62129856897071)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 29140413874196) (lf 414377900465750036) (lf 17114783959)) (node (lf 119857237680274) (lf 864795044787617948) (lf 121510733455517) (lf 3178801)) (node (lf 125906229469349) (lf 11953940561512599404548) (lf 55531981545509) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 116561118134336) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 14966972615) (lf 9372026984762365821102)) (node (lf 10182981046450943836164) (lf 30239925518358) (lf 122609976631495) (lf 7315628093)) (node (lf 2214813719) (lf 69823216672815) (lf 6510338135) (lf 3244363)) (node (lf 127005338443943) (lf 12027736546106338197510) (lf 57731273252903) (lf 12885426211))) (node (node (node (lf 11342585993) (lf 15302418532) (lf 11342585993) (lf 11342585993)) (lf 132504104607919) (lf 132506252353743) (lf 1153054011731837104)) (node (lf 117110136283269) (lf 12685107379) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 292768064666468384) (lf 140202699612375) (lf 3178861)) (node (lf 792726454291169416) (lf 114362498449544) (lf 62129454243941) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 17047027838) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 5436448837) (lf 7315693645)) (node (node (lf 7674638247921714299016) (lf 125358687682646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 14698586323) (lf 2023603)) (node (lf 10805764233) (lf 4094074925) (lf 6510321749) (lf 3326229)) (node (lf 1368227) (lf 565315) (lf 1013431976714698912) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 1098999269653364932) (lf 16577650871)) (node (lf 1286173) (lf 4362592315) (lf 121510330736797) (lf 3326269)) (node (lf 125905692565637) (lf 15369674949) (lf 486445941139456036) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 14966972559) (lf 62129856946257)) (node (lf 99516339626131) (lf 105015642742935) (lf 135804653068439) (lf 7248511036)) (node (lf 6375612439) (lf 140200686117051) (lf 69825364451415) (lf 3178833)) (node (lf 100617059360903) (lf 15503909063) (lf 495453140528414790) (lf 1335363))) (node (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766673) (lf 14027432081) (lf 1153054011597390000)) (node (lf 5838659603) (lf 16845889723) (lf 16846135515) (lf 141304358904001)) (node (lf 12953329821) (lf 106115691421857) (lf 1144036915530088654) (lf 3285391)) (node (lf 483373) (lf 13960249480) (lf 1621357445551800420) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 7315497029) (lf 132507057823917)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 14698569875) (lf 1859795)) (node (lf 10738647188) (lf 106115557187765) (lf 6510321693) (lf 3211559)) (node (lf 55528894341157) (lf 1614019) (lf 1153045214430625952) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 125356540198966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 7449747535) (lf 132507192058063)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 1007675)) (node (lf 121506572230805) (lf 69823350956087) (lf 995415378645057692) (lf 3293509)) (node (lf 8412526040113556504708) (lf 117111747289221) (lf 1099008066820260036) (lf 131951865233436))) (node (node (node (lf 11342520455) (lf 139650862661696) (lf 11342520455) (lf 11342520455)) (lf 35737416605713) (lf 53331750412305) (lf 508967238281003056)) (node (lf 12147990677) (lf 1107986125593821334) (lf 1108007568553951382) (lf 69827176546366)) (node (lf 1318945) (lf 140200551866551) (lf 6376054863) (lf 3277139)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 495452590436827174) (lf 14362001443))) (node (node (node (lf 918828892453732493) (lf 16107724912) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030800529) (lf 15101206673) (lf 811091)) (node (lf 5838921751) (lf 35738222026781) (lf 14967070875) (lf 141304291786944)) (node (lf 123708011454621) (lf 141300197744801) (lf 53332622934096) (lf 3219847)) (node (lf 1433773) (lf 12175328519692063703106) (lf 876643) (lf 12215189558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x58c465c33d06d9 0xf242a584c6919b 0x21042f98846919f 0xb6434b82e091a3) (w 0xaec34782c485b3 0xb1614b82dc8577 0xb8607481ad0575 0xd44469c6bb0dc1)) (q (w 0x235e24484c891ab 0x236611182250289 0x236e368867b0951 0xd5e1ab835d0415) (w 0x167a1aec67b0dc1 0x10bc03e48dd8df2 0x1aa435583c491bf 0x238e19382be91c3))) (q (q (w 0x2396357857109b5 0x1602473c55511a9 0x1a2c2e448e98a36 0x1c640d245c38b86) (w 0x172600687030e0a 0x1a5c475c6a10bc9 0x23be31586de91db 0x23c634a869b0dd1)) (q (w 0x51c0a682f10269 0x23d633e82cc91e7 0x1a0c26448f78dc2 0x130434684b891f3) (w 0x130614582cc8973 0x122425548fb81fe 0x23fe35784de91fb 0x132a480c6bb0da9)))) (q (q (q (w 0x1584264490381fe 0x138a482c48901fe 0xf4426ec4dd0d2a 0x1a1c15f44e38ad2) (w 0x24261dc84bc920f 0x16842eb490b81de 0x243e07384ba921b 0x1652488c77f0e99)) (q (w 0x1224263491388fa 0x245e37c8598922b 0x16248cc5f30cc1 0x19fc263491b87b2) (w 0x247e1db83f2923b 0xf5c35981d30bd1 0x214440088571066 0x248e1eb85e89243))) (q (q (w 0x1b72492c3d709c1 0x19ec36e49278d76 0x24ae1d884b69253 0x1b7a496c4890959) (w 0x1aac487492f8d76 0x6bc459820a921f 0x1372498c195034e 0xcfc370493387b2)) (q (w 0x82a49bc6bb126b 0x15ac4994939839a 0x24f62f888a29277 0x24fe3d380e70f61) (w 0xaba4a0c2710415 0x8ec16549438516 0xec425c423b847e 0x251613e8392847f))))) (q (q (q (q (w 0xdc24a3c47d0b3d 0x39c3fe49498666 0x39c41c494b900e 0x39c449494d9032) (w 0x39c448494f9062 0x1d943a94951905e 0x254e0fe83ff0e56 0xafa4aac1d105bd)) (q (w 0xe2a4abc0db0536 0xf64010495984fa 0x25760d382ba92b7 0x1cb24afc33305b9) (w 0x206a396c1fd0e1e 0x125425d496182ee 0x259635882dc92c7 0xd74263496786b6))) (q (q (w 0x25ae0e882d892d3 0x20824b6c29f05b9 0x24fe49f80df01c2 0xafa4b7c62b0dc5) (w 0x25ce3558971852e 0x25d61f9842307e9 0x13824bbc21b0415 0x36425c497987b2)) (q (w 0x8206cc3b10a6e 0x72c16c497b853e 0x25fe1af820a92fb 0x260641281851035) (w 0x213a4adc3a112b5 0x21424c1c887030a 0x7d24c2c895030a 0x5dc429498784fa)))) (q (q (q (w 0x65c0f8498982f2 0x1594499498b832a 0x263e0bc811c931b 0xb7a4c8c6c10dc1) (w 0xb7a4c9c6950d46 0x1a0c25649958d62 0x1cae39581fc932f 0x2666176824d06cd)) (q (w 0x19424cdc1d503e5 0x10b4336499d88a2 0xf6c4bd82de933f 0x104a4bdc1d30d6a) (w 0x167c22784f30856 0x4ac28249a18b3a 0x18a437149a3893e 0x269e13a81f4934b))) (q (q (w 0x26a613881a703e9 0x7ca4d5c27d0721 0x444105805304ce 0x26a44c580b50532) (w 0x5dc06f8124935b 0x26c635b82de935f 0x26ce0cb81990f9a 0x26d608381030041)) (q (w 0x21224dbc27d03e5 0x1b5a4dac883136a 0x147c36a49b98c1a 0x26f627b86a49377) (w 0x4724dfc537047d 0x1c409149c180e2 0x271628386d49387 0xdaa4e3c3c30979)))))) (q (q (q (q (q (w 0xcfc16549c9867a 0x3cc05e81209397 0x273e06e8124939b 0x7f4389877d0e49) (w 0xedc2e249d1819e 0x1b2636486a493a7 0x1dd24eac54f098d 0x18e4488c3ff1222)) (q (w 0x27661a2837093af 0x1dec38349db82d6 0x277e006872913bb 0x16fc2e282270c49) (w 0x88411381f493c3 0x27743a749e38c4a 0xaaa4eec3ff001a 0x1dec3a749e58516))) (q (q (w 0x27a633c85b693cf 0x161a4f5c54d098d 0x1a0416549ed82e6 0x27c614582ca93df) (w 0x1c324f9c24f0115 0xa6c05d470d8e1e 0x12a433f85b48e1f 0x27de14e86a493eb)) (q (w 0x1b424fcc29d0415 0xcfc4f849fb8d76 0x146406484aa93fb 0x28060ce82ae93ff) (w 0x211a501c3550719 0x104a502c83f0c1a 0x19d433784470c42 0x8843364a078742)))) (q (q (q (w 0x19b43138a098cea 0x2836363820a9417 0x1612507c6150da5 0x1c1c0064a1188c6) (w 0x9141c547078e12 0x109c3134709849a 0x1b52509c66f0cea 0x126c3644a1585f6)) (q (w 0x28663968778942f 0x12c250dc41f0da1 0xa5c15e4a1d817a 0x28860e7820a943f) (w 0xe24511c3330dbd 0x289e13d8388944b 0x287a4efc9df03f9 0x19f41564a29836a))) (q (q (w 0x1ca639481fc9457 0x28b6255867b0da1 0xffa517c6790b69 0xc7c105474f8e9e) (w 0xcac191820a9463 0x28d642d87ab1467 0x12a451bc67b0da9 0x28ee4cb82ae9473)) (q (w 0x24d251ec223057d 0x19f437049358cfa 0x1c14381800c947f 0x1c1617d83888e07) (w 0x1baa520c5190b01 0x153448a4a4386b6 0x291e07984cc948b 0x2002506c6091419))))) (q (q (q (q (w 0xcf41684a4983a6 0x293628c87a89497 0x12ea527c28b059d 0x2282528c0bd0a0e) (w 0xf0c2e24a538a9e 0x295e34184ca94ab 0x137a52cc60d0da1 0x29760798a5b8a86)) (q (w 0x1b5252fc54f0b09 0x298e1568a618cfa 0xb72532c51f0f49 0xf0c25c4a678512) (w 0x2926524883294d3 0x46a535c0650129 0xcf44f84a6d81e6 0x29c60af812494df))) (q (q (w 0xc64539c0c90559 0x29de05e84aa94eb 0x137a53cc1650b01 0xc5c3694a7b892a) (w 0x93c0494a7d8c2a 0x29fe0388124849f 0xcb2535c07714d5 0x1d40924a8185e2)) (q (w 0x2a1607984ca9507 0x131a543c3190f55 0x5ac2c04a898cf6 0x28c61928a309517) (w 0x1602546c223065d 0x2dc2504a8f8aaa 0x2a4e28f8a789523 0x12f254ac30d06e5)))) (q (q (q (w 0xd143704a97892a 0x1b5254dc5611533 0x2a7e18c8a9d8a4a 0x2a8633a84270cdd) (w 0x181c43d8a910d49 0x175a548c6090822 0x149447e4aa38cfe 0x2a9e31586dc954b)) (q (w 0xd92554c5250955 0x82a555c1ff0402 0x8741424aad8c92 0x2abe1c8838d0496) (w 0xcc2558c56909b5 0x136a559c39102fe 0x138255ac49b0aca 0x1adc0868ab7893a))) (q (q (w 0xe4c10d82ba9573 0xd6c2b586ec9577 0xca41054abd8d6e 0x16842ec4abf8642) (w 0x2a7635d8a9c9583 0x2b0e02a805705bd 0x193a562c19d0575 0x18dc4a94ac788a2)) (q (w 0x141c2ca4ac98c6a 0x2b3612681de9597 0x2b3e351899305ba 0x2b32568c04b0245) (w 0x138416f82dd1586 0x18ac5604acd8216 0x49401782c095a7 0x158446a4ad581c6))))))) (q (q (q (q (q (q (w 0x2b66137839095af 0xe441c98359157d 0x82c55f8a0295b7 0x280e56d827904de) (w 0x167a56ec6790bad 0x11bc2ce4adf88e6 0x2b8e08589b295c3 0x15a42ce4acd959a)) (q (w 0x14b42cc4ae588de 0x41c0ef4ae78aca 0xb6c16e8197048a 0x2bae03589ce95d3) (w 0x17b2576c60d0da5 0xb408f4aef878e 0xbb45464af18246 0xe42546c2c1057e))) (q (q (w 0x9e41054af3848a 0xe341c9835506b2 0x2bde0ec82da95eb 0xb6a57cc3550415) (w 0x16e257dc6b106b6 0xbc15d4afd874e 0x1be455e4aff805a 0xb5c02981dc957b)) (q (w 0x18ac4454b01849a 0x15844694b039122 0x25de1238976960b 0x12f2583c04d0bd1) (w 0xd9c1c44b0981ce 0x2c362b088d69617 0xb02587c6ad0bd1 0x2c22588c68b0d42)))) (q (q (q (w 0x1baa589c6ab092a 0xd5c1c88b158496 0x2c6623e8674962f 0x1372386c70d0019) (w 0x15ac26e4b1b8aca 0x2c7e1378a30963b 0x2c861ac8af305b5 0x2c8e34486871485)) (q (w 0x3cc0858b0d1139 0x2c9e0ed82de964b 0xe4c1c883591461 0x2cae07f88469653) (w 0x77a596c2ed06c9 0x1bac16d86450c7a 0xd844bf4b2f8d62 0x2cc629286d692ff))) (q (q (w 0x2cce35481b90581 0xb7a59ac25105b5 0x2cde14b82c5049a 0xb1257bc6b515ed) (w 0x2cdc5964b398d6a 0xf6c1fa4b3b858a 0x28f651e82c0967b 0x44259fc56b11fd)) (q (w 0xb625a0c011001e 0x197a5a1c1c10666 0xbec5624b458c56 0x2d1e2c98124958b) (w 0xb125a4c24505b1 0x16842ed4b4b92fe 0x2d3e35d8a9a969b 0x2cee14b8b3b057d))))) (q (q (q (q (w 0xb125a5c6b11695 0x1baa5a8c35b0d62 0xedc0de4b53941a 0xfd25aac2c1097a) (w 0xb1c5714b5788fa 0x2d662a1859895c7 0xcc25adc0c91551 0x1baa102c1ff040a)) (q (w 0x16942f14b5d8d3a 0xd645a4839096bf 0x2d8601884bc9693 0x1ea25b1c3db16ad) (w 0x19145064b658626 0x1ee25b3c6f10dda 0xccc3764b698626 0x2dae33e86b9059a))) (q (q (w 0xebc1ff89e70e79 0x279e30686130e7b 0x2bd65948b1f15e9 0x2c7e19282790725) (w 0x1bbe37786910de1 0x1bc614b829b0221 0x2ca601a82250379 0x27ca01bc03711bd)) (q (w 0x65c58048df80a2 0x2c060ca8b2893e7 0x1942151c1990545 0x181432546518c0a) (w 0xf8e1d083e28c97 0x169a326c6050c99 0xe8c25045a7874a 0xf161cf83c48943)))) (q (q (q (w 0x772470c39f11c1 0x65c0f041dd832e 0x77e0cb81de83c3 0x1892327c6050c9d) (w 0x180c31346258c06 0x6f60ca81bc8c4f 0x6fa0ddc1950375 0x18144ce41bf832a)) (q (w 0x25de0ca8976933b 0x238a563c605158d 0x17ec30d48e381be 0x241e34b89068c37) (w 0x7220e3c18f038d 0x64414a41c9831e 0x124e1cd8492852b 0xf321d7c397075d))) (q (q (w 0xe641e743cd8732 0x68e0c681a2879f 0xeb231dc5fd0c75 0x17f431c43ad872e) (w 0x168e2ff85a28c73 0x266a0d2c18d0349 0x1fec4da499b80c6 0x28d63e88a34936b)) (q (w 0x29aa4e9c6a713a5 0x1a9c52a4a6b82ea 0x2c263558b0894ab 0x2682525c0ff1495) (w 0x80c50349a1873e 0x278e30189e2940f 0x2b3a569c5ef15a5 0xe844bd4acf8d2a)))))) (q (q (q (q (q (w 0x279e2fd89e692f7 0x2b32564c5fd1591 0x6342e44acd858e 0x36385800c8b93) (w 0x7f2385c72503f9 0x1ccc14a41fd8e4e 0x1c963a583fe852b 0xffa393c74d07fd)) (q (w 0x1d4c1ff47338ea2 0xffe3aa83fe8e97 0x124a3a6c7610925 0x1d7c24947518eba) (w 0x124e3ad84928ea7 0x168a3aac7690b45 0x1df438545a38ece 0x1c963be87248e17))) (q (q (w 0x168a249c77d0925 0x1dfc0fe45a38efa 0x1c9e3bf872683fb 0x1c6a38ac77b0e29) (w 0x1dec390471b8ef6 0x1d163bd87448e43 0x1d423adc77b0ed5 0x1ddc39947518ef6)) (q (w 0x1cfe3b2873e8e67 0x1d623a3c7650e8d 0x1d9400647598eca 0x1d2e3b2874a801b) (w 0x1c5a3a6c7650e99 0x1ce439b47178e72 0x1ce643d80208e6f 0x82204c4090041)))) (q (q (q (w 0xe7c01043a38746 0x1d763ea8020873f 0x823afc8790041 0xe840104395872a) (w 0xe961d280208743 0x82201c4030041 0x2014010440f881e 0x1d9643780208ec3)) (q (w 0x823b3c8630041 0x220c0104769909a 0x1dde43f80208ed7 0x823bdc8670041) (w 0x21cc010477d906e 0x1f5643580208eff 0x82402c81f0041 0x1ebc010478f8f1e))) (q (q (w 0x7e00f84128043 0x104a3d7c7d90825 0x6c2094015802a 0x104e3f987ae8037) (w 0x169a39cc7f30e71 0x62c3ae45a78336 0x1d7e3f8875e8ebb 0xe921cac7d70729)) (q (w 0x64c3aa43a58336 0x168e0c985a28eab 0x1d923b0c7c50ec1 0x1f743b347658fce) (w 0x1da63e887688ecf 0x1dda3b5c7fb0ed5 0x1f843bd47778fee 0x1df63e6877c8ef7))))) (q (q (q (q (w 0x1f523bfc7eb0efd 0x1f2440247af8fc6 0x1e0e3c1878e8fab 0x279a010c7a30041) (w 0x1adc566478f872e 0x1fae14b89ac8fb3 0x1fde08381030ed1 0x201636b860b0b8d)) (q (w 0xfda40fc06116c5 0x213623e8837876e 0xb0451e802f0379 0x219e1dd83f690c7) (w 0x40c1cf486b88fa 0x3fc166486f820e 0x1ad42f44873867a 0xcba43dc1d310f3))) (q (q (w 0xb042e082990c3e 0x6bc3548b110576 0x159c2b6801a90ff 0x26b612382869107) (w 0x266c0f8821b037d 0xd4447d49e783aa 0x28f419782be959b 0xab2594c69d0d8e)) (q (w 0xa6c1604b6d8516 0x25fc4b24b6f835e 0x2dce1a2836c96e3 0x1d825bac30b06e5) (w 0x2dca5bbc0d501ca 0x18f43374b798616 0x157c2ac874a96f7 0x20bc315882896fb)))) (q (q (q (w 0xd1419e884896ff 0x2e0e14588729703 0xfca5c2c26306e1 0x40c083886f0742) (w 0x2e260d682c0970f 0x2e2e41785f5104d 0x2e3645b85f51191 0x2e3e41f85f5108d)) (q (w 0x2242594c6891651 0x22f25c8c8890bea 0x1e9a5c9c5f10bea 0xe8a5cac30d0626) (w 0x16525cbc99303a2 0xe7a5ccc56d08de 0x12e44878b9b8932 0xb6c1af8976973b))) (q (q (w 0x18f447681f303e2 0x1d825cfc1d30d62 0x23325d0c1070206 0x40c3ea4ba38626) (w 0xc2c4664ba5820e 0x2ea60e985e4974f 0x2eae35885a50c7a 0xe34136827715f1)) (q (w 0xe415e4af98726 0x2ebe39d83ac975b 0x2ec615d8b010299 0x2ece2db86790da1) (w 0x2776246848b13b9 0x19fc15d819d0b71 0x2ed625884a9017a 0x82a5dbc9970559)))))))) (q (q (q (q (q (q (q (w 0xe2213bc27704da 0x151c4c84bb98666 0x117423083fe9777 0x2efe06b8766977b) (w 0x16025e0c60f0cb9 0x2f162868bc38a92 0x2f1e2fd85fd0cbd 0xb325e4c41f0961)) (q (w 0x2f42564bcb8526 0x2f3e28484a8979b 0x6f25e8c5091785 0x15543714bd38436) (w 0xf541f74bd586a2 0x2f661e888e497af 0x2f6e2d0862b0bad 0x5400d801f0ed1))) (q (q (w 0x5400d876a97bb 0x11842c34bdf918e 0x2f8e1a586e097c3 0x6340c985b70fc9) (w 0x2f9e087876a97cb 0x21b45f4c60d0b69 0x161a5f5c397073a 0x18043694bed8a2e)) (q (w 0x1aec5764bef8bf6 0x1cd639a831c97e3 0xe4c1c4835b0df9 0x183428b8bb297e7) (w 0x2fde1ad86f297eb 0x1b525fcc6010da1 0x2ff61838bfb8d7e 0x242a5ffc6af0de5)))) (q (q (q (w 0x8dc36f490b8d56 0xe5c2544c018466 0x8dc3714c038736 0x1c943ab4c058466) (w 0x136a603c4670eaf 0x1d02604c6b307ae 0xe5c01383ad0e1a 0x302e2ff85b68e83)) (q (w 0xd6c1c5832516cd 0x8c41684c0d8dee 0x17ec5fc4c0f8466 0x304610886d697f3) (w 0x304e30b83a913e9 0x176a5fdc30117f5 0x8c45604c15808a 0x16842db4c17846e))) (q (q (w 0x110422285d69833 0x30560218c149837 0x16d260ec63d0ce9 0x10842dd4c1f8b42) (w 0x2942494c21883a 0x1b72249c4a509d6 0x1b82252c6010bfa 0x16d2275c3390d86)) (q (w 0x12043384c238842 0x309e1eb85e2984b 0x168460a4c298c7a 0x302e2fd8c0a9857) (w 0x30b630c82110da5 0x1a12617c33906d9 0x1b2e36585ad8b5a 0xe7a618ca2f0da5))))) (q (q (q (q (w 0xcdc1b64c33807a 0x27a46164c358602 0x84c6084c2d8c32 0x1bcc31e87009823) (w 0x12544924c378dda 0x30ee2aa88d29873 0x17aa61ec6b70589 0x234a61fc6af0c7a)) (q (w 0x6546194c418a86 0x310e2a184dc9867 0x27d25eec85b17b9 0x310a4fac4170836) (w 0xd041b84c43878e 0x311e36186de988b 0x312625e842b0a79 0xe82625c6291445))) (q (q (w 0x106c46d4c4d803e 0x1dc430d4c4f882e 0x1de431c4c518e96 0x3156305867698a7) (w 0x30ba62bc63d0bc9 0x7642f24c2f8602 0x9e45b34c598c82 0x1bdc358835b181a)) (q (w 0x5400d877a981b 0x178a62dc89d003e 0xf5c31e84e50d3e 0x27cc34c86f298bb) (w 0x18f461f8c5d0bc6 0x53261fc3d70d66 0x28f45aa4c5d8856 0x242c355829b01b6)))) (q (q (q (w 0xf6408784e096ab 0xec41f74c5f8d6e 0x318e24584a898c3 0x2d9a49ac9350599) (w 0x2d4a632c6f706ae 0x1bdc13c826f06ae 0xc9c076897098cf 0x18f45504c698d56)) (q (w 0x31ae37b863d18ce 0x1372636c4951811 0xf5c1fa4c6f878e 0x31ce32085ea98e3) (w 0x151e2a885470e9d 0x31d631f83d30bd5 0x2f7a5e7c48b179d 0x198a5efc8c7003e))) (q (q (w 0x145c2c04c778c1a 0x31ee28f858098f3 0x31f613c826f0415 0x181430486e9118d) (w 0x320634e82c098ff 0x17a2641c17b0725 0x82642c4e50d3e 0x3132643c0ed01de)) (q (w 0x1dda626c3d107b2 0x3226461801f0036 0xe82645cbbd0b0d 0x12544854c8d81b6) (w 0x32461da83f6991f 0xdca649c6bd0da1 0xf141f94c958622 0x36c6434c9792ea)))))) (q (q (q (q (q (w 0x24d619f8934990f 0x17a42f1825103b9 0x17424083f49933 0xfd44ba848480bb) (w 0x169e30385a69937 0x32761fa803107d9 0x12f264fc3c507d9 0x26cc5674ca181b6)) (q (w 0xafa4d9c2c709a6 0x9543264acf975a 0x328e02483ee975b 0x32961ec810f09b9) (w 0xfba653c49d0745 0x190c5054ca9878a 0x3b451982be9957 0x32be225864e995b))) (q (q (w 0x18ea622c25b1889 0xdc250cc1c31432 0x300c4304c17982e 0x32ce19e82cc9963) (w 0x161265ac19d03dd 0x11c1e64c1b9836 0xebc39f8770996f 0x8640138cb98c36)) (q (w 0xea446d4cbb8956 0x70c1654cbd8c2e 0xb3a660c33b197f 0x10ec2eb4cc3838a) (w 0x306e60d8cc5887e 0x26604d802b0131 0xb6a663c5530b09 0x182c36b4cc98396)))) (q (q (q (w 0x33362b784da9997 0x178a667c1ad03e9 0x1abc6144cd18c7a 0x1bcc31485d89853) (w 0x334e36a86b90cf2 0x4d266ac30d0da5 0x101429d4cd78166 0x5c4520453b8a82)) (q (w 0x336606f82be8a83 0x197266dc4690b39 0x18ac4934cdd8c56 0x115c027808a99bf) (w 0x338e22783e299c3 0x34c672c0610ec1 0x492673c11f0246 0x33ae0358ce981c6))) (q (q (w 0x1be41ab83251575 0x33b62a184c69577 0x30c2593c6b5164d 0x42c08f4cef8c1a) (w 0x1ab431e8c6699e3 0x271617d89c498cf 0x19da583c04b160d 0xc346774cf38c3a)) (q (w 0x33de08584de99eb 0x205267cc54f0991 0x2a4a67dc80d0bea 0x1940924cfd8aaa) (w 0x1382680c0dd19ff 0x198a681c10b1326 0x2c5c55f4d0588c6 0x1841d14b178652))))) (q (q (q (q (w 0xd142aa896e9a0f 0x2c7c1ab838c9a13 0x343608481229a17 0x235a687c54f11ad) (w 0x1240924d1181fe 0xe1415d4d13823e 0x3456018803d024a 0xeba68bc45b07e1)) (q (w 0x6f268cc7030e76 0x17cc40a4d1b947a 0x15fa68fc80f1a3b 0x1aac15f4d218a9e) (w 0x187c0da85c09a47 0x349e0b487849a4b 0x34a606880dd0ec1 0x1702695c16b14bd))) (q (q (w 0x95459a4d2d8b4a 0x34be24a84e0966b 0x34c607780db0ec1 0x77a699c4550c99) (w 0x125425b4d3580a6 0x34e61db84b69a6f 0x19da69dc24503bd 0xcac5144d3d88fa)) (q (w 0x35060878d2e9a7f 0x350e2d085ef0b6d 0x351628585450b01 0x351e1888c1106e5) (w 0xb2a6a4c47d0b39 0x2faa6a5c18f0322 0x25da5f5c86d0bea 0x35361c9838d05ea)))) (q (q (q (w 0x1be46a7c6bb1101 0x273a6a9c5991aa3 0x145c6014d5580d2 0xafc14d8c329aaf) (w 0x12b44304d598576 0x357619e83709ab7 0xe526afc5190961 0x14946014d61815a)) (q (w 0x35860728d609ac7 0x353a508c1691421 0x2fac43e86850dee 0x2184353839d0736) (w 0x21826b2c28b1aae 0x35a63558d679aae 0x175a6b2cd65103a 0x18a431e88710be2))) (q (q (w 0x1a1435d88810dd2 0xe6c1cc8beb10fa 0x1a9c6b5c86d073a 0x20741458d5710c2) (w 0x35963438d651ad2 0x21846b4cd610975 0x13fc27c8d651aae 0x29e2281c5030a02)) (q (w 0x354c3424d658a9e 0xa2c6b6c39d0736 0x13e42818869030a 0x16626b7c83509fe) (w 0x35c60c284f909fe 0xa244718d630f59 0x1aec1ce839b0d0a 0x2fac354890f10c2))))))) (q (q (q (q (q (q (w 0x1be437d888110fa 0x21a46b7881d1ae2 0x20d427c85010a06 0xe5c2fa85b48a07) (w 0xe644814beb873a 0x14046b449038736 0x120c2cd4d6989f2 0x219407984de9adf)) (q (w 0x35c619e8873059a 0x1a126b9c60d17d5 0x1bd44408d758d76 0xa2c1ce839b0b2a) (w 0x14041458d709aef 0x140c425883509fe 0x11f42cb4d798d0e 0x358c3d68d7b82f2))) (q (q (w 0x1aac43084f909fe 0x1aa44368d7310fa 0x20726bccd79103a 0xe54144828b15aa) (w 0x1eb409581791ae2 0x20d427f85011746 0x35c66bc85031096 0x2194357847d0dfd)) (q (w 0x5e42cc85971206 0x13e427f8d630f5a 0x35f61898a9c9ac7 0x21826bfc1790f5a) (w 0x35e46b88d691ac6 0x13026b1c503106a 0x137c6b8c0f3067a 0x35a44878687103a)))) (q (q (q (w 0x140627c84ff0a02 0x14046b4c90310c9 0x358c4348d5710c2 0x140641a85031096) (w 0x2a12281c0710f19 0x178a6b1c39b0732 0x1ab43238d7987a6 0x360e0d782ba9b03)) (q (w 0x3616356863d0dd1 0x15ec608823113a1 0xdac15686bf02e2 0xc344f8868506da) (w 0x21d43e9839b0516 0x2e1ce800b0006 0x1eb22bdc9031069 0x26c0fe813d05fe))) (q (q (w 0x2140378711012e 0x161422d808d0f1a 0x2443a87d307f6 0x20c1b6821104b2) (w 0xdc4093815d046a 0x26401816b067a 0xc341ca890b1039 0xdb424a88ff0166)) (q (w 0x212c434816b067a 0x150c2aa88811ace 0x219442588690012 0x7a041c8350af6) (w 0xec46bb83950ad2 0x21643b847d0772 0x23635d856b1101 0x21b46b9808510f9))))) (q (q (q (q (w 0x12ec25c881d0d4e 0x21624a8d61121e 0x5409ec07b11e5 0x57643b8395025e) (w 0x4ba11acba30f59 0x11a42cb471182f2 0x3740ae48f38ad2 0x5764798395025e)) (q (w 0x200a4e8c6b3184d 0x2cc08e8c1180ea 0x22020aec15d015a 0x2e40598b3f1afe) (w 0x214430815d0e22 0xe6c1cc84ca810b 0x35de034880282bb 0x212c04180851ad1))) (q (q (w 0x1bba042c8350a02 0x137a6bfc6430ada 0x167438880b90166 0x240c432856b0d5e) (w 0x7c00a83949b0f 0x10946c5c46f1b13 0x1bd46c34d8d90ee 0x1eb418989009b0f)) (q (w 0x361c44085070a66 0x140404180851b1a 0xab26c3c8351096 0x363e0648d8d8616) (w 0x141c6014d918516 0x361c6cac8611b27 0xbc0924d87810a 0x12f4312869f0b8e)))) (q (q (q (w 0x1c4409983c30402 0x4ce3538501072a 0x2e46cbc3b70979 0x35cc43686a70266) (w 0x364c43085310a66 0x361c43e8083010a 0x38c6c8881c8107 0x35841ca87ad10c2)) (q (w 0x21404180ad027e 0x2dba041c8351096 0x304409040858d52 0x492099c0b30173) (w 0x5dc097413f9aee 0x4cc1ca813f1b0f 0x14040418d951ac2 0x364e35984e08a03))) (q (q (w 0xe526cac0750241 0x358425c83b90266 0x1eb428c8cb08267 0x21840c2817710d2) (w 0x2cc6bb83949ac3 0x24926bbc11f024a 0x15ac6a949258d66 0x4cc6b08d769aa7)) (q (w 0x21845e680830a02 0x14041cb839b0266 0x4ce23c8d8a8107 0x200a280cd4d0575) (w 0x35cc43e4d4d835e 0x35de13e81ec9ac3 0x2db26c5cb4d10e1 0x327464f4d998632)))))) (q (q (q (q (q (w 0x366e38d81a4993f 0x367635384951b2d 0x170a6cfc5a513a5 0x11c42ce4da1876e) (w 0x137c22784e09b47 0x12ec21584bc9b4b 0x312662484ba9b4f 0x5ac6d4c30d06d9)) (q (w 0x18a42eb4dab867a 0x4ce43b81329b5b 0x21926d7c179023d 0x22026d8c56b1706) (w 0x141c2cb4db3926e 0x5fc2cd4db588b6 0x36e629884b89b6f 0x36ee26d805509bd))) (q (q (w 0x13726dec4ff0269 0x5ac1b843df87be 0x13826e0c33d1b7f 0x2eb43764dc380a6) (w 0xedc2df4bad8dd2 0x371e05e82ac9b8b 0x226cbc6a71b2d 0x472004c8810aaa)) (q (w 0x37261cb839b179a 0xe6c6e5c28b0d09 0x13e46c34dcd873a 0x1254073890f023e) (w 0x1aec6e6881d1ace 0x42400b80091096 0x482004c88110ca 0x13427f812f01c2)))) (q (q (q (w 0x5c24a84e111fe 0x246b386af0212 0x20d4041857b10ca 0x15ee23583f68013) (w 0x16026b3c05f1005 0x33b42cc4d8782be 0x2c3a6e7c39b0732 0x2c3e1ed85a503aa)) (q (w 0x37466b481091319 0x3cc084815d10c9 0x20745ca8b6c82bb 0x2f443080e701c2) (w 0x5746b3811d1b92 0x20c6e880170e22 0x1c460048869106a 0x6146b3815d0245))) (q (q (w 0x2443487111096 0x150c46a40098106 0x57623985968107 0x1c4623983b307dd) (w 0x32c26b3c62b125d 0x360a6e4c5070a66 0x2f44964dd1864e 0x7c402b8b569ba7)) (q (w 0x38c08c83951bab 0x5e40d7887f01a6 0x212a6ebc803030a 0x150c37d86f51b66) (w 0x4ca6d9c5970b3e 0x11f46d941338036 0x376e1db84b89bb3 0x375c6ec4ddd81ce))))) (q (q (q (q (w 0x1545ce4dd7906a 0x376607383b90242 0x34c14d849d0175 0x263400d4ddf820a) (w 0xb94105498d89c6 0x1c6413a826b0e16 0x18a411e81a30ce2 0x175c2ed860b042e)) (q (w 0x17c440185b90b6a 0x240c4328c7110e2 0x1f4c43b87d70732 0xe741cb800310ea) (w 0x21b403a847d054a 0xe40188351bae 0x212a172c07507ed 0x37860c28dd79746))) (q (q (w 0x315211acdc90469 0xc4c1b986d704b2 0x57c2838dc90f5a 0x164e00185930b22) (w 0x164e2c981851095 0x11546c4c01b1b11 0x21dc33b86750862 0x9341c84de389e6)) (q (w 0x2514518826b03da 0x1f5c37d8803035e 0xdca6f2c59310ee 0xc8c3d68de782da) (w 0x1e3414c82bd05f6 0x9d4135827f0416 0x1aa443b87d704b2 0x378c2ce4de9835e)))) (q (q (q (w 0x11bc43b81329bc7 0x141c2958cb08267 0x37b621281329bd7 0x37b42c98de91bc5) (w 0xc6f2884b1bd6 0x372418987ac9bc7 0x1bd444086bb0daa 0x378c4014de98a0e)) (q (w 0xc6f2884b1bd2 0x28c412a8a129bc7 0x9f44a28b1f0722 0x1bec40188770fae) (w 0x164c6f182351096 0x3622001c003106a 0x4241ef423590ee 0xf7e035886a84ab))) (q (q (w 0x4241ec87111319 0x14c0f8459380c2 0x21dc2c98d688e23 0x36261168624931b) (w 0x11a41fb4de38b86 0x6e46f1803e9bcb 0x246ef839501c6 0x378e41a8003131a)) (q (w 0xf8c2d28d4d0b89 0x379435483f31bc6 0xfda6f1c835131a 0x378e6f18de588e6) (w 0xa6c6a6cd4d0581 0x378c1dd839501a6 0x263641a898d0d52 0x26326f1c4991b2d))))))))) (q (q (q (q (q (q (q (q (w 0x16942e2498d9822 0x26346b0886c9bd3 0xe6c5e640038006 0x36ca4c6c861072e) (w 0x1f25e6c4790a6a 0x5241148483027e 0x5e40a38bcd1b66 0x12b428380c90f5a)) (q (w 0x241cb839b1962 0xc4c68861103a 0x1594432413f906a 0x10a422484c7046a) (w 0xe642cc859f0a86 0x98c4e442298736 0x15a411a4d618f1a 0x131c4328deb8aca))) (q (q (w 0x358423f85970a86 0xdaa6b0c39b0732 0x98c4408ded867e 0x1e42cb878d1b62) (w 0x52417d8d610852 0x3243d68179028e 0xe6c65884ad0a0e 0x218440e8009072e)) (q (w 0x21f441a8003131a 0x1be4114413f827e 0x51c6e686bb1102 0xc4c6881d0012) (w 0x372409f884b106a 0xe6c06484ac8453 0x5fc114498d872e 0x4fc425898d0f5a)))) (q (q (q (w 0x4fe001881d10c2 0x3734263808d10c9 0xe6c1cc8d6d0a86 0x3582046c5330516) (w 0x5240a382fb085e 0x14cc00480e10972 0x20d409f808d1096 0x3572046c003103a)) (q (w 0x5fc3c6884b04c6 0x20d4046815f02fa 0x15942638864811b 0x373435c85050a86) (w 0x125c004839b0732 0x2f342998db30266 0x20d4001881d02f2 0x23609f808d10fa))) (q (q (w 0x4ce2b386c50a09 0x8a6224844b0ddd 0x6146e78d5310c9 0x2e9c425498d9a9e) (w 0x26366e6898d179b 0x1eb44c68d511799 0xc40e8dcd011a 0x35446eb498d906a)) (q (w 0x15b46f084690b3a 0x14c411a86bb1102 0x1eb46e6898d0a56 0x207441a813f011a) (w 0xe6c6ba40038006 0xd44166408d873a 0x263603583ee827f 0x2f3635983d70bd5))))) (q (q (q (q (w 0xb32507c311141d 0xe52658c28b067e 0xc341554d4f81aa 0x354e24e89249aa3) (w 0xb326a7c0e51a9d 0x1d44314d6181e6 0xc6ab886890c7 0x35d623586749adb)) (q (w 0xf4423583b707d9 0x36ce0ce85c29b63 0xdb26e4c3d307e9 0x11241f74dcf82e2) (w 0x375e08484dd00c2 0xe526f0c0610811 0xe526f7c109020a 0x37bc27080bb07b2))) (q (q (w 0x67c50c4df18012 0x16e435f8b4d0bae 0xe642f8808d0d0a 0x21d43e9839b07f6) (w 0xa2c6b9839d072e 0x2c425408d906a 0x35ac37986f70666 0xa2c00188690a86)) (q (w 0x18f435685a90d72 0x35cc43e808d10e2 0x20d46e686bb1102 0x1bdc29b8a0a8017) (w 0x2a2c0b2884b0f5a 0x2c2c0857f08b6 0x23443e88710c7a 0x21a443b85a91ae6)))) (q (q (q (w 0x220425185070006 0x2e41a8dcd0d76 0xa0411a86430ce9 0x1e3437b852f0a6e) (w 0x5940b4884b0f5a 0x16042bf845b1516 0xfee283800310d2 0x37bc3c6c0e5138d)) (q (w 0x1a9c24a86af09be 0xfec43ac5431ad2 0x20d46e686bb1102 0x22021fdc00b10da) (w 0x20d46e686bb10ea 0x118c28183f690eb 0xedc43a857f08b6 0x2c43683fb10fa))) (q (q (w 0x2e283800310d2 0x49401880610729 0x21940af8ddf1626 0xe6c1cc84c70b02) (w 0x39c00188690012 0x37bc499839487f7 0x2424a8ddf1216 0x20d46b483fb0a86)) (q (w 0x26283800b103a 0x2e02f80690729 0x21821fdc54f0b01 0xe6c28380090952) (w 0x37c0a44009872e 0x7540f8450382ee 0x7d45b7800a90eb 0x8d2499c1af0d52)))))) (q (q (q (q (q (w 0x125c2f183f50896 0x37641d886950d3e 0x21c403a84b9121e 0x39c00487d70be2) (w 0x7c449c8394938f 0x8740058a550532 0x24cc5b78b110582 0x271c43681af1b06)) (q (w 0x355c43080e70d56 0xc43488770fae 0x246ee49339006 0x271e28b84a89273) (w 0x2416086a3121d 0x16e40ce86ab01ce 0x24e44368397073a 0x24ce4998d6d10c2))) (q (q (w 0x12ec1dc868f1be1 0x24e624a80090972 0x3546f789790729 0x218424a893901ca) (w 0x24e600188691aae 0x21c41db808d10d9 0x24e434386b3096e 0x355c4308009092a)) (q (w 0xc4348933103a 0xdb2001c8351ad2 0x57c465400982d6 0x20d60798cb2811b) (w 0x34da499c0e712c5 0x37841f94939876e 0x1f5c62682351572 0x1f624b1c00310ee)))) (q (q (q (w 0x1464257497980ea 0x34406a87ad10c2 0x21a414f80bb017a 0x317c27f8deb072a) (w 0xe6c4b1849b09be 0xc08586b7072e 0x6ac5b8857492c7 0x100443b87d70fb2)) (q (w 0x42c35b84df080a 0xe5414f849d0006 0x109c1ec83d70b86 0xc1fb83f308e6) (w 0x137a4b1cc1112c6 0x8d46f58a198936 0x8d600186b708e6 0x3943d68d5f10c1))) (q (q (w 0x21a409080bd01ba 0xfdc1f98447046a 0x42c1cb896300d6 0x39c6ad42358006) (w 0x2e005880292c7 0x12c2e2802f0729 0xb6434786a1053e 0xb7a1cac00305ba)) (q (w 0x11f41fb4c11853e 0x356e05e8a009a6f 0x27561cd839913a9 0x357e434823510ca) (w 0xdb26b4c0d50015 0x39c40e8d6b8616 0x131c0ad84ad10c2 0x2f442587ad0996))))) (q (q (q (q (w 0x4840af818502f2 0xe6c1cc8d630246 0x357c11a8865072e 0xccc0ab8da89ac7) (w 0xe5600186b1072a 0x2f42568d6910c1 0x15844404d69823e 0xe6426384cb072a)) (q (w 0x358c1cd823510ca 0xe6c05e8962846b 0xa5c3548d4d072e 0x8d60018235103a) (w 0x8d442581851ad1 0x358c6af83970736 0x8d4081800a846b 0x7c2005c0031ac6))) (q (q (w 0x3546f1423583a6 0x258e0308122872b 0xccc1b54d4d820e 0x358e0e988029abf) (w 0x362a6b4c23d0c75 0x25e26b6c1c103a6 0x353c25e81210d1e 0xc0858c5f124a)) (q (w 0x25e64ea8865092a 0x2e26c5c35b05b1 0xe5c1cd84ad017a 0x373643080030216) (w 0xc2f88d6310e1 0x21944bc8dcc9ac7 0x11f4172497993aa 0x25e443488031b9b)))) (q (q (q (w 0x2c4368d7310fa 0x21f60e982de8017 0x25e607386ab0581 0x35ce018803b0241) (w 0x1adc025804d1a05 0x378620285749bb3 0x35b26f1c26306e5 0xdaa6b6c0030732)) (q (w 0x7b46f5c33304b2 0x16e40ce8d6d05b2 0x35b6001839d072e 0x1ad443d86a105bd) (w 0x17c443883b912f6 0x1f5c4018d6d1ac6 0x21c6425800b0006 0x47c091805f1a9d))) (q (q (w 0x2a4c3d64d63830a 0x137c2a18d9501c2 0x275443286b7092a 0x1eb60018d6310d2) (w 0x200a4eac6b714f5 0x21c643887ad8f5a 0xc4c40e893f12e5 0xbec2518003061a)) (q (w 0x25cc3d6884a92e7 0xedc43647ad90e2 0x2de23d6c00b0f5a 0xee4437486d82c6) (w 0x2c3eb80030f5a 0x1eb608589248017 0xa5c3ebc6a90581 0x42c265886490e3))))))) (q (q (q (q (q (q (w 0x12b405e80b901e6 0xc1cb839b0732 0xb02005c00b10c2 0x2e635481af01a6) (w 0x4824b9c0750245 0x15ac374486390c6 0x358e11281ba96f3 0xbe26b6c1af10e1)) (q (w 0x1b40f841298252 0x327421683c49bdf 0x11bc6554df187da 0xb3a655c6f50802) (w 0x7c3b34df391f2 0x37d6447801b002a 0x37de06980e30ecd 0x137426f83e1194d))) (q (q (w 0x3743b34ca78d66 0x2844ef4df981a2 0xb2c66082cf066a 0x37ee125864e93bf) (w 0x37f60d782990579 0xb6a4a0c2671281 0x12242654dff8d6a 0x114402683e29c03)) (q (w 0xf12701c3ed07ee 0x178a702c03b096a 0x13a41ff4e078d5a 0x1acc61c4e098842) (w 0x27de35a89f69873 0x382e31e86ad0bd5 0x38361a4834f12a5 0x175c2ed823d038d)))) (q (q (q (w 0x38462d2887a9c1f 0x384e06180cb0e19 0x1c3a70ac5171471 0x6a387c49901b6) (w 0x82a70bc46908e6 0x546444e1985da 0x1c347044c899186 0x1b5415686d3004a)) (q (w 0xb40f54e1b8556 0x1a9c49c4e1d8072 0x1abc24d8ccc9273 0x1aec18c89ba999b) (w 0x388618b86d49c3f 0x19c0d4827303dd 0x388e08584dc80cf 0x24aa712c6230b8d))) (q (q (w 0x85c36b492b8a62 0x2c82713c3170556 0x2afc58b8e298d3a 0x1ac41ad86f9071a) (w 0xb3c02384ca962f 0x10ec1e74e2b8202 0x38be14d875c9c5b 0x1f1c0c681911aa1)) (q (w 0x1a45b7875c9c63 0x2ac3ae4b6f80be 0x38c5994e33857e 0x41c081875d1c6b) (w 0x8740f54e37852e 0x38ee1ac8cc89c73 0x2e2271ec10b09c1 0x255271fc6ab01de))))) (q (q (q (q (w 0x58c1b64955821e 0x15ac7114e418626 0x39163068be49c87 0xb7c07181d10eb9) (w 0xa5c71b8d6d0172 0x38ce5678e329c6f 0x391e0e8810705bd 0x392608381030eb9)) (q (w 0xb64725c3331609 0x38c3ae81d11c9b 0x1f7c35887f901a6 0xa5c4314e4f8d6e) (w 0x393e7278d6d0d0e 0x393c72480e31711 0x334a5c4c2970d0e 0x1fe429288d70a86))) (q (q (w 0x17c45198b0d0f42 0xbec3f482d70396 0x1f6c15d823503e2 0x38fc07181ad00d2) (w 0x3cc0858e490fbe 0xa5c3f7818b031e 0x8d65c48e370fca 0xaec0fa821d1c31)) (q (w 0x1fbc0c581ad00d2 0x87403a81f499a7 0x28c451982ed065e 0x2cdc3f7818b0576) (w 0x38665c48235058a 0xbd459d868d0175 0x69c5a5820b06aa 0x62c669875d1c32)))) (q (q (q (w 0x7441628b370fde 0x2e2414b823505be 0x34c071875c99a7 0xb7c0e88cd30ebb) (w 0x8d614b8b89046a 0x25f25c4c60d1765 0x150c264497d86b2 0x19c270cc6f319a7)) (q (w 0x8d43e14e3788fa 0x120c0c1809a846b 0x24a649484c89c93 0xb02727cdd90245) (w 0xcf46a54e518d46 0x309e2d28c269ca7 0x7b2399c7330ea5 0x150c5534753834e))) (q (q (w 0x395e0c283909cab 0x64c0c884890d09 0x396e28b88fc9cb3 0x394e11a8e530f95) (w 0x38ba3aec75d16dd 0x73c51882bd15fe 0x62c0f681f503aa 0x2dbe72987cf0fde)) (q (w 0x1f2a639c1cf18e5 0x1fe41a882351a96 0x1fe611a87cb0c7a 0x1a8434f8e331249) (w 0x28c43fc85e30d16 0x62c13e899b18e6 0x1f3c1eb86b30fde 0x17d472247f99ca6)))))) (q (q (q (q (q (w 0x9c43124c738fca 0x17042e28b6f0766 0x31cc35485a5035e 0x394c3e787f90fea) (w 0x39c54147f58f86 0xb3a5b7c1850ff3 0x6440c78c7381fe 0x1fd43ef82350f96)) (q (w 0x1f2e24c8b54846b 0x1fd637b863d1425 0x2d56354831f1bf9 0x7d4354805f0eb9) (w 0x62c0d78b551282 0x1f0c72987cf0fde 0x28c41ab8ad88317 0x1a123aecd0b163e))) (q (q (w 0x1d0c39386bd0916 0x130c58987db079a 0x1fb43e980070322 0x16e41d38be50c2e) (w 0x176c2ec8443031a 0x62c3f285f10326 0x1e0c782350fd2 0x1aec35e89110c75)) (q (w 0x185c3f687d303f2 0x17642218be50c1a 0x1f942f881930bb6 0x63c11a87e90316) (w 0x121c58487da831f 0x1f7c0c786851cb2 0x17c42dc83a7000e 0x8d43f4818b0fca)))) (q (q (q (w 0x1e0c9818d0322 0x62e0bb8a830f85 0x38c20c7c35b1355 0x190c6ba4193800e) (w 0x7541ed85e883f3 0x64c0c587ce846b 0xc643d082af017a 0x1f1c0c8818d0556)) (q (w 0x6a40fa4007800e 0x63621385be8317 0x7ca0c8c29d05b5 0x2f4541419384f6) (w 0x1e860798d0e879b 0x47228ac51517c1 0x11242cf47c380ea 0x1f3e03481248f8f))) (q (q (w 0x19423e9c1051aa5 0x1f6e33786770896 0x38423efc4951211 0xe743aa47e587ae) (w 0xe761ce85a28eab 0x38122d1c4351b11 0x39c6fb47e98856 0x1fbe35589328fdb)) (q (w 0x2d32499c6f51731 0x17c45604ad98be2 0x2e662f88c2a963f 0x34e25f0c6a91a7d) (w 0x1adc6a04be58d4e 0x255635b89549857 0x3822281c3270a05 0x1aa46fe4d0b8bf6))))) (q (q (q (q (w 0x2f6e2f78bda9a73 0x1f2a60cc5f11831 0x148465e47cb803a 0x340e35b8d02997b) (w 0x32aa622c1671889 0x3c4f34cab881a 0x2e760738b9c93cf 0x32b2635c6ad18d5)) (q (w 0xec68a4cad8d56 0x1d7637b875c9a2b 0x2fa258bc177162d 0x83c6164be98bea) (w 0x32561308c94985b 0x17aa61bc6ad186d 0x2e22f3c5e70d26 0x18c4f340b98536))) (q (q (w 0x279e2038c6a8bd7 0x27d2609c5211825 0x148462749f58832 0xfcc01d8c96989f) (w 0x2ade0558ab698d7 0xc7606580c70639 0x3462157c1a1055d 0x1bd46b74d19800e)) (q (w 0x8cc4f785d89a7f 0x7440f849ef846e 0x4143b54d4180be 0x3c0784d4b8212) (w 0x3bc6464d53802e 0x13926b7c4bb191b 0xb3a6bac6af0936 0x12a2149c0f90526)))) (q (q (q (w 0x3326c4c5211436 0x37de00387030e26 0x47a67fc0e319fd 0x25e26fec10501a6) (w 0x346e07386ab1a36 0x242a702c1850249 0x1fa704ce3f0d46 0x9440f54e2f8866)) (q (w 0xe7c29e84be9c63 0x294a719c403081e 0x147c36b4a538aaa 0x394e3068d429c8b) (w 0x1eba72cc1cd03d5 0x27a45764e5d8206 0x7a409249e98c1a 0x1d40f94e5f8702))) (q (q (w 0x326a730c0e71cbe 0x39641054e6387c6 0x38cc208805f1282 0x664351829b1892) (w 0xb04192831f064e 0x382407386ab0576 0x38ce1d18e329cb3 0x9440e78a131cc5)) (q (w 0x3124208840b0416 0xe147198499020a 0x65470486ab063e 0x26bc0f181a7035e) (w 0x48402981250302 0x38ce0738e5903ca 0xafc6ac8b130de1 0x79409080531c66)))))))) (q (q (q (q (q (q (q (w 0x38ce72c80e70d56 0x5dc62484110fd5 0x17c09081091a26 0xa6c35184bd073e) (w 0x39640ca8e09057e 0x38cc73086ab01ce 0x5a43c047eb9cb2 0x18145564e0982ca)) (q (w 0x5400f8782955b 0x1662719c79b0036 0x4046fb47c78f8e 0x74c57d4e5981f2) (w 0x398e18886d49cc3 0x3996029805709b9 0x399e024804d09b9 0x16dc20f861112a5))) (q (q (w 0x2ad2734c0070b72 0x1b72735c6b307ae 0xf3a736c6c10aae 0x141c2554e6f8e92) (w 0x1a7c25f4e718b2e 0x1c5644e738d16 0x1c0e00387029593 0x1c324eec00713b9)) (q (w 0x1c383470d800e 0x36003800c8e0f 0x1cb2395c0070e55 0x1c394472d800e) (w 0x1c2e003870a8e53 0x254a0fec00703f9 0x1c3a04953800e 0x277e00389de8e83)))) (q (q (q (w 0x386a706c0071c19 0x1c7094e1b800e 0x384e1868900800f 0x39d602f81d103e5) (w 0x39de00687230391 0x39e641f85f11081 0x30ea73dc4f30ae9 0x343954e7d868a)) (q (w 0x1c6638c81a49cff 0x3a06603825f12a5 0x1322741c58511d2 0xd144694e8581fa) (w 0x3a2647682de9d0f 0x7aa745c5a51751 0x1c1ff4e8d8382 0x89c10d86709d1f))) (q (q (w 0x5d403781229d23 0x1ca439081c69d27 0x5400d87ae838f 0xffa390c8a9003e) (w 0x5c463d4e958e1a 0x70c1a789f09d2f 0x1adc08684de9d33 0xbc0f64e9b893a)) (q (w 0x6142cf4e9d83e6 0x8b4115814c9d3f 0x28860cb8a209d43 0x3a8e0848e670239) (w 0x4247328e671235 0x1a5408582dc9d4b 0x42c4ea4ea78d46 0x1c943b1852893ab))))) (q (q (q (q (w 0xab401285c88a53 0x6dc2e145c98556 0x1aec1568830836f 0x27c23b1c6d50cfa) (w 0x38344a9892f047a 0xc5c18285210a1e 0x1b7421e865c9c1b 0xf842f44ea98c62)) (q (w 0x37da755c6b303aa 0x15143a74ead8142 0x8dc31c4eaf8a96 0x2dc40e589f89d63) (w 0x32453149f985b2 0x25fc3794eb38a4a 0x3ade116807e9d6b 0x545ef86af18fd))) (q (q (w 0x21f635a887c9d73 0x12e275dc5171515 0xfba75ec3b901ca 0x3afe1dc84b9005a) (w 0x3b0634c86a105f1 0x2272761c1d30bd9 0x181c30289d111fa 0x230c13e88129d8b)) (q (w 0x2cc03e81449d8f 0x49408f873900e2 0x3243de8aeb1a26 0x3b262038203017a) (w 0x3fc14581c105a5 0x15ac42285e5113a 0x234c463835b0dce 0x3b1428385990a86)))) (q (q (q (w 0xdf419986070c0a 0xb4e1bd83751d92 0x180c302847d0cd9 0x3b161ad88c686fb) (w 0x12aa745c6b51d15 0x396c44e4ecb8a2e 0x3b24303860513a2 0x103420382d30e42)) (q (w 0xb4e1ba837b0822 0x181c30186a71b89 0x3b3e52988d29d9b 0x130c199835b118e) (w 0x3b4e47d88449da3 0x30e2768c3331da2 0x3b5614582cd01e6 0xccc1ad8c3b118d))) (q (q (w 0x1044203840d0e42 0x30ec76a88449877 0x223c1998ed118b6 0x101c206872105a6) (w 0x2cfc1b34c3b8822 0xa2c16680f31dab 0xccc1048207108a 0x31044ea4ed78d1a)) (q (w 0xccc76b835b118e 0x3b6618c87bc9daf 0xccc1ad8b05118d 0x2274769ced3113a) (w 0x3b4a76bc3331dae 0x3b52769c3330986 0x82410382a3016a 0x231c62084de8547)))))) (q (q (q (q (q (w 0x1a94151835b05aa 0x3b4c62d86b3092a 0x103420386091dae 0xa9419986070822) (w 0xa8e169888f1876 0x2ea2169cecd1165 0x1a8c58442d58d6a 0x39c68982bf1ab2)) (q (w 0x15c2f14ba98d56 0x30ee30386050bca 0xdec5d44c418d2e 0x2ea6151882d06ea) (w 0x1ce2769caa50f79 0x2b3c15f86a50162 0x1ef276ac6070c12 0x227405e8aa5135e))) (q (q (w 0x78c0f389d10576 0x81c30285e503ba 0x2ea444783750c0e 0x30ec16382a3105a) (w 0x3b5e0e988129753 0x150c2b084df18b5 0x3b6e208840d080e 0x234c76d82d70bc9)) (q (w 0x2ea4422835b118e 0x181461d8ed50d1a 0x20b41ba83330c0e 0x1d141e74ba98546) (w 0x1ab41b34edb8e9e 0x8241038ba90d6a 0x33a2620cc411753 0xa6c620873915fe)))) (q (q (q (w 0xdec151882d1752 0x6b440942a386ea 0x31060718ba98576 0x204a674c10b05bd) (w 0x82410385f11262 0x37c769888e9dbb 0x31fa769c0bd01ce 0x31fe208840d0ae6)) (q (w 0xaec09281e90379 0xdd462082031da6 0x2d439c4edf86f6 0x3b4c689811f057e) (w 0xdd46208edf0d52 0x17c40940b586f6 0x37f439c81090246 0x101c62080b518b6))) (q (q (w 0xdd41bd8411081a 0x31062608844816b 0x17c09180f3020e 0x20b41bd83331026) (w 0x3b641564edf816a 0x3cc08f80bd01a2 0x25ca770c28b059a 0xccc77088450206)) (q (w 0x1ce405a882d06f6 0x2ac09240b59dbe 0x2d44094edf8246 0x40c0838738816b) (w 0x49401c81f09dc3 0xb5c4098ee380d2 0x3b961bd80b515e2 0x81c0f0837b1dc5))))) (q (q (q (q (w 0xa8c77280b5001e 0x5a42c340b59026 0x3b1e2f98ec68547 0x2b22771c4630b0d) (w 0x3b9636f88d30ab6 0x5bc773c5190b0d 0x101c20687210f7a 0x2112774c88f0822)) (q (w 0x42439c4eeb85b6 0x1192776cedf0246 0x15342ae841b0eae 0x2d1449486611cda) (w 0x119643b85f90c56 0x21122eecc6f0bb9 0x1ac42a1889d1a22 0x182437586ef0d5e))) (q (q (w 0x28541c647578c0a 0x31be30a8952942b 0x3bb2777c0d50e71 0x345a778c12501ca) (w 0x34d416e4ef3878e 0x3947024d3585b6 0x3841984ef580d6 0x1d5c541838d111e)) (q (w 0x118c45486f9030a 0x80c12c860d0cc6 0x103413d8e330412 0x9f446184070822) (w 0xa9405a8ec71026 0x1be468287208eaf 0x103413d8e3304b2 0x183476384070822)))) (q (q (q (w 0x3bde409827d1186 0x1c843f584631dd1 0x3ba6208840d080e 0x223c0738e5f12f1) (w 0x6141c680ff11ae 0x238c44e88451dd2 0x1a5c35786b10a86 0x3bdc37586ef0d0e)) (q (w 0x1044206827b1c66 0x204c13e88c3080e 0x20b43048605016a 0x3b3444747578eae) (w 0x211407f8e5f91ae 0x1abc3588543113a 0x181445986eb0dde 0x17244164ee98c12))) (q (q (w 0x223c4a987eb0522 0x40428b850b0d9e 0x17e472f857f01f2 0x103439088b310ee) (w 0x18b42a78411080e 0x246430986150c5e 0x1be439084630cc6 0x10442068e331dd2)) (q (w 0x219c7764e5f880e 0x15cc379486780ea 0x397c42286b11def 0x18144598867113a) (w 0x103477486f90c12 0xe1c37c84850822 0x103413d82591dd2 0x204c13e88c3080e))))))) (q (q (q (q (q (q (w 0x1d5e3ab80b51d8e 0x14fa433c0e50249 0x3b342ca859d02fe 0x116c23188b31152) (w 0x2d1448c85430c1a 0x18ac2088407154e 0x2dbc3f54e5f8d76 0x231c7638e5e96df)) (q (w 0x38cc13e88c30eae 0x101c208840d04f6 0x1ce2719c2591026 0x48c1fb80550076) (w 0x1d454183f51dbe 0x230c315891908b6 0x204c13e8259118e 0x1d5e71983870eae))) (q (q (w 0x1baa719c517111d 0x1c347374e5f8d5a 0xb8c1e38a469cdf 0x3b1e0ce85c0948f) (w 0x21143568ad7118d 0x274444e85e50d6a 0x31ca774c6050c0e 0x74c4228c738516)) (q (w 0x274444e8ee90382 0x181430387571176 0x37408d4ee99026 0x1ce4770896c9df3) (w 0x3bee07c84c892db 0x20b414b8ed71bfd 0x1d5c45d80b51dd2 0x1bcc37c85729daf)))) (q (q (q (w 0x2b5c46386ad0dd6 0x104420686050c12 0x38c39c4efd8986 0x3bf44224eff81a6) (w 0x22ec05a889d1dae 0x1d5c45d83d70eae 0x181c30285e2816b 0x3b5e05a87571176)) (q (w 0x1aec36a8507121d 0x1ab415f88c705f6 0x39c76b86950d2e 0x22ec774882d0d56) (w 0xbec54e4ed78eae 0xafc05e8aa49dfb 0x231c44e87bd1dfa 0x1a5c35686b311c6))) (q (q (w 0x3ba441685e30d0e 0x1d5c45d86070c0a 0x2d676b888f016a 0x4823abc05315a1) (w 0xa1a568c10501aa 0x223a76bc3f508fe 0x121c24486a50d56 0x48a774c6070c12)) (q (w 0x3441d04f018216 0x3c0e0ba811d01ba 0x1702782c2971a35 0x82410388b31262) (w 0xb52498c6070c06 0xb2a16ac6070c0a 0x37c3de4f07947e 0x3a406b87389e13))))) (q (q (q (q (w 0xbec18982bb0f7a 0x1ab4379833306d6 0x216c12c86050c12 0x204c0f181d5016a) (w 0xdc40ab82d09e17 0x3c2c463833f1e0e 0x2d442d82590382 0x231c56b889c9e17)) (q (w 0x3c2c2f286ad0d66 0xdaa785c6070c0a 0x216c12c8f0d861a 0x1ab43794f0f816a) (w 0x1824199833f118e 0x3c3c4164f118c0a 0x2d442d8f111e16 0x3c3e186882c9e17))) (q (q (w 0x2112788c99309bd 0x3c2e4098f0b05aa 0x1ab4463833f12d1 0x3c4e19f8f0692d3) (w 0x181c30286b51d85 0x3c5630285e69d87 0x7047038f13118d 0x181476188451e2a)) (q (w 0x204c05a885b0c0e 0x3bba761cf0b0a86 0x223c0908eef81ca 0x150c6f9891501e6) (w 0x7040f3889d078e 0x211478583d707b6 0x3c4e4098ec305aa 0x211478989690bc9)))) (q (q (q (w 0xf1c1eb82d5113a 0x204c78585431d86 0x2d442d86070c0a 0x3b0e5ab8ed692d3) (w 0x8646628cc112a5 0x19f433c86c10836 0x23bc5a28661188e 0x21dc2fc85f30c56)) (q (w 0xcfc4b488bb04b2 0x3c3a5a2c0b510b6 0x3b5e0b687bd19b2 0x2d14461827f0f36) (w 0xcfc6f6837105f6 0x1a1c05a885b04b2 0x1a1c76b4f0b8d2e 0x119276bc2fb0d2e))) (q (q (w 0x1b8c33c85d7098a 0x230c2f9862b11de 0x22ec12c879b04fe 0x3b5c1b8446592d2) (w 0xdac05a885b04b2 0x2d442d825908ca 0x3c2c42286b7113a 0x119605a885b068a)) (q (w 0x3364262c3130f79 0x2bf425f4cd985f6 0x1ac419e8844897f 0x216c23288c715fb) (w 0x33641b54ed7816a 0x1a1c34b82591dae 0x216a76bc0b510b6 0x12a2785c0b51706)))))) (q (q (q (q (q (w 0x3c2c4164f0f8a0e 0x1ac444e88451dae 0x119623288c70d5e 0xaac144828b1dd5) (w 0x1541f14ed7833a 0x23c03783f5023a 0x141c3de814d006e 0x24b451c8eb3017a)) (q (w 0x1a9c1d3888f065a 0x57c76b85c10b86 0xc341b583730666 0x103410482030986) (w 0x119412c86070c06 0x2d442d8969054a 0x9fc2b586fe9dd7 0xdc04785970b3e))) (q (q (w 0x2f43de88a9029a 0x2edc7598e150a0e 0xe9c447832d1472 0x3b5c2e085c30d4e) (w 0xdac1b9833302be 0x181c30182090406 0xa9405a885b04b2 0x4240828738806f)) (q (w 0x22741868036811f 0x2d442d84651dd6 0x19ac33188c2806f 0x216a335c25908b6) (w 0xfda5dbc0b5061a 0x116c4f64ed780e6 0x181413f866d0f36 0x3bae05a885b0c06)))) (q (q (q (w 0x1814304856b0de5 0x3c2c1a288c69e17 0xdcc199816b1152 0x119412c8bb706d6) (w 0x216a5dbc0b510b6 0x1322789c0b5068a 0x2bb41b9867b02aa 0x1bcc4618543061a)) (q (w 0x3c4c46386eb0dea 0x96430286090666 0x96478680b510b6 0x36fa78ac0b510b6) (w 0x22a405a885b04b2 0x3bdc4634dbf9e2a 0x3c546df83331e26 0xdc4598bb7113a))) (q (q (w 0x104420686050c12 0x6b439c403788ca 0xffc07b870c976f 0x107421f8e191d0a) (w 0x197c33d86bd0052 0x2bb46a186d70cc6 0x1bd4461860d17d2 0x1bac37985430ae6)) (q (w 0x104420686050c12 0x119412c88770bf2 0x22ec2f885a1113a 0x216c12c8d5f12d2) (w 0x37ac42d4d5f816a 0xa5c16d4dbf816a 0x36fc6f688451bd7 0x216c12c8d5f118e))))) (q (q (q (q (w 0xdc4168465016a 0x22cc35489309abf 0x36fe5a7885a9263 0x3fc70c4e85816a) (w 0x1814304884506c6 0x231c05a8209040e 0xb7c1708ee09c33 0xc4c3de8e851c32)) (q (w 0x2d442d868f1dd2 0xfca70cc2fb105a 0x7a45488ac30966 0x287c16f8ed50d4a) (w 0x181c304829712e2 0x2a461d38be88967 0x336605a8cd910b5 0x3364742c28910e5))) (q (q (w 0xbec70c84b3108a 0x2d442d889d1abe 0xdc416893108ca 0x85410c85b68967) (w 0x5ac78588a8842b 0x82410388c706c6 0x96419e8371058e 0x1e6a66cc0b510b6)) (q (w 0x2d14461827f02ce 0x96419e837119b2 0x7c25a2c0b510b6 0x2ede14b8955176e) (w 0x96419e8b4506d5 0x2eda5a2c0b510b6 0x211414b82df021a 0xdc4168465168a)))) (q (q (q (w 0xa5c6744b458966 0x5b4037879a976f 0xbec15d80df0f7a 0x211419e836b06e2) (w 0x12cc5a281e9176e 0x9642328037105a 0x1ce201bc0b510b6 0xb4a232c05f1bfa)) (q (w 0x1abc5bc42d38be2 0x1cb2259c6050c12 0x7c25a2c2fd0612 0xb6a5bcc069035a) (w 0x150c54c4bb78d1e 0xc444a94a9993aa 0x19b26afc30119b3 0xdc4094e198dea))) (q (q (w 0x3b560b88f08806f 0x1ca2774c0d10e71 0x1b420d1c1a30e36 0x1baa77bc6bd0a1e) (w 0x1814304833315fa 0x1a1c34b82bc95fb 0x3c4e0b383729e13 0x15ac78589d506c5)) (q (w 0x3c563578209040e 0x79e02581e703bd 0x17026e1c0571b85 0xdc303860303c6) (w 0x3c662a18e869e2f 0x3b0a78dc6a71e2d 0x2d41018ad9078e 0xdc10381e70382)))))))))) (q (q (q (q (q (w 0x22cc761c9691176 0x1de278ec8131e36 0x90431d8f1f8e5a 0xdcc1b882e7042a) (w 0x1e6c14381730ca6 0x9642fc82070406 0x2b6456084430b42 0x2d442d8f1d1152)) (q (w 0x204c78d88b305a6 0xdc0e089691176 0x79c54883f2850f 0x70456c83c7040e) (w 0xa1c13f88c3006e 0x204c78d88b30b42 0xdba143c9691176 0x108436d8ac90602))) (q (q (w 0x161c2c2821709d2 0xe9c22d85b90b6a 0x21dc0b983f307ea 0x168410381e704b2) (w 0x9fc3cd8ad9078e 0x216c560862b1186 0xdc0e082d3016a 0x22ec1438f1b1166)) (q (w 0x22a22dac81312d2 0xf1c46185b516ae 0xa1c5608ad90c56 0x204c78d82d31166) (w 0x81c01b81e70382 0x2d5a143c9691176 0x70445d8ad9078e 0x81c4b4803703ce)))) (q (q (q (w 0xcb42c68ec88b6b 0x24c474d84ad105a 0x7841f187390cfe 0xf1c02b85db03be) (w 0xdf469b83f5074e 0x11f42da88b310d6 0x2d420682090406 0x81c01b81e70382)) (q (w 0xa1c44789691176 0xdf60f185c2865b 0x150c37f8acb0951 0x116c1be8aa7074e) (w 0x198445986790cfe 0xa0c3158ac10bb2 0x81c101832d1186 0xdc0e082590c06))) (q (q (w 0xa1c44789691176 0xdaa141c0b50db2 0x1ce4186810d12be 0x1a3c02b81e107c6) (w 0x20b45ab886b0d0e 0x204c45989311e2e 0xa0c2f985f11186 0xdc0f38259081a)) (q (w 0x216c4b488bb040e 0x2f45384283816a 0x122418684ad06e6 0x79c05a885b04b2) (w 0xa1c4478969040e 0xdc409837d074e 0xccc785432d8c06 0xcb4186889d06d6))))) (q (q (w 0x24c478b882d0d0e 0x2d442d82591026 0x3b0c4598283118e 0x67415542839152) (w 0xe9c1868e14865b 0x204c498837d105a 0x223c01b86030b52 0x2d442d8283050e)) (q (w 0x230c28b8eea86fb 0x223c12c86630cd6 0xdf445985f1050e 0x116c14189691176) (w 0xb6b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,15089819494550180372486),(4,53330676531260),(5,67),(6,1823994134176776196),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(27,15772033190),(46,132504439890055),(51,779215655408902277),(65,14966317111),(66,1031423831812767891),(70,88515048603703),(71,129207045906564),(76,7674638256168252850309),(90,15772164273),(92,125906229469331),(108,117111746961555),(148,75564874335441879278264467),(153,9408852908469007302810),(158,544759511306622050728527675525),(159,69822679760918),(174,1013431976714674336),(197,792728653515522181),(198,9003042556543770403012),(199,77380661380287484403196064),(200,1107989974488637606),(201,869287647956312200),(209,32038674276312695781498884),(210,1315106069726666756),(219,1062975419295572101),(221,810742502202318980),(222,1026915284316102788),(223,1026919682631049348),(227,32038674285319895036256262),(228,1324114368627269638),(238,819750800968704134),(239,1035923583082487942),(240,1035927981531652230),(243,1035925232752582793),(252,1153061708514320560),(254,1769972931565568044),(258,103915929854108),(266,468429893160902701),(276,1153061706366836926),(282,1108012517094137991),(285,30239925592079),(287,120960574922900),(295,53199193175658590463164552),(298,122060220784775),(315,8633945523490613641361),(321,15772033120),(323,15772328113),(329,47832447107091),(330,14905230450026009223186),(337,53332488618001),(343,454892702778163205),(349,103366241058964),(354,1107989974220185750),(361,129206911311975),(362,129208119910569),(364,104465886920854),(368,846776247090651269),(370,13960249513),(398,782403796863485137507091390469),(406,90713736257586),(427,9408893426020367302818),(430,69825297276990),(446,15772459185),(458,15369674899),(462,213861857525859),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,1459212463857246212),(471,1459221259950268420),(482,1026937276964839556),(486,11342708757),(487,1468229558850871302),(495,132506520920197),(497,1035945575865442438),(509,53332488675360),(511,15053020595190753755202),(513,923326993851793540),(516,932334193106534532),(519,986377388634980484),(521,119860593524899),(562,71032324817555611146330244),(585,1751951388109856789),(592,981902380739747986),(594,8523702366),(601,1153061708111814871),(604,120960574849172),(607,4949452701291341344343972727504932),(608,34088551882774),(610,129203085779005),(622,122060220711062),(625,123709488226454),(629,69825297129531),(640,633896029395852145253445492884),(641,990898033041580186),(650,508960089911697440),(660,2150173130585465956269840052797468),(669,123160135106716),(672,436900846606229533),(675,119688342092277903713206338),(701,132505044287624),(713,1053968221987332231),(721,16108069005),(723,15436906723),(726,4501496501875354517541),(730,1058460823276822636),(737,129757741613220),(740,247607957346947703477347958790),(750,67103315764164038528655398),(755,130857387475110),(757,1040456870329131143),(781,13429734148748914294828),(786,131957301805228),(787,130307430383788),(796,13503521126143398363182),(797,13503584177088541343790),(805,1144046262788341966),(806,1080995317645164718),(807,1144046262788145326),(808,1144045712428351662),(868,74357940935341590908985522),(869,4021845122763840700453),(887,1153061708313116862),(888,963869838073323654),(897,1751936540138848260),(898,869299193499615293),(899,1787965337157812228),(900,1153027620096827559),(901,1751958533056086060),(902,1842008532686258180),(903,959366236768223379),(904,761198507113644167),(906,3252501),(907,3350805),(908,1747451633954234372),(909,3252517),(912,1008926177124515936),(914,14352044320389790793794),(915,14499618272979467206722),(916,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(921,2150158273189152981948456065581074),(922,117268165960611931365933084),(923,3350845),(924,129202415255684),(926,262473514794756239832709087236),(927,3318085),(928,3099395315889445421062),(930,3252551),(931,3318087),(933,14942340130748496445506),(934,14942268070955837972498),(935,14610298737421724516418),(936,14647120165776485146642),(937,815248301188522150),(938,224307217989731),(939,11208491143),(940,3318097),(941,3252585),(942,77077913385024565716205728),(943,80273342496875),(944,92368775725188),(945,1144013267573112852),(946,1026900988382969956),(947,954843394345042004),(948,864771401797632064),(949,1143994578694602878),(955,1080944183911415920),(957,963850593599782998),(958,819735405523927094),(959,1035908187637710950),(961,657604719426961424),(966,1099004217455689861),(967,4169455102501000355844),(976,83019638169685),(982,127008023134391),(983,1008886589873487968),(993,92919471194260),(995,1153045214430617760),(997,117110136438931),(999,92919471177861),(1001,15503909011),(1002,810728206269186100),(1003,1031423832416878740),(1004,8486470663287281696936),(1005,77380624486822979638263982),(1007,1098996520873787525),(1010,1040457422433869993),(1012,125359158239381),(1013,1008923427472842921),(1014,99515802632276),(1015,120960709206197),(1018,631422266450292404973601161388),(1019,864791743903596608),(1020,117110136447136),(1026,73752924623199417563578428),(1039,132506655137927),(1050,83017490423858),(1051,125908377272456),(1062,1085493419378909320),(1073,9003038028203050582164),(1075,117108726890629),(1077,1085493419378278533),(1078,69823350874141),(1079,887309742778802308),(1080,1031424932129833108),(1081,47833118335026),(1082,1040424433662099591),(1084,1040455772025577638),(1085,1040455772025577641),(1086,1040432131183288470),(1087,72846230105357812350812308),(1089,9408893443614701092999),(1125,35738154885152),(1126,35738154885149),(1127,463924093772251215),(1128,1080990366620786742),(1129,8523595838),(1130,8523595831),(1131,51682885672982),(1132,6383316631413488566420),(1133,59379802611780),(1134,9408852908468268966048),(1135,13825794191),(1136,1103494072113733764),(1137,1098984424098644125),(1138,1148536116574019782),(1139,8523620407),(1140,53332622811168),(1141,1108016365720461478),(1142,130857387319462),(1143,572024230469492798),(1144,1153061708313116883),(1145,1013430876867518624),(1146,67624126308374),(1147,572008833883758614),(1148,51682885394454),(1149,47832917008437),(1150,50583374045204),(1151,1148539965200285846),(1152,8523579452),(1153,5839020087),(1154,69824827531319),(1155,135802303979668),(1156,1098995421160833157),(1157,117112082702469),(1158,495453140528439366),(1159,120960574963893),(1160,13540387581146570522690),(1161,1153054010859307228),(1162,51682885673030),(1163,9408852909568585900192),(1164,508967237945262128),(1165,7932847631706153353351),(1166,54432134520902),(1167,125908377190536),(1168,8338793068526037368886),(1169,1108012517094514854),(1170,127008023134358),(1171,8523726942),(1172,572017632124526614),(1173,1099002018432434381),(1174,47834460618772),(1175,8523726910),(1176,129204764352612),(1177,1148550411231920335),(1178,572008834085085206),(1179,69825297129527),(1180,125908847091925),(1181,1148541614467235975),(1182,1026943867390058592),(1183,81919253839900),(1184,8633945523490613698722),(1185,30240126828564),(1186,9445818439364976648352),(1187,1153054010859290784),(1188,105007722922016),(1189,92368976642100),(1190,819737051435286580),(1191,1143996227424780340),(1192,1080945831702069300),(1193,262470492037476332793191841836),(1194,968374537145360519),(1195,1098995419684708499),(1196,9445818439365111021737),(1197,968383332164452484),(1198,846776247359185044),(1199,1107986125593690175),(1200,810736454149341236),(1201,10738647175),(1202,1148522370866495638),(1203,1148524020133937302),(1204,15772475569),(1205,855784545856962695),(1206,9076856534643418120324),(1207,572019281996005438),(1208,1098981675453816980),(1209,11342708886),(1210,13758939272),(1211,1053947328648847525),(1212,117110136520868),(1213,69822808711137822655037572),(1214,869295345141883030),(1215,9408893424920318804130),(1216,810736450055700532),(1217,954851638131720256),(1218,963858837386477632),(1219,1085473624411111560),(1220,88521222914112),(1221,11342733448),(1222,114362498449541),(1223,1013396237888684168),(1224,69825297342526),(1225,116010759012502),(1226,1148518522240155798),(1227,46733808001044),(1228,1144019321397624999),(1229,127005405552775),(1230,1144045712428294318),(1231,9445818464105330745541),(1232,77379886544987041975279776),(1233,9224371956933029240979),(1234,131400163115070),(1235,1085462629294833800),(1236,869294245496037512),(1237,9445818439365110866080),(1238,8855301951524280041616),(1239,106115020071048),(1240,968374537145335958),(1241,69521167678161807717236870),(1242,1143997327339405366),(1243,1085473624411127944),(1244,62129185718332),(1245,67076719345693),(1246,74357940935342691024781490),(1247,117111746961556),(1248,87970997764241),(1249,10738647185),(1250,14832607354),(1251,53332018872388),(1252,35738154885168),(1253,571992890495352870),(1254,9126993941),(1255,87971467427973),(1256,130857387704535),(1257,125909249728676),(1258,122060220833975),(1259,2271904730338006202848682145497134),(1260,69823350833184),(1261,69825498456112),(1262,262468981064678267941168398340),(1263,144296838723723621971026709771024144056324),(1264,73753330487615982296203460),(1265,1080994216388403336),(1266,32989040255012),(1267,9408924972109419520162),(1268,508963939275997220),(1269,572010484829143110),(1270,436899746759057425),(1271,3837386668333064380454),(1272,34088551882790),(1273,105014636109975),(1274,468429892288651341),(1275,75566866777478066511241399),(1276,631420149206578397316054794390),(1277,8523710556),(1278,571992890495377446),(1279,436895898602479645),(1280,90713266470932),(1281,633898146528692003996467200157),(1282,1080989267109191734),(1283,77380144857956366622785709),(1284,1153054011731607725),(1285,77380144857965164662227148),(1286,1148555905367113890),(1287,67077793128493),(1288,62128917299217),(1289,77380144857965164661964972),(1290,9445602264931715989596),(1291,74357940935341591244529842),(1292,1108007568822427798),(1293,67076383940677),(1294,81919790981188),(1295,1098981675453816996),(1296,8634116660276118233255),(1297,105011884277870),(1298,58337607564899076342235246),(1299,7121298999746523037841),(1300,9003042535651304448173),(1301,67623992074260),(1302,59379802611732),(1303,554002134774620228),(1304,8633945525140149616802),(1305,8633927506343123763357),(1306,7084401004151520624668),(1307,6174695484),(1308,50583239688252),(1309,382843355278901268),(1310,1098977826827509908),(1311,69825297104947),(1312,436900846605959197),(1313,77380661420849021798850743),(1314,572010484829167686),(1315,609126650398519927660924878935),(1316,1040437078246555702),(1317,47833118335014),(1318,6715317457704702353462),(1319,30240126844950),(1320,1098995421160382485),(1321,139652338819167),(1322,1031448573777313925),(1323,47833453846550),(1324,67077793423452),(1325,1108003719927218271),(1326,1108003719926767639),(1327,53332153073696),(1328,6174507059),(1329,50581561843732),(1330,92369446510685),(1331,1107989974219931699),(1332,1031445275242299525),(1333,936835043887792261),(1334,87970863448087),(1335,35737819324454),(1336,9933226017),(1337,382838957232504861),(1338,46732801359901),(1339,81919790981202),(1340,53332622934045),(1341,1108007568553975958),(1342,67077793030189),(1343,10738630801),(1344,864795044384964763),(1345,11342708884),(1346,83018967040070),(1347,864776894657568821),(1348,67626274054214),(1349,53332622934081),(1350,73751559406503730701631636),(1351,69825498677280),(1353,6510329885),(1354,35737685065760),(1355,1098996520874180756),(1356,7933059319029574877249),(1357,69827176357953),(1358,69824693108765),(1359,67075913981981),(1360,1153054011731583152),(1361,495453140528291910),(1362,47834460299284),(1363,572024230469492830),(1364,46734747344916),(1365,139650863194285),(1366,9408915964908889538722),(1367,633897844481704544924962390160),(1368,9076811512392852299974),(1369,5192853989890187460090664479752364),(1370,1108009218089869510),(1371,1108003719121903763),(1372,118210789040275),(1373,5172593872878760172897590335242388),(1374,9408965501208202059959),(1375,8633945525139679756445),(1376,495453140528439334),(1377,1107994922022486151),(1378,99515734925349),(1379,1144046262788087982),(1380,314470321470415540720478142508),(1382,69824827285557),(1383,1098981675319574661),(1384,118211795378312),(1385,572019281996062758),(1386,1098977826827403397),(1387,8523538487),(1388,56631627399206),(1389,633896029395829624506663829661),(1390,554003234286264390),(1391,1153045214430601376),(1392,9445818456959444705440),(1393,14429905059),(1394,9445818456958974943392),(1395,9445746396066401747101),(1396,74357424264358147099336872),(1397,10738704517),(1398,67077793423420),(1399,9076870067985174544455),(1400,10738647173),(1401,9445602264932722991264),(1402,633898146528692003997742284960),(1403,1040435979809603759),(1404,633896029395852146353091379345),(1405,1148524020133937318),(1406,1153061708110503999),(1407,103366240837765),(1408,125355601207437),(1409,8855473099851636269140),(1410,8523538494),(1411,1108012517093875847),(1412,117112082825397),(1413,628931877564583126819287711904),(1414,69824827531286),(1415,1148544913941799047),(1416,124806717800596),(1417,118211795779765),(1418,77380661420849018577494191),(1419,77077655090075137270366365),(1420,1153054011731746992),(1421,1013430327111630998),(1422,1148541614467629206),(1423,60480052568102),(1424,77380329122715877623849120),(1425,9445881518350417797303),(1426,1058446527880486997),(1427,1040432131183132807),(1428,9408969986663605567636),(1429,1080963973643952151),(1430,1144019871287713966),(1431,42540468498609103542788855944636022918),(1432,59379332644893),(1433,1031423832416747653),(1434,1108016912255041711),(1435,1107986125795221654),(1436,1040435979809628310),(1437,628947897897755379059177734292),(1438,127007552766087),(1439,1148541614467727510),(1440,117659959222405),(1441,100615380787239),(1442,15089914069593136472110),(1443,1157548814124613768),(1444,9445602261084432236694),(1445,77077654900917355112841366),(1446,468430992873930790),(1447,8523538497),(1448,1148524020133961878),(1449,633902378211985178799935684770),(1450,1031430430090764457),(1451,132506252263560),(1452,1153045214430232671),(1453,46734747541533),(1454,9445881518900173586611),(1455,1108016365720871110),(1456,9002970490149545255045),(1457,1085494518889906311),(1458,819740898450972726),(1459,633902378211998707192077582498),(1460,1035913683047817277),(1461,77380661402821421431185430),(1462,32989040254996),(1463,117110941851817),(1464,77077654900915705845399702),(1465,69823350931488),(1466,292763116058705949),(1467,117109263868038),(1468,99517145071749),(1469,9445881516151260635312),(1470,14942340133497879494722),(1471,8855473082259450224692),(1472,139650191073343),(1473,47833118335029),(1474,508942496181780497),(1475,824247802385203332),(1476,508963939276259364),(1477,1080989266974941236),(1478,1144046262049292393),(1479,1080989267109158966),(1480,1080989269122424916),(1481,131956831232101),(1482,98966516015165),(1483,63777589254200074196631684),(1484,56631627014151),(1485,7859263343234412232836),(1486,8117526758669507674244),(1487,77077913385045456571408520),(1488,100616589467780),(1489,4362526749),(1490,824257697989820468),(1491,35737819324445),(1492,1058449278672994437),(1493,9408924972111030050985),(1494,633902378359595187678180262094),(1495,1747442840008957956),(1496,564567155771003225575670390932),(1497,486445941139406884),(1498,56826191711672146827321412),(1499,1108020211259728038),(1500,869298093987987519),(1501,69825498669118),(1502,123314603042287727034376258),(1503,64079746868077093224218708),(1504,4169459613798752714829),(1505,53332488708128),(1506,53332421115933),(1507,62129588469808),(1508,490942942623146004),(1509,34088551628819),(1510,130857387614374),(1511,53332421550148),(1512,53332421550112),(1513,1026918033095172228),(1514,69826371133495),(1515,936862535100989575),(1516,140202162667727),(1517,572019281996062790),(1518,981897982156210240),(1519,1144034165945630846),(1520,1031424932129906845),(1521,69827176415291),(1522,125908847075538),(1523,76774722469722402436710526),(1524,62129185767492),(1525,62129655554115),(1526,53332018855968),(1527,876604),(1528,69826572492860),(1529,72543814187520866819375264),(1530,4169432590551452655652),(1531,77078245480485829779923127),(1532,876636),(1533,6174548027),(1534,6174498845),(1535,9408965508355497582782),(1536,69827176046639),(1537,6174711875),(1538,69825296998447),(1539,277330608654923736974124138512),(1540,127008492937426),(1541,58830852235300),(1542,77077913330981370322133154),(1543,30239858483222),(1544,1107986124788383891),(1545,57181383336013),(1546,468430992672219143),(1547,31435871794158843363450912),(1548,59380540940324),(1549,3837386691975785865248),(1550,9445881516150924902576),(1551,486445941273698372),(1552,468429892825489444),(1553,3837377684776262672452),(1554,1085498367919128721),(1555,1108016365720871127),(1556,1148550411634622679),(1557,968391031162069127),(1558,57181383041069),(1559,69823350923296),(1560,486445941139210300),(1561,108312969494662),(1562,4362559520),(1563,77078245412924138787963070),(1564,127008023158934),(1565,135255702691975),(1566,968378385771700374),(1567,9408924972110560551080),(1568,1058445972151377942),(1569,118207567093831),(1570,4362461201),(1571,69826370846779),(1572,73752740119739232385466516),(1573,131404458352762),(1574,70730204196258027511496836),(1575,5704917069),(1576,2271899778577775274351287710793772),(1577,15053047628335000698926),(1578,1153054009718079597),(1579,9408947495606859612326),(1580,9076883578784056795311),(1581,981902380337037398),(1582,61964717119179488180207756),(1583,118211594346631),(1584,959381083598143624),(1585,50583642480708),(1586,631423777865834847792350462114),(1587,77077913385045457242562722),(1588,959372835784401053),(1589,1026937276561793160),(1590,127008492937429),(1591,2292182188181057955849465059819566),(1592,127008023117960),(1593,47832447229990),(1594,1108018014988132518),(1595,508963939276161072),(1596,53332622876704),(1597,53332622442525),(1598,8892384591956164354210),(1599,9445840980455273971838),(1600,1130537659036631188),(1601,9445602263833278390417),(1602,74357461301979076122427542),(1603,959366236432547868),(1604,1080983771162443888),(1605,1010193228122421060965725913120),(1606,7859209291242790887558),(1607,118211795656837),(1608,114362967720069),(1609,7248511067),(1610,62126769414176),(1611,1026937276561686660),(1612,74357461319984127709347974),(1613,8855446074960102162568),(1614,13960265861),(1615,1026937277233332422),(1616,9002970490152766840979),(1617,936857587298787463),(1618,122060220588167),(1619,8523395679379461947524),(1620,68916594074382001775902852),(1621,1148550411433287887),(1622,70730019575680607756501149),(1623,1144046262788169902),(1624,571992890495377430),(1625,35737819299862),(1626,792726454290939941),(1627,1468220762757849127),(1628,33853944789819434383802372),(1629,2271899776764091374508365482336317),(1630,6778691661),(1631,463904850171019311),(1632,463906499438460975),(1633,463901001544548359),(1634,468430992672694351),(1635,53331683303456),(1636,9076653868811560542377),(1637,15905554492),(1638,140202431144134),(1639,815248300919816325),(1640,9408947495606859612358),(1641,122601385639958),(1642,67077457584181),(1643,119859250946199),(1644,2150158270771006118245676865765422),(1645,1153045214564835488),(1646,4685981960860727042128),(1647,69826572509278),(1648,122607224676495),(1649,1035950524204638342),(1650,92368775749764),(1651,815243902269440132),(1652,1108003718115508390),(1653,12148015237),(1654,122601385640006),(1655,508963939276062780),(1656,118209782218900),(1657,9445818459157528420528),(1658,4169432590549506334773),(1659,1108007568553951415),(1660,53332153090070),(1661,131956697530473),(1662,8523620381),(1663,99516540919941),(1664,87971467501701),(1665,118210789040294),(1666,4169450606599229276177),(1667,950348591616041092),(1668,572019281996030017),(1669,15053034108739421585474),(1670,118208238518407),(1671,53332153114646),(1672,51682885673015),(1673,10738630791),(1674,1157533419083047045),(1675,108864805601361),(1676,30225949706249592599789572),(1677,8412674663849934520452),(1678,131952670482535),(1679,131956831748201),(1680,53332488675408),(1681,959370086871089300),(1682,9003096601389706944685),(1683,92368641204257),(1684,92369514045574),(1685,53332153073729),(1686,1099008066954502308),(1687,1108003720128938134),(1688,959366237707739270),(1689,1080995317645303982),(1690,74357424264358147099312296),(1691,132506252247176),(1692,1031427681311695017),(1693,1035925232349929606),(1694,1153054011597529264),(1695,77077913344508114605703313),(1696,100616656683143),(1697,508966138433806372),(1698,53332421566496),(1699,50581897322528),(1700,1153054010859307168),(1701,1144032512986611838),(1702,12282232967),(1703,117107988676675),(1704,35737685082148),(1705,954862087519248519),(1706,92919471251589),(1707,6510256195),(1708,9002898420463094104198),(1709,90719708946482),(1710,35737819283488),(1711,262470492037476332793661726766),(1712,83017289097266),(1713,810740302977540228),(1714,53332488675357),(1715,69826572509246),(1716,13503584177088541343783),(1717,292768064196575261),(1718,1031424932129874068),(1719,604181237950603219490953248902),(1720,83017490423861),(1721,13221675141),(1722,9408839397120100843670),(1723,1085473624411127972),(1724,1108016365720846543),(1725,1085491220154384541),(1726,69824693149725),(1727,9445881516150522241214),(1728,140203236540623),(1729,1031427680908943508),(1730,9445881521099398504670),(1731,88517196365916),(1732,67075914219597),(1733,1148524020133838998),(1734,292763116192899092),(1735,382841706011574301),(1736,382841706145816605),(1737,1040449725517054102),(1738,11342626964),(1739,125908377288852),(1740,30240126771220),(1741,1787984030600568836),(1742,125908511531156),(1743,127008962683044),(1744,129757741752484),(1745,9445746397715132317841),(1746,1108003719927685270),(1747,1098995421161300116),(1748,35738289086496),(1749,53330676473909),(1750,1076417492459208774),(1751,123705595445396),(1752,1085493418707820751),(1753,129757741613093),(1754,1013431972687224913),(1755,77379554490089513994952861),(1756,1013427027905642644),(1757,1108007568553951367),(1758,122608030015634),(1759,129205502206039),(1760,53330676473904),(1761,1108003719927357575),(1762,1099008066820260053),(1763,81917643235378),(1764,127007553347720),(1765,549493036112338997),(1766,132506252247209),(1767,436884902144081949),(1768,8449478080004202143892),(1769,81919455436868),(1770,8892344046363901755527),(1771,968387732627292295),(1772,118209782030471),(1773,125908847075476),(1774,125908847075509),(1775,118209647952019),(1776,1144037465621381325),(1777,508942496047562769),(1778,123708817047688),(1779,292766964349378577),(1780,1099005318040944804),(1781,1107989974220185766),(1782,571992890830938160),(1783,92919873962117),(1784,1067478470241157318),(1785,423386197419933718),(1786,981901280825409620),(1787,19949194611137382822494212),(1788,954849442665644116),(1789,1144046262788145329),(1790,118209648001171),(1791,1040435979809603750),(1792,47834460635158),(1793,1076486769141743812),(1794,123708011348104),(1795,1148548762367180998),(1796,85771571437601),(1797,1148550411634393254),(1798,2576128491062752248309297376059445),(1799,88859885128367218314625030),(1800,1040457421293019305),(1801,69825162911797),(1802,53332018757692),(1803,1053966022494265479),(1804,9408924975959790854352),(1805,20272877106370138091793196425368715270),(1806,792726454291046533),(1807,69825498357789),(1808,67076383744045),(1809,122060220711095),(1810,73752924623204367514050724),(1811,50581092057133),(1812,77380513828852892863684768),(1813,391858251249369095),(1814,1468229559052197894),(1815,995390086119030925),(1816,8818336396986193051784),(1817,129206844137565),(1818,125906229543045),(1819,1085498367919530160),(1820,6973648475517619568776),(1821,9076667379610442653865),(1822,1108003719927611575),(1823,959366238378991749),(1824,4362584093),(1825,1148541614467629239),(1826,59380137951261),(1827,1107986125593845895),(1828,8892344050210917433480),(1829,12818833495),(1830,824250001341276247),(1831,968374535937245319),(1832,1098994319703179412),(1833,62129320009764),(1834,1004372544080191591),(1835,1153045212618539184),(1836,215421516141055859897210675204),(1837,53332153114644),(1838,8264965586775809491040),(1839,9445881521099197178046),(1840,9408879915220948369577),(1841,67076383842349),(1842,122060220457095),(1843,122060220211335),(1844,153825244228829027910474014717492913881124),(1845,127008694296791),(1846,69826371084375),(1847,30830486412040401280090116),(1848,68010268644528307246350356),(1849,1022438075987951764),(1850,100617126486151),(1851,30830043577577798159613956),(1852,1035953270835454006),(1853,1144037465621504206),(1854,8523620417),(1855,262463237744553761983627837444),(1856,152464114477142015958780054190553332850734),(1857,1248986026960085592082140470194289306891567136),(1858,98412129689655),(1859,8523595841),(1860,9076870067982288863382),(1861,1071983720276615337),(1862,792726454156722215),(1863,2150158272886700134584118252052486),(1864,1085498366040055973),(1865,92919269867665),(1866,262470492037476332790507159556),(1867,53332622712861),(1868,572013781216305199),(1869,122060220588179),(1870,96768366002309),(1871,1153045214430625985),(1872,8744747577974843482260),(1873,999917325514866823),(1874,122060220252295),(1875,118211661512887),(1876,4686022496006420889679),(1877,1040455773166313607),(1878,19949194611138482535448580),(1879,119687567288493311217205314),(1880,13503521126143398363185),(1881,46733271146525),(1882,5172633493308538258687149508755618),(1883,1067465272343003277),(1884,633892403540852115988185915518),(1885,53332622876737),(1886,14765695109),(1887,990909029970133125),(1888,1022421581635739802),(1890,1058452028123439230),(1891,1099008066820259877),(1893,53332018872340),(1894,15772459221),(1895,1144031961619898430),(1896,8670839014381442490421),(1897,129204764188759),(1898,8670784948096169680929),(1899,114362364010641),(1900,129203085746229),(1901,262474119257666047147430658054),(1902,1058445429308203111),(1903,10738622600),(1904,129204898422916),(1905,508960090381090833),(1906,314473646016356425058098823212),(1907,436895898468089885),(1908,1058432234095165572),(1910,1058464120670584964),(1911,129206911672454),(1912,1058464124227551368),(1913,107761266991175),(1914,123709353894021),(1915,7248502869),(1916,720662262109503621),(1917,423386199232012307),(1918,103912372346909),(1919,129204764188806),(1920,118209782218888),(1921,60150036978055297937506438),(1922,8412674664949647474820),(1923,572008833883758630),(1924,135802303979684),(1925,9408947492307921985726),(1926,35738289086512),(1927,121501739794500),(1928,9076798001592157913238),(1929,35738154827793),(1930,9408897947213791666368),(1932,14966317121),(1935,1652879341253935148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca335c62f12a5 0x216c141825902d6 0x2d442d830d016a 0x216c0b582828db7) (w 0x116c5f68a91816a 0x79c2dc83a707e2 0x1684143888f040e 0xa0c2f88ad9078e)) (q (w 0x25a445d837d1166 0xfc2565c0370382 0x79c1d385b30b6a 0x22cc56c83c7040e) (w 0x7044b488bb06fa 0x145c5da4037806e 0x17c4143888f006e 0x22ec1be88b30506))) (q (q (w 0x1b6c4168acb12d2 0xbec5488372806f 0x2d442d8259006e 0x96454a40379026) (w 0x79e35d86d2816b 0x2b22141ca831025 0x5dc3de42878a16 0x1ce402d8eec86fb)) (q (w 0x16d60c08dfd19fe 0xe2a36dc3270f79 0xdc10482031566 0x2a4628f87bc92d3) (w 0x254a559c5170afd 0xd143714acb8d7a 0x3b0e070811e99ff 0x183e308860f12a5)))) (q (q (q (w 0x48c5788dd90e71 0x3b2602d81228c23 0x181430486b11485 0xc9c54889009487) (w 0xa341554eeb85f6 0x2e665cc800c9ddb 0x165a78bc23d0e59 0x1abc7854f1b88fe)) (q (w 0x1af427486d09e17 0x2b2e35f8aca9e3b 0x3c8635f83050da5 0x290a791c21112a5) (w 0x9841b54a438df2 0x22ea793c3111e4b 0x181c30285f313a2 0x3cae1d3892c9e53))) (q (q (w 0x31fe46386b118fd 0x27a2796c555118d 0x7f438f4f2f833a 0x3cce199836c9e63) (w 0x184c36884190cb9 0x3cc679881c88833 0x3cd61a183390e55 0x181430486b117ed)) (q (w 0x353477f811e97ef 0x23be56e88ee9e6f 0x211256ec4891b11 0x2bc42324f3995ae) (w 0x36fc44e88130246 0x1ce43e7881288cb 0x4240828f3b9dfe 0x11966df889d08ca))))) (q (q (q (q (w 0x57c0bc84c516e5 0x3cda232c85b08ca 0x38d445944c5830a 0xbec77088c315da) (w 0xe441c484c50df6 0x61435d80371c96 0x37f430844c5852e 0x614262889d0216)) (q (w 0x18462328f39098b 0x48c5788e670e71 0x3cdc0848f3a9e6f 0x184444e8dfd0106) (w 0x11940c284c5108a 0x1ef4759888e88cb 0x1ce4262c0d101aa 0x3c6474d8f368c23))) (q (q (w 0x223c75987bd02f2 0x36fc44e810b1532 0x1194416830d0d76 0x14a254cc85b1152) (w 0x342c0218139000e 0x1b7c1b6844509d2 0x27f449b8b6d059a 0x2a64422828b067e)) (q (w 0xc3436989010842 0x21dc2fc885b0d76 0x4e64548465105a 0x2bc408f87570c21) (w 0x3ac534452985b2 0x14a45928ee1111e 0x1b5457685071166 0x1bec17d83311186)))) (q (q (q (w 0x80c72589690712 0x1aec0c280370412 0x3b62308c465105a 0x376439c84c501a2) (w 0x42c0918af1023e 0x20b40c28611113a 0x184679c84c588ca 0x47209fc0f3027d)) (q (w 0x141c05e859707d2 0x13740c286d516da 0x47c0688f3692d3 0x4fc4b483190f7a) (w 0xa2c308889d0106 0x61435d84c5108a 0x22a4232882d0272 0x3b8471f888e8273))) (q (q (w 0xcba09fc297164a 0x6b409282bb02f2 0x204c6ca8ee100d2 0x119676982090406) (w 0x13160bc8ba30f79 0x3b4c23288450506 0x1662141c85b1152 0x128429f86a50dce)) (q (w 0x34c07382b9056a 0x181c20884070c12 0x235c29f8b58856b 0xae620884070946) (w 0x141c232c8f50da9 0x1fcc15c888f173a 0xc9c17d83910666 0x2d040c280370726)))))) (q (q (q (q (q (w 0x3fc15a8d13023e 0x21141c88393064e 0xa0c0c28a430df2 0x4e446388a9006e) (w 0xccc47d42838986 0xae60b3836c856b 0x14a474983330f36 0xc340bc8d551dc2)) (q (w 0x338404c879a8943 0x230c29482631dc2 0x1bcc37a858d0b16 0xdb41b9833315fa) (w 0x204c25087bd02c6 0x181430486b1061a 0x20b442d8037040e 0x83c6da86628133))) (q (q (w 0x2bb2250c2171c4e 0x12842e487290d7e 0x1c1c15588770bf2 0x27c416682310086) (w 0x94262887706d6 0xc345b6828b0556 0x2645c188448943 0x4e446388a910b6)) (q (w 0xe4204cc283105a 0x290c37c8845056a 0xa0c4168099030a 0x4e446388a9006e) (w 0x1a340bc8a8c8133 0x2b0c47f8f371dfe 0x390c14b810b1d36 0x1be478586af0ad6)))) (q (q (q (w 0x82410383630966 0xa0e25986f91e16 0x57c0c18b850f35 0x15ac0858e9b1e6e) (w 0x1be442d86f51186 0x13162598f0b0666 0x21145b680c30941 0xa0c416830d098a)) (q (w 0x216c78583330ad6 0x3c5444786f51186 0x26444e84b30df2 0x4e64548139118e) (w 0x18142f98e371185 0x4e445480370c06 0x2644e8889c8273 0x181c30281391176))) (q (q (w 0x16140b9879a8133 0x4e604c845b0902 0xdc4698eeb1771 0x342404c42838132) (w 0x4e609c86708943 0x19e46028c1b1d05 0x2a6c4ed816b1776 0x13ac43b85f9068a)) (q (w 0x22ec25080990a9a 0x231c14b813f10fa 0x4fe4638f391026 0xa0c250c15f18f1) (w 0x47a141c0990a9a 0xa0c44744b381be 0x204c09f885b0fd6 0x4fe04c88c70af2))))) (q (q (q (q (w 0x2a9c141c6790bb1 0x181409c44c58c56 0x254a09cc0370c06 0x39f446344eb887e) (w 0x3b84294458b8132 0x141c28b888f1d7a 0xdc1c482fb1202 0x2a442c045298132)) (q (w 0x231c294815f02ee 0x2b34422854d0132 0x4fc41688c70132 0x33a294c58b10b6) (w 0x14a2308c7290e2a 0x20b42c5885b1da2 0x1c0209fc099027e 0x130c63f854f0272))) (q (q (w 0x2642bc813f0db2 0x15cc5fb452990b6 0x15e4208840d0a52 0x4fe09f80990986) (w 0xdc30186051849 0x3fc47c88728a53 0x26442d858b8a9e 0x343a373c13f108a)) (q (w 0x1fac44787f381fe 0x15e441686e71026 0x1b9e09f88450132 0x26409f858b1089) (w 0x25a607f8df29153 0x25a40e0807503d5 0xaac0ce8813006e 0x1b9c09f88450516)))) (q (q (q (w 0xc641be83889487 0x216c15a8a4305f6 0x4fc42280371152 0x9042ec413f8dce) (w 0x153c09f437d8472 0x5ac04c413f8132 0xb1419986e786da 0x4fc44e86b70216)) (q (w 0x290e07281209153 0x2f4534c0690241 0xa7c0e882ad0e72 0x2a4616e82d90512) (w 0x227435b810b1026 0xccc454882d027e 0x22a642d86e710b6 0x22a4422833d0dcd))) (q (q (w 0x1b6c1c446e790b6 0x26401b815f02de 0x141c3f78e328db7 0x1b6e04c86db0b02) (w 0xccc36d85b50f35 0x1b6e373813f113a 0x16043de8519111d 0x42c35b8a909153)) (q (w 0x204c09f889d0666 0x3652548c6db105a 0x1a40f54a99817a 0x41416787390382) (w 0x2a6401b80f30212 0xa2c5b682ab033a 0x4fc44e8a91108a 0x1b6e36d882d1026))))))) (q (q (q (q (q (q (w 0x5dc39c81311bbd 0x48408f806100d6 0x2902548c4110412 0x37c44787bd02de) (w 0x16d43cd8a9101ce 0x29043de45b58132 0x2a6e04c815f02ee 0x16d609f85b51139)) (q (w 0x41477f87cf0e71 0x223c54d85b50212 0x2642bc88130fd6 0x2bf6373813f113a) (w 0xa2451f8ec505b9 0x25b403481f4964b 0x1adc01b82d903a2 0x48c54d888e92db))) (q (q (w 0xd6c2ba807514f6 0x15e4208840d12da 0xac40ce86b70132 0x25b635b8b251532) (w 0x25b44228a9916d9 0x20b436d813f113a 0x1b9e373881315fa 0x1b9c079810b1881)) (q (w 0x20b436d813f113a 0x3b5445446db95fa 0x1b9e04c80e701be 0x57c0b989c10f35) (w 0x23c6ca48a98132 0x227437382bb035a 0x204c36d82fb027e 0xa24500408f905a)))) (q (q (q (w 0xdc0e8895503d6 0x117c4a946e780be 0x1b6a500cc4512db 0x23e42d808f061a) (w 0x2ea439c45b58b6a 0x16d408481051dfe 0x1b6c17d813f113a 0x204c54d89728b6b)) (q (w 0x5dc7614afd811e 0x2bf44478ed9164b 0x23c2da882d0db6 0xccc54d838895fb) (w 0x1b6c17d8037059a 0x211414580f3011e 0x4fc44e8afd0216 0x3b6254dc5b5105a))) (q (q (w 0x2a6c4478ef102ee 0x424082873900d2 0x16d4416881315fa 0x4fc44e86db011e) (w 0x16d606e8ee8811f 0x1b6e6c7868313fd 0x23c04c8b511e59 0x18143048bfe9537)) (q (w 0x23c2a1813f113a 0x26457ecf2d0c13 0x37c6ca4b9d811e 0x16d25dcc8131753) (w 0x22746ca80bd0dce 0x2bf2373c813027e 0x264104820706c6 0x20b43738363811e))))) (q (q (q (q (w 0xf641f746e79772 0x3bfc258805f074e 0x365409f889d017a 0x5c4409858708b6) (w 0x1b9c3de851910b6 0x1b6c4164afd8132 0x216c37387bd15fa 0x2fdc79646e78132)) (q (w 0x2ee60bb897295fb 0xd9a5fbc8130dce 0x2f4255848711fe 0x4fc44e8209040e) (w 0x2e7428c808f0a86 0x2fdc3de80991536 0x4fc44e8a910dce 0x150c57e4a918dce))) (q (q (w 0x1b9e3738099011e 0x20b454dc0c91b31 0x2a465fb87bd1522 0x1b9e54886e71089) (w 0x223c24a88ff1e59 0x4fc44e80990dce 0x522373c08f0a86 0xde41048cd70b6a)) (q (w 0x1ce42a18eb906fe 0x101c2068109020a 0x182408583630822 0x22743738555118e) (w 0x2a4604c808f027e 0x116c231809b0f35 0x2a443de81650b0e 0x145c29c881300d2)))) (q (q (q (w 0x22c2bc80370946 0x230c304837f040e 0x1ce42a18eb90dee 0x101c2068109020a) (w 0x23c2aa88c70822 0x1b9c08583630132 0x14f2548c13f113a 0xc401584b9028a)) (q (w 0x2a444478eef1de2 0x3ae4304837906fe 0xd8c39c8555118e 0x42c084810519ae) (w 0x227404785430dce 0x10342038209027e 0xae04c85790822 0x1ce43de80d11b29))) (q (q (w 0x1d40fa81b10db6 0x17c44598931105a 0xdc16a8e751176 0x23e40980990056) (w 0x227209fc6ad1875 0x26404788450b16 0x19c42fa88c28413 0x161c416845b1262)) (q (w 0x18140b885190db6 0x26401580370c06 0x17c65a43639026 0xdc05e85b51286) (w 0x101e065870686f3 0xbf44a1872901ea 0xdb40ce8cc10422 0x22a40f788bb06e2)))))) (q (q (q (q (q (w 0x17e4302807513a2 0xa2c01b88770c0e 0x7041bc84c10086 0x2ea4416833d13e2) (w 0x21141b187bd0412 0x204a047c813011e 0x23c42d82099772 0x211448288c686c7)) (q (w 0x22ec33782d50dee 0x24c42fa85f11186 0xac01b86030c0a 0x23c42d889d1026) (w 0x1ef44ff882c86f3 0xd8c1bc80990912 0x3a6c0f04363913a 0x1bdc0788d530aea))) (q (q (w 0x22ec33780391dba 0x365446181f303ea 0x1814794807513a2 0x180c208840d040e) (w 0x2642bc80370c0e 0xd8c10488130056 0x23e251808f10b6 0x122404780f319f1)) (q (w 0x27440f042098132 0x41440987391d3a 0x82444e810b0212 0x181c1038605011e) (w 0x3bbc25c408f806e 0x381c09f850707ca 0x15340b988c70b0e 0x14a409c845b0f36)))) (q (q (q (w 0x22cc2fa88c30ce2 0x181c30186051d9a 0x223c16988bb006e 0x227404c802b011e) (w 0x4408881208273 0x266c0fa81bf1dde 0xdc10180751d9a 0xac16988bb05aa)) (q (w 0x15e409c885b0fd6 0x23c44788130132 0x223c16988bb13a2 0x1814303802b011e) (w 0xde0228eac8057 0x132a047cedb0995 0x184c33140998796 0x308c2544139989e))) (q (q (w 0x110c493413f8752 0x131a101c55d098e 0x1af436a42079c5a 0x1b4a169c50f0413) (w 0xba414a42d58c32 0x14b429a8bdc852b 0xd8e2a7880a85d3 0x1b4a1bcc51714b1)) (q (w 0xcfc36f440d8d7e 0x1ad435888be8823 0xc4416a452985be 0x16d623e83ec85ab) (w 0x2ec22fcc32b1761 0x179a301c0df064e 0xc042064605934a 0x180e0bb86028c0f))))) (q (q (q (q (w 0x13162628b4312dd 0x82a304c1db0bd1 0xb7c1aa8359032e 0x265236dc02b05ba) (w 0x1aa44b846e7852e 0x10ec221865c8e73 0x1e6e3618be28cbb 0x1b8422186c107fd)) (q (w 0x18cc37147bd8dc6 0x20b60b28a409027 0x1b7414a84430e95 0xa56252867d147e) (w 0x1b0e36182e70dc1 0x1ef60aa84170f79 0x211631e85a51c0d 0x1cf439d83c90739))) (q (q (w 0x10743668685075e 0x216e35882e2873b 0xac1ad87d112fd 0x1484287874e90ef) (w 0x22761828eec911f 0x22a619b83410e51 0x22ce42985b510b9 0x53e0aa814f05d5)) (q (w 0x12ac256841d1a31 0x131c01380369177 0x2c24488d70952 0x358a461c82d006f) (w 0x65c16d48c7806a 0x18f472f49318332 0x214c4c48d48934b 0x169462b4a3f8f56)))) (q (q (q (w 0xd6c3764a918d5a 0x41c3d74afd8d62 0x2e76000873c9687 0xe325d4c0f91795) (w 0x2ec601581851576 0xd5a5dcc5a50b7d 0xac10543578056 0x268601589a08417)) (q (w 0x28ca509c02b1425 0xac4f04a338056 0x28c60158a3093c3 0x282a55fc02b157d) (w 0xac56d4a0b8056 0x2bd60158af495b7 0x25fa4bbc02b12ed 0xac5a5497f8056))) (q (q (w 0x2dc60158b709697 0x525cfc02b173d 0xac57c40158056 0x9de015827695f3) (w 0x7a00dc02b0035 0xac441401f8056 0x2f2e0158c649107 0x2aea5f1c02b1959)) (q (w 0xac63e4abb8056 0x1d76015875c97ef 0x280a5ffc02b18cd 0xac6264a038056) (w 0x164e01585929847 0x2c5a280c02b0a01 0xac4a04b178056 0x30960158e169283)))))))) (q (q (q (q (q (q (q (w 0x3ad23fac02b0fe9 0xac5104c3b8056 0xae01589f89443 0x28c24fcc1031685) (w 0x6145d883910496 0x2c39e4b438df2 0x34d2626c0271883 0xa5c358835b1642)) (q (w 0x319637a8d489643 0x319e0bb81850f69 0x2aec5a1cb430ddd 0x2bd637d8af498fb) (w 0x1f5263fc2590711 0x1aa44714cad802a 0x2c07e8eac91c7 0x228c39c883c996b))) (q (q (w 0x335e19d872a8e73 0x2ecc562cac50dad 0x1cd6385873499c3 0xcac5198b351875) (w 0x37c16082bb0d12 0x20f43da86b1052e 0x342e3f18825115a 0x2172687c34712a5)) (q (w 0x19145184a3f947e 0x1be437b88aa9ac7 0x2aec37c8b429b6b 0x338255dc7c51016) (w 0x2f447e4b438c1a 0x36fe1458e2a99c3 0xf3440b4dd9800e 0x29dc55d4e1791fa)))) (q (q (q (w 0x29de244880b030a 0x284c6b1cd630715 0x9f403a89a906ae 0x16a40c287e31156) (w 0x2f45a18db514ee 0x38ce05e8a771506 0xe441c9832506ad 0x28c41ab838c9c6f)) (q (w 0x38de71b826704e2 0x1ffa719ce3311f9 0x1e940038b171b7e 0x304c2558b5b07fe) (w 0x12243e2880b0ffa 0x3245524e4b8016 0x153c4c08c671d07 0xe4c19483569d27))) (q (q (w 0x22ac13e8e9d8722 0x23f275ac7e31b6a 0x38cc7258e93079a 0x153c2af85590a86) (w 0x22b40c28e169c67 0x373270bc54f1c66 0x38ce42984a9074e 0x2d5c09083c71509)) (q (w 0x38cc42e4a8580ea 0x338440084891686 0x1eac4c48a8299c3 0x200405e8e338192) (w 0x385c670881b11fa 0x37443da4ce18a9e 0x72c5184dd19146 0x7c00d8cac9c2f))))) (q (q (q (q (w 0xe4c13883569c97 0x153c53b4e93871a 0x35244054a778a86 0x5dc2a186f70a9e) (w 0x346275cc0c90f4a 0xbec1c782590272 0x36fc71385c9056a 0x1be458b87ff0516)) (q (w 0x3ae440a854f1016 0x32406187a502ee 0x12a40138a770ffa 0x12243e288170956) (w 0x1f9a09cc00b19c2 0xad60cc81950fae 0xe3e37c818518f9 0xbec25483a71009))) (q (q (w 0x6bc3548d831622 0xe3c244854f1146 0xad62a180bd056a 0x1efc1c7c1771505) (w 0x1f9e0648c668faf 0xad42a78a831302 0xad609c80bd19c2 0x360c58882fb1009)) (q (w 0x2a0a402c1af0d52 0x153c4568a77830a 0x23f409c80bd056a 0x1a7432286e88273) (w 0x21fc1608a330d2e 0xad60d786a91b06 0x21de358887716cd 0xe9c4028e331035)))) (q (q (q (w 0x215405e84890952 0x338409c854f1002 0x1a4c33385c08273 0x34e417686ed0dde) (w 0x73413a820b141a 0x1da402f81f103ea 0x6bc35482b501c6 0x23f215ac7d10172)) (q (w 0x7c3b041398272 0x25041c84667802a 0xd544a0487f86ae 0x376263ec393071a) (w 0x351c3954ce18912 0x16cc0d24dd997f6 0xdcc119836c9c67 0xc3436b4dd99bb2))) (q (q (w 0x20fa761c8191d73 0x19f41554805900a 0x2d0c54288469d8b 0x2f43ff883d100a) (w 0x122425483a711fa 0x1c5c5d480cc9d9b 0x1c5e1ff833d1746 0x31965a18c651029)) (q (w 0x11c385833b05a1 0x37de0668df70e26 0x16ac2ea872d0ea9 0x2ea414986850676) (w 0x39642658df70146 0x3c741698e630626 0x28e2af871709de 0x153c09c8bfb1d9a)))))) (q (q (q (q (q (w 0x12a401382a50006 0x21ca277c8fd0912 0x20142d5cadd0cfa 0x12a41d483a7017a) (w 0x16ac3ff45d58912 0x23f409c84ef0baa 0x16cc2e1883e89df 0x1b5433e82ab033a)) (q (w 0x2064761830d0c16 0x4e427784a9074e 0x16cc2e445d58912 0x3ae41868e270556) (w 0x12ac0618dbf0516 0x175405184890952 0x12ac25480270006 0x28e09c8bfb0912))) (q (q (w 0x28c20f85ab1d85 0x122409c84ef0952 0x1724107836a8147 0xc2439544ef8556) (w 0xc4c3d245ab85fa 0x57c0bc8dd90bab 0x6d45d08b708e2f 0x319440688711666)) (q (w 0x205c4058b7d0e2e 0x2f42a785430f8a 0xa5c09c8c0311fa 0x1d41f947178146) (w 0x122425483a70eab 0x22f2402c717078e 0x70456c88a5150a 0x132c079887d132a)))) (q (q (q (w 0x1c5c14b854f100a 0x2f40518b430912 0x2a14464480591fa 0x12245a18805115a) (w 0x1c5c47e80bd0a9e 0x1c5c2af8c4c8e2f 0x1c5e47e84890952 0x1edc402c1791505)) (q (w 0x1ce415f86a9101a 0x107c36b82fb0626 0xb1c2a787170752 0x4e425488fd017a) (w 0x156405182970912 0x1c5e6d982aa8147 0x16cc39ccec50da9 0x300e75c830d1667))) (q (q (w 0x2e544dc4c658ffa 0x2a0c5428179105e 0x31946018489104a 0x1b5433e8716950b) (w 0x3ae418687178c16 0x2a141d387fd101a 0x2f424484a90146 0x300e09c854f11fa)) (q (w 0x1b5c54181791729 0x157c2ac8c4d083e 0x12a40518a85104a 0x153c47e80bd0912) (w 0xeba2accc030272 0xaac0d2871d0e7e 0x107c36a867d1c4e 0x2a142ac8eb9061a))))) (q (q (q (q (w 0x2f425480270146 0x153c09c848911fa 0x4e603a8b568147 0x15660cc81950581) (w 0x49238ec5a10b71 0x1b3c32f4a8580de 0x254c607823d06d6 0x2aee55d88008d9f)) (q (w 0xdb462283110e55 0xa44601c52116fa 0x5d419e879510e6 0x23a632c15f1312) (w 0x1ebc0ce80411a86 0x3ad405982bb0c1a 0x37c28183271ba2 0x59c601408f8f6a))) (q (q (w 0x300c54287949807 0x214c19e88730522 0x47c5a08521011e 0x130c3da80df18ca) (w 0xc27485070912 0x20f407f880b0abe 0x2d060d781f0811f 0x153c0518525011d)) (q (w 0x201606f8804811f 0x1b3a632c7ff0f52 0x1e1469f88151e4e 0x292c43982911806) (w 0x13a42838543067a 0x2aec07f85210abe 0x150c3d280df02f2 0xc041b646cf8a4a)))) (q (q (q (w 0x1eac3c0833d1806 0x57c0c281790306 0x18342dd4abb8a4a 0x1aa40d78de88b77) (w 0x1b3c06f8a829a7f 0x14946328abb0a9e 0x36ce0518003011e 0x1e026e8c6f91c6d)) (q (w 0x21cc1488c031e36 0x1e8c6e887ab067a 0x31943678abb1b66 0x28c28385430a4a) (w 0x23e04780030a9e 0x69c0d689f91695 0x149468546cf8fc6 0x28c2a1880b0d9e))) (q (q (w 0x1b3e04782c70a9e 0x33ac4fccba1023d 0x17e65f085f89577 0x1e9406f81791575) (w 0x31960798e0097c3 0xcac51a897f1991 0xcae3e886b1052e 0x2cc16d81d10ed1)) (q (w 0xaec1128b4b12fe 0x1ac414b814d0292 0x28cc4ae42e185c2 0xb821b0c36112fe) (w 0xaea170c7d10656 0x45c4bf81a71c72 0x1ac414b899505b6 0x1d416b81208657))))))) (q (q (q (q (q (q (w 0x1ee456086290de6 0x1edc19581c103a6 0x1e8c3588d6d1652 0x25760e889948657) (w 0x34c07181130042 0xcae14b81850656 0x38c010810712b9 0x20141958a8301a6)) (q (w 0x28c2a1852517c2 0x23e367808f052e 0x3a4c190832910fd 0x1ff2195c6f90643) (w 0x21fe0bc86cf9506 0x11fc1488c030f0d 0x150c2cb833d10e6 0x20940bc881d0a0e))) (q (q (w 0x28c29287a70a2e 0x1f243fe832b1036 0x209429287a702f2 0xa4604780a30a2e) (w 0x1e9a51ac54f1049 0x153c412852510fe 0x48a43fc08f0146 0x3745d287d500be)) (q (w 0x21fc5f0c17901a2 0x1ff405185250f4e 0x153c41282911032 0xcdc4a9408f811e) (w 0xdcc1b6825b04be 0x157c3ca8291861a 0x21a40af81751312 0xd3418b8d0e90ff)))) (q (q (q (w 0xffc67088fb16da 0x25ae083896a9807 0x202c6aa8e5d023d 0x3743d74cc98f6a) (w 0x25ac6648d0b81a2 0x21a4601883d06b6 0x13a4047852110fe 0x145c29287b51016)) (q (w 0x22aa43fc55f0146 0x38445cf88a319de 0xf1c1e588a500ea 0x129c00380fd0996) (w 0x145c40588690912 0x1c1c2d98b9c9993 0x19f414780290da6 0x332425682ad0566))) (q (q (w 0x223c1ff8c03107a 0x21a429084e90912 0x145c43f8853061a 0x82a43fc08f0146) (w 0x21fa5cec26b04ea 0x24c4195487f8abe 0xcaa664c35b0d62 0xcac4194d0f82fe)) (q (w 0xcae3e687ff0f52 0x1f143d28b171001 0x1ea44c4832a9b67 0x5e43d5432b8af2) (w 0x1fdc4b94df7830a 0xcac6d98cc91aaa 0x9c45064cc99bee 0x31f457e8391040a))))) (q (q (q (q (w 0x1e8c3d586f906b6 0x150c04782a51992 0x21fc6fb832b1b66 0xa4629082908f47) (w 0x5e40c187810abe 0x332600584e902be 0x1e12148c1670521 0x157c14883cd1e36)) (q (w 0x150c28384e90016 0x1b4c2d9873c8523 0xab4159867d0052 0xc342af8291095a) (w 0x2c27484890a42 0x23c43f87a31992 0xa4605185250146 0xc274855f1805))) (q (q (w 0x28c39ec521058e 0x287a047c08f0522 0x48a148c6a9035e 0x5e46aa8075136a) (w 0x1f0428b88ad102e 0x1e8e04780a30a4a 0x205c402873d1061 0x14943e08517115a)) (q (w 0x23e04787a30146 0x16423482530111 0x2d0445b40a387de 0x28c1e38e0f0b42) (w 0x1dac02081d112d6 0xe9c03a8d9501a6 0x22fc4568489095a 0x205c14b89b510fa)))) (q (q (q (w 0x230c72d40a39092 0x3cc5a8473d8a2e 0x1ff43ff880111ae 0x113c22886e88f47) (w 0x57c08f444f87c6 0x23f405e858110ff 0xae4bf802a9187 0x230e46b80f31185)) (q (w 0x5d42c284630f15 0x34408f4b4182be 0x332628b88c29807 0x18a44864d55811e) (w 0xd861b082c49c1f 0x5400f801b0041 0x3ad604788d69c73 0x20cc40c81851ba1))) (q (q (w 0x23f2761c83d0f9a 0x1e8c46b80f31532 0x3b4e07988d69da3 0xd6c1c882710056) (w 0x206c3e488250df2 0x3b563d18ec31302 0x4dc4c480df05c1 0xb8429287aa85c3)) (q (w 0x141c46b80f316a2 0x1e8c7618ed51da2 0x1e8e07f8eb485c3 0x23c6aa8d1105c1) (w 0xd86358836085c3 0x6640cb89950f99 0x13c635e84f08f9b 0x31c00681631bb1)))))) (q (q (q (q (q (w 0x12ac18980a10016 0x11425580370912 0xde46b8489098e 0x37c68883611079) (w 0xd8640587e30f6a 0x2d2c06f81790bf1 0x17e63e687ff0f4a 0xa5c4ae49959b2a)) (q (w 0x34c07187a90042 0x3cc2fc899501be 0x17e607f85250a0e 0xd824a4c2591291) (w 0x149446b80f30bf2 0x2f846ca4361806e 0x1e9c07f87fd1032 0xdc2928361104a))) (q (q (w 0x20f201bc8d701e6 0xdc170436181fe 0x47a01bc08f1aaa 0x3a0c63387b51a16) (w 0x202c429835b12d6 0x16bc1ce42e19da6 0xa4366850f0d0a 0xab425584ad098e)) (q (w 0xb841b0439d9286 0x22a41b642e191ae 0x32c08f870702be 0xc3407980bd0142) (w 0x1b4c2d988ba86c3 0x12b433e828f0052 0x16be24482ad0566 0x20f4015820d06c1)))) (q (q (q (w 0x3fc07987e310d2 0x202c434830d0b5e 0x235c24484c7008a 0x355401b808f05c2) (w 0xc240cf82aa85c3 0xcac5418db286c3 0xdc0648df7017a 0x17e60478d1105c2)) (q (w 0x25ca366c29f10f9 0xcac6d988bb9da6 0xb840478aa51bee 0xa2c1ce432b8bf2) (w 0xdc04784890656 0x22a2195c5f90016 0x59c1b9836d04be 0x1e140bc89c0873b))) (q (q (w 0x60c3c045f98f4a 0x17e43e1895d82f2 0x1c1c05e80f3073a 0xc342d780c30196) (w 0x114005848916b6 0x16be00d8666873b 0xcac46b839d098d 0x23c244803705c2)) (q (w 0xb861aa820a806f 0x22b2195c5190f81 0x17e601b808f1992 0x23c2fc81851175) (w 0x17e601b885f102e 0x3652333c29710f9 0x23c46b899581e6 0x2d2e05e8037102e))))) (q (q (q (q (w 0x1c8c0514be191fa 0x122426383c90e96 0x199c45f8b4b1102 0x365407181831092) (w 0x5e43e085230a22 0x22b440b8ed312e6 0xdc04787a31992 0x9741b840a397c2)) (q (w 0x1a8443d45118676 0xab23d1c87d0a47 0x22b25a5c28b061a 0x235c2638d55073a) (w 0xdc2fc80a31062 0x1cf201bc489011e 0x61455d408f8a9a 0x1ff43ff808f1016))) (q (q (w 0x23c2a68d10811f 0x3cc586408f817a 0x23c4058185023e 0x6d403e408f817a) (w 0xc9c30182bb029a 0x11cc55287a501be 0x12ac2838e711e36 0x28e0c28ceb0912)) (q (w 0x150c46b80f319cd 0x202c0c28ceb0146 0x23e3fe808f1cb6 0xda051c2390391) (w 0x23c40045f98ac2 0x74c6ff408f806e 0x9f47018b188e7b 0x1a142e88eda9577)))) (q (q (q (w 0x11407b82950ba3 0x131c36e8443072e 0xb242e840f78912 0xe5c022844301ee) (w 0x143c25684c70dba 0x234c47e88d70a42 0x3de01b84890d76 0x6bc5aa894103e9)) (q (w 0x3cc48382c4852b 0x2c341998ecd05f6 0x234c2928a9d15ae 0x17466648c670593) (w 0x3da170c35905c1 0xdc2e888fd817a 0x3cc08f45d18bf2 0x17e42e88be191ae))) (q (q (w 0x73402f81ea8ba3 0x17e447e85d099cf 0x2f416487aa8ba3 0xdc66480f71312) (w 0x230a07bc5d10bf2 0x3dc45d42c98a32 0x1e9a047c5f9011e 0x206c4c081770592)) (q (w 0x23f404785f917c2 0x23e01b8b4f0bf2 0x33207bc6330dbd 0x85c15540018002) (w 0x1b7c758836a819b 0x174637d8a028593 0xacc10b80291c65 0x197a45dc30d0da6))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c44748c38c66 0x12b425480c30196 0x22cc6338972895b 0x1d141e788bb19be) (w 0x129c44785170e36 0xf1c5ad86bb01e6 0x249c22184ad074e 0x122400584c7008a)) (q (w 0x30c0658e7e8887 0x24042558e210d86 0x249c02282410886 0x234c00588d7098e) (w 0x23c01b84890d76 0x25ec3d144438bf2 0x1e8e0bc87c2895b 0x1224263839d011d))) (q (q (w 0x1e921cec5f911ae 0x2bc43b080d116b6 0x20040c28d4d023e 0x3cc3ff808f073a) (w 0x17e422188d70912 0xe7428b880a873b 0x1c3de48b38886 0x12a425585810afe)) (q (w 0xdc1ce880b1166 0x131c0228803011e 0x17e422188d70912 0x23c5668036800f) (w 0x31fc5e34007800e 0x74c2ec88b8806f 0x23e2ff85fd0382 0x145c3dd8805114d)))) (q (q (q (w 0x20442fd86d10a4a 0xe7600386011056 0x1b7c4608333006d 0x2bec0bf88c50ba2) (w 0xc3428b8859114e 0x1b4c36887bb05f6 0x18043f885fb16b6 0x210c408808f0bfa)) (q (w 0x180434282890516 0x1c244839d0bfe 0x2b6c1338abe800f 0x2b1c2f2403798fa) (w 0xe7656185e8811f 0x110e2e185a3007d 0x17e623983b507dd 0xa5c51e86db1675))) (q (q (w 0x90410c87348f7b 0xa5c71d8a308e6b 0xe2c625866e8fe3 0x22ee1f183f09167) (w 0x7d2320c6410bc9 0x153c54548fd84d6 0x9f46b186ee92f7 0x120c2cf4a038dee)) (q (w 0x2b1e02f8dd48907 0xe22566c3db18d5 0x28bc52c4be182f6 0x312e02f876a945f) (w 0x31fe06f8a330575 0x39ba6aacc011185 0x8bc1054d63808e 0x375628b897a9b67))))) (q (q (q (q (w 0x18bc6ecc1c30bb1 0x31be3098c6e9c07 0x38862968535003d 0x1f52719c6791cd1) (w 0x1b7a71dcaeb1dbe 0x5fc01b4e69847a 0x61423e89a0806f 0x170a738cdcd0272)) (q (w 0x230a741c61d0766 0x111c1f148c384ba 0x170a758c3f307ee 0x119a75ac1b10776) (w 0x11046b1446782e6 0x122426588d7059e 0x2454716857e9ac7 0x2b0c1d04e2d9d5e))) (q (q (w 0x3b0e12281e09587 0xfba766c1f503e2 0x143c4a9445388a6 0x366c4544ed18a42) (w 0x81e103857e9b37 0x19da769c4790b3d 0x37c469e4ed588ea 0x1d2475782069db3)) (q (w 0x254a103c70d0e0e 0x2afc1c9470d833e 0x5dc1904eaf82ee 0xf2c1e48e948643) (w 0x3a560e28e7e8797 0x37fc14e8aad11d9 0x5ce0b98b84955b 0x335a76ec2631a09)))) (q (q (q (w 0x3243e04cd7866a 0x26608080989dc3 0x3ba626480f30989 0x34d2775c0ab05bd) (w 0x179a776c2db0e12 0x1ac77c4eef8c7e 0x18cc3188e329de3 0x38ce3cd86e30dc2)) (q (w 0x171277cc0751351 0x17a277fc3bb0372 0xa746ff4f0b80a6 0x262c4a081f29e2b) (w 0x22ac2fa88a29e33 0x262e03a898a9e4f 0x37a2794c6490bc9 0x34426f4c3bb0362))) (q (q (w 0x3c62796c4c314a6 0x250a79bc0751442 0x1f1279cc0c9033a 0x23c2f44f3b9316) (w 0x3cf61e985e6811f 0x20aa79fc5f1101d 0x17cc4574f419b96 0xf4c7774f43916a)) (q (w 0x82c5108f289ddf 0x6ac4d34f298d5a 0x2b360318acc934f 0x35e2744c6b51d11) (w 0x1d2c79a4d798c7e 0x3d1e14689529e8b 0x16aa7a4c17916b1 0x18b43354f4b84ba)))))) (q (q (q (q (q (w 0x3ade21a8eb68cd7 0x35d26fcc0e11bf1 0xa5c71f4d758ade 0x309e3598c269c7f) (w 0x3c6a71ac2971c69 0x1aa477f4f4d8306 0x316635a8c589dff 0x34624eec39b13b9)) (q (w 0x1ac461d4d19872e 0x32163598c849877 0x3ab2788c6b71e21 0xe647374ead8016) (w 0x17460bf85d09cdf 0x35ba0c7c6f7031d 0xe6476d4d6f8d56 0x2ec637c8bb09db7))) (q (q (w 0x183a637c5fb18dd 0xe641e5460f8bf6 0xf2e2fe866a8733 0x2622335c1c313dd) (w 0x240c6b149ef9682 0x2d0618c8eb29207 0x2d0a4f7c17713dd 0x5d40924b438bea)) (q (w 0x2d660af8b589ac7 0x3d3e348869d05c5 0x3d4623984690029 0x1fa609287e907dd) (w 0x3a327a9c5671849 0x3243d44e8d84b2 0x3d5e77088309eab 0x32b27acc0c90f71)))) (q (q (q (w 0x32b62b38883003e 0x9743964f5b8ada 0x3cfc4064f5d84c2 0x3d7e0e08a4a9e7f) (w 0x3ca27b0c3db0741 0x38025cecb9d140e 0x17c445f4f63878e 0x17c44144f65916e)) (q (w 0x24f44524f67904e 0xb8c19986e2927b 0x17a42f386a10c52 0x27ac26483c701e6) (w 0xaa4f5c54d0d6a 0x131a4d3cba5134e 0x17c43db45cd8b9a 0x7c00a83a49ed3))) (q (q (w 0x2e4c7a14f6b8036 0x1edc2fa87be9e87 0x1a8414e8f289edb 0x3dbe0e9897f1bfe) (w 0x3dc641785f31051 0x17227b9c2a105f1 0x32220fbc1f705fa 0xe425c4f758ace)) (q (w 0x6640cb82de9eef 0x299e1998a669ef3 0x3d2e1b68f4b06e1 0x29527bdc2470415) (w 0x291a7bec5a50362 0xccc31485e711da 0x27ac33d835d0dba 0x21ea4f5c6b50a9a))))) (q (q (q (q (w 0x1caa43dc3a50742 0x1caa17fc2ff061e 0xab2187c303062a 0x1a846ff4a47851a) (w 0xf1c31483330bda 0x1324266892906ba 0x2bbc26349298d6a 0x2bbe371835d0c52)) (q (w 0xc24159820f06e5 0xb3c02384cc9eff 0x7c1cf4f818202 0xf0c1de84130036) (w 0x3e0e4d1801e8787 0x15ce20084050ae5 0x33a7c2c48f0991 0x2c38180cf8e26))) (q (q (w 0x1c4e2488efa8e07 0x1b3277dc2630f09 0x3943d746cd8206 0x2aac4d64f8781aa) (w 0x108c225801a9557 0x314e3968c529f13 0xc3c05f80c50019 0x3e3606282ae9f17)) (q (w 0x3cc23bbc0d50eed 0x26da7c7cf81069a 0x1a8c16d4f9180ea 0x3e5625e8f938d2a) (w 0x12fa7cbc0ff0999 0xd9a25fc4870cfe 0x36121b3c1ff0402 0x11ac1fa4f998ace)))) (q (q (q (w 0x3e760c287c69f37 0x16527cfc4690b29 0x104c1d14fa188e6 0x334e66986ec9f47) (w 0x161a7d2c3490e55 0x3af4782451d8a3a 0x1c4e38987029e0b 0x1f027d3c07107dd)) (q (w 0x19ec7744fa982ca 0x141c53c4ee9954e 0xdb41308cd69f57 0xbec5b94fad86e6) (w 0x1476230851c9f5f 0x3ec631683c91219 0x18e2252c4a51189 0x3b6a31cc6dd0482))) (q (q (w 0x3ece26384c9008a 0x16ba7dac0e10971 0x16027dbc47708da 0x39b2286c5450a1a) (w 0x3943bb4fb98c56 0x3eb428882fe8eef 0x21bc09042ff8e96 0x2cc0884fbb8972)) (q (w 0x3efe1db82e49f7b 0x2db27e0c86f0971 0x1d1c3914fc3817e 0xedc7b083f28e47) (w 0x1d1e7be8075072a 0x3d8621384230b7d 0x3df66cf81950e8d 0x3f1642b85f110a9))))))) (q (q (q (q (q (q (w 0x3f1e3dc85f30f7d 0x3f2642e85f310ad 0x3c5678c83551e29 0x3c6642e85f510a9) (w 0x1361fb804d07d9 0x2bc409180d51895 0x11ac23a80149897 0x3c6e0be8f1a9f97)) (q (w 0x7da7bac56d1ee9 0x233442041f7851a 0x74c35a8dea9f9b 0x28605087029bd7) (w 0x7ba381c05f0f5d 0x82c58388ed0496 0xa6c14c839f1442 0x264471941ef8d2e))) (q (q (w 0x38ce49f81249323 0x6840fe82fd0555 0xd840e48e770e3e 0x27c45d482cd0202) (w 0x114432641c98516 0x3d3c27282510bc2 0x1ac437686ef0d36 0x9a412781ea8bc3)) (q (w 0x4c03b81ad18fe 0x136a03bc06f02ea 0x281c105424f8ad6 0x1b143638c590bc6) (w 0x18f45ff8e5f0d32 0x3982134c35b0dee 0x23141eb88110a46 0x148e45c88431136)))) (q (q (q (w 0x204238fccd51055 0x2162333c8b90cce 0x17ec2918a0799aa 0x42c33345238c02) (w 0x226c42185231056 0x199e0358a428a47 0x3c442efc1c10bbd 0x17fc2fe83c709a6)) (q (w 0x145c36a4a438ad6 0x397e24a84da98b3 0x42c7218a43167d 0x3c441e385de9487) (w 0x42c2ff85fd09ba 0x22343f7871e8bbf 0x5ac2c085070a2e 0x2bc238fc6010bf6))) (q (q (w 0x2a4c3af87bb02ee 0xb64753829f1b86 0x1c7c42c835b12ce 0x42c35b85df0a86) (w 0x23142918a43114e 0x20aa291c89b1086 0x1a8c52d45df940e 0x129408586b705ba)) (q (w 0x17f43008a230db2 0x150c371471f9086 0x1d7e16c8f110666 0x136a31fc63f16bd) (w 0x1c7c2914a078d1a 0x32741cf45239136 0x11d43288e908e3f 0x3352511c1ff0802))))) (q (q (q (q (w 0x10f448e4a438c16 0x15c0ee491d998a 0x2bca0eec5e50bc6 0xbec1b9424d849a) (w 0x2bce131866294b7 0x2d7e42f88cb1091 0x2bf25dbc687176d 0xf4426d4e618ace)) (q (w 0x3d3e2b48f9e9d23 0xe8a748c5691d21 0x3a446528e9b193a 0x15a435b846907a2) (w 0x3f3e1a980f69f3f 0x38f27e8c56919b5 0x1a7c2f64e3d8d6e 0x136a2f6c6b309b6))) (q (q (w 0xd441684fd38d3e 0x3f5e23d85ae9fab 0x281a6d1c5691b45 0xd442604a078d0e) (w 0x93e357824e9fb3 0x137427084fb0ae9 0x191c1ee8e0689f7 0x43c086839e8aeb)) (q (w 0x185430685c89fb7 0x208c003893e9fbb 0x22622b80889fbf 0x91c14e894106c9) (w 0x14f2123c2d905be 0x1aac25c84bd09ea 0x3f86038878686cb 0x3f8e1e18531096d)))) (q (q (q (w 0x3f9634786a31b4d 0xcba7f3c16f18f5 0x97460342f185e2 0x2fec66c432f84b6) (w 0x303c1b84cd99472 0xe841d184da9fd3 0x3fb61d98cfa9fd7 0x2f027f7c00710a1)) (q (w 0x24fc15f446188c2 0x2f0615282fb0626 0xe447f8c29d17ed 0x1af46374ff39a6a) (w 0x2afc1c64ff58d7e 0x290c2e14ff782fe 0xacc156819d0cfa 0x1a443d4a43861a))) (q (q (w 0x1b340e981f11a82 0x1c0e03487029ff3 0x6227fdc23312a5 0x4841bd809101c2) (w 0x1544b58e751a9a 0x1d1c7df83f31d62 0x17a23a3c075076e 0x1acc1eb81970336)) (q (w 0x15bc7254e758fc2 0x370c38f4ffd8ae2 0xf5c35987d307da 0x14d429684128e3f) (w 0x12e428386d69fff 0x6540cc8978a003 0xe9c2d99000a007 0x272612c89c8a003)))))) (q (q (q (q (q (w 0x66e0cd819513a5 0x5724e9d0030f91 0x1cc4132415d8a6a 0x101a801c1670e63) (w 0x123425544078186 0x161a803c0c3200b 0x2b7a0acc57f02b2 0x28dc2554adf8a62)) (q (w 0x1be42b5859ca013 0xd261a48c46a017 0x311e2ec8cb70bad 0x12e2649c50b1925) (w 0x14ac2cc4cb78a66 0x129c36b500d8aca 0x14c42958412a01f 0x404e2958be4a023))) (q (q (w 0x322a80ac5431fd5 0x184c3684c8b97a2 0x40662a18580a02f 0x406e35b83510ef9) (w 0x17a42f182510c9d 0xe941d086d9203b 0x3cec204901b0ca6 0x406c80a8926a03f)) (q (w 0x3cec80f877f0c56 0xe344bb8392a02b 0x407e35584b6a037 0x359c3bf86b31fd5) (w 0x405479d88d30a86 0x40863f88290a02b 0x116c2318fa70f05 0x1e0e79d83a1073e)))) (q (q (q (w 0x1c843c185431565 0x102480a876b0ad6 0x2ace79d840f0806 0x59425c8df91c71) (w 0xe7c2bf85850a0e 0x15ac39087830a86 0x100c20490150ed6 0x2acc3b38f3b081e)) (q (w 0xc5c0cf8ec48f07 0xe7c3aa4ab394fa 0x1d8479d87558742 0x1d563aa87609c73) (w 0xc1c18d8d5512a5 0x391a183c5270a26 0x36ea723c68f0d0e 0x15946dd4fa78ad2))) (q (q (w 0x245e0c28916a02b 0x1b143638b9d1c0d 0x1bd46c2863d0d32 0x381e33d84ca973b) (w 0x2782811c47707e1 0x12f20c6c3ed031a 0x1e341d2502581ca 0x1a4c26f8dbb020a)) (q (w 0x2bea1d2c69f0d16 0x1e3614b8b5100a6 0x27ec754830715d9 0x1dea183c60d0d76) (w 0x1dea813c0d301c6 0x348a814c103020e 0x1a43bd4d2381ce 0x3244cb502b80be))))) (q (q (q (q (w 0xdf460b502d9b1e 0x5471c437d8b42 0x11cc612801f182f 0xac653082b0a05f) (w 0x131a530ca530b01 0x22dc30b839914a6 0x130c46288bf1b42 0x67436a86bd0cf6)) (q (w 0x31405f86d70c16 0x224c39c82a50ec6 0x40c628f83191682 0x3fe44248e2b040d) (w 0x220446287fb0c2e 0x34b2103c5cb033a 0x40c410388b70d4e 0x182c06280bf102e))) (q (q (w 0x1d8c33e867b033a 0x1b5444987390dae 0xa9428f8b410632 0x18fe1ee863e840f) (w 0x7fc10d82270fb5 0x1f6e01e8f768ec7 0x3dde04e844d0125 0x3542136c26d157d)) (q (w 0x40ce42490318516 0x7fc10082231615 0x40d633e8aec9617 0x40de36d829d0415) (w 0x1dac81ccc5f1091 0x6744a783951286 0x367401c80bd092a 0x115426e503b9126)))) (q (q (q (w 0x4345f3503d88a2 0x3c2e7858c9897cf 0x40fe29b852f0029 0x2ac635983dd1561) (w 0x1f6c298852b0029 0x22fc7b2871ca083 0x12540ce89252087 0x352a822c3a7116e)) (q (w 0x193a822d045007a 0x410c45b425784ae 0x40ec8228892a087 0x13cc0558e72a08b) (w 0x7945ef876b1246 0x11ac23a802f0092 0xf5c63683ed07e6 0x2e347b286b31872))) (q (q (w 0x32863558ca09ce7 0x32840df821b03e5 0x1f02823c1c10ed6 0x14bc39f8739061e) (w 0x1f6c1d688310a0e 0x8f48238023035a 0x16dc2ed890d083e 0x22fc5ef85a10b72)) (q (w 0xf441eb83d908ea 0x1d41f983f7078e 0x22dc24a819d118a 0x40ec40b90451ce6) (w 0x141c5c4430f9126 0xeb6464819d0fb6 0x1dac3458ab70979 0xfcc2248063203a)))))))) (q (q (q (q (q (q (q (w 0x1acc1eb8c6d07da 0x394c4644063892a 0xc3c1d68063117e 0x411473988b7033a) (w 0x18e449903b102e 0xdca187c5311da5 0x47a1d6c2190426 0x169443c473f9896)) (q (w 0x4d627c81348fb7 0x1b5a43cc4991941 0x1c3a18dc31b0c2a 0xf2426342f185e2) (w 0x144c395895316fa 0x1b5445f82130842 0x19f4341873d0da6 0x1c3e44088c50512))) (q (q (w 0x348c4da82f10ed5 0x20c414b81a7035a 0x25ac61a870f1aa2 0x4dc1b4819d1092) (w 0xdcc1b682330666 0x18c45088930626 0xda41638b5e85e3 0xbc640b82f10626)) (q (w 0x22b2387c075102d 0x2206283853314c2 0x162c42489b50959 0x20c24b5c7fb2086) (w 0x1e8c402886f2066 0x3ed41d3896b115a 0x220407087fb1bb6 0xaca3d1c8a1033a)))) (q (q (q (w 0xa3c12f825b0c22 0xc346a88373051a 0x1e8c01181ad1062 0x224c031819d118a) (w 0x1e7a147c2f10f82 0x1c3c070828f1ac6 0x205c44982f10f82 0xace0b187c0851f)) (q (w 0xace15980e114e1 0xbc60a38a810299 0xacc03781670f3d 0xa3e449828f102e) (w 0x1cfa159c0390f9d 0x86c5854611936a 0x39c48f81be8e1f 0x1dac02f812300aa))) (q (q (w 0xb1c3878a7701aa 0x224c0c282b30c22 0xe3a159c28f10be 0x20c410387c101c2) (w 0x228415988ad0fd6 0xa3c42f889300c6 0xc4c6f34063902e 0xa3e2b28a18840f)) (q (w 0x4092159c3d70b69 0x3843e0438f8772 0x1c3e29784ba8c23 0x278a39fc0e1196d) (w 0xeec75a83f708e6 0x126406d84ba8ed7 0x2bc1d047a38d56 0xcfc1b640af8072))))) (q (q (q (q (w 0x12ec0188b9a9103 0x14cc39f8d13024a 0x1bd460e403182f2 0x145c6278586923f) (w 0x26d63108ed492d7 0x14f24f1c10509c1 0x1602530c4010816 0x11242424a718a9a)) (q (w 0x308c1e8801494ef 0x194c6368f709503 0x11242128e4a956f 0x24fc25d444989e6) (w 0x2c2e25185070a3e 0x392a1dec3bd1b71 0x11c47254b5f8a56 0x14d409e447b88f6))) (q (q (w 0x2abc375413d880a 0xc60708030955f 0x120a5c4c6311da1 0x4143ea44838306) (w 0x1d43fe4b9b8212 0x312e77d82069847 0x1ac236845314d5 0x151c3608aa688a7)) (q (w 0x151e3a187450e4e 0x1b0623784791c95 0x16642cf856508f5 0x368c29a8e4a88f7) (w 0x11ee0be847b0a5a 0x16642cf85650d81 0x2b5c77488189943 0x1584414882f1ee2)))) (q (q (q (w 0x358e3148926996f 0x158465b827d1632 0x9c40df4da38ffa 0x394e2b08cde9b73) (w 0x32de6d186fb196d 0x3284572830f16bd 0x19b413786509943 0x39ce1a58ed09b47)) (q (w 0x24fa615c3e11855 0x17bc60f4ed382ca 0x26d45064ed58c1a 0x7e433a8e4b0c8a) (w 0x1f2436386c517ee 0x40ce7f8838aa04b 0x392a74ec1771d39 0x40ee27985310ada))) (q (q (w 0x311a6d1cda30ced 0x9b457c45478a8e 0x2604805426d95b6 0x33ca56dc369104a) (w 0x26046504af988ea 0x59c4ec4ca1904a 0x39ac1d88e4aa087 0x411624a8ab10566)) (q (w 0x24e46d8892b16bd 0x12548228f670d4e 0x1a9c7f18e4a96bf 0x18fe359863e9fc7) (w 0xfb2822c61d1771 0x411e63683d70892 0x5bc49c85070b0d 0x1e1c725852f0f4e)))))) (q (q (q (q (q (w 0x36c422d848108ea 0x3dc43fe8fbf1272 0x36c61db8939208e 0x2e6a823c07518e1) (w 0x5a42c250499d7a 0x411c22d84810f0e 0x3d9c3fe8c6d0a86 0x3f8a6d8cdb11716)) (q (w 0x2e2c55b8ab10aca 0x20945af882f1ee2 0x23fa55bc4951b62 0x1adc67b4b5f9ffa) (w 0x5be0b7858699ef 0x1ff26d8c4810f0e 0x1d45cf4e119c22 0x2e7e5c58f670ffa))) (q (q (w 0x3dbc43d80670909 0x1ff45d581d30d9a 0x2e7c3e48e1107b6 0xeec7584067884a) (w 0x1d44d3800f1757 0x2e7c0338f710ffa 0x19e22487c919ee 0x235c01380451d59)) (q (w 0x15342bf4045898e 0x269c67b8822934f 0x141c22d80671062 0x2092033c8250892) (w 0x13d4033881911ce 0x19e21285390816 0x3ad433486650dd1 0xf5c7b38f710ffa)))) (q (q (q (w 0x1abc26f8ccd1736 0x14e427b84f50892 0x19a60338831084a 0x206c37b83210ff9) (w 0x1f24240878713da 0x2afc7b949ed88b6 0x73c79b83571c72 0x7d40f981ab0362)) (q (w 0x1ce587807304f6 0x2e2c039897b1035 0x27b424287fd1ee2 0x19c41886691046) (w 0x14ec20584f709f2 0x141c3e488250a72 0x2e546f34067884a 0x3c60788a8280e7))) (q (q (w 0x14b403a876b1dbe 0x11f472587fd1716 0x19c2c8842508d2 0x11a47358e4a80cf) (w 0x19a62348e4a8b23 0x19c4f6c4250a56 0x1a9c2d289e0973f 0x36c46f3cb8b076e)) (q (w 0x141c29787a7084a 0x19c5cf882508b6 0x38446d88f709c23 0x141c22d852f0f4e) (w 0x2e7e0338b9f104a 0x392c2358de71ee1 0x19e2128067173e 0x11a45cfcd211049))))) (q (q (q (q (w 0x1094283845b1c96 0x36c62248c6d1046 0x208c6d8852b173d 0x1124283845b18da) (w 0x379e75a88269b63 0xf5c29c84f509b5 0x1c41186b30b22 0x10942248db11042)) (q (w 0x1acc72f4db180ce 0x361637b8d849c23 0xedc35383a513c1 0x4921d2c4250892) (w 0x2e6c38080e50302 0x20c43578b5f175a 0xe94413860d19ba 0x116c417848500e2))) (q (q (w 0x20a403384250892 0x13dc20584951b62 0x3ab65ca88cc874b 0x2dfc75ac351125d) (w 0x206466688311ee7 0x379c3fe504799ee 0x20c466e860b0c1a 0x20a426c8b9b175a)) (q (w 0x3e4440d44d9905e 0x70456487fd0602 0x2b644868617105e 0x8642df88270c1a) (w 0x1a4c48089fb0c16 0x2d7c50c88310d0e 0x209266ec4e7103a 0x120423e87870546)))) (q (q (q (w 0x57c5754de788b6 0x20941d285870a76 0x33746f38b9b08b6 0x1f2454083e509ea) (w 0x20a42248425078e 0xe9628380671b62 0x379c1d2858f09b1 0xf9427b84f519ba)) (q (w 0x1f241e384471502 0x1094224850708b6 0xe966d8882900ce 0x11a472584f5208d) (w 0x11241d28de7084a 0x392a26cc5071b62 0x20c43c38ccd08da 0x20942c388e702d2))) (q (q (w 0x1374085881909b2 0x1124283845b074a 0x354c75143a5884a 0x11b647888e48893) (w 0x208c00389ed1041 0x116c5cf8067074a 0x19e1d288230a0e 0xe96225844708d9)) (q (w 0xb3456486831b11 0x11b635d833f0822 0x136623f8af30f0d 0x2bca27ac6070795) (w 0x11fc41387870c1a 0x17cc033845b17ca 0x239631588ee8b1f 0x116c2318fe107dd))))))) (q (q (q (q (q (w 0x28dc25483a70b0e 0x23be292831302e2 0x1ac54084731921 0x3a6c67b8e390936) (w 0x4dc3e48ead1032 0x1c411856b07b2 0x2bce480883093db 0x27b6292831313da)) (q (w 0x390c2a18cdf1061 0x27b475688191c46 0x20a40038823026e 0x1b5435c8bac93db) (w 0x20c447786af07a2 0x5c42c089010a86 0xda44f688250e02 0x149400388230ca6))) (q (q (w 0xf5c47749ed8626 0x23be003882313da 0x3ab440c8e4315e5 0x27b41eb88ef104a) (w 0xc4c29280071046 0x305466148ef826e 0x2bce2aa8cfe93db 0x175a5cfc55514f1)) (q (w 0x121c33f84db078e 0x169412885e8982b 0x192c32786b307ae 0x193e47a84108c97) (w 0xfca47ac047038d 0x1ac6834cc39866 0x33fe06a87d499bb 0x1b82683c4011bc1)))) (q (q (q (w 0x1cd449346398c72 0x234c48082e70da2 0x26044b947358d76 0x1d5a6c4c05306d2) (w 0x3a926d8c7a702ee 0x147c1fd88232032 0x36243ab815f00a2 0x147c6b240519b62)) (q (w 0x7cc6dc81f09b13 0x36e649f8a829b63 0x1c411810912e5 0x17c4db8f711b72) (w 0x37863d3817700a2 0x20c44118463134d 0x20bc75585170f0e 0x26dc13d85a5161e))) (q (q (w 0x17c028899b0bd6 0x169475545eb9bc2 0x5dc2f58db89337 0x2e6c7ef45eb8f4e) (w 0x20624d3c123024a 0x208c6a68db9120a 0x1444db8b8b1336 0x269c3e48d0f1062)) (q (w 0x1e9c0bb85eb104a 0x3dc22f5c00f00be 0x269c0f985eb04fa 0x17c00787a702ee) (w 0x3df407845eb80a2 0x7cc6d8827d1ee2 0x14402f800f002e 0xfea078c5eb026e))))) (q (q (q (w 0x1c28f8a831da6 0xfee07885eb1046 0x157c4a98e031db5 0x132c30986790d7a) (w 0x28dc36b86d50992 0x16622afcbfd0636 0x157c28388dd1ea6 0x20c437c8e9305f6)) (q (w 0x1f24415881d15ae 0x206407988230082 0xfec4128123174a 0x3c07885eb1a1a) (w 0x17c02889b7105e 0x1674033859881e3 0x161c231882e87f7 0x14402f851f136e))) (q (w 0xda44c0815f0bd6 0x14607881810f0e 0x3c627680a50e65 0x364a276c6af1795) (w 0x43416f455f87c2 0x2f5c6b7053e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182836931262867980295),(1,1491011),(3,6980034645),(4,53330676531260),(5,67),(6,1823994134176776196),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,9408663730893022838934),(24,1099002018432041117),(27,77379554359464781218594973),(34,232759024658543935502294417429),(38,13960249479),(40,869293695471509556),(46,132504439890055),(49,139649050722388),(51,121510062096436),(57,6641530463814657744913),(59,815244451823886469),(65,14966317111),(66,1031423831812767891),(68,122607224619151),(70,88515048603703),(71,76775866424604137023193254),(76,463918595878346759),(80,3099179117818564100100),(81,1324114369768120326),(87,7342610376390283010182),(90,97311141568544),(92,125906229469331),(102,490925348289396781),(103,14315051718961883398148),(108,117111746961555),(120,2150170652589545835751205056823317),(123,572024230469156911),(148,75564874335441879278264467),(153,9408852908469007302810),(154,121508518387858),(156,132506252263593),(158,68009641239055373968752773),(159,3837377684775725842509),(167,4501275802401721557015),(172,53332488618047),(174,1013431975707672733),(183,436899746758762513),(185,508960088569397265),(197,792728653515522181),(198,9003092097790079713476),(199,9408924951217222000800),(200,1107989974488637606),(201,869287647956312200),(205,15369674915),(209,32038674276312695781498884),(210,1315106069726666756),(219,1062975419295572101),(221,810742502202318980),(222,1026915284316102788),(223,1026919682631049348),(227,32038674285319895036256262),(228,17614340000019892293845105676510470190),(238,74357719596934550942761128),(239,1035923583082487942),(240,1035927981531652230),(243,8523710524),(247,38386042690662957084099721668462919812),(251,30225580753349873957486598),(252,1153061708514320560),(254,1769972931565568044),(257,69824827506767),(258,103915929854108),(259,35737349365777),(260,6174761020),(261,102266259734690),(266,468429893160902701),(276,1153061706366836926),(282,1108012517094137991),(285,30239925592079),(287,120960574922900),(291,628947895647185040374613950614),(294,1153027619224346784),(295,1148541614467727558),(298,122060220784775),(299,1144046262788145295),(308,77078097884011391729721506),(310,77378373722796522057474193),(315,869296994543485073),(321,554003234286264358),(323,2576140873485902440565880637571116),(327,1108009218089869462),(328,1031427681043259561),(329,47832447107091),(330,8449478080004202184840),(337,53332488618001),(343,454892702778163205),(344,414364154623983636),(345,1085494518890553540),(346,5192928280801093412942544173867072),(348,35738289143825),(349,103366241058964),(354,1107989974220185750),(356,7423676388582859890083266424193084),(361,6107603004),(362,67076987822125),(364,104465886920854),(368,869299743725289634),(370,13960249513),(372,8302030241949530955840),(376,544751652366511396798814388364),(383,18777495598732707710884520402922766365),(387,38387564214363876540039197),(391,9445818456958840709280),(397,62128581353501),(398,782403796863485137507091390469),(400,9445881489758484709533),(405,9371648620262064889941),(406,90713736257586),(407,2150158271677774314969489882882095),(420,69826370822199),(427,1148524020670759074),(430,69825297276990),(432,454899300049502253),(433,123156577378391),(434,67707705130236722323619988),(435,139650796011693),(444,549501283724959829),(446,3837386693622905561120),(455,134154714497157),(458,15369674899),(460,262474421489161483201370275844),(462,74357461319975881103687815),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,9445881505704490705103),(470,59927746158624),(471,1459221259950268420),(478,1031448024021835924),(481,1031444175731146949),(482,1026937276964839556),(485,279808000370424893023302664236),(486,11342708757),(487,1468229558850871302),(495,132506520920197),(497,1035945575865442438),(509,9445746397713320378420),(511,15053020595190753755202),(513,923326993851793540),(515,14647097636781151133702),(516,932334193106534532),(518,7248248891),(519,986377388634980484),(520,572024230267854903),(521,119860593524899),(524,549501284328996941),(545,72543998668459206308331653),(548,67103316043425702091128967),(551,633902378359595182179548192902),(553,932352885542494341),(560,4169459613798752854093),(562,414365254605529110),(563,831929559901757939104627564577),(566,21103583744129614784699847595606245398),(573,77379554458542322947858484),(577,1153054010859290769),(585,1751951388109856789),(592,88517196365909),(594,17046528094),(598,8523220013705227059332),(601,99516541018262),(604,120960574849172),(607,604181237950323944081884602404),(608,34088551882774),(610,55313890842610679671480414),(620,4564059674163878467607950323621940),(622,122060220711062),(625,123709488226454),(629,2251609936497483573855380341899308),(630,77077913330993465621053602),(631,2028404388097684947838993942331398),(632,423388948615282714),(634,2292187140546157676566991220514860),(637,76775866352537745550262422),(640,77378373745324965554774164),(641,990898033041580186),(646,436899197472735261),(648,508942495712141344),(650,508960089911697440),(654,508960089374457885),(657,7181353014),(660,6752310062980900307046),(669,123160135106716),(672,436900846606229533),(675,1416251146015577968656245512340924377781076034),(684,134152566628500),(687,1040449725516660871),(697,123160269340877),(698,1148544913740849359),(701,132505044287624),(709,53332152950839),(711,4564069586754678496886143077326900),(712,69823768085966836678950964),(713,125909182636167),(721,16108069005),(723,15436906723),(725,14905446628856040955950),(726,4501496501875354517541),(727,119860593524904),(730,132506252263620),(733,508963939276062756),(737,129757741613220),(740,247607957346947703477347958790),(742,4095650118955552137298),(744,8892344059559316570269),(746,92369446248509),(750,67103315764164038528655398),(751,864790092689801323),(752,633902377990552206066352316566),(755,130857387475110),(757,118209782268051),(758,8781690632659889864870),(764,1013422629388877957),(769,8412706195644597207197),(770,8523287566048020906046),(771,7248289851),(772,9076838540037124972679),(775,279807395833728110513388732462),(776,1144031413340717084),(781,13429734148748914294828),(786,131957301805228),(787,130307430383788),(796,110621398517234025747955790),(797,13503584177088541343790),(799,1085494519158989007),(800,9076883578784056729766),(805,9372026984762030350542),(806,1080995317645164718),(807,4685968426419525967894),(808,1144045712428351662),(814,508966138500735047),(819,14295416965),(820,8302016732800721780788),(821,468430989786751023),(864,8892344073304956895284),(865,69825297096763),(868,74357940935341590908985522),(869,4021845122763840700453),(870,127005875314835),(871,98966785130548),(877,9076667379610442629270),(883,1148518522441482390),(887,1153061708313116862),(888,963869838073323654),(897,1008899235062554720),(898,869299193499615293),(899,1787965337157812228),(900,1153027620096827559),(901,1751958533056086060),(902,17614319690372888063741565640496234533),(903,9002997513400737833108),(904,761198507113644167),(905,232759024621528827622867386372),(906,3252501),(907,8449491551215497478197),(908,1747451633954234372),(909,3252517),(910,468430992873914404),(911,8523364151436378431650),(912,1008926177124515936),(913,2679079),(914,14352044320389790793794),(915,14499618272979467206722),(916,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(920,14610325736477352624144),(922,38387305905897049524961308),(923,3350845),(924,50581561843748),(926,1040435979809603753),(927,123709353918621),(928,3099395315889445421062),(930,3252551),(931,69219268278169972659003554),(933,14942340130748496445506),(934,14942268070955837972498),(935,14610298737421724516418),(936,14647120165776485146642),(937,815248301188522150),(938,89070240841860),(939,11208491143),(940,3318097),(941,3252585),(942,9408924951217087725728),(943,7932924201696448471150),(944,92368775725188),(945,9445877012551230136485),(946,1026900988382969956),(947,954843394345042004),(948,864771401797632064),(949,8855468603401653256325),(955,1080981018557595760),(957,963850593599782998),(958,819735405523927094),(959,1035908187637710950),(961,8228216211067687174257),(966,1148524020133961863),(967,4169455102501000355844),(973,8523595835),(976,83019638169685),(977,120960574726291),(982,127008023134391),(983,1008886589873487968),(990,76775866442592144233513108),(993,92919471194260),(995,1153045214430617760),(997,117110136438931),(998,140198672515126),(999,92919471177861),(1001,15503909011),(1002,810728206269186100),(1003,8855306443027332857884),(1004,8486470663287281696936),(1005,1040457421293019302),(1007,1098996520873787525),(1010,1040457422433869993),(1011,7121168344774156394517),(1012,8412710707491702571144),(1013,1008923427472842921),(1014,99515802632276),(1015,120960709206197),(1016,74356059200793093166407842),(1017,53332153114679),(1018,77077913371533009093001388),(1019,864791743903596608),(1020,117110136447136),(1026,123707206213789),(1033,572019281391763503),(1039,132506655137927),(1046,53332622876701),(1050,83017490423858),(1051,125908377272456),(1058,1148550411634647238),(1062,1085493419378909320),(1069,9408695262138332397718),(1073,9003038028203050582164),(1075,117108726890629),(1077,1085493419378278533),(1078,69823350874141),(1079,887309742778802308),(1080,1031424932129833108),(1081,47833118335026),(1082,1040424433662099591),(1083,633902378027445676620377243712),(1084,117111143178387),(1085,69822218352273219801628804),(1086,1040432131183288470),(1087,10067542049),(1088,571992890830938144),(1089,1148541615004549255),(1095,14610298739071461736514),(1102,3959857188),(1108,1783483730917580844),(1113,633898146602478983041023729786),(1117,69521130771166710578872454),(1121,4685981960860726730799),(1123,98967322140813),(1125,35738154885152),(1126,35738154885149),(1127,463924093772251215),(1128,1080990366620786742),(1129,8523595838),(1130,8523595831),(1131,51682885672982),(1132,6383316631413488566420),(1133,59379802611780),(1134,9408852908468268966048),(1135,13825794191),(1136,1103494072113733764),(1137,1031430429688086685),(1138,4685981958661636407358),(1139,8523620407),(1140,53332622811168),(1141,1108016365720461478),(1142,130857387319462),(1143,54405831315240066073657373),(1144,1153061708313116883),(1145,1013430876867518624),(1146,32039153918684608174850087),(1147,572008833883758614),(1148,51682885394454),(1149,47832917008437),(1150,1085463728806461576),(1151,1148539965200285846),(1152,8523579452),(1153,252566065286988412263367589892),(1154,69824827531319),(1155,135802303979668),(1156,1098995421160833157),(1157,117112082702469),(1158,495453140528439366),(1159,120960574963893),(1160,13540387581146570522690),(1161,1153054010859307228),(1162,51682885673030),(1163,1148541614937571521),(1164,508967237945262128),(1165,7932847631706153353351),(1166,3837386685927398170694),(1167,9408924972110761820336),(1168,8338793068526037368886),(1169,1108012517094514854),(1170,127008023134358),(1171,8523726942),(1172,69822218338743175975985174),(1173,1099002018432434381),(1174,47834460618772),(1175,8523726910),(1176,135252682399907),(1177,1148550411231920335),(1178,572008834085085206),(1179,69825297129527),(1180,125908847091925),(1181,1148541614467235975),(1182,1035953273654026336),(1183,81919253839900),(1184,869296994543542434),(1185,30240126828564),(1186,9445818439364976648352),(1187,1153054010859290784),(1188,105015239254048),(1189,92368976642100),(1190,819737051435286580),(1191,1143996227424780340),(1192,1080945831702069300),(1193,262470492037476332793191841836),(1194,968374537145360519),(1195,1098995419684708499),(1196,9445818439365111021737),(1197,968383332164452484),(1198,123705862881296),(1199,1107986125593690175),(1200,810736454149341236),(1201,10738647175),(1202,1148522370866495638),(1203,1148524020133937302),(1204,51682885427238),(1205,53332018831392),(1206,17614238560735380151424580822902341649),(1207,572019281996005438),(1208,1098981675453816980),(1209,11342708886),(1210,13758939272),(1211,105015844151461),(1212,117110136520868),(1213,53332488675393),(1214,869295345141883030),(1215,1148522920622260386),(1216,810736450055700532),(1217,954851638131720256),(1218,963858837386477632),(1219,1085473624411111560),(1220,88521222914112),(1221,1384611),(1222,114362498449541),(1223,1013396237888684168),(1224,2576145826153012237253676672466980),(1225,116010759012502),(1226,11342610455),(1227,46733808001044),(1228,1144019321397624999),(1230,1144045712428294318),(1231,9445818464105330745541),(1232,9445746390018014355616),(1233,9224371956933029240979),(1234,9445881521099398504638),(1236,869294245496037512),(1237,9445818439365110866080),(1238,8855301951524280041616),(1239,106115020071048),(1240,968374537145335958),(1241,69521167678161807717236870),(1242,1153054009516753069),(1243,1085473624411127944),(1244,62129185718332),(1245,67076719345693),(1246,74357940935342691024781490),(1247,117111746961556),(1248,87970997764241),(1249,10738647185),(1250,14832607354),(1251,53332018872388),(1252,97311141625911),(1253,571992890495352870),(1254,9126993941),(1255,87971467427973),(1256,130857387704535),(1257,14295523380),(1258,122060220833975),(1259,2271904730338006202848682145497134),(1260,69823350833184),(1261,69825498456112),(1262,32039670540121858879045636),(1263,144296838723723621971026709771024144056324),(1264,9003092097790079762628),(1265,1108003719927611539),(1266,32989040255012),(1267,9408924972109419520162),(1268,508963939275997220),(1269,8523220012053610373207),(1270,3837386691972967055367),(1271,725165859253502016),(1272,34088551882790),(1273,105014636109975),(1274,468429892288651341),(1275,75566866777478066511241399),(1276,824251101524164740),(1277,8523710556),(1278,571992890495377446),(1279,436895898602479645),(1280,17614238560735380151424584671998345233),(1281,631422266007399389527205552290),(1282,1080989267109191734),(1283,134705074331846),(1284,1153054011731607725),(1285,9445818464106672947404),(1286,1148555905367113890),(1287,67077793128493),(1288,62128917299217),(1289,9445818464106672685228),(1290,9445602264931715989596),(1291,74357940935341591244529842),(1292,1108007568822427798),(1293,67076383940677),(1294,81919790981188),(1295,1098981675453816996),(1296,1040433780048076967),(1297,9372031483412244439205),(1298,58337607564899076342235246),(1299,7121298999746523037841),(1300,9003042535651304448173),(1301,67623992074260),(1302,59379802611732),(1303,4169450606599498072132),(1304,869298644079460514),(1305,851279847053607069),(1306,1008905278953545780),(1307,6174695484),(1308,50583239688252),(1309,382843355278901268),(1310,1098977826827509908),(1311,77379443674457701771378716),(1312,436900846605959197),(1313,1031432071169875988),(1314,572010484829167686),(1315,32989308690452),(1316,1040437078246555702),(1317,47833118335014),(1318,6715317457704702353462),(1319,30240126844950),(1320,1098995421160382485),(1321,139652338819167),(1322,1031448573777313925),(1323,47833453846550),(1324,67077793423452),(1325,103908211294240),(1326,1108003719926767639),(1327,53332153073696),(1328,123160135065756),(1329,50581561843732),(1330,92369446510685),(1331,1107986123713929267),(1332,92918800089221),(1333,936835043887792261),(1334,87970863448087),(1335,35737819324454),(1336,572010485164728352),(1337,382838957232504861),(1338,46732801359901),(1339,8855446084306689687696),(1340,53332622934045),(1341,1108007568553975958),(1342,67077793030189),(1343,10738630801),(1344,981902929958592674),(1345,11342708884),(1346,92919471177873),(1347,864776894657568821),(1348,67626274054214),(1349,53332622934081),(1350,73751559406503730701631636),(1351,69825498677280),(1352,1148550411634647206),(1353,6510329885),(1354,35737685065760),(1355,1098996520874180756),(1356,11342626837),(1357,46732935602205),(1358,69824693108765),(1359,67075913981981),(1360,1153054011731583152),(1361,495453140528291910),(1362,47834460299284),(1363,572024230469492830),(1364,46734747344916),(1365,9372026958920956649616),(1366,77077544251979209758785698),(1367,42540468498610616544782824195403022480),(1368,1040455223410835663),(1369,62129185398829),(1370,1108009218089869510),(1371,968391029953470516),(1372,118210789040275),(1373,5192893615155299808382027172421801),(1374,9408965501208202059959),(1375,869298643609600157),(1376,495453140528439334),(1377,74356280534697629862477956),(1378,815232903663026213),(1379,1085491216597155975),(1380,314470321470415540720478142508),(1381,37178380014216030353473580),(1382,8523422699328428482695),(1383,1098981675319574661),(1384,118211795378312),(1385,572019281996062758),(1386,1098977826827403397),(1387,8523538487),(1388,56631627399206),(1389,77076954037239142440239156),(1390,67076048461901),(1391,1153045213960839328),(1392,9445818456959444705440),(1393,14429905059),(1394,9445818456958974943392),(1395,9445746396066401747101),(1396,74357424264358147099336872),(1397,10738704517),(1398,67077793423420),(1399,609136323133165828765366542398),(1400,10738647173),(1401,69826371133505),(1402,72846082535909922618753184),(1403,1040435979809603759),(1404,1153054011127603376),(1405,1148524020133937318),(1406,9445881521098123124919),(1407,103366240837765),(1408,125355601207437),(1409,8855473099851636269140),(1410,8523538494),(1411,1108012517093875847),(1412,117112082825397),(1413,9002970490146122342452),(1414,69824827531286),(1415,1148544913941799047),(1416,124806717800596),(1417,118211795779765),(1418,77380661420849018577494191),(1419,9408852893623184015517),(1420,1153054011731746992),(1421,1013430327111630998),(1422,1148541614467629206),(1423,60480052568102),(1424,633902377621486702610177392800),(1425,9445881518350417797303),(1426,117110941655190),(1427,1040432131183132807),(1428,9408969986663605567636),(1429,1080963973643952151),(1430,1144019871287713966),(1431,42540468498609103542788855944636022918),(1432,59379332644893),(1433,4021845122213212553269),(1434,1108016912255041711),(1435,1107986125795221654),(1436,1040435979809628310),(1437,628947897897755379059177734292),(1438,127007552766087),(1439,1148541614467727510),(1440,5704687645),(1441,815232903998644316),(1442,15089914069593136472110),(1443,1157548814124613768),(1444,9445602261084432236694),(1445,35737819324436),(1446,468430992873930790),(1447,8523538497),(1448,1148524020133961878),(1449,633902378211985178799935684770),(1450,1031430430090764457),(1451,132506252263560),(1452,1153045214429700129),(1453,46734747541533),(1454,9445881518900173586611),(1455,77076954046252389009375284),(1456,9002970490149545255045),(1457,1085494518889906311),(1458,819740898450972726),(1459,633902378211998707192077582498),(1460,1035913683047817277),(1461,77380661402821421431185430),(1462,32989040254996),(1463,117110941851817),(1464,9408663734191759048854),(1465,69823350931488),(1466,292763116058705949),(1467,117109263868038),(1468,99517145071749),(1469,9445881516151260635312),(1470,14942340133497879494722),(1471,8855473082259450224692),(1472,139650191073343),(1473,47833118335029),(1474,508942496181780497),(1475,824247802385203332),(1476,21103786620225480808157291788160581676),(1477,1080989266974941236),(1478,1144046262049292393),(1479,1080989267109158966),(1480,1080989269122424916),(1481,131956831232101),(1482,98966516015165),(1483,63777589254200074196631684),(1484,122407539720160235898421252),(1485,968372886065676340),(1486,77077913371531361771659426),(1487,69825498677277),(1488,100616589467780),(1489,4362526749),(1490,824257697989820468),(1491,35737819324445),(1492,47832917008403),(1493,8486533715877933662341),(1494,633902378359595187678180262094),(1495,1747442840008957956),(1496,77077322904563873509294228),(1497,486445941139406884),(1498,56826191711672146827321412),(1499,134702926586022),(1500,1099008066954502340),(1501,69825498669118),(1502,123314603042287727034376258),(1503,64079746868077093224218708),(1504,9002826357364987797565),(1505,53332488708128),(1506,53332421115933),(1507,62129588469808),(1508,490942942623146004),(1509,77078097884006443927306402),(1510,130857387614374),(1511,53332421550148),(1512,53332421550112),(1513,1026918033095172228),(1514,69826371133495),(1515,936862535100989575),(1516,140202162667727),(1517,572019281996062790),(1518,981897982156210240),(1519,1144034165945630846),(1520,7121298999746992775313),(1521,7859128224801036189853),(1522,125908847075538),(1523,9371914363979785339006),(1524,62129185767492),(1525,62129655554115),(1526,53332018855968),(1527,876604),(1528,69826572492860),(1529,72543814187520866819375264),(1530,4169432590551452655652),(1531,1085473625552068770),(1532,876636),(1533,6174548027),(1534,6174498845),(1535,9408924972108614082722),(1536,69827176046639),(1537,87971467542675),(1538,69825296998447),(1539,277330608654923736974124138512),(1540,127008492937426),(1541,58830852235300),(1542,77077913330981370322133154),(1543,30239858483222),(1544,1107986124788383891),(1545,57181383336013),(1546,74357129229002821289697363),(1547,981897982155833478),(1548,59380540940324),(1549,3837386691975785865248),(1550,9445881516150924902576),(1551,486445941273698372),(1552,468429892825489444),(1553,12080717876),(1554,123709689569415),(1555,130857387729111),(1556,1148550411634622679),(1557,1040449725718257799),(1558,57181383041069),(1559,69823350923296),(1560,486445941139210300),(1561,108312969494662),(1562,4362559520),(1563,77078245412924138787963070),(1564,127008023158934),(1565,77078245444448234050519202),(1566,968378385771700374),(1567,9408924972110560551080),(1568,32040223973969267557703684),(1569,118207567093831),(1570,4362461201),(1571,98531513050719486512644174),(1572,73752740119739232385466516),(1573,6198754589239519977489),(1574,32040223973969267557703701),(1575,5704917069),(1576,2271899778577775274351287710793772),(1577,277332120402588641210264829996),(1578,1153054009718079597),(1579,9408947495606859612326),(1580,67076719550524),(1581,981902380337037398),(1582,61964717119179488180207756),(1583,118211594346631),(1584,959381083598143624),(1585,50583642480708),(1586,83018967064646),(1587,106113677393948),(1588,959372835784401053),(1589,1026937276561793160),(1590,127008492937429),(1591,34156176199688194714189870),(1592,127008023117960),(1593,47832447229990),(1594,1108018014988132518),(1595,508963939276161072),(1596,53332622876704),(1597,53332622442525),(1598,77378373745326065670439072),(1599,815247201072857245),(1600,1130537659036631188),(1601,9445602263833278390417),(1602,8523395679381877997718),(1603,959366236432547868),(1604,1080983771162443888),(1605,1010193228122421060965390368800),(1606,7859209291242790887558),(1607,118211795656837),(1608,114362967720069),(1609,7248552027),(1610,62126769414176),(1611,1026937276561686660),(1612,74357461319984127709347974),(1613,8855446074960102162568),(1614,13960265861),(1615,1026937277233332422),(1616,633898145827805799534354235444),(1617,936857587298787463),(1618,122060220588167),(1619,8523395679379461947524),(1620,68916594074382001775902852),(1621,1148550411433287887),(1622,77077323039681759478710324),(1623,1144046262788169902),(1624,571992890495377430),(1625,35737819299862),(1626,3209967671400791711748),(1627,69521536531968039496376372),(1628,33853944789819434383802372),(1629,2271899776764091374508365482336317),(1630,6778691661),(1631,463904850171019311),(1632,463906499438460975),(1633,891803445727658118),(1634,468430992672694351),(1635,53331683303456),(1636,53332622893141),(1637,15905554492),(1638,140202431144134),(1639,815248300919816325),(1640,9408947495606859612358),(1641,633902378359595160180791853078),(1642,67077457584181),(1643,14905446628856175190060),(1644,17614137148688570892724093505833017390),(1645,1153045214564835488),(1646,116009349562505),(1647,69826572509278),(1648,123615875171906914477318165),(1649,1035950524204638342),(1650,92368775749764),(1651,792729753027379335),(1652,1108003718115508390),(1653,12148015237),(1654,122601385640006),(1655,508963939276062780),(1656,118209782218900),(1657,9445818459157528420528),(1658,4169432590549506334773),(1659,122060220809399),(1660,53332153090070),(1661,131956697530473),(1662,8523620381),(1663,7859123705255805616180),(1664,87971467501701),(1665,118210789040294),(1666,4169450606599229276177),(1667,139653010940109),(1668,572019281996030017),(1669,1008892638194090080),(1671,9408852893622244491421),(1672,51682885673015),(1673,10738630791),(1674,1157533419083047045),(1675,108864805601361),(1676,3689691126247949647876),(1677,8412674663849934520452),(1678,131952670482535),(1679,131956831748201),(1680,53332488675408),(1681,117110606307506),(1682,9003096601389706944685),(1683,92368641204257),(1684,92369514045574),(1685,53332153073729),(1686,1099008066954502308),(1687,1108003720128938134),(1688,959366237707739270),(1689,1080995317645303982),(1690,74357424264358147099312296),(1691,132506252247176),(1692,1031427681311695017),(1693,1035925232349929606),(1694,1153054011597529264),(1695,1040457421158785193),(1696,100616656683143),(1697,508966138433806372),(1698,53332421566496),(1699,50581897322528),(1700,1153054010859307168),(1701,1144032512986611838),(1702,12282232967),(1703,117107988676675),(1704,35737685082148),(1705,954862087519248519),(1706,4686022496006420889647),(1707,6510256195),(1708,9002898420463094104198),(1709,90719708946482),(1710,35737819283488),(1711,262470492037476332793661726766),(1712,83017289097266),(1713,16040058974),(1714,53332488675357),(1715,69826572509246),(1716,13503584177088541343783),(1717,292768064196575261),(1718,1031424932129874068),(1719,66498779337645340180627590),(1720,83017490423861),(1721,13221675141),(1722,1148538315932745878),(1723,1085473624411127972),(1724,1108018014988288207),(1725,1085491220154384541),(1726,69824693149725),(1727,9445881516150522241214),(1728,140203236540623),(1729,1031427680908943508),(1730,9408965510005369061569),(1731,88517196365916),(1732,6510272541),(1733,1148524020133838998),(1734,292763116192899092),(1735,382841706011574301),(1736,382841706145816605),(1738,11342626964),(1739,125908377288852),(1740,30240126771220),(1741,32040223861371028388487172),(1742,125908511531156),(1743,127008962683044),(1744,129757741752484),(1745,633902075796053849198806286529),(1746,1108003719927685270),(1747,1098995421161300116),(1748,35738289086496),(1749,53330676473909),(1750,1076417492459208774),(1751,123705595445396),(1753,102266125434927),(1754,1157565304919687264),(1755,77379554490089513994952861),(1756,761196303593406492),(1757,1108007568553951367),(1758,122608030015634),(1759,391858251249393671),(1760,53330676473904),(1761,1108003719927357575),(1762,1099008066820260053),(1763,81917643235378),(1764,127007553347720),(1765,549493036112338997),(1766,132506252247209),(1767,436884902144081949),(1768,77077322904560024413290656),(1769,81919455436868),(1770,53332153114689),(1771,968387732627292295),(1772,4058752127208773836847),(1773,125908847075476),(1774,125908847075509),(1775,118209647952019),(1777,508942496047562769),(1778,123708817047688),(1780,1099005318040723589),(1781,1040435979809628329),(1782,571992890830938160),(1783,92919873962117),(1784,1067478470241157318),(1785,423386197419933718),(1786,981901280825409620),(1787,123705863176220),(1788,86321663098964),(1789,1144046262788145329),(1790,118209648001171),(1791,1040435979809603750),(1792,47834460635158),(1793,4169432591651031146543),(1794,123708011348104),(1795,67625804152854),(1796,85771571437601),(1797,1148550411634393254),(1798,2576128491062752248309297376059445),(1799,1076417492459233350),(1800,1040453574143418566),(1801,69825162911797),(1802,53332018757692),(1803,58337644489923968843964578),(1804,9408924975959790854352),(1805,20272877106370138091793196425368715270),(1806,792726454291046533),(1807,69825498357789),(1808,1013431426018943123),(1810,73752924623204367514050724),(1811,50581092057133),(1812,77380513828852892863684768),(1813,391858251249369095),(1814,539061437393782748522743209248337298997254),(1815,995390086119030925),(1816,8818336396986193051784),(1817,720650712807538716),(1818,125906363785349),(1819,77380661164108104280064160),(1820,9798992004),(1821,6641548528796608544820),(1822,118211594469559),(1823,959367338091946117),(1824,4362584093),(1825,1148541614467629239),(1826,59380137951261),(1827,134702456709255),(1828,8892344050210917433480),(1829,981897982156111924),(1830,824250001341276247),(1831,968374535937245319),(1832,1098994319703179412),(1833,69826572509271),(1834,1004372544080191591),(1835,1153045212618539184),(1836,215421516141055859897210675204),(1837,53332153114644),(1838,8264965586775809491040),(1839,1108007568553976006),(1840,77380661420837475651690679),(1841,67076383842349),(1842,122060220457095),(1843,122060220211335),(1844,572024227046481959),(1845,127008694296791),(1846,69826371084375),(1847,3763487110841554223108),(1848,1153054010859069609),(1849,2576128491062752248309297510203436),(1850,15503482966),(1851,30830043577577798159613956),(1852,1035953270835454006),(1853,1144037465621504206),(1854,8523620417),(1855,262463237744553761983627837444),(1856,152464114477142015958780054190553332850734),(1857,132506520756388),(1858,98412129689655),(1859,8523595841),(1860,1071983717189468310),(1861,1071983720276615337),(1862,761198506106298407),(1863,2150158272886700134584118252052486),(1864,1108009217821393103),(1866,17614360195764928077432756408097587204),(1867,53332622712861),(1868,572013781216305199),(1869,122060220588179),(1870,9445881489758954471581),(1871,1153045214430625985),(1872,8744747577974843482260),(1873,999917325514866823),(1875,118211661512887),(1876,4686022496006420889679),(1878,810733699196182557),(1879,9445602257236074447005),(1880,1035945575193837702),(1881,46733271146525),(1882,8523726903),(1883,130302598054029),(1884,59379802447925),(1885,53332622876737),(1886,14765695109),(1887,990909029970133125),(1888,1022421581635739802),(1889,1035927981732978822),(1890,67623992074276),(1891,1099008066820259877),(1892,87970997739655),(1893,53332018872340),(1894,8486322021958314688646),(1895,1144031961619898430),(1896,262471398990104467996261335084),(1898,62129320009796),(1899,114362364010641),(1900,633898146307475206246034358448),(1901,32040297760945562395926534),(1902,4169450606599229415441),(1903,10738622600),(1904,9371648620261259255829),(1905,508960090381090833),(1906,314473646016356425058098823212),(1907,436895898468089885),(1908,55313042229327946379411543),(1909,9076622340864584360083),(1910,5192905994554511962466671706652840),(1911,132506654990502),(1912,87971467542661),(1913,107761266991175),(1914,123709353894021),(1915,7248502869),(1916,106115020202153),(1917,756683909819277361),(1918,103912372346909),(1919,125909249466501),(1920,118209782218888),(1921,60150036978055297937506438),(1922,8412706206639847809192),(1923,572008833883758630),(1924,135802303979684),(1925,74357461319984127709347991),(1926,35738289086512),(1927,121501739794500),(1928,999917327058518166),(1929,35738154827793),(1930,8523265057398552051848),(1931,15089936610131060293671),(1932,1080989267780247616),(1933,1013431976714281105),(1934,7248535643),(1935,1652879341253935148),(1936,7248240693),(1937,2150158270771006118243477641109550),(1938,508942496182009901),(1939,1080989269927731296),(1940,77077544414110445611589794),(1941,108307734503444),(1942,1143967637505220663),(1943,743156067903250492),(1944,32040297616812779986280454),(1945,105007723020320),(1946,14905541226988472623148),(1947,1040437629278322857),(1948,743140671451734045),(1949,163),(1950,130857387548838),(1951,126459139391593),(1952,6641377364520427208759),(1953,131956832239721),(1954,2576128490155799620174094575067180),(1955,2150158270771006118239079124811820),(1956,1153045214430208095),(1957,122105677222655503794348064),(1958,123709958094993),(1959,1153045214430683343),(1960,123709689569413),(1962,6715317451105015078933),(1963,9371756723147742289941),(1964,8486204891529061244949),(1965,9408852910117267865652),(1966,15089945617330784911409),(1967,91815059922999),(1968,1099004218328096973),(1969,109407246131222),(1970,1144040764491153513),(1971,1035953270701236276),(1972,1026906483994714140),(1973,124809201172684),(1974,1080989265364328476),(1975,9408879909722651959458),(1976,1080990366486569012),(1977,8855473082259449765940),(1978,9408920465212465315952),(1979,7637744768020833730696),(1980,135252212474006),(1981,860289795288826018),(1982,127008962683049),(1983,292763115857379348),(1984,423386197420032007),(1985,75566055071188231870718099),(1986,51683154124822),(1987,1008923424519667808),(1988,1076480171736342663),(1989,262463237855265752723526688774),(1990,454892702778236933),(1991,17614339982688731633137788339647512615),(1992,132504104542374),(1993,116011228913830),(1994,73752334192277772777603220),(1995,51682885550135),(1996,77380661420846272550281435),(1997,132505044304008),(1998,1153045214430617793),(1999,1013428127551381666),(2000,1153045214564942029),(2001,65894242622850078675615876),(2002,122106193731488467680346156),(2003,9076811512392852299911),(2004,1144000075715584033),(2005,121502545199133),(2006,122105677222655503660146720),(2007,103912372183072),(2008,4169432591651232735311),(2009,262474119405294048980687765580),(2010,120960574849181),(2011,119860794556561),(2012,572019281995980887),(2013,66498779216027807061704836),(2014,963870386218524806),(2015,125908377272489),(2016,66498779216027807263129732),(2017,270246217769000979),(2018,1035953271506542656),(2019,1080990364875956252),(2020,1080990367291875392),(2021,132505782591621),(2022,8486321985118030757917),(2023,69827176570927),(2024,1153045214095073440),(2025,1108010317802823878),(2026,69822679662614),(2027,8302016732800855900305),(2028,69822679785494),(2029,7932987261437885997188),(2030,279807394542320903619929587718),(2032,98965240840208),(2033,567044548113797287115417354292),(2034,117111747141780),(2035,53332622417937),(2036,2398355982998862823446),(2037,74357129229031411410845828),(2038,1080976623732588649),(2039,963875880353570880),(2040,8892199938873414262946),(2041,348490022376541597985392620583243331420320),(2042,4538408008819061309486),(2043,77379554359468629844836509),(2044,1040432130579267746),(2045,2150158270771006118244577152737324),(2046,9408843898519966613556),(2047,1013431426018992285),(2048,7858979563675088027685),(2049,119687788505281716136804385),(2050,50583239294995),(2051,50583239565331),(2052,50583239622676),(2053,9408852905719489896608),(2054,9445746396066402181280),(2055,486435493631197205),(2056,1013431426489106595),(2057,1031448024424554706),(2058,9076811514592211124359),(2059,67077793349709),(2060,122602056810528),(2061,9445602263833949544608),(2062,76775866424604137023455430),(2063,990909030104334517),(2064,74357387384380798763606178),(2065,923346788416626824),(2066,633902378396466140232793096244),(2067,963869836059918422),(2068,963870935705747542),(2069,963863238788849750),(2070,382843356084346909),(2071,123709689569486),(2072,35737819324452),(2073,633898145016045481903590367394),(2074,62129185456179),(2075,74356059173766546995822742),(2076,9371914378822118522934),(2077,77077323039690006419898420),(2078,131406069620886),(2079,995412629462950021),(2080,1013427027972497541),(2081,69823350833169),(2082,9003096602489420095684),(2084,8117535783462156558388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cce1ec8b9b09b9 0x150c4cdc8d51061 0xf6427084dd0d5e 0x269e24a8c5f1032) (w 0x269c00784d70e65 0x1cce46a881889af 0x135c6dd854318be 0x25d47fe4d0d892a)) (q (w 0x135c6dd8d0d1062 0x12541ec89a70092 0x269e0728b6089af 0xfea5b0cead0f4d) (w 0x8540d14d0d8df2 0x19c17287fc9b27 0x36c65cd90490772 0x8542838acb14b1))) (q (q (w 0x2b2e1d390010972 0x39406a84d70f05 0x1e0e6d8849511fe 0x183460f8acb1a85) (w 0x20ac40e862d0f06 0x12545af8415156e 0x1e9a3c1c5a11b62 0x7f45fe8bfb12c2)) (q (w 0x142c36a86d10432 0x18ec3ba87270d7a 0x57c60d882b103a 0x24fa0fec415023a) (w 0x8f43c181fd1526 0x308c2d0890d15b2 0x128c36c8b5f156e 0x23fc2a18b3f104a)))) (q (q (q (w 0x36c435784e1078e 0xf5c41441fd892a 0x125435784e103fa 0x3eac49f41fd9b62) (w 0x1a9c1e184bd096e 0x369425181fd104e 0x150c59f88250d5e 0x36c424a88ff0ade)) (q (w 0x1e0e40c899b03fb 0x209440d86fb1941 0x263e070898e92c3 0x1554412896116c2) (w 0x36c461188190f06 0xe823c1c1fd1062 0x2b4409080e509ae 0x1adc2708c230f92))) (q (q (w 0x1e0c26bc4951b62 0x258635984de8f07 0x2354497854316fe 0x125426b881906a2) (w 0x1e0c0fe88311b62 0x135e2988e4a83fb 0x2eb23c1cabf0711 0x2ade725899b8d8a)) (q (w 0x22a0bec17d0b2d 0x14ac26b425384a6 0x4406e813c89af 0xf5c64b413d82f2) (w 0x1a7416d4acb80ea 0x330a5afc6b10de6 0x3f72650c7d307ae 0x1b5436b867913da))))) (q (q (q (q (w 0xa2c2f98b6d017e 0x10ec48e4cc38632 0x41c0818766923b 0xbb410e8f7a8ecf) (w 0x1a2c3438c569b63 0x1546a98d9498af 0x1b0c1208f1e9bc3 0x155c73688d30c72)) (q (w 0xcdc38545578d76 0xf6c30446398682 0x127c4de4de78d6a 0x127e24f86c8937b) (w 0x2ce2364c2ed12e1 0x1aa405886c9016e 0x25c40558b388163 0x2c435282f305ee))) (q (q (w 0x1aa414b85a50d6a 0x213c18987b08163 0x17041158a1e85ef 0x16940ec820b036a) (w 0x766058801d0d52 0x1ad40ec82971dd5 0x170411582c28d93 0x82a4b8c6a9036a)) (q (w 0x17943648971166a 0x1ad400e80b103b2 0x24ba00ec2970b4a 0x76c1ce40b1868a) (w 0x76614b85a50d6a 0x740ec887b0ec1 0x7679d85a51dfe 0x18220ecc6a91a49)))) (q (q (q (w 0xfa1cec6b507c2 0xf042e3460981d2 0x38921e0c6a90372 0x28a22e3c6a9036a) (w 0x1b2635482e11462 0x2cea43dc107164d 0x25c614b8a3d16e2 0x35e06b80e91c71)) (q (w 0x1e52514c30d150d 0x25fc0c84a8782ce 0x208c53a87b28323 0x1c4034a75910a) (w 0x1c4114b399012 0x231c21b4b3b9042 0x122c28784f0886f 0x111427489d689e3))) (q (q (w 0x1b8436f82370cb2 0x33542108bef06d6 0x196618689010d76 0x275e06a80e50811) (w 0x2fbe29585310b5d 0x7cc692c29d12ed 0x3fe403a887d05b2 0xe841cf83f290fb)) (q (w 0x389623a83f69c47 0x74c43e4e6d8762 0x8cc20d895290fb 0x2fec1b9836d0dae) (w 0x1c8c0514e939a8e 0x108448840a3879e 0x1aec48086d30592 0x111435d86d509d2)))))) (q (q (q (q (q (w 0x3ca2164c92f11a6 0x1f121e7c6990d8e 0x1c8e0cb81951aee 0x2432488cf3b06ad) (w 0x1bca6b4cad91ad2 0x3a9635c86791b5a 0xc441b582130da5 0x3aae08590288427)) (q (w 0x2ba4abc6ab12ad 0x14c47d040af832a 0x39c637d8e709da7 0x3982775c1852015) (w 0x126c80a4e618d8a 0x278e24e89e29e3f 0x1b221d2c5710749 0x377478246c986b2))) (q (q (w 0x9a635882689bbb 0x1642727c1071c9d 0x11c051459188e6 0x28e2fe8c52808f) (w 0x25c238fc1970e3d 0xcec7f445598ab2 0x91e7bc824692e3 0x7ba0fdc1fb065d)) (q (w 0x1b43b541998332 0xc1e2fa830683df 0x26420fdc1fb1d01 0x2fe4749432f9816) (w 0x254124808a8ed7 0xecc1fb4249813a 0x2c3c6f48e229323 0xf469b8b8a961f)))) (q (q (q (w 0x3fe40e98b8716f2 0x38e25bcc07510fa 0x38d405c81af1a82 0xb844a087529817) (w 0x3cec0e98deb06aa 0xd6c3648f648ea7 0x247a629cf3b0ea6 0x3cac1f94d4188fa)) (q (w 0x37a605e8e3900aa 0x3745c58b5b1ed9 0x3b7c0928de903de 0x1c24480750246) (w 0x3d8c1f941ef830a 0x48c07981250076 0x241440b4de9830a 0x1542f48e818d5a))) (q (q (w 0x2e1c71c87ff0eae 0x3cec0918edf1bd2 0x347c67d85a5030a 0x32626f4c00703de) (w 0x40c3ff8e819d02 0x1c68f8cfb0b4a 0x3445a087a49d27 0x38843d24f53823e)) (q (w 0x2b5c40b8b5b11ba 0x3a4c3ff83d307d2 0x18471c8f530206 0x6142448de900d6) (w 0x1c0f787fd1a3e 0x37a600b8e8083df 0x38e40698c65023d 0x1c68f83c707b6))))) (q (q (q (q (w 0x1ffc2d28de898cb 0x1c67d8d1f003a 0x38e46e98d129bd3 0x31940c683a71bd2) (w 0x33ec68f85a50d52 0x2b3471c4c65800e 0x2a0c14a8edf1e86 0x7bc6758c6500ea)) (q (w 0x3cec00384a3030a 0x17fc7a0884283df 0x3cac52145ff8c02 0x1c5400280009487) (w 0x1494287888f1db6 0x6341d384a90a42 0x380446b83c70882 0x3462000c00b0912))) (q (q (w 0x12a436b8005883e 0x31e18980c70a4a 0x347440880ff0001 0x743ff85a50d52) (w 0x1c68f8cfb0ffa 0xf1c2a189148003 0x27840c6817902ba 0x24b455483a70f4a)) (q (w 0x12243fe86a90002 0x1c67d8d1f0b4a 0x129c38b8eb88003 0x5320c6c30d074e) (w 0x129e46382f10446 0xbc62d18ea105e1 0xf9408e8b871e15 0x7c71c43eb87d6)))) (q (q (q (w 0x1bfc6c088830ace 0x1a1c1f5859f0b2e 0x170c2e08fed0776 0x12a428384a705e2) (w 0x5e452180bd031a 0x41528b5b0f4a 0x33ec68f85a51002 0x7bc79d80070912)) (q (w 0x3d0a1f5ca830003 0xf6c7e48f711486 0x24b471c83a707e6 0xfac05e80d101ba) (w 0x1d40f78007100a 0xf3455243eb8002 0x40038fc7094f 0x129c00045a387d6))) (q (q (w 0x3bfc43a8e38894f 0x1d43d381af0172 0x425387158b4a 0x290a2d1c5a307d6) (w 0x168c5a087ab079a 0x168e1f5800103de 0xfac2d184a71ed9 0x265426543eb800e)) (q (w 0x12a41d383f3078e 0x12245528525017a 0x378a253c00100ea 0x1efc38a895d061a) (w 0x57c3d58fc71eda 0x1c1f584a702f2 0xb02000c00103de 0x40ec8199017a))))))) (q (q (q (q (q (q (w 0x6bc69f85a51dfe 0x34fc1d3892d0d52 0x7be670892c8333 0x12a4263855d111d) (w 0x37341e383a70bfe 0xfae00084890272 0x17dc3ad8ff90016 0x6642e585a90ca6)) (q (w 0x129e00080071316 0x21222d1c5671739 0x7c2d1883103de 0x3fe471183d3074e) (w 0x4e46e683df103e 0x1db474184a700ea 0x16a400086530bee 0x262c00581990b96))) (q (q (w 0x40c442f41ef800e 0x1b341f588311092 0x388a1f5c0011ce2 0x262c0008075103e) (w 0x2a421f5c00b07d6 0x6c41f5891f03c6 0x1d6c23e81ef033a 0x1c00086530bee)) (q (w 0x6660cc85cb0b52 0x3a0a0f7c2e10e79 0x35221f5c61d086e 0x313221bc6fb030a) (w 0x129e25484ab17f2 0x41122d1c5fb0bbd 0x12947d945df8766 0x1b642e584a58ac2)))) (q (q (q (w 0x122410186bb15ba 0x3bdc10c85568bff 0x80c2ff83fd05a6 0x172c00086530912) (w 0x3bdc65d8c6287fb 0x12241fc850f05a6 0x541d0884485a7 0xfe65ef801f0036)) (q (w 0x41fc8d81102d 0xff479d81990b4a 0x179412281dc8aaf 0x2d6c3e041dd8ce2) (w 0x14d40ee863d1062 0x177c34386a907d6 0x12242ab83b30c3a 0x6642d2800108fa))) (q (q (w 0x3d5c255455787fa 0x17fc31e8e188bff 0x18741f585070a6a 0x1ad46bc83f90766) (w 0x11f42448557003a 0x3cec0cc85a50002 0x1b147cc43eb87fa 0x13cc4a343f98dea)) (q (w 0x34422abc185086e 0x11f40bc85970a86 0x205a2ffc52d0002 0x6641fe83eb07f2) (w 0x2e8c3e041998002 0x473885ff10be 0x20ca1f5c8171092 0x1ffc73883fd969e))))) (q (q (q (q (w 0xfae1f5800115ae 0x200415a8b5b1035 0x10da15ac653147e 0x26406345ff8ace) (w 0x2662448aa90182 0x3fc52585cf1c01 0x1d45638ecc8183 0x31e0008199035e)) (q (w 0x352404c81790f49 0x33845214099901e 0x1c2fb88290eda 0x26406380c10b52) (w 0x1c2bc85ff056a 0x6642d486530912 0x159c00086f50006 0x2d9451c409987d6))) (q (q (w 0x16540bc83a70a0e 0x17fc4198d491b9a 0x1bd42b380990ffe 0x266000847d07d6) (w 0xdc40af8f0f0b35 0x86c2e183a71002 0x187c69e825904ea 0x1bb479d833312fe)) (q (w 0x1ac473086c50ace 0xf8a060c47d0dea 0x130c60581391bc2 0x66404c840b0946) (w 0x21bc4b940c78002 0x3cec06381790776 0x31e0008dcd0132 0x174415acb4f1001)))) (q (q (q (w 0x80c25385250f4a 0x31c40b86bb15ba 0x30427385a91e76 0x26600080990912) (w 0x1aec56e82030949 0x31e2e689268183 0x25fc5b343eb8ac2 0xccc0b38370894b)) (q (w 0x129635884a48b37 0x173630f82751a79 0x16d22ffcf3b12fd 0x131c25483c7074e) (w 0x10dc4a385430a0e 0x1c5624486fb030a 0x12a42d785071265 0x16d440b83a70766))) (q (q (w 0x131c06383c70272 0x1c04c80010912 0x5e42b087c08133 0x14942ca85970dea) (w 0x150c000847d0a0e 0x1b5c1898cb48e2f 0xf8c21c84a7083e 0xf1c030818d1c02)) (q (w 0x37342da8d371002 0x12ac25483a7004e 0xb4c38a80990e2e 0x432984890986) (w 0x2a6204cc1990b52 0xe9c700892d01e6 0x409c8dcd078e 0x66404c880f0e2b)))))) (q (q (q (q (q (w 0xb4c2d88c628133 0x666003850f1dee 0x1c04c87151e7d 0x12240cc80c085a7) (w 0xb4c2e580010ca6 0x33b42ca40c18db2 0x19b46f88431078e 0x205c31e86f51416)) (q (w 0x122425187150182 0xb4c04c800108fa 0x3064cf8a0a8133 0x1792169cbff123d) (w 0x1ab434c8a0d048a 0x143e37c8db6848b 0x279238ac21103cd 0x85e18b81e7042e))) (q (q (w 0xe841d18e3d0ef9 0x1af427486d48e2f 0x1cf617082da89d3 0x1d6e427809910a1) (w 0x28a3bec6bb14b1 0x2b241208657087e 0x201646989270afe 0x211637b891112b1)) (q (w 0x1eba43ac3bb0b89 0x248a463c1050212 0xaea48ac6b30b4a 0xf940ee492381c6) (w 0x169435985e3035e 0x7763548bb91a5a 0x405a481c5cf1205 0x10f4493492d883a)))) (q (q (q (w 0xc3415c443f887e 0x1c407381248573 0x118c0b48a5e9267 0x26564d08d369317) (w 0x7b24cfc4972025 0x26860d78b551282 0x62a25fc507097d 0x173c023418b80da)) (q (w 0x3e41498ba91c02 0x6c40fa4047800e 0x173e102870881f3 0xa12384c3b32045) (w 0xe3410e8aaf1c52 0x2b52142c35b0722 0x250a51fc9a70d46 0x3072521c9e51f16))) (q (q (w 0x14ac4874a5f8dee 0xbc7284a91892e 0x2a6635580e7134e 0xa5c07180d31585) (w 0x2b0e3448c80955f 0x258a563c68d1ca1 0xa5c4d849638212 0x23de1a888f69363)) (q (w 0x2d9e082849d167d 0xfd25dcc5f1183d 0x116c4c2812300aa 0x34c071877b00c2) (w 0x302e0e98f1497bf 0x162c3e48fbb1031 0x141c28f8ebd127e 0x30763fe80751042))))) (q (q (q (q (w 0x3840924c1f92f6 0x8b421a8626989b 0x186410a81e6845b 0x318e78b8778886b) (w 0x38ea151c4630545 0x5943d38fe112c6 0xfea640c15f18cb 0x32d637a830f1eb6)) (q (w 0x20841d88dcd0ff9 0x15b44118e4b0132 0x213265dc56b0ace 0x1bb2426c8211846) (w 0x206467b869b1e66 0x57c3578b951d5a 0x15ac1fd81790f4e 0x9547254ced8dea))) (q (q (w 0x26046864d1d9e3e 0x1ff2686c8251036 0x1b5c30688271f7e 0x34fe37a89129a5b) (w 0x1e1a6a4c263040d 0x270a6bccd491e9a 0x1c945d74db78302 0x3b7c02a8e38975f)) (q (w 0x2ef26e9c12315d6 0xde26f0c60d1926 0x324c4a98baf0d7e 0x153449b43798c1a) (w 0x295e52b82cc8d7f 0x34d21dfc3bf0971 0x11445054b35966a 0xeec03683f69bd3)))) (q (q (q (w 0x386621385c29be3 0x254a714c06d1921 0x5ac5474e3b8aa6 0xf640388f029c7b) (w 0x11d46484e5189ba 0x33741ec8a810faa 0x137c26e8a19093a 0x102c29c4c918f92)) (q (w 0x162c40c4e818802 0x193450686f29d27 0xffc30d8ef69d43 0x153463c47738ee6) (w 0x37be0d48dee9d9b 0x21f276dc0d10fa9 0x1f244f588230216 0x27ae41887fd03a6))) (q (q (w 0x1f540348e1d0241 0x42c681824707c2 0x1ff40e986cd0d6a 0x1ff40e98e4c848f) (w 0x1b3641882471046 0x3947028b4f1035 0x2cec3668ba500d2 0x27ac41282471046)) (q (w 0x38f2123c7fd1062 0x2de44128b0d183a 0x1a40d88c0b1036 0x3cc0858ba51046) (w 0x1f241238ff91062 0x1f243fe887d0ffa 0x74c6f784ac848f 0x1b3612387c90056)))))))) (q (q (q (q (q (q (q (w 0x1b347b78def1749 0x91e0e982470f92 0x27da366c6f91cc1 0x16124f5c20b141a) (w 0x3aec41249f782d6 0x2de62a1856b161b 0x3aea123c2470ff9 0x2f4461a896b1c76)) (q (w 0x2e5454e4c1d82d6 0x2e5c57881790f4e 0x33b441887c90ffa 0x1adc08584df1d36) (w 0x288c6e681ba99db 0x288e74183b307be 0x3061e38e0f0181 0x150c2b58e871061))) (q (q (w 0x3242586cb0d19da 0x1adc0858b0d0a86 0x8dc14186d0961b 0xdf41b8861b0462) (w 0x30d46a389530682 0x2092141c74b0ee2 0x2c3441180991baa 0x1e1c0858e5086fb)) (q (w 0x2cec3e485170546 0x20bc47787a70946 0x1dc61be82471ee2 0x1f5408581791de1) (w 0x23bc3d38e9b194a 0x2de43b88825105e 0x91c1be8f711676 0x2dfc05847718946)))) (q (q (q (w 0x91c1be87711062 0x7f45a788228163 0x208a1bec0b11042 0x2c441081fd183e) (w 0x2c363b585868ee3 0x20925bcc51f0626 0x56c1b647718ee2 0x208c36a8e0702c6)) (q (w 0x14cc74887a7172a 0x1ac43b8850709ae 0x2c4410837d1062 0x381c07e81c682b7) (w 0x30ec411892d041a 0xa434481fd175e 0x181c78e8d43096e 0x18a411e862d074e))) (q (q (w 0x2b644868be90c1a 0x209c7b3882f0b42 0x20ac0ad8be51a7e 0x1dc42a182c7103a) (w 0x2c4410837d1062 0x3f612388290f92 0x1ff41d3807507dd 0x20bc2d08be90b1e)) (q (w 0x56e5f28d3f104e 0x1bb47fa86f5105d 0xdcc1b683330466 0x1b5c0b186b9103a) (w 0x14cc3d38b950daa 0xf1c220815b0a0e 0x150c123882901fa 0xdf441886b10ee2))))) (q (q (q (q (w 0x135a07ec0b11042 0x20844268d3f1956 0x220c723892a82b7 0x24fc06a87d51af2) (w 0x3af45d287fd1b2a 0x20843b8837d1062 0x34b20e3c82f0162 0x71c2838533172a)) (q (w 0x91c414882f0b1e 0x71e05888210ee2 0xec42398c2307dd 0x2c44108771078e) (w 0x20bc30684f48883 0x19ec24782d51976 0x3d9c22084c7121a 0x392c7f18415104e))) (q (q (w 0x20a440e85670ada 0x3f41be8831048e 0x20840fe88230ee2 0x56c0e340fd8162) (w 0x1dc41be883101fa 0x39453440fd8162 0x12643e487fd172e 0x56e058882101fa)) (q (w 0x208c24384cb01e6 0x2c441080fd092a 0xee403383ee838f 0x2e940ad437d9d7a) (w 0x71c1e38cdd06fa 0x208407e84990f92 0x106c36840b18162 0x38ca07ec51b0afe)))) (q (q (q (w 0x57c0b481651fc2 0x33fa0adc54f0b02 0x301a0e3cd950cce 0x233c0b48199189e) (w 0x122463c85f30afe 0x20ac4108b3b0a2e 0xdf6261854f103a 0x1e9c20dc1771b71)) (q (w 0x128c0ad84418a3e 0x91c41487fd06fa 0x20c20adc0b11036 0x20bc2aa87fd031e) (w 0x5a428b82a30b02 0x56c41181fd1042 0x1b5a1bec0b11036 0x28e480480270f1e))) (q (q (w 0x63c5f9882f05f6 0xdf43c3857904f6 0x208c0fe88210a2e 0x20c42a4855302b6) (w 0x123e058881b0aaa 0x132e1ad8ea719ed 0x1602247c48f0ff9 0x208428b837d18ca)) (q (w 0x123c0ad882303fa 0xdf40c0878686fb 0x2bf2247c0b11036 0x20bc41886f7204a) (w 0xa8c22d85430aaa 0x123c28b85870b02 0x7f4410837d02be 0x2c440d815b1046)))))) (q (q (q (q (q (w 0x3e603680f882b7 0x32dc4188185031d 0x2094058881b048e 0x22ca1bec7fd02b6) (w 0x1b5436882fb0c16 0x9f401b87a70a4a 0x1aec37d87c90ffa 0x2c440d815b104a)) (q (w 0xdf441181fd1042 0x392c3108676891f 0x21dc1ad86ef0c86 0x2af43638bf70ad6) (w 0x1b043e4837d1046 0x1bec24788311cc2 0x56c41280b11036 0x8743268b5286fb))) (q (q (w 0xe341c8856d040a 0xd6c37c8b171a1a 0x209412387c90d62 0x2c44c0881b06fa) (w 0x9b414240b182b6 0x197a0adc6f91a1e 0xd4c63789530e2a 0x10642ad85630696)) (q (w 0x20ac35d8b7f1ace 0x3dc44178829103a 0x20c210ec24706fa 0x87610e80b18162) (w 0x20a410e8cdf0161 0x2c6123837d105e 0x129a10ec33b0e15 0x2062123c6d10cf6)))) (q (q (q (w 0xa1641280b111ce 0x15fa1bec6f71355 0x1e9c266851f0876 0x9f437b8e9d01fe) (w 0x20c405888190f92 0x1ff4412854b050a 0x11742a5857e891f 0x110227ac825105e)) (q (w 0x1ff424784f50a2e 0x162c40d4441904a 0x2c440c8441091f 0x1bdc1904441904a) (w 0x20643e4848f0643 0xa1441887fd0162 0x13d6412851f0f4e 0x1d2c2888d5f1f59))) (q (q (w 0x206a2c7c50b0a36 0x13d4417858f0836 0x1e9c3fe80b11032 0x20ac40e85170a3e) (w 0x1b3a20dc441104a 0x209428b851f127e 0x3a4a20dc41b02be 0x2de2220c8250162)) (q (w 0x35943d344f582e2 0x20c43fe87c90642 0x123c412841b050a 0xc8641280b11032) (w 0x2e2c7be8d111041 0xc843fe80b11032 0x2964413448f946a 0x2cec2648f7d0cf6))))) (q (q (q (q (w 0x206451a80ff091e 0x106c26187fd0162 0x3b7a247c321105e 0x71c088854f1b0e) (w 0x1d42478f711676 0xc84220881b00a2 0x209405884c30836 0x5a464041c78ffa)) (q (w 0xc860e38823104a 0x208441285170b02 0x106e0e3882303fa 0x208c4b98aeb1735) (w 0x11060bb87fd038e 0x20ac28b8d471839 0x20bc2888821103a 0x20643d384411036))) (q (q (w 0x71c41181fd0162 0xcf40b9448f904a 0x2f3c4b88cd88b1f 0xb9464883a701e6) (w 0x1abc3fe881d1056 0x25ac2a182851062 0x145c2c3843d08b6 0x2c440c8821091e)) (q (w 0x206c0e3882303fa 0x106c41287a70882 0x11065d1881a85cb 0x13a42c3843d16f1) (w 0x146420d881d0626 0x208c0fe882105ca 0x3242247c825038e 0x20c40e388230d5e)))) (q (q (q (w 0x193620d8543050a 0x2e6a360c27d14bd 0x9f4276864d0316 0x1ff43e4848f1036) (w 0x71c41182851062 0x1f52247c41b0a86 0x3b7c092809d0066 0x1e1c7f0818104f6)) (q (w 0x144412845b08c6 0x281c58740518ffa 0x2e2c03a83d70fa6 0x20c43fe87c91ee2) (w 0x150c0e38823050a 0x23bc40d42858836 0x20bc142858700a2 0x20941728519091e))) (q (q (w 0x71c41181fd1042 0x71e65a80518642 0x264411856b07f5 0x14437a81c71042) (w 0x71c0bc8b60838f 0xa1602880b11032 0x57c0bc8b9516e5 0x206c142883100a2)) (q (w 0x2c4440881885cb 0x58c5ca82851062 0x138c72543218f4e 0xc8402885350a5a) (w 0x8f423680a28837 0xc4449a82d10ab6 0x3cc49786d50602 0x14b472584390836))))))) (q (q (q (q (q (q (w 0x14440e85070a6a 0x2c440c833f0ca6 0x7f441083210d76 0x3b6a20dc2851062) (w 0x13541ec811d1de2 0x11f409c80750b2e 0x4e619080510836 0x206409c8ad71045)) (q (w 0xb9414288310162 0x78209cc7fd1036 0xa160f681f50096 0x1cca172c2750356) (w 0x1bec1fd85430162 0xda44c081c71062 0x4e602885790272 0x1be448b8f9d1959))) (q (q (w 0x3d6c02841c780a2 0x2e2c30684d88643 0x125c25d86a7104e 0x19c22d8139105e) (w 0x14441180991042 0x108c0e3881b0cd2 0x208c04c88210972 0x206a20dc06700a2)) (q (w 0x20bc0e383211af2 0x106c49f80670272 0x11cc02888230132 0x14cc0be406780a2) (w 0xfec81d88dc82fb 0x71e02886f9030e 0xc841d88ed70ff9 0x208c04c882100ce)))) (q (q (q (w 0x5f45b0432180a2 0x20640e3881b0642 0x208c04c88210162 0x2e120e3c06700a2) (w 0x2064190c33d02ce 0x1e1c09c882f0162 0x61446e41c7838e 0x1440e3881b00ce)) (q (w 0x135c2b68d0c80cf 0x20842bc81c700ce 0x20c402888230132 0x19c2c8805080cf) (w 0xfee23f8050838f 0x1be42398469156d 0xfec3c383211036 0x15ac41780b11032))) (q (q (w 0x71c03386af00a2 0x266a0e3c8310272 0x11043d343fb8816 0x20642ce847b030e) (w 0x20c4033856b0162 0x2e2a0c3c1c700a2 0x23bc3ea87fd1be2 0x4e441787a70892)) (q (w 0x1444188b670ad6 0x7f603381fd1042 0x14d468e8d010fa9 0x2d9c0c1859703fa) (w 0x19c35780510ad6 0x61c37c881b1062 0x61e0e380511062 0x206428783211035))))) (q (q (q (q (w 0x20c4033856b0162 0x71c09c882f00a2 0x20620fec1870f0e 0x106e3d380b11d5a) (w 0x19c2b586f90b29 0x108e0e380511062 0x108c40d826300e5 0x4e441781fd0f4e)) (q (w 0x1f52039c1870f0e 0x14b468e8a81193a 0x1f245b3841b0a6a 0x71c41886af0ad6) (w 0x1ce033805100e6 0x71c0398adb1035 0x19c41880510af2 0x7040798fd480a3))) (q (q (w 0x2c440c85ed09ba 0x2064041862900a2 0x2062033c0510162 0x208c02880b115ae) (w 0x3ad4028406780ce 0x3dcc058881900ce 0x14409c80b11032 0x144582882280cf)) (q (w 0x20641a8806707ae 0x1b7a039c0510162 0x20642eb867906a2 0x20a403383c70162) (w 0x1cc7b8805116fe 0x294c41640518272 0x225441687b280cf 0x18461283f480e7)))) (q (q (q (w 0x31bc44c84e707b6 0x219431886330c56 0x2c45ef86608163 0x34c071877b06d2) (w 0x14944fd82590af2 0x37c3d980e7110a 0x23542a184368273 0x6143f08af51076)) (q (w 0x2ff409c889e830f 0x39c4428525030e 0x289209cc0df0f66 0x27ec36a80b105f6) (w 0x1aec4428525030a 0x38c3bd813917fa 0x39c442852501a6 0x2682058c0df0f66))) (q (q (w 0x202444c889703aa 0x2c43f085f30bea 0x2c606980e30ef6 0x2c60588187113d) (w 0x7d209ccecf1141 0xd5c0d382bb0232 0xccc13e87e10272 0x25644a28369130a)) (q (w 0x280c2a180728273 0x147c4428a8f1142 0x6144c283770fd6 0xc9c3d9836902be) (w 0x3e42039c1390fc2 0x4e45188073049a 0x19c39a40738fc2 0xda4152889b14a6)))))) (q (q (q (q (q (w 0x221428b86f71142 0x1cc37d88950fd6 0x161410884ea80cf 0x30145dd879b11d2) (w 0x5ac1b88b7315e6 0x15b45704073868a 0x61e3ae80508273 0x71e1c88ff115d1)) (q (w 0x1420fec567122d 0x11f4169424d9462 0x106e5aa805085a7 0x286a211c47d1575) (w 0x15b462d441d883a 0x3e9c00d44418ace 0x16940ec44499e3e 0x1ab436286ec83b3))) (q (q (w 0x147c28b87b088db 0x1a3434a855888f7 0x135e43f88ca891f 0x33ea179c2f30415) (w 0x314226ccf4310fa 0x1b7c222895301ee 0x97462840f791a6 0x157c71c425d92a6)) (q (w 0x143e29883be89d7 0x1422afc1090abd 0x45c51f45919652 0xa5c4bc45ed8d56) (w 0x15341018fb28c9b 0x3dd466d8c888407 0x19a62b783fa8cc3 0x29c234acad71191)))) (q (q (q (w 0x90a367c32708f6 0x8ec31b81c30cd6 0x268c4ad423b869e 0x2052121c6c50ade) (w 0x1f3c40a466b8f86 0x41408487771c72 0x1c563bb866a8e17 0x1abc38584e107b2)) (q (w 0x365440a4733892a 0x125427083d90eee 0x7ac10f8e2e8e6b 0xb3c0ce81c1007e) (w 0x3af440a828b0e72 0x4140848e390772 0x1cd407981170226 0x6040bb87bf0a3e))) (q (q (w 0x32e208bc6af0e66 0x1b5c2d98733883e 0x32c2548e270e72 0x145c62c8a630cf6) (w 0x35943df47358516 0x1dc640a8a8302ee 0x147c3c3c7d71029 0x227c15680bd0ee2)) (q (w 0x232439a8891022e 0x205208bc28b11ce 0x1efc0bb80e11506 0x250a3b8c1170632) (w 0xc643c3478f880e 0x10468c4787822e 0x123420f80290b66 0x3b2c51684b11c72))))) (q (q (q (q (w 0x2f406880dd1286 0x16cc65c441f8a2e 0x250c51684b10052 0x224420f87868b67) (w 0x45c18c87bf0ee2 0xb3c11c8e94822f 0x38e23b8c28b0982 0x1e1e778811d00c2)) (q (w 0x4143bb87df1c71 0x15bc50c47a78212 0x19a464447c38d5e 0x3bac3578db508e6) (w 0x2a6c3df47c99156 0x1f56295852d1122 0x2a6c44887770971 0xfa41f28dd30f7e))) (q (q (w 0x6142b287d50b2e 0x1c2c33543e587b2 0xfa654d88910eee 0xfa43df808302b9) (w 0x1f2446483e51502 0x3cec1eb83d107b2 0x245a1f2c8ab030a 0x2b7c7ba86610a56)) (q (w 0x444886951b6a 0x22ac0c283e5113e 0x19ae50387a687cb 0x232456b889f1636) (w 0x227a34ac52b03fa 0x232434a856515ae 0x1efa34ac52b03fa 0x4141f48e3915d6)))) (q (q (q (w 0x26444f8b1b0212 0xfa60c286951122 0x4f400a84691939 0x4f608481051c72) (w 0x4f434ac08309b9 0x4f64648a9b0f7e 0x36d477584730cc1 0x61404c889f027a)) (q (w 0x4f645583e507d2 0x22ac6da8adf0cc1 0x15a433584e28cc3 0x1dda335cad7113e) (w 0xec41f784b900c2 0x19ac64484730a62 0x4f444886611192 0x22ac0c283e507d2))) (q (q (w 0x14c411f4117822e 0x38e211fc0e7027b 0xf966758dfd12c6 0x1f2c1f4cd131c71) (w 0x4448895116de 0x61467583e5113e 0x1e72000c11700a2 0x57c0b48911144e)) (q (w 0x153c48285811192 0x3d0c79b831f0a2e 0x205403a82951352 0x22ac08b80511e76) (w 0x198644f80070002 0x19844488b6f1029 0x161a330c11700a2 0x10bc62e466b887a))))))))) (q (q (q (q (q (q (q (q (w 0xaec01e8d5911c2 0x1e9e1f280508e17 0x2d323e4c661022e 0x325c45e8f43078e) (w 0x22d40d681c11596 0x2dbc14a81f503e6 0x1443308f3b00ea 0x4146ca47cb822e)) (q (w 0x150c52047d581a6 0x1f5e1ec810909ba 0x4bc08984ff1431 0x1a2417c813b015a) (w 0xa6415d8f09057a 0x22443eb8e38815b 0x5dc5b787d50f7e 0x2b40d6815f1156))) (q (q (w 0x1f2c1bd83811282 0x408b80511e76 0x640a87c90cc2 0xa52056c54f18f5) (w 0x385c4d0411780ea 0xa7c71c413b8522 0x33dc2a18c788cc3 0x23223e4c8ab02be)) (q (w 0x1f243518967151e 0x22ac28c815f0216 0x31e23e4c1770f7e 0x22ac3e4889f0a9e) (w 0x153c7f347c982be 0x38e23e5c8ab113e 0x1254568866718be 0x1f2444887cb0216)))) (q (q (q (w 0x5dc03a879d0f7e 0x442388150302 0x1f4c24e87d88f93 0x25cc5788e39053e) (w 0x3f023e5c10b12c6 0x2c94070850715d6 0x5a476688910b02 0x33f43df826d0f3a)) (q (w 0x3cec36c85550dfa 0x9b63e5889f1156 0x1ddc0b28c791121 0x1ac57581250f7e) (w 0x153c08381031c72 0x347a3bbc7cb113e 0x3bc471c81d103b6 0x1c24489ff0f7e))) (q (q (w 0x38e23ebc7cb113e 0x224433387df9a9a 0x259c6c5829f0fae 0x211c13688c90eee) (w 0x9b63e488ab0002 0x2d245188c7d1029 0x1dde5a88f3b0dfa 0x1f5e67d87531e85)) (q (w 0x41c0818ceb1c71 0x1f2413680510eee 0x1c52136c001108e 0x3cec26c47159a9a) (w 0x1dde68f800689b3 0x1f2602b804b07dd 0x11cc287802d07ed 0x43471c450f8772))))) (q (q (q (q (w 0x40c71c47fd821e 0x224438a8ef51033 0x35343e5889f0132 0x4423826d030a) (w 0x38a40c586268003 0x1bec13e8d3d01f2 0x15ac252471588fa 0xb642e790369037)) (q (w 0x173e17086b7187a 0x81419882ef1a69 0x20768198eec85df 0x173c23e84d51939) (w 0x208637d80130ba2 0x34f2411c4310c4d 0x3272412c6fb0702 0x194433a482787ae))) (q (q (w 0x14fa414c47d1f3e 0x102c2b48f4f1cbe 0x20ae328899d0802 0x11661e8856908b1) (w 0xdd4115882b0ce5 0x11f437d82e106b2 0xe047f943758d6e 0x20941c8426f84de)) (q (w 0x208448948258df6 0x208637d822b1046 0x1bec1ba826f1049 0x2cd2137c5d10d6e) (w 0x15ac55e86ef0d3a 0x21c21bac6b706b6 0xbbc0dc886b005a 0x2074137822b1042)))) (q (q (q (w 0xdd400985d10d6e 0x1bec38a847d104e 0xd645fb88288457 0x1bec1ba822b06aa) (w 0x11f441387150026 0x9be18c81e68457 0x201a177c2791369 0xdd640483558132)) (q (w 0x3c0368c0b1175 0x11f41ba83b50802 0x279c1f1406d8456 0x3b4c2988ebf0aee) (w 0x1bec200840500da 0x8ac007801308fa 0x12e40168d3680db 0x10161dc80150a56))) (q (q (w 0x10da2dac3d30b69 0x10142da800f19c6 0x2bfc02844058772 0x11f42028c9c8b6b) (w 0x1674279859e880b 0x228404c88928ddf 0x62c07c86268e2b 0xdd437d827d1a7a)) (q (w 0x4115806d080a 0x1f7404c87e080db 0x1ecc04c87b081f3 0x316c04c8df48317) (w 0xe7c21185ae8457 0x104c00d801f05a6 0x1bec1ad8e611afe 0x108e1d083ec880b)))))) (q (q (q (q (q (w 0x12416c4821873e 0xccc50a48258096 0x141c2a186bb11a6 0x205c0c289470b3a) (w 0x1014738847d0df6 0x19440e98d76880b 0x34f431381ff044e 0x209e37d827d1632)) (q (w 0x101603684050001 0x206c1c582050ca1 0x40843f285cd05c2 0x209c7308a808b9b) (w 0x3e7c23e86fb193e 0x2c647cf85cd1e76 0x1bec13e8f3b006e 0x3f6c21140378d6e))) (q (q (w 0xfb2211c10f021a 0x2a0400d801f073e 0x1adc7cf8423051e 0x11f401b87c50847) (w 0x2ae41478a80806f 0x108a2e6c6b7021a 0x1594489442388fa 0x125474884132022)) (q (w 0x101435b8423006e 0xde03680010df6 0x1bec2e882ef0b9d 0x43420144058e46) (w 0x10163918405021e 0x104e44c80991115 0x104c17781ef06e9 0x1bec14f80ab027a)))) (q (q (q (w 0x2d8c63084128157 0x2ac20180550092 0x61456f40ab88fa 0xdd2211c6fb03df) (w 0x173e0298049136e 0xdd413e8cf31db1 0x2ac2e585cf07c6 0x108c200847d0df6)) (q (w 0x1942055c42301f2 0x25f458c82ef0056 0x100437d827d095a 0x7bc05580f906ea) (w 0x1bec0368037080a 0x544278402b8002 0x1b0c2c080fd100a 0x86435d855511a6))) (q (q (w 0x254a01bc51713f6 0x31a4028406d9e42 0x3e63e981de8157 0x77e3f687171b2a) (w 0x32943e48d070789 0x2cdc57182c703be 0xa5c35b810b05be 0x10160d9892283df)) (q (w 0x7bc1ec846b09f5 0x2cdc57182c703be 0xa5c35b810b05be 0x57c2598e0883bf) (w 0x3a6c6528fea83df 0x145c0f785810a86 0x1b24691840503be 0x2cdc16290371462))))) (q (q (q (q (w 0x1adc0858ae31b6e 0x1ec20efc6d9052e 0x47c03a81771bba 0x145c28f893f0242) (w 0x36dc0f785810a0e 0x1b6402881df14a6 0x2e1a0f7c0010056 0x3cec03a81f5035a)) (q (w 0x145c6b2442384fa 0x41c75587670042 0x11ec2c044ad8206 0x294c14b8d230967) (w 0x141c6ee45cf8db2 0x20242e8ca710d9e 0x77c0af81770b9e 0xc9c54987b28ca3))) (q (q (w 0x24cc23d86d48d9f 0xc9c36785d11c12 0x1b6452986bb05f6 0xe241408e088ba3) (w 0x248c0d982e10b9e 0xa5c69184ad0026 0xf1c26688088367 0x6f423a806b07e2)) (q (w 0x4d427c82010a72 0x1c2c15d8b01028a 0x6cc47180df0c06 0x108c32885d11a46) (w 0x3cc083810314a6 0xac00081df03de 0x6ce36c8051052e 0x77e443893d000d)))) (q (q (q (w 0x202c5b78753022e 0x3e438b41ef8fc6 0x11ac1e287c881f3 0xf6465284fb1a0e) (w 0x10146918ef901f2 0x2cdc81b86c91462 0x225435b8c3d1362 0x1f8c14b82c703de)) (q (w 0x3e4211880a81f3 0x7be3f8880a81f3 0x3e21f8c27d199d 0xac00086d90366) (w 0x2ffc69d40f980a2 0x221a0d9c38b12b2 0x7bc0d94423800e 0xd6c6da878d15f6))) (q (q (w 0xa5c3f188ad0d62 0x44c62484b283df 0x150c34d84fd02be 0x30345a88b2f1646) (w 0xc9c14b86f70eba 0x75c0e5832505c2 0x205c0cb8a3104a2 0x7bc0cb8a310396)) (q (w 0x1adc6b288a0832f 0x1fec3e0873d0a3e 0xc9c192819715f6 0x205a0cbc1ef052e) (w 0x3be440b41d798a6 0x287a0f7c7fb05c2 0x12b644980630d56 0x1fec7b2813b102d))))))) (q (q (q (q (q (q (w 0x13f46f5881689fb 0xfc440b41d783ae 0x7bc1628be715fe 0x75c00388a10d6e) (w 0x40158197095a 0x2bec49881b283af 0x1ac41ad86f70f1a 0x407c819703ae)) (q (w 0x3e602882970056 0x10220cbca8109c9 0x146c143402d805a 0x75e24f801e8367) (w 0x56a0f7c67d19a9 0xd6457b415b82fe 0xa1e3fe84ea82ff 0xa1c71c81db1325))) (q (q (w 0x40c0328e3883b7 0xa1e08f81251a26 0x5209ac1350289 0x26521f8c5350a5a) (w 0x4343b0449f88fa 0x139674b87a8895b 0xa5c2ac8b27190d 0x1ec40748bbe89d7)) (q (w 0x13f62748b7881d3 0x39122a2c5451f09 0x183451745cf8632 0x180e68a80508ba3) (w 0xefe00a903f077d 0xfcc2f38f8907e9 0x72611881c88ca3 0x3212036ca7d00d9)))) (q (q (q (w 0x32c44fe80f30382 0x1b3e08284de8d93 0x329c385c1091c71 0x1f1c2b38fd68e47) (w 0x1cf60c185990b3e 0x1c8e3918105194d 0xc9c6fe8aff07d1 0xfa60bb89af01be)) (q (w 0x27a2387c4970e1d 0x1d4e3068c312002 0x2fd23f2cb071679 0x1fee28b860d158a) (w 0x3852402c0e10f49 0x206e28b8bb505f6 0xfc61f88e210741 0xfca413cf511939))) (q (q (w 0x3e8a414c3db160e 0x14c328482b802a 0x175440040538092 0x214418987b28ca3) (w 0x25410f8080905f 0x6c60b40818136 0x14d4710852d012b 0x25600f80948137)) (q (w 0x40f210fcf0b09b9 0x87a418c3dd1e16 0x6c415421f9fa6 0x213617e8f309057) (w 0x704798822f011d 0xa840eb486b8b96 0x21f613d8c8283af 0x36a243fc2590139))))) (q (q (q (q (w 0x3343694881867a 0x403c15640cd862e 0x22ce30690351862 0x87245dc489138d) (w 0x352440a421d866a 0x232e23f847d0f0a 0x6da470c3b91d61 0x15942d741b78442)) (q (w 0x3f442cf859908e6 0xc9e193805091df 0x349a1e1c3c3096d 0x29fa491c12500ca) (w 0x24b63d2878501c2 0x24c628f854314f1 0x1bb4499c3330981 0x2a5c0288689126b))) (q (q (w 0x3cc6dd8b771626 0x251e24a86af09be 0x1aac6988da706c9 0x1bb4499805086cb) (w 0x1192499c6890d56 0x12ec27b86ed0666 0x15e418c8b771892 0x3cc4998dbb026e)) (q (w 0x147c357849509be 0xd5c1928d5888cb 0x312425d84f70dda 0x24cc23280511a62) (w 0x4dc2bc87c5128e 0x1abc26f80f31b76 0xe141f24465892a 0x15e469883651ab2)))) (q (q (q (w 0x12543578dbb026e 0xf5c407436588ca 0x200c1b280511986 0x1abc24a84db0a3e) (w 0xd9623286f7102a 0x14440683191371 0x20541b286ab0d4e 0x147c49884650dee)) (q (w 0x185c3a74365902e 0x31471587070b92 0x1b5c33d86bd017e 0xc6471386d516da) (w 0x10ec54444658516 0x10ee18c84650daa 0xd961b28d891011 0xa8c3c2818107c9))) (q (q (w 0xc7438344f7902a 0x29c07d86d51552 0xb2c168867d0d06 0x30fc1a6880f0386) (w 0xffc10687370e5a 0x15242a984ed0e9e 0x57c520896b0a86 0x1445fe84f70eba)) (q (w 0x1f1440888031682 0x3624404851906d2 0x13de4f689dc814f 0x205c1b280a7100d) (w 0x9e437b8e9c814f 0x1e9440a87c509da 0x1e4038809c84f3 0x5a422d87850502)))))) (q (q (q (q (q (w 0x5dc28b85810afe 0xd9607089be8503 0x16bc14085c9900e 0x9e42a185710ade) (w 0x130213cc7a5102a 0x3af20abc15902ae 0x12545ec8159a07e 0x3a8c47f81050ec2)) (q (w 0x492140c49501c2 0xa8c3c28071083e 0x5dc14088070a2e 0x1e1a140c1770f4e) (w 0x14400b8109083e 0x1e41f280710492 0x15fc151845b0f0a 0x16bc2e481770a2e))) (q (q (w 0xa042a185710ade 0x205c05387a504f2 0x85432e895280f3 0x203467d860d0ea6) (w 0x204440180e11b2e 0x3344a942158ca6 0x1d7440780510792 0x5dc10a88151c16)) (q (w 0x7041a3834d01fa 0x19ec243867f078e 0x15142668df3059a 0x3fc40388f90992) (w 0x204440187f30a9e 0x16c425340cd8f8a 0x8562448add0da2 0x85433e8903059d)))) (q (q (q (w 0x396c0238e01004e 0x11e28b80071176 0x1e9403c80cd1011 0xa1a03cc817014e) (w 0x1e140bd87ff01c2 0x3844fc40a79422 0x3363ff81771d7a 0x147c3d28517100e)) (q (w 0xd6c75342158a0e 0xa7c4b3424998be 0x926124876104f3 0x926124810f0959) (w 0x1ffc0bb810b1de1 0x201a124c7ff0492 0x2ddc7f242819482 0x42c6c589671b86))) (q (q (w 0x150c14084950d62 0x1e940b287a50996 0x15bc2b885ae8503 0x1ffc12482810996) (w 0xa0656780508493 0x92440482151ac9 0x3bc414f8ce4894f 0x12b60bb89670236)) (q (w 0x1ffc72d80bd0f42 0x92425387a51012 0x153c49185808997 0x5dc07084ad1742) (w 0x1e9440482150ffe 0x132c4038249094e 0x202a03cc81700f2 0x85640b80792016))))) (q (q (q (q (w 0x205c2b68bef11b9 0x1e44058099100e 0x202440b86f90b3a 0x85603c880b042a) (w 0x16742cf856d17dd 0x16bc73586688493 0x194c37c8425074a 0x26440486af042a)) (q (w 0x23bc40b80791016 0x202c37c80991012 0x16ba253c81700f2 0x33ec2398469133e) (w 0x16bc5f781fc895b 0x202c40b847308d2 0x854253880700f2 0x85603c880b030a))) (q (q (w 0x2fbc2d785670b31 0x926187824908de 0x1be40c28eeb06ea 0x85440a847d102e) (w 0x202203cc0791016 0xac3ff807915ae 0xacc6d142158ca6 0x167c2d784310856)) (q (w 0x1bec23e86d90dde 0xace0c28079042a 0x854159818515c9 0x155452042158df6) (w 0x145c01b89008567 0x8544058803006f 0x234c03c437580f2 0xd440668a6488df)))) (q (q (q (w 0x1554403850708de 0x33603c82151016 0x57c0b281691259 0x155440380cd0b02) (w 0xdd403c82151016 0xdd647387fe819b 0x54421f84f112a5 0x15fc07e821906a6)) (q (w 0x27ec46986d50b02 0x15543cd85170d76 0x29c46a807882a3 0x1e406688150aaa) (w 0x5945478078814f 0x29e05387a50a3e 0x353477a8b7713f1 0x10fe053880b030a))) (q (q (w 0x205403c8d67101d 0x16bc0248c6088df 0x39ac5588c39184a 0x1e41ec835108de) (w 0x1ffc053880b019a 0x16ba237c495087e 0x23cc0a487610256 0x141c17d87a51d7a)) (q (w 0x18344fd81e704de 0x4f46ce8051101a 0x11bc0c28b7707ca 0x202c066881500f2) (w 0x2b5c03c40a7814e 0x29c404843f0ffe 0xf9605e8d98814f 0x14c43b087a30375)))))))) (q (q (q (q (q (q (q (w 0x16fc4f0802f0c46 0xedc6cf85a507ee 0x33ec68f84ad0d4e 0x10fe1e88dd68377) (w 0x115435983d7043d 0x33ec68f8c270c96 0x87e03c86d9019a 0x1ff40cb849d0ec1)) (q (w 0xe740cbcc9d0f8a 0x112c200840b043e 0x309c2d2864b08aa 0x33ec68f83d70d66) (w 0x87e03c80cd0db2 0x102c22a844b032d 0x40742f1839d0802 0x1adc03c80cd0db2))) (q (q (w 0x1a7c3d6419787ae 0x15540394197832e 0x11be274876a80e7 0x203435385a51b89) (w 0x193a253c60b0c1a 0x194454e44cb867e 0x23322d8c7a509e3 0x17263d288010ca2)) (q (w 0x399a2f1c0a7100d 0x1d8408481230106 0x1440c280d301c6 0x241454d880b1012) (w 0x204440185e302a2 0x4241ec86948107 0x201c3b089051012 0x1e9407080d101ba)))) (q (q (q (w 0x5e44b140838106 0x202c40487a51a52 0x200c0a889051536 0x2d2c4a545e39022) (w 0x20c4004623817a 0x178c02846238c46 0x188c04185b101be 0x37c5a580508107)) (q (w 0x20c03c8801017a 0x16c45d187a48b63 0x20e04180791002 0xc34076c0ed00a1) (w 0x26ca2d8c8010ca2 0x33dc78884dd00ae 0x37c02845e38216 0x188e1868a6281bf))) (q (q (w 0xab214dc29b00a1 0xdcc1198f7f1e8e 0x142c2c0464f86da 0xa246e38fe48d2b) (w 0x3c1402889650ddf 0x143e2878ba10b52 0x1b4c05e8a2b1295 0x143c406861b077a)) (q (w 0xccc12f86390ede 0x120c3c2836d06e6 0x1ffc20a86531022 0x205c37a87a5119a) (w 0x201c1b4865116e6 0x33541078ec4877b 0xeb618483ad06e6 0xe9677586f90749))))) (q (q (q (q (w 0x142241c1091871 0xaf402841a7834e 0xb061608050857b 0x142162c2c500a1) (w 0xc7c02842bf857e 0xc961928050863f 0x142073c0e700a1 0xaec02842c38586)) (q (w 0x34e06980508577 0x14206dc0db00a1 0x3bc02840e381c6 0x143e355805081df) (w 0x14230dc6a900a1 0xa5c02841ad835a 0xcc61528330852f 0x14214cc29900a1))) (q (q (w 0x6bc02843238646 0x6d60da8050835f 0x6fa0dcc1b900a1 0xadc02841bf854a) (w 0x1aa64878050856f 0x142355c9af00a1 0x28cc02846d39352 0x1dae5a880508ebb)) (q (w 0x1423b7cb0900a1 0x28f402847879626 0x237654680508f43 0x142477cb3700a1) (w 0x2c44028490395aa 0x8161528204921f 0x142378c6f100a1 0x242c0284085810a)))) (q (q (q (w 0x248e5f180509217 0x142496cc8700a1 0x360c028493199d6 0x251e6ac80509267) (w 0x142280c50100a1 0x1fb4028494b9bbe 0x218e43180508fdb 0x142281c50300a1)) (q (w 0x35b40284971991e 0x21c6438805092e7 0x1423f7c7ef00a1 0x2e402849799a72) (w 0x241e48380508173 0x1424becd6f00a1 0x37f402847eb8fd6 0x265668d80509303))) (q (q (w 0x354a4cdcc8d00a1 0x1fe4028499d854a 0x268e71f80508ff3 0x1424d4ce3500a1) (w 0x1b9c02849af9762 0x26ce5a180508dcf 0x1423dec7bd00a1 0x1fc402849b59642)) (q (w 0x238e47180508fe3 0x14214ac29500a1 0x374402842918522 0x277671b8050938f) (w 0x1424f0caf500a1 0x3bfc02849e798fe 0x280e691805093f3 0x14203bc07700a1)))))) (q (q (q (q (q (w 0x1e8c0284a159782 0x286e80f80508f47 0x14243cc87900a1 0x1e34028495792ae) (w 0x168e15285a28f1b 0x1422acc55900a1 0xf0402846098c12 0x171e2e380508783)) (q (w 0x14250fc2a514e9 0x7402840d781ae 0xbc615282f0803b 0x288a512ca9100a1) (w 0x77402842a5854a 0x26c64d8805083bb 0x1424d0c9a100a1 0x2b1c0284a239586))) (q (q (w 0x28be5578050944f 0x142518ca9900a1 0x2c4028464d8c9a 0x4ee09d80508163) (w 0x142519d02700a1 0x13ac028406780ce 0x1f5e3eb805089d7 0x142247c48f00a1)) (q (w 0x17b40284405880a 0x3a607480508bdb 0x1423eac7d500a1 0x8fc0284117822e) (w 0x7660ec8050847f 0x1421f4c3e900a1 0x206c02847fb8ff6 0xeac4cb82ae80a3)))) (q (q (q (w 0x124c05280ce9037 0x33e1458a72814b 0x47c09180611465 0x3aac601877a8927) (w 0x1dee0c28aeb1a9a 0x8524cbc99d1a25 0x169443a42159ce2 0xcbc09f870c90eb)) (q (w 0x1b8433c835d0bea 0x4fe37186330c62 0x3aa477b8d5500d9 0x2a0a036c6bb0c1a) (w 0x1f844e387150162 0xf345b6432f830a 0x249a1e6c83b06bb 0x226c70686310ac6))) (q (q (w 0x156c07b46e190ca 0x27ec30988d506a2 0x21941e683050dc2 0x1c5410b86bb030a) (w 0xcbc1458a1f1a1e 0x226c3f088851076 0x17d465e806c81ef 0x2214432889b01ee)) (q (w 0xa2c50f8d0f0e2a 0x1b63f0832f1076 0x3d407d84451c35 0x130436f88d305f6) (w 0x26ac13e83330726 0x1aec036889f0df6 0xa2c50f8d0f0e2a 0x21943f0889b065e))))) (q (q (q (q (w 0x1b6404883b030a 0x341a3834d0e55 0x2d043bd818a81ef 0x124a197c06d110a) (w 0x61419789311d56 0x14dc04a432f80da 0x1d5c4eb43cd8a5e 0x3c8a249c11f05b2)) (q (w 0x197c78e82e71802 0x249c49781e71d52 0xcba29bc6bb0832 0x202232fc8951dea) (w 0x47c09180d52056 0x2254197865f1d56 0x119232fc369130a 0x10ec2bf44658a3e))) (q (q (w 0x1b5430084650a96 0xc6416380030a3e 0x11966a487968877 0x174236fc469205d) (w 0x3bdc76889530752 0xc8c16146e18c1a 0x13e409843238532 0x125435383c289f3)) (q (w 0x136c34f8d808787 0x24c2386c3d70d66 0x12545ec477b830a 0x100e79d84029357) (w 0x34ba4e3cf3b0e2d 0xe8251ac3d91946 0x28f675e80d51e76 0x28d475e80d50805)))) (q (q (q (w 0xec409e892b0d0e 0x2322201c49508e6 0x2c6c00d44739daa 0xfca495c3d909c6) (w 0x28f41cf8d2f022a 0x3af420184950892 0x24aa08acf3b01aa 0x1a1c25b839f0212)) (q (w 0x3af406a8f3b022a 0x211a08ac403092a 0x22da25bc83f1daa 0x3cec1cf447388e6) (w 0x112425c892b8772 0x125408a84bb0d0e 0x2cc28244498806 0x112400f85651432))) (q (q (w 0x12ec34386891d22 0x45624a8403022a 0x22f2201c6bb1dc9 0x112645f88af0efa) (w 0x14ac00f810509c5 0xb200fc1150a62 0x365c016c3ef1cce 0xb250cc495076e)) (q (w 0x442e402d896a 0x12dc75a8472896b 0xe9c79d8a191356 0x112424a8a07097a) (w 0x38e402784590c52 0x286401684bd0772 0x2ac47488a070d6e 0x2a044d584e30ad2))))))) (w 0x125479d80950dbe 0x454298852b0a0e 0x4f803e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107708528),(1,1491011),(2,4021840605965778468868),(3,6980034645),(4,53330676531260),(5,67),(6,1823994134176776196),(10,119860593524869),(13,119860593524871),(14,127008962437172),(15,123709488275603),(16,702641815212294172),(21,123708011634800),(22,36890559827932422359630224124053463186),(24,1099002018432041117),(27,69825498619970),(34,232759024658543935502294417429),(35,29319771931447927266271254),(38,13960249479),(39,131956496589013),(40,3837377684225969913908),(41,1040451373978804359),(46,132504439890055),(49,139649050722388),(51,8892294519962475348020),(54,8301998720050741559382),(57,572015433302425665),(59,761194658420269108),(60,12953387134),(64,515044717463179285298995593348),(65,11275509815),(66,1031417233333706804),(68,122607224619151),(70,88515048603703),(71,76775866424604137023193254),(74,14631420108),(76,15100207189),(77,123709890871453),(80,3099179117818564100100),(81,33854018585804027250196524),(82,28110698524368806665691140),(83,14295769256),(85,959372835784204340),(86,53332152680477),(87,896314743211597958),(88,68009973429063088987619380),(90,97311141568544),(92,125905423982644),(96,5192893614550209641716158561050725),(99,4685945929314257789010),(102,16174817448),(103,382838957366747165),(105,10000425012),(107,86321663098932),(108,117111746961555),(109,117107988783156),(111,10537312308),(113,10000310324),(115,14295408692),(116,7822090597270244720668),(118,117108525670452),(119,117107988668468),(120,2150170652589545835751205056823317),(123,262463237929061735117369688068),(124,106115153920052),(126,67076719624269),(138,123709823836373),(139,1031430428882649140),(148,75564874335441879278264467),(153,9408852908469007302810),(154,547226323740569426758552666252),(156,9445881516150522241184),(157,8449478081103713812532),(158,123709353992340),(159,172882219891462711664189336323312667017269),(167,4501275802401721557015),(168,572015433302581314),(171,29319956421403912176050209),(172,117111814070405),(173,631423777828900811304695251101),(174,1013431975707672733),(183,436899746758762513),(185,508960088569397265),(190,8302034749398522765457),(191,1040437629077045423),(195,9408924951215812640820),(197,1013427578130890780),(198,8448991629664814800917),(199,9408924951217222000800),(200,77078097640790622163222690),(201,869287647956312200),(203,1040449724376080552),(204,61578758774869),(205,15369674915),(209,32038674276312695781498884),(210,1315106069726666756),(211,95119098552372),(214,92919806599220),(215,125905424130100),(217,314470321470447075263718572076),(218,125905692565556),(219,1031432078687051909),(220,125905155432500),(221,8855450582406006882409),(222,1026915284316102788),(223,1026915284114505781),(227,42540285934636425535326247629387743392),(228,144296673280162957671179105701973771821095),(235,74357940935334443680751763),(236,1085494519158644788),(237,8523364136589078970500),(238,596759038729724023150615117876),(239,8486529217780964393047),(240,1035927981531652230),(243,8523710524),(247,59377990410291),(251,30225580753349873957486598),(252,1153061708514320560),(253,18611342099260499994968268333807779889),(254,1148541614803345601),(257,314468810276279067181973127244),(258,103915594154037),(259,35737349365777),(260,6174761020),(261,102266259734690),(265,67074571878445),(266,16175079617),(267,69822679785517),(270,14352044306644888641580),(271,118210453373033),(276,1153061706366836926),(277,8302016735550037934284),(278,15906668685),(282,1108012517094137991),(285,4685941425712012869679),(287,123709353992244),(289,631415919036265032420110344324),(290,77078282337941328869294242),(291,32644686892790379073617996),(292,77380661380305078602498208),(294,869298643609600052),(295,1148541614467727558),(297,113262516625542),(298,122060220784775),(299,1144046262788145295),(302,148380726276937133354443399985792811409452),(308,9408924972108614131874),(310,131956429299824),(311,69826236555293),(315,869296994543485073),(316,1148524020133707923),(320,1098981675117879348),(321,152464114761150224003388928392419770638368),(322,8486322025807276744868),(323,100616052572305),(327,1108009218089869462),(328,1031427681043161140),(329,47832447107091),(330,8449478073406662443060),(331,12282388532),(332,12550823988),(333,12013690932),(337,62128917282833),(338,76775681912126304075489333),(343,454892702778163205),(344,414364154623983636),(345,572010484694515741),(346,105564391596119),(347,103914923008052),(348,35738289086481),(349,103365100077108),(350,1098981675118133300),(351,1098981675118002228),(352,1098976176620339252),(353,9002857882567748780084),(354,1107989974219931700),(356,314470623812604946517932359740),(361,9408924972110761697442),(362,67076987822125),(364,104465886920854),(368,869299743725289634),(370,72846267165479696074121385),(372,8302030241949530955840),(375,1153054009516892333),(376,594282855829226870262306340917),(377,1130507421997170850),(379,954868684588482621),(383,18777495598732707710884520402922766365),(387,4685981959761013784605),(391,9445818456958840709280),(397,62128581353501),(398,782403796863485137507091390469),(399,106115557187636),(400,62126769496081),(401,9002853371271070253108),(402,106115557072948),(403,106115556941876),(405,9371648620262064889941),(406,90713736257586),(407,1013427578131193942),(408,851282595698409525),(420,69826370822199),(426,123709286580311),(427,1148524020670759074),(430,761196301982818357),(432,454899300049502253),(433,123156577378391),(434,14295867549),(435,139650796011693),(442,100066833457249),(444,153825244167971889534059072963844774395908),(446,9408924951217691762848),(455,134154714497157),(458,15369674899),(460,262474421489161483201370275844),(462,1040455773166428295),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,1148541614467702977),(470,35737685041184),(471,1459221259950268420),(478,4888617853996214993860322633719840),(479,8043739796118229385349),(480,8707894651364148551732),(481,8449599697538193727694),(482,1026937276964839556),(485,279808000370424893023302664236),(486,121510330744989),(487,9408970008103478436002),(495,132506520920197),(497,1035945575865442438),(498,81917307691037),(500,118210453282868),(501,572014883949437010),(504,68010231742054406217244806),(508,1148550411634614491),(509,77380661402831324217852123),(510,864791192536801334),(511,15053020595190753755202),(513,38387195144353520189653036),(514,103365703934004),(515,14647097636781151133702),(516,932334193106534532),(518,7248248891),(519,986377388634980484),(520,572024230267854903),(521,1035951623716372582),(524,549501284328996941),(525,1031430430090666036),(526,8187912261),(527,5792948728821296062517),(529,1008922871743643735),(538,572014334059495469),(539,132506252460225),(541,436896996302168093),(543,118211393126535),(544,9408852910117939150934),(545,72543998668459206308331653),(551,633902378359595182179548192902),(553,932352885542494341),(560,4169459613798752854093),(562,8412363878087015276573),(563,831929559901757939104627564577),(566,9445881510652762874046),(567,235236415746797245701980389408),(573,116558702321757),(577,127008023158919),(583,7785390790849267400756),(585,64382937702310064694755478),(591,9445818456957900816520),(592,88517196365909),(594,77380661380303427321823394),(595,1040448623186157677),(598,8855450582408758624361),(601,954848889419841568),(602,16107044928),(604,120960574849172),(607,604179119931864728865178542116),(608,34088551882774),(610,55313890842610679671480414),(613,572017630178107414),(619,675621312328597559),(620,1080989267176636521),(622,122060220711062),(625,123709488226454),(626,6715317457704769298486),(628,6376087612),(629,4990076947060807450377153533083676),(630,77077913330993465621053602),(631,2028404388097684947838993942331398),(632,7084306414812296552477),(634,3579073717151499558941),(635,144297005627753963531376748892962293170180),(636,121508518396059),(637,76775866352537745550262422),(638,240189082487568969585580572701),(640,77378373745313420347080756),(641,990898031430942772),(646,436899197472735261),(647,16443416628),(648,508942495712141344),(650,508960089911697440),(654,508960089374457885),(657,7181353014),(660,6752310062980900307046),(667,38387564232380474408632386),(669,123160135106716),(672,436900846606229533),(674,53332421566486),(675,1416251146015577968656245512340924377781076034),(683,1153054010859282625),(684,74357940782199408342237236),(687,127008023134343),(697,123160269340877),(698,1148544913740849359),(701,132505044287624),(709,53332152950839),(711,508960088569339921),(712,9408969986661927780404),(713,125909182636167),(717,105007722922001),(721,105561304424501),(723,15436906723),(725,14905446628856040955950),(726,4501496501875354517541),(727,119860593524904),(728,959372285021691965),(729,277326377230065114390852894740),(730,103363288014900),(733,508963939276062756),(737,129757741613220),(739,8449626711987856973876),(740,105564391833655),(742,8302003219251651166355),(743,59380137893917),(744,508963939276259396),(746,92369446248509),(750,67103315764164038528655398),(751,1099010815733571789),(752,633902377990552206066352316566),(753,1035949974515802280),(755,130857387475110),(757,118209782268051),(758,959349742952816692),(764,1013422629388877957),(767,140200551833772),(769,1157533419082653748),(770,8523287566048020906046),(771,7248289851),(772,59243416400315122732539956),(775,279807395833728110513388732462),(776,1144031413340717084),(781,16443547700),(785,50581897388052),(786,131957301805228),(787,130307430383788),(796,1751958533525987372),(797,13503584177088541343790),(799,1085494519158989007),(800,9076883578784056729766),(805,9372026984762030350542),(806,117110270623796),(807,17614096554156082120668584334258864148),(808,105564391833661),(812,4685932398172464201781),(814,508966138500735047),(815,963876435411075158),(816,100617327526020),(819,14295416965),(820,77380661402831324217827543),(821,436901396831920160),(842,53332622925856),(852,120960574963764),(853,106113409286196),(863,572010484829003831),(864,9408924972109620846761),(865,69825297096763),(868,571995401465826033167269027893),(869,4021845122763840700453),(870,1148541614736023735),(871,1108007568553951379),(873,869289847180820532),(877,9076667379610442629270),(879,15101280465),(880,18777495633401980466433389290110435372),(883,1148518521434718260),(887,959379432584740917),(888,963868736682508340),(897,1008899235062554720),(898,869299193499615293),(899,1787965337157812228),(900,1031437027898433672),(901,118207634620548),(902,1148544913472413903),(903,1098998719897116820),(904,761198507113644167),(905,232759024621528827622867386372),(906,1144038014773264510),(907,7932829615108083712054),(908,1747451633954234372),(909,3252517),(910,468430992873914404),(911,1040449725517136039),(912,1008926177124515936),(913,1040453574143000708),(914,14352044320389790793794),(915,14499618272979467206722),(916,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(920,14610325736477352624144),(921,4132561619850535206916),(922,4132507568408065663029),(923,3350845),(924,50581561843748),(926,9445881507354093355153),(927,123709353918621),(928,3099395315889445421062),(930,3252551),(931,69219268278169972659003554),(933,14942340130748496445506),(934,14942268070955837972498),(935,14610298737421724516418),(936,14647120165776485146642),(937,7858979570274506940476),(938,89070240841860),(939,11208491143),(940,3318097),(941,1013427578131185728),(942,851275997957562420),(943,7932924201696448471150),(944,92368775725188),(945,9445877012551230136485),(946,1026900988382969956),(947,954863736451006548),(948,864771401797632064),(949,1148524020133707828),(951,117112082825268),(952,17614360195764928077464281604348329988),(953,8275500448898905409603325349347372),(955,1080990365681115221),(957,123708011225140),(958,69826572492892),(959,1035908187637710950),(961,58337681351883070110957725),(963,118211795779636),(966,1148524020133584948),(967,119989023840512291746643974),(973,8523595835),(976,1098976177224319028),(977,120960574447668),(979,14429716532),(982,127008023134391),(983,1008886589873487968),(990,76775866442592142153121844),(993,140202431144086),(995,1153045214430617760),(996,114362363994247),(997,14429905056),(998,140198672515126),(999,92919471177861),(1001,15503909011),(1002,118208842588212),(1003,8855464082210779111476),(1004,8486470663287281696936),(1005,1040457421293019302),(1007,100616052555908),(1010,1108012517094457479),(1011,7121168344774156394517),(1012,8412710707491702571144),(1013,1008923427472744500),(1014,81922609545268),(1015,120960709206068),(1016,74356059200793092361044020),(1017,53332153114679),(1018,77077913371533009093001388),(1019,864791743903596608),(1020,117109331066932),(1021,44734424758331830916784180),(1022,118209782145156),(1026,117109263867932),(1033,572019281391763503),(1036,100615448477828),(1037,454910295165534213),(1038,42540285934636425535326250379173494946),(1039,132506655137927),(1040,936837792733905028),(1041,130307430523052),(1042,104465886683271),(1043,123709689479301),(1044,1108012517094359175),(1045,981900731069595794),(1046,53332622876701),(1047,963875883843239997),(1048,609138741169542763124549402792),(1050,83017490423858),(1051,125908377272456),(1058,9408924951217557569705),(1062,2150187977402386592745276683116550),(1069,9408695262138332397718),(1073,9003038026551904075828),(1075,117108726890629),(1077,42207978933214619937091176740145127430),(1078,69823350874141),(1079,887309742778802308),(1080,1031424930988851252),(1081,47833118335026),(1082,1099005318040682629),(1083,633902378027445676620377243712),(1084,117111142899764),(1085,127005875388551),(1086,9445602263832808628369),(1087,7674566190327542120497),(1088,35737819324448),(1089,1148541615004549255),(1095,14610298739071461736514),(1102,3959857188),(1108,1783483730917580844),(1113,4169432590550647144501),(1117,53332153114692),(1121,4685981960860726730799),(1123,1008924524165496928),(1125,1013424826398285853),(1126,35738154885149),(1127,463924093772251215),(1128,1080990366620786742),(1129,8523595838),(1130,8523595831),(1131,51682885672982),(1132,6383316631413488566420),(1133,59379802611780),(1134,73751559406502079957729332),(1135,13825794191),(1136,8486466161333767291013),(1137,1031430429486587956),(1138,4685981958661636407358),(1139,8523620407),(1140,53332622811168),(1141,1108016365720461478),(1142,130857387319462),(1143,1107986125392363572),(1144,1153061708313116883),(1145,1013430876867518624),(1146,32039153918684608174850087),(1147,69825297047574),(1148,51682885394454),(1149,47832917008437),(1150,1085463728806461576),(1151,1148539965200285846),(1152,8523579452),(1153,1098976176351780916),(1154,69824827531319),(1155,135802303709236),(1156,1098995421160833157),(1157,117112082309172),(1158,495453140528439366),(1159,124805576818740),(1160,140200686117036),(1161,1153054010859307228),(1162,127008962699430),(1163,1148541614937571521),(1164,508967237945262128),(1165,7932847631706153353351),(1166,468430991934496847),(1167,9408924972110761820336),(1168,8338793068526037368886),(1169,7859114711802325475380),(1170,127008023134358),(1171,8523726942),(1172,69822218338743175975985174),(1173,117111210000518),(1174,959348643239198748),(1175,8523726910),(1176,10738507828),(1177,1031427680103465012),(1178,633902378359595177770830176278),(1179,69825297129527),(1180,125908847091925),(1181,1148541614467235975),(1182,1035953273654026336),(1183,81919253839900),(1184,869296994543542434),(1185,30240126828564),(1186,9445818439364976648352),(1187,9002898420460879396916),(1188,105015239254048),(1189,118207835955252),(1190,819737051435286580),(1191,1143996227424780340),(1192,1080945831702069300),(1193,262470492037476332793191841836),(1194,968374537145360519),(1195,117110606028852),(1196,9445818439365111021737),(1197,968383332164452484),(1198,123705862881296),(1199,1107986125593690175),(1200,1040453574143393942),(1201,14429716615),(1202,1148522370866495638),(1203,1148524020133937302),(1204,51682885427238),(1205,53332018831392),(1206,17614238560735380151424580822902341649),(1207,572019281996005438),(1208,118211795263540),(1209,1031424931324395572),(1210,13758939272),(1211,105015844151461),(1212,1031427681311596596),(1213,53332488675393),(1214,66498779337645338905329716),(1215,1148522920622260386),(1216,118208238608436),(1217,954851638131720256),(1218,963858837386477632),(1219,1085473624411111560),(1220,88521222914112),(1221,62128917241873),(1222,114362498449541),(1223,1013427024684040328),(1224,125908041703560),(1225,116010759012502),(1226,8412674662199995695156),(1227,954851092402855989),(1228,1144019321397624999),(1229,7859209280796557885492),(1230,954848892909838389),(1231,125909182669013),(1232,8449478073406931091508),(1233,959367337286344756),(1234,9445881521099398504638),(1235,1098995421160743045),(1236,125906363392052),(1237,140202162692303),(1238,8855301951524280041616),(1239,77077322904563872234111028),(1240,968374536339898420),(1241,666594874036551732),(1242,633902377621486702609304911924),(1243,1085473624411127944),(1244,62129185718332),(1245,67076719345693),(1246,74357940935342691024519315),(1247,117111746961556),(1248,87970997764241),(1249,10738647185),(1250,14832607354),(1251,968354193227153462),(1252,97311141625911),(1253,571992890495352870),(1254,9126993941),(1255,87971467427973),(1256,130857387704535),(1257,14295523380),(1258,122060220833975),(1259,959380530956247174),(1260,69823350833184),(1261,69825498456112),(1262,77380661164101506740518964),(1263,144296838723723621971026709771024144056324),(1264,72846082535909921343668276),(1265,135254360244371),(1266,32989040255012),(1267,783716505988866100),(1268,508963939275997220),(1269,5172618633494152180603390147264674),(1270,3837386691972967055367),(1271,725165859253502016),(1272,34088551882790),(1273,105014636109975),(1274,468429892288651341),(1275,53332622835777),(1276,125909249073204),(1277,8523710556),(1278,571992890495377446),(1279,436895898602479645),(1280,17614238560735380151424584671998345233),(1281,117110606282804),(1282,1080989267109191734),(1283,134705074331846),(1284,1153054011731607725),(1285,9445818464106672947404),(1286,1148555905367113890),(1287,67077793128493),(1288,62128917299217),(1289,9445818464106672685228),(1290,9002812794887784079412),(1291,74357940935341591244529842),(1293,990909030104334388),(1294,81919790981188),(1295,7896161312436369399858),(1296,1040433780048076967),(1297,137999716352052),(1298,123709756710964),(1299,116009483796532),(1300,105563585749045),(1301,67623992074260),(1302,59379802611732),(1303,9076694401207132921908),(1304,117107183362100),(1305,963852242866847796),(1307,6174695484),(1308,50583239688252),(1309,382843355278901268),(1312,436900846605959197),(1313,262463237633904823839481896966),(1314,572010484829167686),(1315,32989308690452),(1316,1040437078246555702),(1317,47833118335014),(1318,6715317457704702353462),(1319,30240126844950),(1320,1098995421160382485),(1321,139652338819167),(1322,1031448573777313925),(1323,391851654649405462),(1324,67077793423452),(1325,103908211294240),(1326,1108003719926767639),(1327,9408924972109620846768),(1328,123160135065756),(1329,50581561843732),(1331,1107986123713929267),(1333,936835043887792261),(1334,87970863448087),(1335,35737819324454),(1336,572010485164728352),(1339,8855446084306689687696),(1340,53332622934045),(1341,1108007568553975958),(1342,67077793030189),(1344,981902929958592674),(1345,11342708884),(1346,92919471177873),(1347,1008885487811174433),(1349,53332622934081),(1351,69825498677280),(1354,35737685065760),(1357,46732935602205),(1358,69824693108765),(1359,67075913981981),(1360,1153054011731583152),(1361,495453140528291910),(1362,47834460299284),(1363,572024230469492830),(1364,46734747344916),(1365,9372026958920956649616),(1366,77077544251979209758785698),(1369,62129185398829),(1370,1108009218089869510),(1372,118210789040275),(1375,869298643609600157),(1376,495453140528439334),(1380,314470321470415540720478142508),(1382,8523422699328428482695),(1384,118211795378312),(1385,572019281996062758),(1387,8523538487),(1388,56631627399206),(1390,67076048461901),(1391,1153045213960839328),(1394,9445818456958974943392),(1395,9445746396066401747101),(1397,10738704517),(1398,67077793423420),(1399,609136323133165828765366542398),(1400,10738647173),(1403,1040435979809603759),(1404,1153054011127603376),(1405,1148524020133937318),(1406,9445881521098123124919),(1408,125355601207437),(1409,8855473099851636269140),(1410,8523538494),(1413,9002970490146122342452),(1414,240188176235980160128348815392),(1418,77380661420849018577494191),(1422,1148541614467629206),(1423,60480052568102),(1426,117110941655190),(1429,1080963973643952151),(1430,1144019871287713966),(1432,59379332644893),(1433,4021845122213212553269),(1436,117661972627560),(1439,1148541614467727510),(1440,5704687645),(1442,15089914069593136472110),(1443,1157548814124613768),(1445,35737819324436),(1447,8523538497),(1451,132506252263560),(1452,1153045214429700129),(1453,46734747541533),(1454,9445881518900173586611),(1455,9408911456361728368806),(1457,1085494518889906311),(1458,819740898450972726),(1459,140202833797267),(1460,1035913683047817277),(1461,77380661402821421431185430),(1462,32989040254996),(1464,9408663734191759048854),(1465,69823350931488),(1466,292763116058705949),(1467,117109263868038),(1469,9445881516151260635312),(1470,14942340133497879494722),(1472,139650191073343),(1473,47833118335029),(1474,508942496181780497),(1475,824247802385203332),(1476,21103786620225480808157291788160581676),(1478,1144046262049292393),(1479,1080989267109158966),(1480,1080989269122424916),(1481,131956831232101),(1484,122407539720160235898421252),(1486,77077913371531361771659426),(1487,69825498677277),(1488,100616589467780),(1489,4362526749),(1491,35737819324445),(1492,47832917008403),(1493,8486533715877933662341),(1494,633902378359595187678180262094),(1495,262470492258846274375257702404),(1497,486445941139406884),(1499,134702926586022),(1500,59380540940356),(1502,123314603042287727034376258),(1505,53332488708128),(1506,53332421115933),(1507,62129588469808),(1508,490942942623146004),(1509,77078097884006443927306402),(1510,130857387614374),(1511,53332421550148),(1512,53332421550112),(1513,1026918033095172228),(1514,69826371133495),(1515,936862535100989575),(1516,140202162667727),(1517,572019281996062790),(1518,981897982156210240),(1520,7121298999746992775313),(1522,125908847075538),(1524,62129185767492),(1525,62129655554115),(1526,53332018855968),(1527,1013431426489106600),(1528,69826572492860),(1530,4169432590551452655652),(1531,1085473625552068770),(1532,876636),(1533,6174548027),(1534,6174498845),(1535,9408924972108614082722),(1536,69827176046639),(1539,277330608654923736974124138512),(1540,127008492937426),(1543,30239858483222),(1544,1107986124788383891),(1545,57181383336013),(1546,74357129229002821289697363),(1548,59380540940324),(1549,3837386691975785865248),(1552,468429892825489444),(1554,123709689569415),(1555,130857387729111),(1556,1148550411634622679),(1557,1040449725718257799),(1558,57181383041069),(1559,69823350923296),(1561,108312969494662),(1562,4362559520),(1563,77078245412924138787963070),(1564,127008023158934),(1567,9408924972110560551080),(1568,32040223973969267557703684),(1569,118207567093831),(1570,4362461201),(1571,98531513050719486512644174),(1572,73752740119739232385466516),(1573,6198754589239519977489),(1574,117108727062664),(1575,5704917069),(1578,1153054009718079597),(1579,1148552611329007782),(1580,67076719550524),(1581,981902380337037398),(1585,13540410107939457957927),(1587,106113677393948),(1589,1026937276561793160),(1590,127008492937429),(1591,34156176199688194714189870),(1592,127008023117960),(1593,47832447229990),(1594,1108018014988132518),(1595,508963939276161072),(1596,53332622876704),(1597,53332622442525),(1605,1010193228122421060965390368800),(1609,7248552027),(1610,62126769414176),(1611,1026937276561686660),(1612,74357461319984127709347974),(1613,8855446074960102162568),(1614,13960265861),(1615,1026937277233332422),(1616,1040449722496647302),(1618,122060220588167),(1619,8523395679379461947524),(1620,68916594074382001775902852),(1621,1148550411433287887),(1623,1144046262788169902),(1624,571992890495377430),(1625,35737819299862),(1630,6778691661),(1631,463904850171019311),(1632,463906499438460975),(1633,34155954847759911646306333),(1634,468430992672694351),(1635,53331683303456),(1636,53332622893141),(1637,15905554492),(1638,140202431144134),(1640,9408947495606859612358),(1641,633902378359595160180791853078),(1642,67077457584181),(1643,14905446628856175190060),(1646,116009349562505),(1647,69826572509278),(1648,123615875171906914477318165),(1649,1035950524204638342),(1650,92368775749764),(1651,792729753027379335),(1652,1108003718115508390),(1655,508963939276062780),(1656,118209782218900),(1658,4169432590549506334773),(1659,122060220809399),(1660,53332153090070),(1661,131956697530473),(1662,8523620381),(1665,118210789040294),(1666,4169450606599229276177),(1667,139653010940109),(1668,572019281996030017),(1669,1008892638194090080),(1673,10738630791),(1675,108864805601361),(1679,131956831748201),(1680,53332488675408),(1682,860288146155643045),(1684,92369514045574),(1685,53332153073729),(1687,1108003720128938134),(1689,1080995317645303982),(1690,74357424264358147099312296),(1691,132506252247176),(1694,1153054011597529264),(1695,1148550411231936732),(1696,1148550411634614448),(1697,508966138433806372),(1698,53332421566496),(1699,50581897322528),(1700,62126769283089),(1701,1144032512986611838),(1702,12282232967),(1703,117107988676675),(1704,35737685082148),(1707,6510256195),(1709,90719708946482),(1710,35737819283488),(1712,83017289097266),(1713,16040058974),(1714,53332488675357),(1715,69826572509246),(1716,906210194052755325548975734854),(1717,292768064196575261),(1720,83017490423861),(1721,13221675141),(1722,1148538315932745878),(1725,1085491220154384541),(1726,69824693149725),(1727,9445881516150522241214),(1728,140203236540623),(1730,9408965510005369061569),(1732,6510272541),(1733,1148524020133838998),(1734,292763116192899092),(1735,382841706011574301),(1736,382841706145816605),(1737,17614380564842423958690922368594124804),(1738,11342626964),(1739,125908377288852),(1740,30240126771220),(1741,32040223861371028388487172),(1742,125908511531156),(1744,129757741752484),(1746,1108003719927685270),(1747,1098995421161300116),(1748,35738289086496),(1749,53330676473909),(1750,1076417492459208774),(1751,123705595445396),(1752,105016045478050),(1753,102266125434927),(1754,1157565304919687264),(1755,12953239697),(1757,1108007568553951367),(1758,122608030015634),(1759,391858251249393671),(1760,53330676473904),(1761,1108003719927357575),(1764,127007553347720),(1765,549493036112338997),(1767,436884902144081949),(1769,109412145668232),(1770,53332153114689),(1772,4058752127208773836847),(1773,125908847075476),(1776,123314603042289926527393858),(1777,508942496047562769),(1778,123708817047688),(1779,127008761110663),(1780,77380144812914873328042183),(1782,571992890830938160),(1787,123705863176220),(1788,86321663098964),(1789,1144046262788145329),(1791,1040435979809603750),(1792,47834460635158),(1793,4169432591651031146543),(1794,123708011348104),(1796,85771571437601),(1797,1148550411634393254),(1800,1040453574143418566),(1801,69825162911797),(1802,53332018757692),(1804,1031439227391869092),(1805,20272877106370138091793196425368715270),(1807,69825498357789),(1809,729663413110751364),(1810,132504910069896),(1811,50581092057133),(1814,539061437393782748522743209248337298997254),(1816,8818336396986193051784),(1820,9798992004),(1822,69825498677313),(1824,4362584093),(1825,1148541614467629239),(1828,8892344050210917433480),(1831,118209782218887),(1833,69826572509271),(1834,1004372544080191591),(1835,1153045212618539184),(1836,215421516141055859897210675204),(1837,53332153114644),(1838,8264965586775809491040),(1841,67076383842349),(1842,122060220457095),(1843,122060220211335),(1844,572024227046481959),(1845,127008694296791),(1846,132505447014536),(1847,3763487110841554223108),(1849,2576128491062752248309297510203436),(1850,15503482966),(1851,30830043577577798159613956),(1852,1035953270835454006),(1853,1144037465621504206),(1854,8523620417),(1855,262463237744553761983627837444),(1856,123160135106767),(1857,132506520756388),(1858,98412129689655),(1859,8523595841),(1860,1071983717189468310),(1861,1071983720276615337),(1862,761198506106298407),(1863,2150158272886700134584118252052486),(1864,1108009217821393103),(1867,53332622712861),(1868,572013781216305199),(1869,122060220588179),(1870,9445881489758954471581),(1871,1153045214430625985),(1872,42374132432687432042625728914939805858),(1873,999917325514866823),(1874,631423777164660360175984369734),(1876,4686022496006420889679),(1877,100615448461398),(1879,9445602257236074447005),(1880,1035945575193837702),(1881,46733271146525),(1883,130302598054029),(1884,59379802447925),(1885,53332622876737),(1886,14765695109),(1888,1022421581635739802),(1889,1035927981732978822),(1891,1099008066820259877),(1892,87970997739655),(1893,53332018872340),(1894,572010484829167648),(1895,1144031961619898430),(1896,262471398990104467996261335084),(1898,62129320009796),(1902,4169450606599229415441),(1903,10738622600),(1904,9371648620261259255829),(1905,508960090381090833),(1907,436895898468089885),(1908,55313042229327946379411543),(1909,1148541614467711169),(1911,132506654990502),(1912,87971467542661),(1913,107761266991175),(1914,123709353894021),(1917,756683909819277361),(1918,103912372346909),(1920,118209782218888),(1923,572008833883758630),(1926,35738289086512),(1929,35738154827793),(1932,1080989267780247616),(1933,1013431976714281105),(1936,7248240693),(1938,508942496182009901),(1939,1080989269927731296),(1940,77077544414110445611589794),(1942,1143967637505220663),(1943,743156067903250492),(1944,32040297616812779986280454),(1946,14905541226988472623148),(1947,1040437629278322857),(1948,743140671451734045),(1949,163),(1950,130857387548838),(1951,126459139391593),(1953,131956832239721),(1954,2576128490155799620174094575067180),(1956,1153045214430208095),(1957,122105677222655503794348064),(1958,123709958094993),(1959,1153045214430683343),(1962,6715317451105015078933),(1964,8486204891529061244949),(1966,15089945617330784911409),(1967,91815059922999),(1968,1099004218328096973),(1970,1144040764491153513),(1972,1026906483994714140),(1973,124809201172684),(1974,1080989265364328476),(1979,7637744768020833730696),(1980,135252212474006),(1982,127008962683049),(1984,423386197420032007),(1985,75566055071188231870718099),(1987,1008923424519667808),(1988,1076480171736342663),(1990,454892702778236933),(1991,17614339982688731633137788339647512615),(1992,132504104542374),(1993,116011228913830),(1994,73752334192277772777603220),(1995,51682885550135),(1997,132505044304008),(2000,1153045214564942029),(2002,122106193731488467680346156),(2004,1144000075715584033),(2007,103912372183072),(2008,4169432591651232735311),(2010,120960574849181),(2011,119860794556561),(2012,572019281995980887),(2013,66498779216027807061704836),(2014,963870386218524806),(2015,125908377272489),(2017,270246217769000979),(2018,1035953271506542656),(2019,1080990364875956252),(2020,1080990367291875392),(2021,132505782591621),(2022,8486321985118030757917),(2023,69827176570927),(2028,69822679785494),(2035,53332622417937),(2039,963875880353570880),(2043,77379554359468629844836509),(2045,2150158270771006118244577152737324),(2047,1013431426018992285),(2049,119687788505281716136804385),(2050,50583239294995),(2051,50583239565331),(2052,50583239622676),(2054,9445746396066402181280),(2056,1013431426489106595),(2060,122602056810528),(2061,9445602263833949544608),(2062,76775866424604137023455430),(2069,963863238788849750),(2070,382843356084346909),(2072,35737819324452),(2075,74356059173766546995822742),(2076,9371914378822118522934),(2079,995412629462950021),(2080,1013427027972497541),(2081,69823350833169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125401689090811 0x95479d83d1140e 0x11f400f81150ad2 0x54410402d809e) (w 0x11f4016801b2022 0x14ac298801f009e 0x2b5c4424015822a 0xf1c6d688f0803f)) (q (w 0x1bd42b58b1d167e 0x13e418901c805b 0x17445fe80290345 0x1bca08ac60d1766) (w 0x1fa0d1c6e906fe 0x6041928eb70782 0xaec01f890f02ee 0x6e4498806b0776))) (q (q (w 0x1b142b786e88813 0x192c61344498d5e 0x33dc085848e88b3 0x1a1c34b82c088e7) (w 0x28b45e485b2896f 0x2a047cd8bdc897b 0xde42e845b38fa2 0x1a5e14b87d886f3)) (q (w 0x1f464048067113d 0x80419481350299 0x102c29f87c6826b 0x109448b414d8802) (w 0x472194c56b1dd6 0x1f23e3c0610212 0xcbc44a47d9806a 0x1daa410c4a30a2e)))) (q (q (q (w 0x141c5ac476b9d56 0x87610e87189063 0x26065800913ca 0xf2a38cc16b0b0d) (w 0x67415848f1986a 0xc340c68e149213 0x287a0c6c5170c46 0x2a0c40449178516)) (q (w 0x3846cc87b2940f 0x286650380bd01ce 0x2024138902b03d5 0x3440ce89f10382) (w 0x244419989171286 0x245e50c8a07017a 0x34c404902b0da5 0x245e4888a07122e))) (q (q (w 0x1f8417d835d0499 0x8f412089f0940f 0x227c41082a29433 0x2a0c6ad8da0946b) (w 0x28f451a8884947b 0x3414305860d112e 0x225a51ac89f0516 0x118c51a897918ee)) (q (w 0x9ec4a088950f26 0xe341c486f904b2 0x245c1be889f140e 0x40224bcc8a10fc2) (w 0x221444b89b3017a 0xc9c3f5811708f6 0xd7444a82fb0fc2 0xe441c486f905f6))))) (q (q (q (q (w 0xdf444f897904ce 0x1e4a1aec8a1122e 0x293c15181c10326 0x225420f811f01e6) (w 0x22141978a1f1042 0x1d408b8f7d0516 0x17cc2fa8899112e 0x1f841be889f06ba)) (q (w 0x64e40488a1122e 0xdc21aec9331011 0xa2419e82cb1d1a 0xa4402f82bd1076) (w 0x58c519861b035e 0x20241ae80df0f66 0xa6c15f42cb85f6 0xdf606f812486bb))) (q (q (w 0x58c08d80df0f65 0xb2c1b9441f82be 0xb2e05c902b083e 0x6bc165825903e9) (w 0x442165c0b92056 0xb2c3888a3310e2 0x20240d780b92056 0x1f8408b88088173)) (q (w 0x9a205cc0b910a2 0x406432f42698fc2 0x1b141778c5a8597 0x7e41658afd10ee) (w 0x1bdc3f083810a3e 0x1ecc0af889f0cbe 0x2072165c85102ee 0x1ac413482cb12b2)))) (q (q (q (w 0x214444f86f706b6 0x63c0e342cb8fc2 0xd6c35882690596 0x227c42886f70fc2) (w 0x20ec36c8192831f 0x9a630585ce838f 0x19c13e86f716f6 0x3de07a80f68597)) (q (w 0x261437b82690cdd 0x19c13e81770f66 0xbec4f2426990a2 0xa14488819d12b2) (w 0x19c13e86f705ca 0x5dc3d982cb1076 0x7047c84067838e 0x19140338897163e))) (q (q (w 0xb2c44c82690c52 0x26140bb87b31012 0x227c428818f038e 0x63e0708d9680cf) (w 0x1e942c0854b09f9 0x71e404880b0ca2 0x20da134c3190f51 0xa161ca819b19ba)) (q (w 0x298a165c4250a79 0x1e94172c3190a3e 0x111c415441f9016 0x1a9c2df83f3084e) (w 0x337424b869f076e 0xa1614283950336 0x14c46128bd70129 0x1845f283b7133e)))))) (q (q (q (q (q (w 0xa141c783951c72 0x2f420f44478d4e 0x48c04881f2883f 0x109402a8057090a) (w 0x107c7df83f314c2 0x111c0308d970ede 0x1a9c1c783951c72 0xedc142818f17ca)) (q (w 0xfb403083a0883f 0x5b444043a187ee 0x1ed43ca8853107a 0x16fe704858689fb) (w 0x1dbc3a38f9109fa 0x11f422d8507031e 0x1a9c1c783a10902 0xa145f2819b072a))) (q (q (w 0x107c1f983d900ae 0x202a27ec3b700c2 0x141c0c784fd0b7e 0x120423e8be508b6) (w 0xe54353838f0742 0xedc142841f0336 0x13f4207853c89fb 0x107c1d0842508fa)) (q (w 0xa140c78be5071e 0xedc353819b072a 0x126424b882a831f 0xa1614d86a48337) (w 0xe5630f81b50b85 0x18a1d0cccb0b85 0x103e199897f1d9e 0x1baa20fc0db0581)))) (q (q (q (w 0x36c71c442592fe 0x131a24bcd9d12e2 0x152c31683c91546 0x5c440181c6898f) (w 0x71e40588010f4a 0x13f62bc81370a3e 0x14da2dfc28912c9 0x63c79f462d98de)) (q (w 0x1c4605388008d4b 0x39402d80870101 0x1f144eb818301c2 0x49402dc4710802) (w 0x1e42e440818306 0x21e5d087ff15ae 0x20240408065023e 0x16e0c1805b002a))) (q (q (w 0xccc3ff8ba10925 0x205c5358b0515ae 0x16c0be856d08ae 0x5440487c50306) (w 0x1bd46bf405b88e2 0x149c2898f448103 0xccc04088171202 0x81c1b6881504be)) (q (w 0x20043288d4902da 0x1e9421c88031022 0x16e02d8785014e 0x15b40bc86df0b2d) (w 0x14cc05382b5102e 0x102c00a880900b6 0x5f605382b480b7 0x33ec25683b70099))))) (q (q (q (q (w 0x5f4404404d8376 0x3841de417d802a 0x34fc2b385af027a 0x205c37a824902be) (w 0x128c053880102fa 0x3bea0bec05b17de 0x4f42d883730e7a 0x2fbc2b3858d012a)) (q (w 0x20040be881500b6 0x1e120ddc15f014e 0x5e47a687a51896 0x12ec67a850e840f) (w 0x376c0cd83a7101a 0x20045f7813d0972 0x6ec1034249814e 0x2054053880117de))) (q (q (w 0x216a0ddc05b02fa 0x39c04387c90dde 0x1ffc39f8ebd16ee 0x159c04a80830762) (w 0x6ec2cf85970dca 0x13412485b117de 0x29c02d817d102a 0x203a041c0151012)) (q (w 0x1654253854319be 0x20c40b86ff03ce 0x13412485b117de 0x29c02d817d102a) (w 0x20c46588048107 0x16c05388010492 0x1360be804d102a 0x3cc202dc6a71019)))) (q (q (q (w 0x1cc40b40838082 0x1e84401881116e2 0x13440580e70a1e 0x21e3ff82970f8a) (w 0x153c54584bf0991 0x2e844d4880d1e7e 0x248c57b808701e6 0x6741b484fd0f4a)) (q (w 0x143c14b87a1081e 0x202c3ff864d01ce 0x128c3e284c3009a 0x1aec4dd87a4810f) (w 0x21c40080790156 0x1ffc14b8a0305f6 0x1e2043c04d1016 0x134405880111ce))) (q (q (w 0x202c043858b010e 0x11741324087809a 0x8cc397895308be 0x23a434a8c350c72) (w 0x34ac1d68a9506da 0x1c442a7830d02d6 0x13440588031022 0x25b41324087810e)) (q (w 0x150c30686170b06 0x1c6c39789d5034a 0xd0445486390ffe 0x20446e78373119a) (w 0x147c04388091006 0x314026880b02e2 0xc3417287391c4e 0x5f6026880b0a3e))))))) (q (q (q (q (q (q (w 0x5f20d2cc390d49 0x2ff436a867d0d7a 0x134405851f1d72 0x5f603c8801061a) (w 0x15c42b789bf0b5d 0xdb419e87ff19ee 0x13440580e102d6 0x1e940438809092a)) (q (w 0x1e4400830d02fa 0x15543cd417d902e 0x12ec365805a8377 0xab42838025014a) (w 0x1034146889d0daa 0x1aec24a84a3060a 0x1e9407080871012 0x134405817d1c3e))) (q (q (w 0x68405286ca80b7 0x42c0d240a58556 0xa2c15387ff0b72 0xe9c25180a50d02) (w 0x12ec353880d0972 0x1e9407084950a0e 0x203a052c0871012 0x150c4938ac90f5a)) (q (w 0x2945b687ff19ee 0x16c40181e70c32 0x1a9c406850b0a36 0x38424a85070976) (w 0x202c0be8e1f0f4a 0x16e0438809009a 0x16e02d830d0e21 0x20040bb8cf106e9)))) (q (q (q (w 0x38402d86d5061a 0x1e9435d80871012 0x134405817d1c3e 0x1a5c08584ea80b7) (w 0x29628784950d6e 0x5f635788e7102d 0x424082890b0ec1 0x6960438809092a)) (q (w 0x1ffc0d2817d1b49 0x4dc38785af014a 0x39c6d3804d1016 0x143c0438809092a) (w 0x20d43ff40a580b6 0x19f440b89d511fe 0x312436a890109e6 0x1fbc40080a50ca2))) (q (q (w 0x16c2878b0b01ce 0x202424a804d1016 0x3a5a026c0a7010e 0x1af42c384f5087a) (w 0x200202dc51f0daa 0x2044039408780e6 0x33440a40a59006 0x29e743880119be)) (q (w 0x29c03c8ebb1001 0x3e820bec04d100e 0x15ac48941a58ad6 0x19a47a785ae840f) (w 0x1abc2e581a5040e 0x81e2b58f4c834b 0x20043d28d490f0a 0x254c76882088493))))) (q (q (q (q (w 0x139c0b388f08413 0x184c40a88030dbe 0x116c48c86630c2a 0x81c2cb87851df6) (w 0x205468f824902f2 0x20042e581a50dea 0x29c40b856b00f2 0x2022053c17d1016)) (q (w 0x202c05381a58132 0x29e026880702fa 0x27920bec3431025 0x358c6134207841e) (w 0x195436e424980f2 0x264405851713f6 0x1aec12488091672 0x201c0668079102a))) (q (q (w 0x1147654249809a 0x202c27e818d1176 0x201c40484890132 0x1732022c801009a) (w 0xfb43b08c990766 0x39ac36f88270fca 0xf5c35985a50f8a 0x5c55c8c98854f)) (q (w 0x386424242b58d66 0x3edc2258fcb005e 0xdd61dd8c9d07e6 0x1d844148f890fc9) (w 0x1acc2d282b506ea 0xad615383d7184e 0x29c4078249008a 0x35d44f98c3686eb)))) (q (q (q (w 0x1cc40b856f0d8a 0xf5c153880b06ea 0x9244008045122a 0x200c40880a7101e) (w 0x150c24d84da808b 0x11415a83d70d66 0x202c2a18d7a814f 0x201c29287a50a2e)) (q (w 0x158c02242b5809a 0xdd47e78e7286eb 0x18ac29b8d670c2a 0x200c40882b5102a) (w 0x203c0268807008a 0xffa15ac6bb014e 0x1cb41bac55b0ac6 0x10646b382e706a6))) (q (q (w 0x86440188110c56 0x8664fd86bb0daa 0x19c43c282592085 0x24bc23e86291e36) (w 0x150c2aa83451016 0x33432880cd1002 0x27ec3058219102a 0x11435d82b50daa)) (q (w 0x194210cc0a7101e 0x165c0af8b7302f2 0x150c2aa880b08fa 0x20040538d1f008a) (w 0x2a02053c219043e 0xbc1f983f71ec2 0x126c34f868d0b8a 0x137210cc7c50776)))))) (q (q (q (q (q (w 0x8641d183d90212 0x1142a187c5093a 0xb0c35089f88433 0x16bc36285050282) (w 0x186c0dc860900f6 0x13041dd80450a86 0x1ac0798bd901ba 0x36ec47f81050ec2)) (q (w 0x33dc3ff833d0d5e 0x1e440080450a86 0x1ae10c80a7102e 0xb3417d82890585) (w 0x186c0dc80e306da 0x1ac3d281631ad6 0x1d8467b87ff067a 0x36ec03c8801020a))) (q (q (w 0x86447f80f30d5e 0x1142a180a7102e 0x1ee0b5828280d7 0x2024022809906c5) (w 0x116026880700d6 0x1ae2ff87fd0bc1 0x10e4f880430981 0x188c1458e270011)) (q (w 0x154c03d4009861a 0xcfc6e7407b8a92 0x15e429d8044814f 0x9741234141809a) (w 0x351c5fd85491b82 0x204421e857d12d6 0x11428385a91006 0x141c545804d100e)))) (q (q (q (w 0x141c38c87ff008a 0x150c54541b9808a 0x11ba10cc0450a0e 0x1604401843d061a) (w 0x5ac02285070b0e 0xf042e3806a848f 0x14e434c84310856 0x1ac438083fb175a)) (q (w 0x34d2035ce81003a 0x7414b86b10bfe 0x97650e82c2803b 0x741ca81b5074e) (w 0x1dcc396822f0eba 0x351c5fd806b0ca6 0x91c30d829712d6 0x5ac2c08587087a))) (q (q (w 0x200c3e288110432 0x15e402285070b52 0x201c052881706d2 0x760dc8141009a) (w 0x141c00e897b1011 0x395460a401d808a 0x1ffa035c62b0cf6 0x2f40bb8cf117aa)) (q (w 0x1ac4ff84ab0f4a 0x205402285070c56 0x1344038079019a 0x1ae00e8801043e) (w 0x309c1eb8197009d 0x1e436c80cd0b4a 0xfa45cf87a4809f 0x141c027880f00d6))))) (q (q (q (q (w 0x744008079008a 0x1ffc3158bd4809f 0x13c35986b7101e 0x202403c80cd102a) (w 0x1dda027c01d1002 0x1e4027854d0492 0x201c00e8801019a 0x1341aa401d809a)) (q (w 0x16ba027c01d1016 0x202c02285350a5a 0x16243e5406b803a 0x202c15380450bc6) (w 0x2960278809003a 0x29605285c90ffd 0x4143b083bb1319 0x1e9a0a0c46909c6))) (q (q (w 0x1e9405281851682 0x13c404804d100e 0x502052c01d1016 0x14d4296806b1502) (w 0x13c4048593014a 0x1f14022801d1016 0x4145758760803b 0x5e4694811f02f2)) (q (w 0x1d82022c17912c6 0x13e3e98aeb12c6 0x1a7c7b584750e3d 0x33347058c290ae2) (w 0x21a035c3d7187e 0x202c4018811019a 0x183432e4087808a 0x18ac5ed84610a8e)))) (q (q (q (w 0x200c4088087102a 0x203c40685a10986 0x202c00e804f1e7e 0x339464b4087808a) (w 0x29600e804d13c6 0xf1c486865713ed 0x203c4068aeb014a 0x1abc022880b1e7e)) (q (w 0x21c03c8801102e 0x506027801d102a 0xfcc1ec8d290249 0x3b741d3878500e2) (w 0x202c00e880d1772 0x1b3a0cbc801008a 0x2941ec8761093a 0x65c0a0854315d6))) (q (q (w 0x1abc03c8f3f101e 0x7440a8087102e 0x1ec75d40a5809e 0x200c40885171826) (w 0x13c79f880f101a 0x201c022880b003a 0x21c03c8801009a 0x3852027c0a50ca6)) (q (w 0x145c1868eb91666 0xcdc2a9860e810f 0x5cc6228a111dba 0x33ec23185870a12) (w 0x744068803102a 0x201a052c04d100e 0x311a0a0c04d17da 0x1c9c3a187750c76)))))))) (q (q (q (q (q (q (q (w 0x306c0a089f502e7 0x3cfc2d08c4517a2 0x294329806b101e 0x20043c28073102e) (w 0x13c0af817702ea 0x13440388031022 0x202c261801d101a 0x2f440b94045808a)) (q (w 0x161c4fa845f188a 0x1ac4078f3f0b42 0x200c4088073102e 0x74406804d100e) (w 0x301a027c6530986 0x161c4fa8cc517a2 0x201c40188111e7e 0x203440785a1009a))) (q (q (w 0x1ac40b40a5803a 0x5ac0278073014a 0x200432988031022 0x141c3be404f819a) (w 0x29600e8cfa80d7 0x181c4618ea90dc1 0xaea0a0c6bb141e 0x32c40d4173864e)) (q (w 0x201c02281a4832f 0x152c02341a5809a 0x11e72d8e5911ae 0x33ec066897b1001) (w 0x69440585171672 0x201c00e80451012 0x2640e34045809a 0x201c29284c306d2)))) (q (q (q (w 0x69602287a5009a 0x6940dac0cd1001 0x6940528b38834b 0x363a052c04d0986) (w 0x201a0d2c4af0d06 0x1143d2804d09e2 0x2dac3ff41b9819a 0x11432886d50216)) (q (w 0x3cc05288090d5e 0x3cfc28385a1005a 0x15ac61f8913101e 0x203406681b9102e) (w 0xb60528809003a 0x1464052804f1011 0x1143d2804d100e 0x205a016c02d1016))) (q (q (w 0x201c37a85d5153a 0xb402287a5009a 0x1464027402d836a 0x134403802d1016) (w 0x29440480450f4a 0x20342ea89b8805b 0xb440a8045003a 0x1e9402688070a4a)) (q (w 0xc1c03c404d808a 0xb440a804d1002 0x7440680450f4a 0x99c00ec8111006) (w 0x1160d682ba805b 0x39da026c0431e61 0xa2c277404f8086 0x218a03cc2c70006))))) (q (q (q (q (w 0x23ea052c0e7052e 0x39a44f840cd868e 0x25cc00e41b5869e 0x6ae0d5801c8373) (w 0x22ca0e3c00b02a1 0x294436a4219861a 0x91e148801c843f 0x720e9c1d30039)) (q (w 0x28b2124c56b173a 0xa8409442838a2e 0x4a64888f29079e 0xa4620d8a211341) (w 0x3e92150c33f0cb1 0x20e2153c34f042e 0x293441c42b58a2e 0x5be231816e8587))) (q (q (w 0x20f441c80991075 0x93e1eb824e85cf 0x721a9c1850f9d 0x3a2c00e406f80de) (w 0x69606481a486ab 0x721b1c1931075 0x3b9c44243958fd6 0x1ecc3c98463072a)) (q (w 0x6144c281770302 0x2144450806702be 0x221405587b2876f 0x38c4d988210a3e) (w 0x64c41d865f0ed6 0x2e444b86d900ce 0x1df43e840ab90a2 0xef605c88971042)))) (q (q (q (w 0x2ae45083b70155 0x2ac1de83951109 0x26521dbc57906d2 0x344c51886f10ff2) (w 0x2c40368e05023e 0xedc44a89850cbe 0x1b61b480b90156 0xc9c18f84f91295)) (q (w 0x143c4e98947073e 0x2ae07387870fde 0x61473384f30a79 0x4246898121164a) (w 0x1fbc3c3842b01ce 0x269c70283948163 0x39c24a80b10156 0x22aa055c06d0a1e))) (q (q (w 0x1bac4568ad311fa 0x7040e78251114a 0xe041bb801d03d6 0xaec51184b7049a) (w 0x494009803d0c06 0xaea009c8a301c6 0x38c0928c671dfa 0x9460d6801c8163)) (q (w 0xfba058c8870162 0x13541f7439f9f96 0x10a41c286af0dda 0xfc192837700fe) (w 0x22b412882bb1446 0x60435580130162 0x4e0718121024a 0x4a03fc1f50039)))))) (q (q (q (q (q (w 0x72009c0e30812 0x4600880130e06 0x1b2009c0450039 0x72008c0ab0022) (w 0x46071801106a6 0x2c60c289811c71 0x4405889810f5d 0x11b41fd41f580da)) (q (w 0x22b21a9c6af09da 0x4c427f83531202 0xc9418f8377070a 0x6f2098c7e305f6) (w 0xd4e15d88c71b2a 0xd4c1dbc1a70039 0x4c415d82bf0c36 0x7d44c48c670a4a))) (q (q (w 0xa6c4a5888706d2 0x2ac05887af01a6 0x72008c01100da 0x75400e40b180be) (w 0x7414a8c968263 0xf64007801900c2 0x46055806d0022 0xafa055c1af0039)) (q (w 0x5ca0fac68b0d42 0xa6c160417381be 0xc94202435381a6 0xf0648088b6877b) (w 0x1c2a1e7ce751c45 0x1b1c17c811b0166 0xe244a081e90532 0x5cc02281a706ae)))) (q (q (q (w 0x3cec06f832702ee 0x256c80c84dc8237 0xaec0f4c1131e76 0x24441bb81a7077a) (w 0x11ec3d387d502be 0xbe62bc87eb0236 0x1f540af80e303d1 0xe0471886ea83d3)) (q (w 0x114511824d070a 0x36540848e39035a 0x1f5403a82f903d2 0x3cec08d847b0f4e) (w 0x46e35785790fd6 0xa540d6895b192d 0x1f5403a8f3b130e 0x7408d8010835b))) (q (q (w 0x6b4036411b80da 0x442bc801d0fd6 0x5dc2808502835b 0x1bf423d80df064e) (w 0x365217cc5070af2 0xbe21bbc0450e16 0xf0217cc5790fd6 0x12d41bb82fb1366)) (q (w 0x1e9c03a829503d2 0x6b479d82f90faa 0x1b41b4801d0236 0xa644bb40118022) (w 0x5cc4718393071a 0x34c1ae406d82ee 0x5ce08588ee8237 0x720d6c95b09c1))))) (q (q (q (q (w 0x73c00e41e983d6 0x7ae499801c839f 0x4a14ac1811d91 0x99c673401381c6) (w 0xbe62a688d284cf 0xd76344869d057d 0x2224448847b1365 0x11ec6b24377910e)) (q (w 0x1c7938f6d071b 0x19fc67c437786ee 0x183408f85b701e6 0x5dc008819d0bea) (w 0x4a411a8764877b 0x3d0c67d81a7008a 0x1160ca8889000e 0x442fa83bd0845))) (q (q (w 0x5dc0c3804504da 0x6544d781f5120e 0xafc30d8a030576 0x69c42240458022) (w 0x4a61b484b5003a 0x114094865306ed 0xaec0ca89af0022 0x11615f861b1406)) (q (w 0xd5c1058b150715 0xd7414c86f7076e 0xaec0ca8045120e 0x1fac4998376830f) (w 0x65400889af030e 0x1f620c3c01d0576 0xe240a288d904ee 0x65437285731b7a)))) (q (q (q (w 0x89409a41a7a036 0x5dc0d386f31222 0xd7448380110986 0xa6415d8195135e) (w 0x244209ac0450536 0x4d40c341a7876e 0x8d62a78886826b 0x92c1c48177030d)) (q (w 0xa6415d81950416 0xaec1db8135008a 0xdda022c2bb034e 0x20f209ac011072a) (w 0x7ac09a418795ae 0x10cc43e807c826b 0x140c0a280351602 0x1b480d85010402))) (q (q (w 0x1bf201ac1770576 0xd609a8035008a 0x2f4c0de83670711 0x38e415f81030c36) (w 0x49408f802f0de2 0xaec00884c31a26 0x2a0c01a8185008a 0x38e201ac035030a)) (q (w 0xbe6898125005e 0x1b600e87eb110d 0x44456883d120a 0x5164738838826b) (w 0x234c19984a10711 0x294c13e87eb028a 0xd409a80110986 0x18a0a2c01d008a))))))) (q (q (q (q (q (q (w 0x4d40a288490fe6 0x3e402280110576 0x2f4a022c0350ca6 0xa6415f861b0ef6) (w 0x1bec80d8393128a 0xaec01a8045030a 0x1160a68576806b 0x6140a2ca830039)) (q (w 0x3cdc7a18006832b 0xc7c1928011022e 0x1b5a0d3c01d1e76 0x45c305880b08f6) (w 0x9343228a130cde 0x2fdc192832705f6 0xc7c25181a71e76 0x1f720d3c195006a))) (q (q (w 0x8d425941bd93a6 0xc9c00881eb910e 0x6541c8815f072a 0x69c0de832506ae) (w 0x5843ca424b806a 0x720b0ce090f6a 0x6f4125831f1282 0x1ed20d3c035034e)) (q (w 0x1f02125c8ad153a 0x145c52988d31aca 0x2a12125c24b0986 0xc7e00e82778302) (w 0xc9c538839508f5 0x31ec3e043578022 0x442618a5306ae 0x5840d38135064e)))) (q (q (q (w 0xd41938195063e 0xbec125806c826b 0x20f41a886d9064e 0x1b60ca80350022) (w 0x22920b0c1950729 0x1c2f9880b0522 0x36d40b0888706ee 0x1f8c03688ad0dee)) (q (w 0xd419283270022 0x442036c135032a 0xddc0d7808519ce 0x4426187eb023e) (w 0xe141c18195064e 0x4d437b8f3b049a 0x3822042c01d006a 0x1fac23d858104ee))) (q (q (w 0x1b40428a53003a 0x65419380110986 0x4ec49e406d806a 0x5fc3f180071016) (w 0x443f18887049a 0x2160368297006a 0x4d63eb865301f1 0x6f444986b10fe1)) (q (w 0x25cc09a80071202 0x1b401a82fb0022 0xc9c042847b003a 0x26d2042c395006a) (w 0x4209ac6f913ba 0x222c44888931ca6 0x27840bf813502c2 0x61404c81bd049a))))) (q (q (q (q (w 0xd40368297010a 0x6146a640358022 0xd400880990fda 0x15741a7862c80db) (w 0x2a9c7dc8d670692 0x39c04c888d0016 0x20e431585f30d76 0x39c008809900da)) (q (w 0x155c022406d806a 0x1b44a886fb086e 0x61406f84c30db2 0xd407380110132) (w 0x1be44ee801c808b 0x39c26180450e2a 0x6140088f3b006a 0x8d423d8a78808b))) (q (q (w 0x37c008893f110e 0x1b601a804501ce 0x4a473c89051ec9 0x261c15b806d000e) (w 0x441b484b501f2 0x45c03a85cb006a 0x1a036cf3b003a 0x1b400880858be6)) (q (w 0x454701883881f3 0xc1c449831b0f1a 0x222423d85ef0b42 0x3e449f8887111a) (w 0x7408b806d1c72 0x39c06f80e30016 0x11479d803501a6 0xa4455487b6808b)))) (q (q (q (w 0x122401a80df017a 0x4400e805f0da6 0x17c08b88ae80bf 0x38e413685f5003a) (w 0xd406980e31e76 0x17e0088099008a 0x37c452838d0f71 0x264022803501ce)) (q (w 0x7547c8406d8022 0x17e02f806d003a 0x17c3d7838d0041 0x39c06f80e30132) (w 0x17e008803501a6 0x21ea036c1171599 0x17c00340f9852e 0x1fa42cf40118022))) (q (q (w 0x6f403687ec80bf 0x11401a80e71116 0xe22008c011003a 0x1134129808b040a) (w 0x3a7a01ac093013a 0x2db2022c53508f2 0x63c41f406d843e 0x4564ad8d2e813b)) (q (w 0x3cec38b81090d5e 0x1c5c0848114822f 0x1ea208acad11e76 0x20f40088b251c3e) (w 0x1c5c0848123030a 0x99a094cad11e76 0x4d600881ff037e 0x40e408a86b70251)))))) (q (q (q (q (q (w 0x2b4479d8717022e 0x45e0f8801c822b 0x16400e81350111 0x150c1a88f070382) (w 0x256c26e818f052a 0x4a6084801915a2 0x27c45278f8d01ed 0x246c5b681c1062a)) (q (w 0xa2c00581350112 0x48405e82950082 0x2b444ad84dd031e 0x7400881090032) (w 0x63c09488c5116e 0x2b444ad8d2f0d5e 0x72020c1090032 0x7043df8089936e))) (q (q (w 0x1ee41a88f0712de 0x150c59280410f82 0x256c69786af09ba 0x157c084801915a2) (w 0x1f4c1e74019822a 0x1a646c240418986 0x1c8407bc5710aea 0x2ffc5bd86c1084e)) (q (w 0x18f437b84490fc6 0x13040084115803a 0x20f444a80ff0666 0x1c8208ac11506b6) (w 0x2ffc5508a5f0452 0x45437586c50fc6 0x45637b863d0d5a 0x2a82094c1c913e1)))) (q (q (q (w 0x1c8209ac6eb1292 0x1114051413b92ea 0x28601280a082c3 0x268c03b818b0f69) (w 0x21bc39f876680ef 0x5fe08181070042 0x38c06981630041 0x6be0b1818a834f)) (q (w 0x59c01080650f01 0x344c092810302c6 0x6ba010c15f023e 0x69c08387571362) (w 0x860af802101ce 0x59c3c980990f21 0x8406f811e834f 0x2640bf41af82be))) (q (q (w 0x17b40d3417f9d56 0x6bc085817f00ca 0x49401081371e76 0x860af802101be) (w 0x2a1a032c16b0f5d 0x1dc405417f82d6 0x5fc085816302d6 0x84083810300ca)) (q (w 0x1de4aa801c80cb 0x5fc3da80df1381 0x84032816302d6 0xa5c03b402182be) (w 0x1de0e8801c80cb 0x69e30b841d1771 0x2d144a98bbd198d 0xd9a0d7c16b0612))))) (q (q (q (q (w 0x221a0dec52b03fa 0x24b407441c980e6 0x7462b5844081d3 0x3ec20eac7e70021) (w 0x18042d141f18bde 0x816357866883fb 0xefa10fc011091d 0x3ffc1f840eb81d6)) (q (w 0x92e2b8870c8453 0x1c8a126cf79206d 0x1ac421242539e76 0x9b6008847284cf) (w 0x2c2a13bc30d1429 0xe6c07842918a1e 0xa561cb8bae81e3 0x292157c0cb055d))) (q (q (w 0x17c46b440a5831e 0x76e3fe81da856f 0x2dc218fc5f31dd1 0xc9614b82c70f9a) (w 0x1a243d082f306b9 0x9c400e42f38d3a 0x9ce139801c84e3 0x7213ac2750039)) (q (w 0x9ec00e41a98352 0x9f613e801c84f7 0x7213fc27f0039 0x9ac00e41e383c6) (w 0x1d603a801c84d7 0x72034c0690039 0x73400e41cb8396 0x6c60d8801c839b)))) (q (q (q (w 0x720f2c1e50039 0x7cc00e41ed83da 0x7ce2858bc2803b 0x213a193c07507e5) (w 0x18a1a4c855031e 0x1dc3b4434f8d62 0x46403f43579066 0x5dc17087828233)) (q (w 0x7be0f78d5086bb 0xb6a1b3c6ad19a1 0x37621bbc6b116ba 0x19fc2db43839432) (w 0xe3614b8a02870b 0x161c21e84e91619 0x38e21cbc581072b 0x6221cdc0690bd6))) (q (q (w 0x34dc092903f04fe 0x2241dc8ebd003a 0xefe03a801c877b 0x31c21e0c075022d) (w 0x6a417043cf88fa 0x33a2170c1171bfe 0x1dc71c43e98d6e 0xe161c284aa87db)) (q (w 0xfc613a826b0415 0x340a1fdc5171d71 0x74c00e440580ee 0x103603a811c8813) (w 0x103e0d883bb0885 0xfd220cc00f11c1 0x74c57d441b80ea 0x10965be872a8847))))))))) (q (q (q (q (q (q (q (q (w 0x492213c1e71141 0x35408f442980d2 0x48c0838e388863 0x40c21844379dbe) (w 0x10dc4128e388863 0x10c477a87de8873 0xccc3508aee8863 0x24a407982d905be)) (q (w 0x7a2220c6b503a6 0x3cc57844438352 0xd1432c444d8982 0x66058801888af) (w 0x43e03b810f05b1 0x38e2230c3091e49 0x327471c446381aa 0x1694325844b0fca))) (q (q (w 0x11b61eb86b3184e 0x3cc0858fd91079 0x11c6666872088df 0x11ce4b888790f5d) (w 0x3b44df870f0e41 0x14bc12144758a1e 0x90e4d58159199a 0x1f8c12189ab0e41)) (q (w 0xccc171883c891f 0x2624186836d1102 0x15402b811d02be 0x5243248abe85c7) (w 0x70442989890bca 0xa2c3f18a4f10e6 0x2ec0798103107a 0xb8c3aa83e30256)))) (q (q (q (w 0x123c44a87e307ce 0x3ed40cd847502b2 0x1a3c34586870a5e 0x3844df87210e1e) (w 0xc344c4814885c7 0x3c9c677449385f6 0x1dc2250c8a31156 0x186406689e50342)) (q (w 0x12841b388a51772 0x3cc081883d0926 0x21a404f812b0176 0x1fa04fc8a3114e) (w 0x1c74455819d07e2 0x228c3f188a51daa 0x4ae09885e88177 0xdcc1b3c25900fd))) (q (q (w 0x1f40a3815f1312 0x674249841b0902 0x1c74100812d1156 0x4ac45280bb1daa) (w 0x27c3d780611146 0x1a3c7da83a705c6 0x14bc38786870d16 0x225423a819b0e42)) (q (w 0x63c07089bf091e 0x4ac49e406182b2 0xb8c04f87af00c2 0x5642478895031e) (w 0x1a2c343819b08ea 0x3ed41d3870f0d1e 0x3844df87210a5e 0x1f64c4812480c3))))) (q (q (q (q (w 0x20f404fc1071031 0x494090815f1102 0x3c9a05dc07500fa 0xf4c758412b8af6) (w 0x4ac3a988ab073e 0xc3405d800f0772 0x228c070807500fa 0x26fc247840b031e)) (q (w 0x1e9a03ec06101c2 0x1d409040bb82ea 0xc843ca412b8216 0x1032096c98902ea) (w 0x80641e81479ae2 0xf5c1258ccd0275 0x4ee2f98075114a 0x2a04390857109b9))) (q (q (w 0x3122171c7c30fc6 0x1a7436289670226 0x3aca1cfc6890d36 0x28ac073448f8616) (w 0x12863a98aed017a 0x129e1ed81310bcd 0x622256c2510c99 0x12be090811f00de)) (q (w 0xfdc46f842f012d 0x11dc200827f003a 0xb741448d8e812f 0x1006357836d0666) (w 0x48c217c0970311 0x6b223bc07505c6 0xaf407181130d46 0x362a08dc11b0576)))) (q (q (q (w 0x228a0d6c10700ee 0x22ac0c78f271e5e 0x12fe06a87528967 0x139e5b680bd0ea5) (w 0x2984219848507ed 0x3af41dc803f0302 0x6b47c38e39024a 0x12cc25f84e7107a)) (q (w 0xc6403a88ab1e4e 0x63c45180110f6a 0x12ce6e181e0890b 0x12fe2d281b114a9) (w 0x112c01d81a30249 0xb8c39088c709a2 0x1abc193897507ea 0x46201dc49b0d36))) (q (q (w 0x48c5d68039070e 0xf444ad84cf0242 0x1f8c01d803989a6 0xee24e869b0d5e) (w 0x127434d86af0071 0x20f42928cc28073 0x1a8c008886912ce 0x42c6cc883c8347)) (q (w 0x22ac0d188530022 0x1ed444380c9114a 0x1fa0d1c8530022 0x72c057824d04e2) (w 0x6b46c584e112ce 0x2db441e810b0256 0x221c06486af0632 0xfba1c3c0110f6a)))))) (q (q (q (q (q (w 0xec450d844b8596 0x26ac24a8ccd0e42 0xf5c2d389bc899f 0x266c24b829b1892) (w 0x133c1ec897d12b6 0x1abc3f1850f1216 0xf9c23844cf892a 0x228a1f3c9ab0762)) (q (w 0x11ca238c5071272 0xf9e26780b107ce 0x143c25d89c5057d 0x150c0e085dc88e7) (w 0x131631584c50ebe 0x6600784950031 0x6fc105829d05c1 0x7408b8271005a))) (q (q (w 0x9c40df42e183a6 0x482267c01d022e 0x13465c380771f0e 0x134e45584190112) (w 0x42c3d681d31325 0x7414e83f089d3 0x256c20244eb87d2 0x13ce1d98e2489e3)) (q (w 0x239227acd8d0f69 0x13d227cc96f1886 0x10da27ac0bd1a16 0x6740f444fd90ce) (w 0x256a280c1c109ff 0x74c1cd4503893a 0x141628787bc8737 0x47c09180b11a15)))) (q (q (q (w 0x1fc76181168a13 0xb7c692801c8a5b 0x72c105452f85b2 0x2dc44bf829d05b2) (w 0x14d613a807e853b 0x134600e841909a1 0x1d42b08cdf09a5 0x221c2e587e3030e)) (q (w 0x2d3c42984c3000e 0x221c24483ea89a7 0x134c2e5893d031e 0x22942b0844087d7) (w 0x40c60843eb87d6 0x134e05880691c72 0x17a20c3c3eb030d 0xf1c45286ad03ea))) (q (q (w 0x292c52b81c10386 0x61c456833b01fe 0x3c9c0e98c568387 0x221c30d8007127a) (w 0x22b414b838d057e 0x3cc4e041f5830e 0x57c0b68c0f0f2a 0x20f215fc36d06d6)) (q (w 0x1ed20e1c1f50386 0x39c06f8887154a 0x1bc20441f5817a 0x96c58f8795114a) (w 0xdbc12c82370462 0x70c17d81b91146 0xdbe1a0802103ea 0xdbc41e833b057d))))) (q (q (q (q (w 0x70c17d875d0f6a 0x70e11787e303ea 0x2ea4660812909dd 0xcec145804306d6) (w 0x1dc72e829c8253 0x1fc00e81ab0362 0x10244528b1f1146 0x8c412d879500de)) (q (w 0x8de3f18259046e 0xc3411b834106d5 0x70c1868129107a 0x22b4453886910a6) (w 0x63c4514129830e 0x70e0038887163e 0x63c4528b1f1145 0x96e29282b0846f))) (q (q (w 0x1ed40ea82fb033a 0x3abc1c8838b00fe 0x22ac6da827d00ea 0x229411b8887010a) (w 0x8bc0c388ad0fc6 0x8e419981290022 0x67408b42378482 0x149441e82b103a6)) (q (w 0x319c0ea834d0632 0xd3441e41d58022 0x17a211cc11703a6 0xe240f182bf9ba6) (w 0x1f8c03a86ad157e 0xc64064825a8677 0x67419d87b504b7 0x169403a81d50472)))) (q (q (q (w 0x4411780071e4e 0x4a411b81150666 0x12120eac187115a 0x45411cc01100fa) (w 0x8dc0ea88870677 0x7560948187115a 0x1bac757839f0721 0x18bc4558db504fa)) (q (w 0x1ac411787e30c52 0x40c1c78e38846f 0x7046c58f93176e 0x1c44382370386) (w 0x4a40c388ad035a 0x6c472e824c8387 0x1d413e807f0356 0x70c2f9893d1156))) (q (q (w 0x61c45686b1035a 0x70e4528129045e 0x2294008828b197d 0x20f41ad81c2846f) (w 0x4a40c388ad046e 0x10645c341c383aa 0x3e1c3f180750242 0x1a42214237835a)) (q (w 0xa7c4f58e3904e2 0x74c34786a10d46 0x20f21b7c423035a 0x7540e1836f11f6) (w 0x1f8c11781290022 0x250a094c187115a 0x221a0e1c029004e 0x17a41e3833b1c02))))))) (q (q (q (q (q (q (w 0x61c45686ad0b4a 0x1c11c888683ab 0x45407f81d51e4e 0x31ca08ac187115a) (w 0x45600881150382 0x23aa0eac305148d 0xdbc21181d30c92 0x45441e833b8d5a)) (q (w 0x4560c388ad0fc6 0x1fc3da819d04b5 0x63c13e88871d3a 0x17cc49e88ab1b6a) (w 0x440c388ad0fc6 0x96e03a8115114a 0x1fc14583190659 0x1f413e883d0f6a))) (q (q (w 0x1c4438239046e 0x22b4261807504b6 0x1f608a8011030e 0x134208ac10304f1) (w 0x1c44380750812 0xa7211bc4c30fc6 0x1fc0d581b11032 0x74c03b893d00ea)) (q (w 0x134c00e42398fc6 0x22b435882370472 0x3d7c1df4237830e 0x1f44298237107a) (w 0x1f45258852846f 0x26a40ef42398382 0x38e40bf8a95095a 0xa740e980770206)))) (q (q (q (w 0x22b43f18239107a 0x96403e8853030e 0x646358819083bf 0x20f411cc17f1ab9) (w 0x214c0c388ad0322 0x9fc0ef825900fa 0x8dc13a87e307e2 0x10940aa88f883bf)) (q (w 0x22746a88f0d152a 0x5560f786150c26 0x221a11bc1d30fb5 0x55432d8007031e) (w 0x4a4453886903de 0x1f442981df1156 0x1e5403783668253 0x214c0ef88ab04c6))) (q (q (w 0x228c094819d00fa 0x1f45c1885282ab 0x19ec0798cd283df 0x834507829d0d72) (w 0x8c6cd420d8d62 0x229c08381030f5e 0x1bb469986ea84b7 0xb640ff869d03a6)) (q (w 0x83412d829d12ca 0xccc0f7883d0d62 0x1f8c09481551e1a 0x22ac4298187115a) (w 0x228c03e81df0e02 0xb04742883c8253 0x214c0fa80ab10e2 0x228c094861b00fa))))) (q (q (q (q (w 0x1c25088868253 0x77c45581290bea 0xe9c2838fb482ab 0xaec0ce85bb1766) (w 0xc3418981f50f6a 0x1c443815505f6 0x22ac094860d0bea 0x1f603e885303be)) (q (w 0x2c4094c52f022d 0x36c40f6415580ee 0x18dc497418785b6 0x67c2db41ef8686) (w 0x63c49e41f58c32 0x13b413e8442841b 0x126c67b425b80d2 0x187c65442798ade))) (q (q (w 0x15bc6ba84ed0092 0x5c007895b0036 0x1dc04440178cca 0x18f4253401b8162) (w 0x82c1db807e8093 0x6fa025c1cd0096 0x3cc52742238446 0x7a471c81c10cce)) (q (w 0x73c320432d95a2 0x9b6517826c8687 0xd9e30f82750ced 0xdbe1ef85931c71) (w 0xed429f82790a59 0xf644ad8d371866 0x2d9c23e841b00ea 0x318c15b438b82f2)))) (q (q (q (w 0x91215bcad9121a 0x91631e891f1412 0xe9410283290129 0x3bd408a84388653) (w 0xe4a1adc35b030a 0x4e404a438f830a 0xc3c1768331037a 0x3cec74e838f1cae)) (q (w 0x4e613e8011030a 0x19ca025c04b03d9 0x2520dec4790c42 0x614218430f861e) (w 0x2b94806830e8663 0x2b9c0228094861f 0x395a022c18515ca 0xe3c19881ed1332))) (q (q (w 0x14ac36f439184fa 0x2521c9c59d0b32 0x2b7c1c9856d0ace 0x5c0f081ec8727) (w 0x15ac27682ef044e 0x7e469e8f3b05a6 0x11f413e86750c8a 0xab4533836c802f)) (q (w 0x43c68587b483c3 0x2e14131833316ea 0x38e2087c79502fe 0xb4e058817f80d2) (w 0x886110822700fd 0x8947bb88df0125 0x1bc139807f003a 0x14bc0d483ec8127)))))) (q (q (q (q (q (w 0x89614f82d28353 0x1562139c3330b7d 0x1f7a1cfc10301a6 0xfb21d2c2971206) (w 0xe7c2ac86e701c6 0x257c1b643b58d62 0xfb67f7884e87d7 0x20ea211c07d1129)) (q (w 0xffa212c839000e 0xbf40d744319eba 0x21c28b80088873 0x55e0ab85868013) (w 0x1fa221c3b713cd 0x134613f848580de 0xc34269c517072d 0x44c1d244ed8016))) (q (q (w 0x186c0dc83b5073e 0x5fc03f43a58d62 0x279c191826b0096 0x2ac30d835301be) (w 0x11ec17b83968097 0x162c41c432390c2 0x55e0ab857e876b 0x335c10e8b990ee1)) (q (w 0xc341d6836d066a 0x71403c421da062 0x20fa03cca6f067a 0x1e219ac8471166) (w 0x13be2128b4b0186 0x3c042438b5b1bed 0x5fc092452f99ee 0x5fe06f81791d46)))) (q (q (q (w 0x6e603280d70371 0x3c04351815f07d5 0x4721f5c10b19ee 0x2db405e8d71011a) (w 0x2d9c16983eb1072 0xfaa046c6af0ad6 0x1abc2b58b6705a6 0x101c15c873087d7)) (q (w 0xc341b58043041e 0xa8a107c33d2062 0x6a403f436b8a2e 0x11ec6614539853a) (w 0x273a29dc8610f62 0x24447fb453d82ee 0x1be474e8271005a 0x3b7c4b187548a7f))) (q (q (w 0x63441f454795d6 0x20cc41e8549810e 0x1d542a18ca48aaf 0x157606880dd13de) (w 0x2904243854319ed 0x21742ae87ab13fe 0x15760af8f3b10a6 0x34406e84f10ea9)) (q (w 0x57c27644f18256 0x157e03a8f0109db 0x1002087c175021d 0x22ac08787b50616) (w 0x4ac085855d0abe 0x43e03a8f0102be 0x31ac068842f1501 0x9d408c81ab0352))))) (q (q (q (q (w 0x4ac14e87c3021e 0x3cec2ab810b1e02 0x151a087c0750d5e 0x1e2a200cf3b09da) (w 0x151c0ba885d06d6 0xdae03a84011e76 0x2f4428a843906d9 0x33043dd816b067a)) (q (w 0x2c6c887bf0f72 0x27b473f44018516 0xc5418181c31c06 0x33c80284b10cfe) (w 0x1eac064851913fe 0xa2c42c885710ba 0x43c005836b0802 0x8044b184f4819f))) (q (q (w 0x22ac6c887b5025a 0xa2c16380cf10a6 0x7f400440cf821e 0xa2c71384bc8403) (w 0x3ec21e8e8e862b 0x25ac2c3858117a2 0x1dc4079840d02be 0xc5405e80c30196)) (q (w 0x145c39a8e27060a 0x2c0fe820110ae 0x33c08786530516 0x33041078b4a8403) (w 0x194c10088a510a6 0x43c145800b019e 0x80679d8546819f 0x7a4394819d0f1d)))) (q (q (q (w 0x10c0e080f503ee 0x29bc12f82590982 0x23043ce8dc1067a 0x83e14585f31982) (w 0x83c45e858f0f31 0x2c03a820102ea 0x3f246c88fc71726 0x83c09d88aa841f)) (q (w 0x32c0798770841f 0xc5418287c30186 0x145c39a85b31c4e 0x2442b8fc509e6) (w 0xa2c005807503fa 0x43c067820f0ca6 0x13cc6b882e28013 0x83c0048853127a))) (q (q (w 0x2603a810f019e 0xdca067c45d198d 0xd0419b81af0862 0x1454067874b1e96) (w 0x103a087cbd10016 0x164c4e381af81ba 0xfac03a87a9066a 0x83e5b38b41061a)) (q (w 0x40b454082790f51 0x106c1d3842b02f2 0x1bd469b89130b3a 0x15ac79d820f08fa) (w 0x57c0a3420f80ea 0x38e20a3c00b043a 0x5e445787c7081e 0x51c45e8f590432)))))))) (q (q (q (q (q (q (w 0x2d2c05e80c30196 0x83c5b3807503fa 0x257419e82b8828f 0x51c23e86f50b3a) (w 0x51e2b5820f1b22 0x2d0471c81af1f8d 0x2d9c03a8f430b26 0x244c1c5859c835f)) (q (w 0x6bc107c47d0dea 0x242b58f3b028e 0x1dc424680a8828f 0x3cc4ad81270046) (w 0x126c1478ab50266 0x1abc79d88f3012a 0x121c74840a98516 0x2a428382e90956))) (q (q (w 0x1abc5b681d5062e 0x15ac0ae88591096 0x223c32e8ea48153 0x101c53e86151c4e) (w 0xccc1a381c50ee2 0x47c07984c1149e 0x2a405e80c30196 0x37dc29788330516)) (q (w 0x3f2442e8b410f56 0x2164425856b0d5e 0x83c5b3807510ae 0x51c004856b1e76) (w 0x2a62b5820e8013 0xc2c6c682731b9d 0x13c409587b1017a 0x135a093cf3b0216)))) (q (q (q (w 0x20e46b88b6d017a 0xc843c84147909e 0x51c186884e82bb 0x49e443884f024e) (w 0xc3404641478012 0x26004884f028e 0x1c44d816b021d 0x2c269408d913e)) (q (w 0x24211830d02d6 0x51e0bc818a821f 0x6be03a8aeb086d 0x2d040c5817909de) (w 0x5e40d741c5861a 0x104c10c81c4835f 0x51a0e2c099113e 0x1d420d849f091e))) (q (q (w 0x51e0e286f508fa 0x16540c585070349 0x127c1d381d102f2 0x1d420d8d3709e6) (w 0x225c04c86f508fa 0x51c2f985f1113e 0x2408784130132 0x31046278d20821f)) (q (w 0x22ec72d88cf004e 0x145c24488590332 0x214442985f30be2 0x43c42b875b07da) (w 0x1d9c14e410f8012 0x1ec40b88322828f 0x24747fd41a5909e 0x2a5434a8c3506da))))) (q (q (q (q (w 0x5ac69588e9075a 0x221c430888d046a 0x213c442888b061a 0x21fa0e2c10f0012) (w 0x58c21b8b750066 0x1e4423f8183050e 0x189a0eac0751a92 0x1fc113842d0b7a)) (q (w 0x58c5ba82590cee 0x224423e86f51a6e 0x1d40d7818b03aa 0x7565c1883882c7) (w 0x43c427888502c6 0x9920b1c1c50012 0x8cc22f81c58e5e 0x30d41b681fb0c72))) (q (q (w 0x23a434a83ad152a 0x8d40b5820f9a56 0xc344438861111a 0x64210ec84f110a) (w 0x2be474183f103c6 0x129404085670456 0x11f437a83670bfe 0x2244444821d03aa)) (q (w 0x22140b185f30be2 0x24087884f1116 0x94471c40099e76 0x43e08481050a5a) (w 0x2f406f8b652011 0x58e03a810f0242 0x31aa0eac83d056a 0x1d41d2812b145e)))) (q (q (q (w 0xedc29a41e38d5e 0x75479d81e2843b 0x34c1ab41d58012 0xa5c09583e901c6) (w 0x240ea82279066 0x2b0412c850083ab 0x17f45e388b11a86 0x1cb464542738bf6)) (q (w 0x1e9c0af8511192a 0x2fec5fc82c70006 0x380c6c942798a2e 0xa1e2d08be90052) (w 0xb8c1ec87090311 0x1e9c087852d025a 0x9e405582c700ea 0x1ed409687a68573))) (q (q (w 0x350c14386d70a4a 0xae4451860d0c0e 0x2413c88a7114a 0x140c47f412d83aa) (w 0x1d4087801309ba 0x16042a1839505f6 0xb1c0018f3b0a2e 0x1d4087812284f3)) (q (w 0xb1c13c815f050f 0x48406f847684f3 0x9e44558075021e 0x7541638009025a) (w 0x1b5418e83ae825b 0x19e42d08ecb0952 0x2ff41e58c47182a 0x1d140ba87ab0636)))))) (q (q (q (q (w 0x150c3c587370e76 0xa8c64587250e9e 0x14542c08bd1019e 0x216435787a702be) (w 0xc003851710ae 0x16ca13cc853058e 0x4843e180df085e 0x217403a8287021e)) (q (w 0x754163812d04f2 0x2f4141412d8012 0x225c3fd860d03ab 0x2400388950172) (w 0x3bcc15b4279825a 0x2fec2c38d47074e 0x5ac60d851700a2 0x1d405c88970b42))) (q (q (w 0x226c44c80090db2 0x4b413c83ed112a 0x14940b14051800e 0x9b4721412d8f52) (w 0x2d9c0bf812d02c7 0x4b679d856b0d5e 0x1e9c1908ba312b9 0x164c296412d825a)) (q (w 0x9b603a83a50156 0x3cec2b586af02c5 0x24096805082c7 0xe9c350825c825b) (w 0x182c30d85c30b82 0x44c49d8e3884bb 0x48213ccb6701c6 0x1e9c13c8283821e)))) (q (w 0x89c163800900ea 0x4b60288009025a 0x3cec0548163108d 0x5fc5d187be844f) (w 0x3cec054856b16ce 0xbfc009044e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107708528),(1,1491011),(2,4021840605965778468868),(3,6980034645),(4,1148544363045322805),(5,67),(6,1823994134176776196),(8,1581108),(9,12617556020),(10,15101255893),(11,633902378027459205014130008246),(12,118211795755143),(13,132504104657031),(14,11812520072),(15,963886877013344311),(16,100609676443681),(21,123708011634800),(22,12953460911),(23,90720447922322),(24,1099002018432041117),(26,3914940856761389667513669268848693),(27,69825498619970),(28,5172608729671200618800309045837960),(29,5172608729671532678214631396802656),(32,1040449720550473860),(33,34088551882759),(34,9445818456958974828701),(35,1967616587058556219950895856844804),(36,140203907670151),(37,1085493415150592052),(38,2150187976495581556580910224474151),(39,2068969206398035638029838209662980),(40,77077507511629393930551381),(41,1040451373978804359),(45,3578965623613214162973),(46,132504439890055),(47,77379665184058157393248392),(48,9408848401020216385632),(49,139649050722388),(50,118209782014004),(51,1148535560240545856),(52,1122437),(53,121504558620773),(54,73752334255290775910146101),(55,1187977),(57,572015433302425665),(58,137),(59,12282290311),(60,31133529496658407978344466),(61,18611342133929470888028653979716567105),(62,15033172055),(63,11812503688),(64,1148550411231813822),(65,40805157581136411987640359),(66,62129319895125),(67,454916894383153205),(68,132504104517768),(70,594275900225691578392572862517),(71,76775866424604137023193254),(73,11611144337),(74,14631420108),(75,132504909652104),(76,15100207189),(77,123709890871453),(78,117110202990646),(79,12282159236),(80,3099219652964123844614),(81,33854018585804027250196524),(82,1098995419348910132),(83,4685909879624235933725),(84,77077913367027761674879138),(85,15369281588),(86,53332152680477),(87,896314743211597958),(88,1122439),(90,97311141568544),(92,125908443381812),(93,118208037265460),(96,5192893614550209641716158561050725),(99,4685945929314257789010),(102,47832715681845),(103,62128917176352),(105,10000425012),(107,86321663098932),(108,117111746961555),(109,117107988783156),(111,10537312308),(113,10000310324),(115,14295408692),(116,671110017394835484),(117,981901830580838533),(118,117108525670452),(119,117107988668468),(120,262472003489934794403223273493),(123,9408924972110090723521),(124,127005875036212),(126,67076719624269),(135,8486470647891971080244),(138,140200686051475),(139,11141415048),(140,96768030417045),(141,609140251736350306225905475636),(147,77077286110168112769433653),(148,1107986124788383880),(149,14429905044),(150,631418941203226601752909119573),(152,15503515783),(153,9408852908469007302810),(154,5192928283521803781967649238949920),(156,77380661380305078602703030),(157,9408848402113486463072),(158,123709353992340),(159,172882219891462711664189336323312667017269),(160,2576145826757548947551934545936449),(162,1310868),(163,77076843244173163418910804),(166,9445746392217574178972),(167,4501275802401721557015),(168,572015433302581314),(170,135252212367495),(171,436899746758975541),(172,117111814070405),(173,631423777828900811304695251101),(174,7822068067727235883063),(176,33854018585813373099032620),(177,1148541614467506228),(183,508960090381066257),(185,1108003718115483700),(190,572019281391788079),(191,631418941572175005026400206913),(195,74355911599816155940028578),(197,1013427578130890780),(198,1031377646686576693),(199,1876181),(200,9408681751339047633058),(201,7896075746245157240887),(202,15101075604),(203,55531041890309),(204,61578758774869),(205,117112150016204),(209,42374010713469195699938773899181555776),(210,954868684588589140),(211,67077122334797),(212,74355690193844127252234376),(213,15369347237),(214,140200686051463),(215,15100993693),(216,15369281669),(217,314470321470447075263718572076),(218,572024226576769071),(219,1031432078687051909),(220,1031442524450037812),(221,8523620411),(222,77380144857960215316136109),(223,1026915284114505781),(225,37936842579973),(226,14315177831297999798288),(227,69826102698069),(228,67707667889921919063441473),(229,12282355879),(230,11745419399),(231,15503581351),(232,1148541615004549206),(233,15503646887),(234,81920864821333),(235,74357940935334443680751763),(236,1085494519158644788),(237,1040449723704688772),(238,596759038729724023150615117876),(239,132506184319063),(240,609121813218970453612662358036),(241,77076954055252991395774516),(242,11208532105),(243,8523710524),(244,96768164659336),(245,8265096193910627794976),(246,11812520100),(247,69825901109295),(248,508963389520404559),(249,6510305312),(250,468429893160837165),(251,30225580753349873957486598),(252,1153061708514320560),(253,18611342099260499994968268333807779889),(254,12885778485),(256,118208238690440),(257,314468810276279067181973127244),(258,9445881515601102069975),(259,270246217769164845),(260,2150145891370613264440178894028844),(261,102266259734690),(262,1035951073892573280),(263,18611342116595589885873696507620139040),(265,67074571878445),(266,16175079617),(267,69822679785517),(268,4169432590550647185461),(270,132502762094644),(271,950360136756658228),(272,15906218120),(273,1026924629963341877),(274,12282388617),(276,8302030241950000717958),(277,8302016735550037934284),(278,15906668685),(282,1008922871139590228),(283,127008962560183),(284,1008885485730717744),(285,4685941425712012869679),(287,123709353992244),(289,9408825884122060963997),(290,633902378396466152879324528802),(291,125906699345972),(292,9408924972110761877666),(293,140203236450511),(294,9076667379610174193814),(295,1148544913673740498),(296,11074052148),(297,127008492937348),(298,122060220784775),(299,1144046262788145295),(301,631422266007498470367268454533),(302,69217939887359503490523188),(307,77380661420844620061180066),(308,819740898182479925),(309,16174686383),(310,77077507534154540437209140),(311,69826236555293),(312,12953460909),(313,8412327849290466394215),(314,16174686381),(315,1098976171250950205),(317,12953460881),(318,16174817457),(319,16174686353),(320,1098981675117879348),(321,8486470647891769753652),(322,75566940623001156504936500),(323,1035946124010324020),(327,1108009218089869462),(328,959382175861153844),(329,47832447107091),(330,32039855012066195602448388),(331,12282388532),(332,12550823988),(333,12013690932),(334,1148518521837469846),(336,4685932398172464144437),(337,62128917282833),(338,76775681912126304075489333),(339,14905541226988338339893),(343,454910295165779973),(344,414364154623983636),(345,572010484694515741),(346,954863183070994486),(349,103365100077108),(350,1098981675118133300),(351,74357461319966534046818440),(352,1098976176620339252),(353,7822239228153448603702),(354,1107989974219931700),(356,314470623812604946517932359740),(357,1008927827197304988),(361,1196169),(362,67076987822125),(364,104465886920854),(368,69823878667337790664015925),(370,53329870954516),(371,963886880704430134),(375,1153054009516892333),(376,594282855829226870262306340917),(377,1130499174854459444),(379,954868684588482621),(380,69825498636350),(383,18777495598732707710884520402922766365),(387,4685981959761013784605),(391,9445818456958974992544),(394,4132485050409593249812),(399,6752080350259691896919),(400,62126769496081),(402,1148518521837371444),(403,1622212),(404,77380661375804228559888577),(405,9371648620262064889941),(406,532378598686600576270611177525),(407,1013427578131193942),(408,123709353894071),(413,1148544911525994658),(417,1108018014988288175),(420,105559827841088),(423,1112489724348448852),(425,134151425646644),(426,130857387729079),(427,7084301905715446415414),(429,1148541614333370551),(430,58337423097466038848340125),(432,454899300049502253),(433,7896075758342067175510),(434,14295867549),(439,1085493419378925714),(442,15053115179580162408514),(443,9445881514498905792678),(444,1260136400722567394167327512949789109623554052),(446,87971467427892),(449,3837386691972967079983),(450,32644834507276464907649044),(451,5172569111056360978105309965910112),(454,117110606323764),(455,1153045212618522800),(456,77380624486816931183599780),(457,1153061707440627872),(458,29319956421396216265801760),(459,3579082717753617383456),(460,262474421489161483201370275844),(461,1040449723704615046),(462,1040455773166428295),(463,9076897068139576188980),(464,1031432077813973052),(465,950348591616016516),(466,1148543811947257908),(470,35737685041184),(474,7822239195717184421953),(475,11611185204),(478,72845639872589600681689221),(479,1441958),(480,1360036),(481,8449599697538193727694),(482,1026937276964839556),(485,279808000370424893023302664236),(486,121510330744989),(487,1085494518890553480),(495,132506520920197),(497,1035945575865442438),(498,81917307691037),(499,77077286110168660109426740),(500,118209782366374),(502,963886881375584320),(504,132503634845858),(508,1148550411634614491),(509,486442091774746677),(510,864791192536801334),(511,15053020595190753755202),(513,38387195144353520189653036),(514,118210789040263),(515,14647097636781151133702),(516,127005875372168),(518,10738647188),(519,1080989814583525509),(520,572024230267854903),(521,1035951623716372582),(524,1035945576334688389),(525,1704134),(526,8187912261),(527,9002970472558433034292),(529,15034138720),(530,963886880704495670),(531,1144031960344739900),(532,10738630789),(538,572014334059495469),(541,436896996302168093),(543,118211393126535),(544,1040432127760121943),(545,783721453791191092),(547,15369773269),(548,1153061708313092311),(549,67708000341193396977893512),(550,720649062063726645),(551,633902378359595182179548192902),(553,932352885542494341),(555,572013232198787125),(556,9372026980363983839438),(560,508942496181952557),(561,117107988676740),(562,8412363878087015276573),(563,831929559901757939104627564577),(566,9372026980363983839378),(567,8265109701963415289909),(568,8265109736046463811677),(569,7859258829188484775988),(570,8265100725002743578676),(573,116558702321757),(577,127008023158919),(578,11812503697),(585,66496713050079462326509621),(587,1031442526463115316),(592,959328850017034300),(595,15973802119),(598,117110270369844),(599,1008911880117469332),(601,74357424376962981458985127),(602,16107044928),(603,135800693096500),(604,120960574849172),(607,127008962683013),(608,34088551882774),(610,64986514988227066514440295),(611,4169432591650964299855),(613,572017630178107414),(615,8412584583608231034933),(616,16174579857),(620,1080989267176636521),(625,123709488226454),(626,6715317457704769298486),(627,64379469327069552522485813),(628,15503909047),(629,8892299018064343875720),(633,132506520756360),(635,144297005627753963531376748892962293170180),(636,64985297399527713069129790),(637,76775866352537745550262422),(638,117110270591112),(639,96768164429861),(642,76775866302980553704636468),(644,1008894287998533728),(646,436899197472735261),(647,16443416628),(650,508960089911697440),(654,508960089374457885),(657,7181353014),(660,6752310062980900307046),(662,1035927980860309638),(667,38387564232380474408632386),(668,631423775725751293475420258440),(669,524933728933394291846971580469),(670,106113409286277),(671,1148541612990939293),(672,436900846606229533),(674,53332421566486),(675,968362991065211016),(676,6715051738727738425397),(684,74357940782199408342237236),(709,53332152950839),(712,9408969986661927780404),(713,125909182636167),(717,105007722922001),(723,15436906723),(725,14905446628856040955950),(726,4501496501875354517541),(730,103363288014900),(733,508963939276062756),(737,129757741613220),(743,59380137893917),(744,508963939276259396),(751,1099010815733571789),(757,118209782268051),(764,1013422629388877957),(767,140200551833772),(770,8523287566048020906046),(771,7248289851),(776,1144031413340717084),(781,16443547700),(785,50581897388052),(786,131957301805228),(796,1751958533525987372),(797,13503584177088541343790),(799,1085494519158989007),(806,117110270623796),(807,17614096554156082120668584334258864148),(815,963876435411075158),(816,100617327526020),(819,14295416965),(821,436901396831920160),(852,120960574963764),(863,572010484829003831),(865,69825297096763),(868,571995401465826033167269027893),(870,1148541614736023735),(871,1108007568553951379),(877,9076667379610442629270),(879,15101280465),(880,18777495633401980466433389290110435372),(883,1148518521434718260),(898,869299193499615293),(899,1787965337157812228),(903,1098998719897116820),(905,232759024621528827622867386372),(906,1144038014773264510),(910,468430992873914404),(911,1040449725517136039),(916,1783483730447679532),(918,1842030525603495980),(921,4132561619850535206916),(922,4132507568408065663029),(927,123709353918621),(928,3099395315889445421062),(934,14942268070955837972498),(935,14610298737421724516418),(936,14647120165776485146642),(937,7858979570274506940476),(939,11208491143),(940,3318097),(941,1013427578131185728),(942,851275997957562420),(945,9445877012551230136485),(947,954863736451006548),(952,17614360195764928077464281604348329988),(959,1035908187637710950),(963,118211795779636),(973,8523595835),(976,1098976177224319028),(977,120960574447668),(979,14429716532),(993,140202431144086),(997,14429905056),(1001,15503909011),(1014,81922609545268),(1015,120960709206068),(1017,53332153114679),(1018,77077913371533009093001388),(1019,864791743903596608),(1021,44734424758331830916784180),(1039,132506655137927),(1040,963876429371195477),(1041,130307430523052),(1042,104465886683271),(1043,123709689479301),(1046,53332622876701),(1047,963875883843239997),(1048,1153045206041075745),(1062,2150187977402386592745276683116550),(1073,9003038026551904075828),(1077,42207978933214619937091176740145127430),(1078,69823350874141),(1081,47833118335026),(1082,1099005318040682629),(1084,117111142899764),(1088,35737819324448),(1089,1148541615004549255),(1117,53332153114692),(1123,1008924524165496928),(1128,1080990366620786742),(1129,8523595838),(1130,8523595831),(1133,59379802611780),(1134,73751559406502079957729332),(1139,8523620407),(1140,53332622811168),(1142,130857387319462),(1143,1107986125392363572),(1146,32039153918684608174850087),(1147,69825297047574),(1149,47832917008437),(1152,8523579452),(1154,69824827531319),(1155,135802303709236),(1156,743144520077975572),(1157,117112082309172),(1159,124805576818740),(1160,140200686117036),(1162,127008962699430),(1166,468430991934496847),(1168,8338793068526037368886),(1169,7859114711802325475380),(1170,127008023134358),(1171,8523726942),(1173,117111210000518),(1175,8523726910),(1176,10738507828),(1178,633902378359595177770830176278),(1179,69825297129527),(1182,1035953273654026336),(1185,30240126828564),(1187,9002898420460879396916),(1189,118207835955252),(1190,819737051435286580),(1191,1143996227424780340),(1193,262470492037476332793191841836),(1195,117110606028852),(1197,968383332164452484),(1198,123705862881296),(1200,1040453574143393942),(1204,51682885427238),(1208,118211795263540),(1210,13758939272),(1213,53332488675393),(1214,66498779337645338905329716),(1216,118208238608436),(1217,954851638131720256),(1218,963858837386477632),(1220,88521222914112),(1221,62128917241873),(1223,1013427024684040328),(1224,125908041703560),(1227,954851092402855989),(1229,7859209280796557885492),(1230,954848892909838389),(1234,9445881521099398504638),(1236,125906363392052),(1237,140202162692303),(1238,8855301951524280041616),(1241,666594874036551732),(1246,74357940935342691024519315),(1249,10738647185),(1251,968354193227153462),(1252,97311141625911),(1253,571992890495352870),(1254,9126993941),(1256,130857387704535),(1258,122060220833975),(1260,69823350833184),(1261,69825498456112),(1263,144296838723723621971026709771024144056324),(1266,32989040255012),(1267,783716505988866100),(1268,508963939275997220),(1270,3837386691972967055367),(1272,34088551882790),(1277,8523710556),(1278,571992890495377446),(1279,436895898602479645),(1280,17614238560735380151424584671998345233),(1281,117110606282804),(1282,1080989267109191734),(1284,1153054011731607725),(1285,9445818464106672947404),(1286,1148555905367113890),(1291,74357940935341591244529842),(1293,990909030104334388),(1295,7896161312436369399858),(1298,123709756710964),(1299,116009483796532),(1300,105563585749045),(1307,6174695484),(1308,50583239688252),(1309,382843355278901268),(1312,436900846605959197),(1313,262463237633904823839481896966),(1314,572010484829167686),(1316,1040437078246555702),(1319,30240126844950),(1321,139652338819167),(1324,67077793423452),(1325,103908211294240),(1326,1108003719926767639),(1328,123160135065756),(1334,87970863448087),(1335,35737819324454),(1339,8855446084306689687696),(1341,1108007568553975958),(1344,981902929958592674),(1349,53332622934081),(1351,69825498677280),(1354,35737685065760),(1357,46732935602205),(1358,69824693108765),(1359,67075913981981),(1360,1153054011731583152),(1365,9372026958920956649616),(1366,77077544251979209758785698),(1369,62129185398829),(1372,118210789040275),(1375,869298643609600157),(1384,118211795378312),(1387,8523538487),(1390,67076048461901),(1397,10738704517),(1398,67077793423420),(1403,1040435979809603759),(1409,8855473099851636269140),(1414,240188176235980160128348815392),(1422,1148541614467629206),(1423,60480052568102),(1426,117110941655190),(1429,1080963973643952151),(1430,1144019871287713966),(1432,59379332644893),(1440,5704687645),(1443,1157548814124613768),(1445,35737819324436),(1447,8523538497),(1451,132506252263560),(1455,9408911456361728368806),(1457,1085494518889906311),(1458,819740898450972726),(1460,1035913683047817277),(1462,32989040254996),(1465,69823350931488),(1472,139650191073343),(1473,47833118335029),(1475,824247802385203332),(1476,21103786620225480808157291788160581676),(1478,1144046262049292393),(1479,1080989267109158966),(1480,1080989269122424916),(1487,69825498677277),(1489,4362526749),(1491,35737819324445),(1493,8486533715877933662341),(1497,486445941139406884),(1499,134702926586022),(1502,123314603042287727034376258),(1506,53332421115933),(1509,77078097884006443927306402),(1510,130857387614374),(1511,53332421550148),(1512,53332421550112),(1520,7121298999746992775313),(1524,62129185767492),(1525,62129655554115),(1528,69826572492860),(1530,4169432590551452655652),(1532,876636),(1533,6174548027),(1534,6174498845),(1536,69827176046639),(1540,127008492937426),(1548,59380540940324),(1549,3837386691975785865248),(1552,468429892825489444),(1555,130857387729111),(1556,1148550411634622679),(1557,1040449725718257799),(1558,57181383041069),(1559,69823350923296),(1561,108312969494662),(1562,4362559520),(1563,77078245412924138787963070),(1572,73752740119739232385466516),(1574,117108727062664),(1578,1153054009718079597),(1580,67076719550524),(1587,106113677393948),(1589,1026937276561793160),(1590,127008492937429),(1592,127008023117960),(1594,1108018014988132518),(1596,53332622876704),(1597,53332622442525),(1609,7248552027),(1611,1026937276561686660),(1613,8855446074960102162568),(1615,1026937277233332422),(1616,1040449722496647302),(1619,8523395679379461947524),(1621,1148550411433287887),(1623,1144046262788169902),(1624,571992890495377430),(1625,35737819299862),(1630,6778691661),(1632,463906499438460975),(1633,34155954847759911646306333),(1636,53332622893141),(1638,140202431144134),(1642,67077457584181),(1647,69826572509278),(1648,123615875171906914477318165),(1649,1035950524204638342),(1662,8523620381),(1665,118210789040294),(1667,139653010940109),(1668,572019281996030017),(1673,10738630791),(1675,108864805601361),(1685,53332153073729),(1691,132506252247176),(1695,1148550411231936732),(1696,1148550411634614448),(1697,508966138433806372),(1698,53332421566496),(1701,1144032512986611838),(1703,117107988676675),(1707,6510256195),(1712,83017289097266),(1714,53332488675357),(1715,69826572509246),(1721,13221675141),(1726,69824693149725),(1728,140203236540623),(1732,6510272541),(1735,382841706011574301),(1740,30240126771220),(1746,1108003719927685270),(1747,1098995421161300116),(1748,35738289086496),(1749,53330676473909),(1751,123705595445396),(1752,105016045478050),(1753,102266125434927),(1755,12953239697),(1757,1108007568553951367),(1759,391858251249393671),(1760,53330676473904),(1764,127007553347720),(1765,549493036112338997),(1767,436884902144081949),(1770,53332153114689),(1776,123314603042289926527393858),(1777,508942496047562769),(1778,123708817047688),(1779,127008761110663),(1780,77380144812914873328042183),(1782,571992890830938160),(1787,123705863176220),(1788,86321663098964),(1789,1144046262788145329),(1791,1040435979809603750),(1793,4169432591651031146543),(1794,123708011348104),(1796,85771571437601),(1797,1148550411634393254),(1800,1040453574143418566),(1801,69825162911797),(1805,20272877106370138091793196425368715270),(1807,69825498357789),(1811,50581092057133),(1814,539061437393782748522743209248337298997254),(1820,9798992004),(1822,69825498677313),(1824,4362584093),(1828,8892344050210917433480),(1831,118209782218887),(1833,69826572509271),(1836,215421516141055859897210675204),(1837,53332153114644),(1841,67076383842349),(1842,122060220457095),(1845,127008694296791),(1846,132505447014536),(1847,3763487110841554223108),(1852,1035953270835454006),(1853,1144037465621504206),(1854,8523620417),(1860,1071983717189468310),(1864,1108009217821393103),(1867,53332622712861),(1868,572013781216305199),(1869,122060220588179),(1870,9445881489758954471581),(1872,42374132432687432042625728914939805858),(1874,631423777164660360175984369734),(1876,4686022496006420889679),(1877,100615448461398),(1886,14765695109),(1888,1022421581635739802),(1891,1099008066820259877),(1893,53332018872340),(1894,572010484829167648),(1896,262471398990104467996261335084),(1898,62129320009796),(1902,4169450606599229415441),(1903,10738622600),(1904,9371648620261259255829),(1905,508960090381090833),(1911,132506654990502),(1912,87971467542661),(1914,123709353894021),(1920,118209782218888),(1923,572008833883758630),(1926,35738289086512),(1929,35738154827793),(1932,1080989267780247616),(1936,7248240693),(1939,1080989269927731296),(1942,1143967637505220663),(1944,32040297616812779986280454),(1946,14905541226988472623148),(1948,743140671451734045),(1949,163),(1950,130857387548838),(1953,131956832239721),(1956,1153045214430208095),(1962,6715317451105015078933),(1964,8486204891529061244949),(1970,1144040764491153513),(1972,1026906483994714140),(1974,1080989265364328476),(1984,423386197420032007),(1985,75566055071188231870718099),(1990,454892702778236933),(1991,17614339982688731633137788339647512615),(1994,73752334192277772777603220),(1995,51682885550135),(2004,1144000075715584033),(2007,103912372183072),(2013,66498779216027807061704836),(2014,963870386218524806),(2017,270246217769000979),(2018,1035953271506542656),(2019,1080990364875956252),(2020,1080990367291875392),(2021,132505782591621),(2022,8486321985118030757917),(2035,53332622417937),(2049,119687788505281716136804385),(2051,50583239565331),(2070,382843356084346909),(2080,1013427027972497541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cec0bf80a910b9 0x2cc2096c051025a 0xdf20bfc18b105e 0x18340bf422782f2) (w 0x89c00380b9112e 0x3041fa427980ea 0x227c23e86f51a6e 0x1d405c889704f2)) (q (w 0x72c3ae40c1800e 0xa5c0558247030e 0x4b40608898830f 0x146004800700a2) (w 0x57c08d825914b5 0x1abc03a87a700fe 0x186c0558fc91e76 0x30600480511e86))) (q (q (w 0x1d40f180df0505 0x106a08dc0091e76 0x62424080971502 0x78c143810f0f86) (w 0xe542a0409780ea 0x25a087c5170626 0x2479d80c10236 0x145c51b8eca812f)) (q (w 0x2a41368f428183 0x25c79d80510012 0x45c0e6852c812f 0x3cec096c07513ce) (w 0x61a0e6cf430156 0x3cec0e681878d62 0xe9c1d041cd9e86 0x9b618981e39472)))) (q (q (q (w 0x2ac0e68fc70a4a 0x73602880091e86 0x12a141c5f1112d 0x9c023404b9e76) (w 0xa1e0cc88bb1cb6 0x39e414382831131 0x12c141c003127a 0xc9215bc1370ca6)) (q (w 0xae635888ef0886 0x9444f3826b00fd 0xae408381031c72 0x2415b8f3b00ea) (w 0xade0e6809700a2 0xa6415e82fb03c5 0x108c03f847b07e2 0x186c0558f3b00ea))) (q (q (w 0xc4c0b8839685c7 0xb8c49e828308f6 0x2da2141c6530006 0x31e41ca83131ed2) (w 0xe9449e847b1aae 0x73415b82830042 0x73604b80510012 0x61c42582871065)) (q (w 0x1eaa0c3cf3b026e 0x17cc28b81871aca 0x215c42888531f8a 0x25c0288009039a) (w 0x17c405c8896830f 0x25c0c380990826 0x4b2028c00900a2 0x1443ee80090156))))) (q (q (q (q (w 0x3b7405d8790812f 0x2404b88890c1a 0x222c44885f3109e 0xa5204bc051110e) (w 0x146c60c80291836 0x18342d08be90a16 0x6e407488891366 0x4dc04b80650042)) (q (w 0x17cc446884f0012 0x144443888b1122 0xa60288887034a 0x58c0c1815d1071) (w 0x224442780090f4e 0x38e2014c02900a2 0x46c0d24097820a 0x2a4028888700a2))) (q (q (w 0xa602887dd0052 0x2a605583a50259 0x213a05dc0230529 0x2ea074c8870b16) (w 0x1d9c5f488e91a8a 0x20e401082b9046a 0x22242d084c701d2 0x213c3ee80090152)) (q (w 0x22442f98885111a 0xa402888871116 0x2ee03a82268153 0x1432054c0090152) (w 0x8d474b40e982e2 0xa4442884f110e 0x46e02880a90f62 0x1ec44278ba31071)))) (q (q (q (w 0xa52096c0510152 0x5760f886bd0a4e 0x1f741db8251028d 0x48403b87ec828f) (w 0x36c40f441638dce 0x1634379418785ae 0x7042ec86290dd6 0x24c42c8818705b6)) (q (w 0x41c3b387ed0026 0x22242d0814702c6 0x4b43588297074a 0x1f7400480750236) (w 0x14444588910be6 0x162c44240a98152 0x221c42788390237 0x14b2096c02900a2))) (q (q (w 0x1c7202bc11700ae 0x67405588890be2 0x34dc20d83a700ae 0x144445812d08fa) (w 0x4b600480750152 0x106a0b1c1eb1109 0x58c23e86f5089e 0x9ac3f689e705e6)) (q (w 0x51c14e807f020e 0x87409686b10042 0x213c3ee800900ea 0x26054802900a2) (w 0xa603a81770a8d 0x256a028cb410f51 0xfd41dd80390d9e 0x160422d854307ee)))))) (q (q (q (q (q (w 0x1abc79d847b0b0e 0xe1a01cc00900ea 0x38e201dc0750076 0x3b7c13d80350066) (w 0x57c7048997024a 0xa401d80390067 0xd600480751e76 0x1ecc3c9851902dd)) (q (w 0x10940c981770302 0x21401a80398846 0x2400086d90be6 0x3d6417287b8806b) (w 0xee4528f3b0052 0x210401d87f31131 0xd60048035114a 0x65c2d08e0306f1))) (q (q (w 0x2d04713845d0f6e 0xcc14585150b0e 0x2403a827308f6 0xcc0d183868067) (w 0xc000836900a2 0xa403a80351e86 0x1ee2019c0091e76 0x3cec01480331682)) (q (w 0x3d0c00380390012 0x2400086d9006a 0x264194832e8067 0xce00480330df2) (w 0x6ac4f289110e09 0x225201ac07f033a 0x46201cc8a5010a 0x4ac14e81a904e2)))) (q (q (q (w 0x1d408a810b0f96 0x36ca01dc6b11e76 0x70447a81ab0322 0x182c2ec85d70b86) (w 0x122c20e86d10796 0xc5c1d3867b0cfe 0x3042588ecb060a 0x2f82028c517058e)) (q (w 0xec01940a984f6 0x2f402841198012 0x4540d68e39081e 0x2c0198f3b00ea) (w 0x226c00480010072 0x14608c80071132 0x1b5c33d82a90955 0x208452c860d17ea))) (q (q (w 0x1c0288897000e 0x2400081190072 0x6b45d5877e8073 0x17cc7a18075022a) (w 0xcc00480010072 0x26419740338232 0x2408c80330073 0x14613d84848067)) (q (w 0x4208cc2fb04b9 0xd2019c0090066 0xd613d806f02f6 0x221c79d80290a75) (w 0x4019888b1072 0x262c3c8412b8012 0xcc0048001006a 0x20e409588850a76))))) (q (q (q (q (w 0x221c00480011116 0x2eac71c412b8066 0x1d408a81ad0076 0x4ae004812b0077) (w 0x14fc09283e50f61 0xcc79d8075030a 0x4ae095812d8012 0xcc095803b1071)) (q (w 0x146c0ab403b8012 0x324c39682951bc2 0x183455981c31e42 0xa444281f117d2) (w 0x221c430888d1e76 0xec44485a11c06 0x222c00480010be6 0x3f0c383412b8066))) (q (q (w 0x2f144a9874f0606 0x67c0b280cf0a3a 0x4ac3d88f8d1486 0x22341458e0313da) (w 0x168400085f310c2 0x221c445803b1112 0x14f2067c0090066 0x6b4095ce3900ea)) (q (w 0xcc0678839022a 0x18342e740cf8012 0x406787b1028f 0x221c01d88890012) (w 0x4b609680cf8066 0x6b402f814d07c5 0x1be403a8329030a 0x1b7c79d86b102b6)))) (q (q (q (w 0x33c09688390d9a 0x4400480330076 0x15bc5e540338012 0x7e427981ab012a) (w 0xee35786f704fa 0x161c22d8c550709 0x59401d8e79107e 0x3d543d482c3033a)) (q (w 0x20f403a8e9d00fe 0x2401986f704fa 0x2734167403b9e76 0x740ce81c11286) (w 0x9f4145807500fe 0x24019803b00bf 0x3d5413489088077 0xad403a8e9d00fe))) (q (q (w 0x108a067cf3b107a 0x33c1b480670fe6 0x1bdc13e86530076 0x14e201dc0090066) (w 0x1ac403a81150216 0x4b679d827d019f 0x45403f8c33064d 0xf8c13e801b00ea)) (q (w 0x6c0fc812d029b 0xec019827d0dee 0xac00b403b8012 0x1bdc329803b0072) (w 0xca00bc0090066 0x5c41c800900be 0x6c067814c802f 0x9f40fc8f3b002e))))))) (q (q (q (q (q (q (w 0x4400480330dee 0x84442640098012 0x3704118836d0086 0x5e537816b067a) (w 0x74c085839b0251 0x232019c5a5073a 0xeec020403b800e 0x4c41eb8075064e)) (q (w 0x25d404a405f922a 0xf5c03a8ccd0496 0x634211408d8012 0x32c00240cf811a) (w 0x22ec1fd8dbf0186 0x21c44b84891cb6 0x108c067803b171e 0x17fc5564005811a))) (q (q (w 0x1d41e0801d0436 0x24002803b83a6 0x1fcc41940059e76 0x1442988510076) (w 0x160048f3b011a 0x209c24e80530745 0x39ac1eb824f163a 0xecc099822a80a7)) (q (w 0x38e42e180b70166 0x5e420782f1023a 0x62c05e819d0136 0x1d46c78b4b0556) (w 0x15e401d82e70516 0x14c2d28d81061a 0x26e79d8009000a 0x169435685e907b6)))) (q (q (q (w 0x4c404d40b78012 0x86204dc009016e 0x227c04d88970bea 0x26479d800900a6) (w 0x14029875b000a 0x3f2a002c0091e76 0x1d438f8041199a 0xf5c31e8bcd0092)) (q (w 0x240028c290d3e 0xb4c1f884088137 0x3a246ff810306be 0x2de31e81d311da) (w 0x108c39a803b0a91 0x194c0048f3b061a 0x20ca067c09b000a 0x240678f3b0076))) (q (q (w 0x17dc1d48e2c825b 0x338420387490eda 0x4b46df84a9062a 0xfb442884890a2e) (w 0x33c425885910a6 0x194c00485cb0136 0x9d40de409b800a 0x1a64374826703a2)) (q (w 0x18f435681d30bca 0x166c3c940cf8dea 0x91412c827f0dd6 0x18f4356847d1a82) (w 0x26c12480990dea 0x1d6c79d8009000a 0x3cec002809b0492 0x5dc1c440058012))))) (q (q (q (q (w 0x4b60b485808137 0x153c00e827b0f12 0x4b62a7812c8267 0x1e2405480931221) (w 0x4cc0e78abf025a 0x302049c07502ee 0x145c0498f5504d2 0x3cec19d84231076)) (q (w 0x24e04680050012 0xa2c0c98177143d 0x23404984230fe6 0x252049c0050db2) (w 0x18f437b844901ee 0x30679d80528153 0x2400280930072 0x182c1d388da800b))) (q (q (w 0x2ac30d85c10b8a 0x19ac17f40938b4a 0xb1c00185190a82 0x73c00e40f78a2a) (w 0x2e3c212412d84d6 0x151402341338126 0x3a407b414d9cb2 0x396c013814d02e2)) (q (w 0x9e44b88b51176 0x145c30681d51365 0xa1c0b8810e81d3 0x9c074889f01ef) (w 0x9e28b809317f2 0x9c1f680931e31 0x145c01d80030266 0x23400280091e76)))) (q (q (q (w 0x38e2013c08d0846 0xd0c6c0820b03ae 0x2ac30d85df10ea 0x12435685a503b2) (w 0xec6ea883a81d3 0x43e04680091e76 0xccc1b88bd103f5 0x161c2a1843d186e)) (q (w 0x225c0b58cbd0b02 0x2fe416380030ca6 0x3da099c51717f6 0x4ca07bc2c70006) (w 0x1d410e812d141a 0x3cec087809301ee 0x9c329808d000a 0x3322013c5170012))) (q (q (w 0x23401388510a9e 0x14008808d0846 0x18f455080a8804f 0x22054c27d0dee) (w 0xea07bc0270182 0x2e201dc0091e76 0x43e0138099000a 0x225c2fa800504f1)) (q (w 0x26407b889f021e 0x3cec07440f7804e 0x57c0a5817e81d3 0x182c04c875b026a) (w 0xbb437a84790cda 0x208c4d2822d05ea 0x2824122866d07e2 0x32ac04a84791542)))))) (q (q (q (q (q (w 0xfe437a824901d2 0x1ab479d80f70c7a 0x1601380050012 0x9c00280530071) (w 0xed2002c0091e76 0x213c04688850076 0x1d02013c005110e 0x16ec1498a4f0202)) (q (w 0x18344a18bb31842 0x74444819d0382 0x1e4413d803500a2 0x20e421d87b11316) (w 0x1d40048f3b0676 0x37e45364035800a 0xafc0e08131149e 0x1d401a8b910b4a))) (q (q (w 0x221421d87b102ee 0x3cec19d8839011a 0x224444380090d5a 0x49a013c027000a) (w 0x2401380a9000a 0xe679d80b6806b 0x2212028c009004e 0x20e4145803510e6)) (q (w 0x1ec2029c00500a2 0x9f437b8e9d0876 0x221c79d8053109e 0x20e401a8885004e) (w 0x304013c00500a2 0x2e0c44240358012 0x366405e814480a3 0x213c4c1853f0316)))) (q (q (q (w 0x15e479d803500a2 0x1401d8839004e 0xd6008884e804f 0x20e4046811b110d) (w 0x1401a80050076 0x2e8c0c54051804e 0x20e402880270176 0xd4002808d0076)) (q (w 0x285a002c027000a 0x3f41cc40278532 0x1334011867b0922 0x3cc3b385450992) (w 0x1ccc1fd4023911a 0x4441940359c4e 0x14608582c48077 0x1282029c01110a9))) (q (q (w 0x20cc04e808d861a 0x2b444ad409d908e 0xb2c01f83ef0153 0x2f40ce84b90866) (w 0x1e1c03a8b6d13ca 0xd9451483650762 0x2541d88787013a 0x63c7a18701040a)) (q (w 0xfe79d80051356 0x256c71c80b107dd 0x286c43c83cd0596 0xec479d849512e2) (w 0x2a4270409d812a 0x125408580750cce 0x1479d803f0153 0xc4c02d403f8d5e))))) (q (q (q (q (w 0x2de5d387b480b7 0x9c401689111d41 0x173c3d440c19e76 0x63c01480e9940a) (w 0xa207bcf3b000a 0xc643c040299e76 0x141c4f281810546 0x39475e819d005e)) (q (w 0x471c8075065a 0x3dc08280050052 0x3040028015007e 0xfc24a8dbb1356) (w 0x143578a7b002a 0x330c27384708183 0x229441e87b50632 0x401480c1041a))) (q (q (w 0xc0028015007e 0xa1201fc00513aa 0x125c4ad86c50b4e 0xfc2878971013a) (w 0x544d58dbb09b6 0x3cec00284950d5e 0x1a40d8807e807f 0x16e0b8805a813b)) (q (w 0xfe0028c6d007d 0x90c4ad80d91501 0x30679d89ab02b2 0x3663d58dab0f51) (w 0xccc36a8ea51f99 0x147c18c816b06da 0x389c5fe877081ef 0xa2c5b680c5017e)))) (q (q (q (w 0x3dc419885910ae 0xc06c83190a3e 0x20f405b8852818b 0x3cc1e380c1018a) (w 0x12543578a7b09b6 0x4144ad40b7800a 0x29ec26d84b304b6 0x1abc05b8bcb03fe)) (q (w 0x3cec002803f092a 0x2dc6368004816f 0xa6c4de8c48816f 0x256c4cd80c112fa) (w 0x25c46dd84db0b4e 0x143c24a86af031e 0x1405b80c19e76 0x39e205bc00518da))) (q (q (w 0x8340c78fc51b56 0x24d2062c005016e 0x39e40798a810d8a 0x63c53d82ef09b6) (w 0x1abc06286f71796 0x2dc01f8005092a 0x31b400280c11e76 0x2754002403f800a)) (q (w 0xfe0028015007e 0x49405bc0e51c71 0x3ac04b40c195a2 0x1bc0604097964a) (w 0x992060c15f1c12 0x18e4396872f177a 0x28041b9836d0682 0x7cc1868c35075a)))))))) (q (q (q (q (q (q (q (w 0x3141b287aa818b 0x142c28c7b03fa 0x15bc04a84150a86 0x316005803f0ae2) (w 0x25406cc0751cd9 0xfc2b8856f01cb 0x135422540eb800a 0x2b4471c86671d7a)) (q (w 0x6404b83b100ea 0x15bc04a856b000a 0x316062803f0ae2 0x3de0b581650f55) (w 0x25c060410186ca 0x1406281010032 0xfc2b8856f012a 0x143c0738da6812f))) (q (q (w 0x2540028495012e 0x25e01f85710ade 0x228c41e831909cd 0x1840c780a90f6a) (w 0x22ac2b880050d5e 0x3cec04b803f0ad6 0x25c07588ab0276 0xf9a030c03f0ad6)) (q (w 0x15c404b806108ea 0xfe002803f0ad6 0x224a030c32b1125 0x17ac16940978a2e) (w 0x148a060c1d309d6 0x31630085fd0822 0x1fa01bc00b006d 0x148c03940eb8356)))) (q (q (q (w 0x43e06280728203 0x30208dc0f50e0d 0x3b7c71c40c19e76 0x4ce03a8200824f) (w 0x60c4e1413582f2 0x213c28b88528277 0x15942b483c2828b 0x5363198b888297)) (q (w 0x55e00e821b037d 0x56e00c8ef508c5 0x1ca2022c6fb0089 0x2520b1c305062e) (w 0x18920b2c4e3051e 0x5a604e85c3036e 0x2afa0b7cf3b0415 0x3cec5c341719e76))) (q (q (w 0x5fe79d892282f7 0x25f20c8cf3b194d 0x3cec4f341979e76 0x68e79d8fba833f) (w 0xc20d2cf3b1b61 0x3cec4ad40319e76 0x6ae79d835c8353 0x61a0dbcf3b09d5)) (q (w 0x3cec17041879e76 0x6f679d83f08373 0xa72067cf3b019d 0x3cec05441bf9e76) (w 0x73606a82d28153 0xf8409080af03d1 0x17120e8c2d31556 0x1a3434f8d730362))))) (q (q (q (q (w 0x9546d28e9b1c72 0x75608586b70ad2 0x48c08f80d105a5 0x11ac1e8841a83af) (w 0x46e07d811a83d7 0x52c0f8c5310129 0xc2c053414b8ad2 0x2bdc04e8660814f)) (q (w 0x379c0478359005a 0xb635a81d30b4a 0x18f43fa82210cdd 0x4a2047c6f704fa) (w 0x1ad40e982df044a 0x2de06a80b6813b 0xc3451c80870069 0xd628b86230196))) (q (q (w 0x21e0908155016d 0x6520aac6f90725 0x191c79e419581c2 0x7fe08182d283f3) (w 0xeec0d88de502d1 0x60c03784fc82d3 0x190c50485fe8307 0x2b5c42040818102)) (q (w 0x1604233857e8363 0x18c42a886dc8403 0x82e4608072840b 0x1e6c1a5815305d5) (w 0x54e35d8305051a 0x8462eb88f50bb1 0x88624a86a700d9 0x2282112c0731065)))) (q (q (q (w 0xfc424406780ce 0xfc44c42279076 0xfc428422b917e 0xfc456422d90be) (w 0xfc4624231912a 0x2c22b42359136 0xc241038dec8487 0x43414f86da840f)) (q (w 0x13c4f842458d6e 0x9262d682aa809f 0x13619f804d13f9 0x92e73586df18e1) (w 0x93e45b803f112d 0x95644f803f1191 0x96e44482371071 0x1b240e085430c09))) (q (q (w 0x221a12ec33f13fa 0x54449420d841a 0x1eca132c03f115a 0x224a133c7c1007e) (w 0x24742c24269800a 0x183413742738a96 0x20ec00a883884eb 0x32ac29581f084f3)) (q (w 0x21420f8c18f1a7e 0x2c039427b865e 0xa1628b8e128507 0xb4c69b8b631255) (w 0x31e24480c6850f 0x146c0fd428d800e 0x9cc0f98373186a 0xc340b5897b1a56)))))) (q (q (q (q (q (w 0x25a47c788fa83e7 0x3a420fdc28b0a9e 0x1acc22c846d093a 0x44c63a83bc84e7) (w 0x13f4094889f1d56 0x74c35a807509d2 0x229400a88988527 0xf469b42958526)) (q (w 0x4a4211889f1d56 0x74c03a84e90782 0xe9c816429d8d6a 0x1d469b89210f72) (w 0x22f42d381af042a 0xa5414e88a51116 0xf7c7554295858e 0xcc211889f013a))) (q (q (w 0xa9404a429d8d6a 0x42c0ea86b7051e 0x8ac44c88bd0db2 0x75614a829d114a) (w 0x194c7a184e9112d 0x37ec00e42958bea 0x108c2238075000a 0xd5411b803308a2)) (q (w 0x2642019c6b503a6 0x1d414781650dbe 0x229444c810b0d6e 0x75432982950066) (w 0xfe415088a083ab 0x2d5c42883d3012a 0x2c211883b042a 0x8de06c807503aa)))) (q (q (q (w 0x7ac0208e7b1d79 0xfc2418c6d079e 0x9ea11bc23700ea 0x108c41d88a10542) (w 0xa56002800b051f 0xa843da898915d5 0x8c4443883d1682 0xa541eb83cf192e)) (q (w 0x75411b80750016 0x544138c96846f 0x227c45583d71cd6 0x392211bc075046e) (w 0x2c150429584fe 0x210410a8857053b 0x8dc452822b117a 0x14147423783aa))) (q (q (w 0x8dc005818f00be 0x15940a5428f83aa 0x3e0a0a5c4bf04a6 0x40b43dc42298452) (w 0x5942b286910452 0x215c0828095074e 0x13cc4458d3707ea 0x8542c9836f03d6)) (q (w 0x22f40c7807508fa 0x8dc14788a51132 0x8de03a824a82cb 0x17d43298f27112e) (w 0x1c5414e827a8497 0xfd2147c18f000a 0x162151c3d308d2 0x38e41ed84a704ae))))) (q (q (q (q (w 0x3cc778840d01a2 0x1d44fe8cb10382 0x108c147883a80b3 0x95e0b2824b03aa) (w 0x75c08281090255 0x92c02f82568257 0xa74115424b82ca 0x75612581d51082)) (q (w 0x3f240c28169024d 0x22bc03a859303aa 0x17d412588a51132 0x2282093c1650ca6) (w 0x6bc06787b310da 0x392067c21510a2 0xa84450800507f2 0xa8c42880cf1076))) (q (q (w 0x22640058075042a 0x88c1c840cf913e 0x9f437d8ef5071e 0x33e067842281cb) (w 0x13020b2c075079d 0x5a61a888d514ba 0x3c020eac24304a9 0x94a111ce4f0736)) (q (w 0xd4446a8543089a 0x21740c28223108e 0x33c0b2825503aa 0x92e121822a83ab) (w 0xc3c18c8a9d1115 0x1140c286fb0f72 0x8ac45e824b10ae 0x8c2022c0cf03aa)))) (q (q (q (w 0x2294060883d053a 0x144c3a682a683ab 0x2fc4808249009e 0xc645a08f8d04de) (w 0xa2c453800b1b32 0x13e11886bb036a 0x4ca0dac46f0a11 0x20f402787b518ce)) (q (w 0x75442988a50182 0x33c02288a31156 0x21440ca827a809f 0x183413a8cd50f66) (w 0x2bac75540c18d76 0xa8c02c40cf83ae 0x225c060842280b3 0x1404688968183))) (q (q (w 0xd8a0cac0c11142 0x654428898506b6 0x108c06088a1000a 0xb62060c04f024e) (w 0x4ec1f48d0303a2 0xfc0e9810b0bd6 0x6540c28222832b 0x74611b80c0832b)) (q (w 0x4140848ef51c71 0x18cc37081d71606 0x3aa43dc8305062e 0x2c13a81e70a6e) (w 0x1aec0c288b90ca6 0x74445788570c1a 0x30402781270486 0x3bd46a5811e824f))))))) (q (q (q (q (q (q (w 0x8aa0adc18502b6 0x49e0608127046e 0x9720e8c30d17e1 0x304274883d07ae) (w 0x7560938231114a 0xc1c3da8c670369 0x75442988a70016 0x30409382311146)) (q (w 0x1d402c404f809e 0x21b43d981790db2 0x194c44c80331076 0x9ea019c04f008a) (w 0x63c0024059831e 0x13c02c80331142 0xcc02f804e8067 0x6143e5884080b3))) (q (q (w 0x2a6c110888a8183 0x1aec3dc83190182 0x92c42b81850256 0x166019804f00b2) (w 0x130443580f503ed 0x2e0453784610086 0xfc35982350016 0x3063298195044e)) (q (w 0x2d040c2812b04cd 0x52c44980c1045a 0xfc02c822b0b4a 0x13c2d480450066) (w 0x108c02f88a48067 0x2d3c019c04f0066 0x2740818286808b 0x20ca02cc07d009f)))) (q (q (q (w 0x1b6403e805901ca 0x211c198885c80b3 0x22202cc07d00b2 0x1d6c0e9809d03fe) (w 0x11402c889105ce 0xcc03e80990986 0x3e52022c03315ae 0x26b41dc8059976e)) (q (w 0x7410d87f70226 0x60c1e084fd0252 0x1d435a81d30662 0x2dc09884ce8183) (w 0x3044198ef51c0a 0x2b5c329807d00ea 0x39602280330486 0xb9a093c0750371))) (q (q (w 0x1d6c093814b95ae 0x114072888903a2 0xcc03e80990986 0x11f406c8a0a808b) (w 0x13c42486f50c7a 0x40c1698116809f 0x74c01c809d00c6 0x13e02782688073)) (q (w 0x7e41e0904102f5 0x3960e984d900ea 0xa7c15582d309fd 0x96419982db0512) (w 0x1e740b3837306da 0x1ab418681d30306 0x9a402788c9108e 0x1e7c0458294809f))))) (q (q (q (q (w 0x1a1c34581670686 0xfe429584bb1102 0x2dc1e980950336 0x1d440f8b5701b2) (w 0x114027809904d2 0x22e019807d0132 0xa2c1638b2b1965 0x264022808b009e)) (q (w 0x232027c03300fa 0x22e329883f171e 0x3c4a072c0e51719 0xc34046879704c6) (w 0x264134818301ca 0x2e0c04540e58ca6 0x114134804f01ca 0x13e019807d0132))) (q (q (w 0x20cc42486f90271 0x13c06082690072 0x1f4022809904d2 0x6140aa40398066) (w 0xe441988490183 0x1f404c804504d2 0x25201cc04f0066 0x36442f83d307f2)) (q (w 0x9a403a821516ae 0x30478c40e58132 0x3ef42494127971a 0x18442998b251a26) (w 0x139c0c283190f82 0x130c45b88c910be 0x2641348127058e 0x20c088413980fa)))) (q (q (q (w 0x23ec0598a4f069a 0x3844c7814901e6 0xc645148df70a66 0x139c5598f2105f6) (w 0x130c42a88590c1a 0x1d401982c700fa 0xcc03e84b50182 0xe407281270272)) (q (w 0x2640228269009e 0x48a01cc03300fa 0x17a2022c11f039a 0x1eaa027c13100aa) (w 0x15605e80e11b32 0x1d9a041c18f0071 0xefa04ec09d07be 0xd54228809d1bf6))) (q (q (w 0x16a4173825b03a6 0x144498ad7000a 0x26426180390106 0xf8a01cc03300fa) (w 0x7c41fa80811106 0x1d423e80d90dea 0x2046f188bc8103 0x1e640af8b4f117e)) (q (w 0x1f4209818309fa 0xcc2618039061a 0x2e0c420408380ea 0x20e01980390106) (w 0x210456b8155117d 0x20c42b81850662 0x130c03e80390826 0x17d404640398066)))))) (q (q (q (q (q (w 0x39f412782270526 0xc9c1dc80408107 0x10603a83d70906 0x2dc085839b0241) (w 0x63c041409d9856 0x712041c5cb0072 0x153c10740b38c72 0x2c045830d02d6)) (q (w 0x20c2e5803903fa 0x2d2041c18f06d2 0x74c27e801d02be 0xe2041c0750106) (w 0x162c01c40b59b56 0xe2072c0830b96 0x39411a8017802e 0xab2072c0830b96))) (q (q (w 0x2582050c2ab0142 0x1b8c2a18a53092a 0x28417e804d047a 0x81c4e58043018a) (w 0xe426080f3014e 0x1b6414584a30b96 0x1afc0728083067e 0x20c2e5803901ca)) (q (w 0x20e2fa84e6809b 0x2860bb812b0325 0x93c03383190105 0x284133818f0082) (w 0x1c4a041c04d045a 0xab415580251f02 0xe421d854f0516 0x3960fd8038814f)))) (q (q (q (w 0x29c182831710b2 0x18c03f41118946 0x23e13e808f0247 0x1eec093c1771899) (w 0xc5c182811101ca 0x128c01c843b014e 0x172c04180a780ea 0x30cc02c4083809a)) (q (w 0x40c08381130bfe 0x45c27e81290436 0x292441986ad003a 0x3a200ec07510be) (w 0x740dc8127011e 0x20c251818f00ea 0x762e58039009a 0x1104419405995ae))) (q (q (w 0x172c01c801d0a9a 0x1ea2041c04d00b2 0x6e4093808f99fa 0xe400e818f00ea) (w 0x16604180590b96 0x20e2e588e70071 0x274419401d803a 0x6e441d409d90a2)) (q (w 0x2740c7804100ea 0x760268059003a 0x10635f8905109d 0x14449803510bd) (w 0x2b7410140358516 0x213c42884890332 0x2c01a86bb0542 0x6345c6403583fa))))) (q (q (q (q (w 0x224c42f88a1000e 0x32c737404d800a 0x291472d90071b7e 0x213c0a288510912) (w 0x13435d82a1040a 0x15e400580350ca6 0xd600e85cb0072 0x14462801710bd)) (q (w 0x23da00bc5cb003a 0x249460480f30a86 0x25d464f8fcb0936 0xf5c02f8075192e) (w 0x13600b801d006a 0xd442aa81bb027d 0x216442e8855179e 0xf5c005825d109e))) (q (q (w 0xc9c1d38017009a 0xe401a805f07ae 0x228200bc01d0b96 0xe400288931e5a) (w 0xd6041801d0b96 0x2744205812f1d81 0xe046578c9b02de 0x73c1bd827d04e2)) (q (w 0x14f40c0811700fe 0xc9c64b8125007a 0xf5c4ba8c6b193e 0xd402f80750fa6) (w 0x172c01c8579002e 0x20e200bc01d000a 0x5c2208833050a 0x172c01c854d003a)))) (q (q (q (w 0xf61218850806b 0x224c42f8dd51141 0x742e58039000a 0x172c01e8035009b) (w 0x2240164035809a 0x74c03a802d8372 0x5c00e80051092 0x74c016403d806a)) (q (w 0xb603a801d000a 0xb441c8843038d 0x5c00e85cb0072 0x33a016c03d006a) (w 0x2c112403582ee 0xb0c7aa84b0807b 0xc9c1d3803d0a7a 0xf5c64b8839044e))) (q (q (w 0x148c02f807509d2 0x7400b802d0986 0x215a00bc5cb0072 0x3e5a00ec017016a) (w 0x19ec07e402d8a9e 0x13242a283c907fe 0x153c07f802d0e5a 0x16841c181f5019a)) (q (w 0x2c7e28349005b 0x2e0c0fe818f0946 0x217201ec01d002e 0x1cfc37a83a71daa) (w 0xd246fb87ab0726 0x2fc3b8404d8946 0x3fc0268d991f1a 0xd242d081f5019a))))))))) (q (q (q (q (q (q (q (q (w 0x2c42c885f1f8a 0x2e0c0c7828b0946 0xf42118017003a 0x1eec2f8802c803b) (w 0xb6005843b0f6e 0x61410a81550271 0x741b4818f0846 0xda409380a7005a)) (q (w 0x7603a818f003a 0x277c0e089c903d1 0x2d2c4f2819d004a 0x226c03a800b061a) (w 0x21441b085a113da 0x63c12785f10516 0x9600b801d0456 0x64c3d981471309))) (q (q (w 0x941b480a100ce 0x760c7801d049e 0x9627e81ff0089 0x141c0708ebd0345) (w 0x153c63d85810f56 0x572016c4fd02be 0x27a457686d70342 0x217430685a117d2)) (q (w 0x26240408df71452 0xd2427e802d0846 0x216442f88331f8a 0x74251801710ae) (w 0x7ca016c075031e 0x63c04588430016 0x220c67183f4807b 0xf421181f108fa)))) (q (q (q (w 0x2124045884701b2 0x7400b88411cf2 0xf60168075031e 0x3af432780bd0345) (w 0x2c58685070a36 0x117c0594045861a 0x1142a5858508ba 0xdb41d681fd0466)) (q (w 0xc3403a8d45152a 0x1efa022c02502be 0x25743e082630102 0x204091404d835e) (w 0x2d7a02cc0750946 0x176c0e083770b1a 0x18a43bc863b0792 0x97c2d082110e5a))) (q (q (w 0x1e7445a88c9186a 0x234232408382be 0x7f402680590106 0xdcc199823304b2) (w 0xc340c7801d06da 0x60c01c802502be 0x5c01680450846 0x2047a1404d807a)) (q (w 0x114211804d1eca 0xb40c78017007a 0xf605b8120805b 0x1d420c817b010d) (w 0x3046c48422808b 0x345a026c8490f52 0x141c530858707c6 0x45471c83b91d7a))))) (q (q (q (q (w 0x1d40938017035a 0x940af83310846 0x1f047f3879e80b3 0x940c0805914a6) (w 0x49c02683310846 0xb6016801d00ea 0x228435880170089 0x7600e802d1076)) (q (w 0xb600e83fd15ae 0x2022cad7011d 0xe421182151ca6 0x740168127008a) (w 0x55c1e0402d80ea 0x5ec09080d506ae 0x1d40c782c70832 0x745a7802d002e))) (q (q (w 0xb640e58170808b 0x5ec01e404d8136 0xc7c000801b0832 0x940af8c7b0f72) (w 0x108c2a68075024e 0x7400b80450662 0x1114078402d805a 0x234c49786170492)) (q (w 0x63c44b81e716da 0x226c251828b067e 0x2dca01ec30d0d76 0xf441d802502be) (w 0x96016801d061a 0x2db430b80f10491 0xc6413788d50ac6 0x1d409388970f66)))) (q (q (q (w 0x226c251828b031e 0x94428801d0d76 0x387c3d9403d805a 0x20ec32f8075024e) (w 0x740128851007a 0x3cb4211401d805a 0x2444987151092 0x6c2012c017003a)) (q (w 0x1092016c025002e 0xb456b8839018e 0x52c012801d0a9a 0xac2012c025003a) (w 0x67477087c10632 0x72c075807f0356 0x63442f808904fa 0x1d47b288c9012e))) (q (q (w 0x22fc00380850846 0x7400488930e2a 0x222a016c025002e 0x11645c803d838e) (w 0x153442780c707d9 0x7400b80451cfa 0x2d3c3ad4045805a 0xb400e80450846)) (q (w 0x22e401e8038808b 0xe6016801d002e 0x387c011804d0f61 0x9f400e82f90666) (w 0x942a6831f0002 0xa340228039005a 0x8e01c802d0a9a 0x940158561063d)))))) (q (q (q (q (q (w 0x108c01c8045005a 0x53c65840238046 0x148431a82091b52 0x2c10b86d5125e) (w 0xc3435d8e990516 0x228444c889b067e 0x7444280170012 0x54421140258046)) (q (w 0x2214005802504f6 0x2401188a11136 0x1cb2012c017003a 0x2dcc1ba81530426) (w 0xc3435d800b068a 0x2d040d787b28057 0x316444a80251076 0x228435d8885061a))) (q (q (w 0x8c00b801d0012 0x108c01b88a0804b 0x2214004802504f6 0x2600b8023003a) (w 0x130c1138dab0459 0x2425182650012 0x43c41988e7003b 0x7400484c30016)) (q (w 0x1b42998a288047 0x1aec02a86870976 0x20cc429849502d2 0xd1401588d2804b) (w 0xc3466a89010842 0xae01986bb03de 0x9400484c3018a 0x7600e80090046)))) (q (q (q (w 0x2426180c50505 0x32c0ce8a3a8047 0x16ac00681e90386 0xdb412c81c101ea) (w 0x5ac53782cd0086 0x1d4005833d1b82 0x22fc1458cc1118a 0x89c00b8009007e)) (q (w 0xfc26180231126 0x217a006c01d0012 0x34427885902a2 0x74004803f0016) (w 0x96413f8238801b 0xaa011c8ab03d2 0x2152012c0090986 0x1a1c349860b1d8e))) (q (q (w 0x5a44fd82af1286 0x121c768811b080e 0x386c6e5830502c6 0x24bc2b180f50ba6) (w 0x235416689f10086 0xa2c0fe800b06a2 0x1aec74c8009042e 0x74012884f1066)) (q (w 0x7f4261800d0066 0x46c80140258012 0x36a47868219185a 0x2c19e8079059a) (w 0x30c1458cc1061a 0x89c1168b4b0196 0x3401980251126 0x2401f84c3003a))))) (q (q (q (q (w 0x8a48168266801b 0x106c1d384df0d22 0x11f469b85651a96 0x8c41ef836f0b26) (w 0x7ac04a849b031a 0x1d412a889309e6 0x8b47b285f3031e 0x5c0068025117e)) (q (w 0x36004803f0986 0x13da00ec0290011 0x12c433f81c3082e 0x3244ff85870aa6) (w 0xa2c4498061105a 0x5c01f88c5117e 0x9600484c304ce 0x128c00c80630a59))) (q (q (w 0x1d400e8fa9004a 0x2401f88e7001a 0x2d041334019802e 0x63c012c893003a) (w 0x5c47380191eca 0x34004803f0986 0x107406584b08033 0x100c08d87510a42)) (q (w 0x1a1470d830502c6 0x156c2fe85d301ea 0x27c416680430ac6 0x2c1a888d5125e) (w 0x1aec145823b0986 0x130c0198009042e 0x3ce410640298012 0x5c03a821500fe)))) (q (q (q (w 0xcc2f984b504fa 0x1ed41b480090986 0xda42f984b5042a 0x242618033003a) (w 0x56c01240298052 0x130c00c80290462 0x660068009007e 0x2124006801d011d)) (q (w 0x9600c8009007e 0x1ea42618b4104f1 0x24012883d003a 0x1012006c019001a) (w 0x34406e89c70352 0x42c03a8121058e 0x213c54f87aa8033 0x2a435d8a2916e6))) (q (q (w 0x1d4780815f0d6e 0x76004800d0032 0x4840af80bd03c1 0x3408586b71e02) (w 0x6400440258012 0xb4c0124019801a 0x96185800d053e 0x5b4118813b0f3d)) (q (w 0xb74199836d1b9e 0x64133830b004a 0xfc261801d045a 0x24006810b0d6e) (w 0xb741bf87628033 0x13ec0e580af049a 0x9f40f581b700fe 0x1d40908f010d6e))))))) (q (q (q (q (q (q (w 0x13143dc401d8216 0x290466f888a804b 0x36dc7048555004a 0x4844ce801d0002) (w 0x1adc054810b00ea 0xfc00684c3006a 0x600c80170012 0x22ac00dc01b0039)) (q (w 0x130c0008033098a 0x340858017007e 0x1f2a000c0190012 0x640068009030a) (w 0x38247718254803b 0x36dc00d80610f3e 0x42c35b80170152 0x64261800d006a))) (q (q (w 0xfc00e8001115a 0x9c407540018012 0x4a47a181cb049a 0xfc00b80750036) (w 0x24006810b0d6e 0x600e80010032 0x115421f8c270789 0x120c0c884fb1a0e)) (q (w 0xf5c359800f0212 0xee422981588013 0x384038811d0fee 0x42c282400d82ea) (w 0x5e0008026801f 0xcfc26580f309f1 0x405c40198c56 0x414d841e8037)))) (q (q (q (w 0x1adc073800e803b 0x694412400f8002 0x9603b81ed022e 0x14b402e81890ead) (w 0x17c03a8057022e 0x9e000804b0156 0xa671c80690a59 0x9a015c26d0f81)) (q (w 0x9e00d857906d2 0xfd44ba809114ed 0x1fc08b80571cca 0x17c03a87a70052) (w 0x4055861b06a6 0x9e00d80270af2 0x51462c811913f5 0x1aec2bc818f109e))) (q (q (w 0x44116402d8002 0x4442840338002 0x239c01d40358002 0x9e00080270066) (w 0xce2a686bf09c9 0x11ec019802b1125 0x63c00280ab0096 0x45a015c001004e)) (q (w 0x1d4468819f039e 0x63c35f84250066 0xce00080ab0986 0x145c0428093117d) (w 0x1401988931192 0x9c0158001031e 0x217c055802c804f 0x40c78011000a))))) (q (q (q (q (w 0x13443c84027804e 0x1ec417b836d02da 0x4442780ab0096 0x9a419f8001031e) (w 0x63c4488011109e 0x415e402b8002 0xce00082c0805b 0x3b201bc0010575)) (q (w 0x406940398002 0x10e00080da807b 0x3ba022c00101c5 0x4287404d8002) (w 0x166000861a80ab 0xa6202ec001052d 0x4354405f8002 0x1b6000894c80c3))) (q (q (w 0x1e1a038c0010b69 0x43d040778002 0x20600088dc80f3 0x5fa041c001121d) (w 0x414040878002 0x22e00089468113 0x218a046c0011295 0x44b8408f8002)) (q (w 0x24e000890a8123 0x241a04bc0010fdd 0x40cb409b8002 0x2860008980813b) (w 0x26ca053c0011351 0x44a740a98002 0x2ce0008a02815f 0xa4205ac0010f45)))) (q (q (q (w 0x44ab40b78002 0x2f600085588173 0x289a05fc00103b9 0x432640c18002) (w 0x31600087a68187 0x8fa063c001043d 0x40ec40c98002 0x33600087fa8197)) (q (w 0x37a067c0011449 0x407340d18002 0x35600080d681a7 0x2aa06bc001096d) (w 0x400840ab8002 0x11e00080468023 0x94206dc00101f1 0x401040dd8002))) (q (q (w 0x29600080a48043 0x5ca06fc001076d 0x41a940e18002 0x12e000804a81c7) (w 0xe32072c001048d 0x400940e78002 0x2ee00080ba8027 0x872074c001073d)) (q (w 0x423940eb8002 0x196000806481db 0x14a077c0010959 0x401d40538002) (w 0x600080508077 0x16407185930051 0x14940f140518156 0xbec5ab80ab0f6a)))))) (q (q (q (q (q (w 0x15c0de805f005a 0x38c01480b100fe 0x172c01380590096 0x142014c02b0156) (w 0x6c01388ab0b96 0x9c455802b0132 0x8bc0b740298052 0x181c04a80a3002e)) (q (w 0x111405f860b0c3a 0x24bc49b82130c52 0x214c118833f0d76 0x32c008863f0d66) (w 0x22ac21181df0b4a 0xa40138059114a 0x2ac071836e802f 0xc440b0402d80b2))) (q (q (w 0xb24469892f0602 0x6c01680168097 0x28e01580170132 0x1404c8273113d) (w 0xa400b80a3117a 0x211a00bc18f0056 0x5c013883d005a 0x9c00b818f05ce)) (q (w 0x22943148c26802f 0x214c19f8d67125e 0x108c01380170022 0xcfc6b34029804e) (w 0x9cc02880288057 0xa436c80170ca6 0x17e02f816e805b 0x6a00fc18f003d)))) (q (q (q (w 0xb4014801f0132 0xa61398050803f 0x5c329818f000a 0x7c01382310036) (w 0xb600288a08037 0x14600280991159 0x7c13480270036 0x1f4118401b831e)) (q (w 0x5c3298028803f 0x6c013883d000a 0x9c0c782e7031e 0x38c71c40178036) (w 0x5c0558059014e 0x5c07280ab004a 0x25c0f583cc802f 0x25c2838e3c8037))) (q (q (w 0x945cf87aa804b 0x6e04b85070036 0xc00d820b10b9 0x214444d80728037) (w 0x384200dc0030036 0x100c1e688a507ba 0x398c2a186170f6a 0x234c4fd8ba317f6)) (q (w 0x25c283833f0d76 0x225442980171146 0x6e001801b107a 0x2234012c1c9109d) (w 0x40200dc0030036 0x353c25d4027858e 0x9c54780650a0e 0x9e0108055092a))))) (q (q (q (q (w 0x148c013886100e5 0x3740194027858e 0x6a014c055009a 0x21940394027804e) (w 0x6c1638523004e 0x10c08680bc804f 0x17403280291c72 0x2254019c6b700aa)) (q (w 0x9e00d8027110e 0x9c427803310a1 0x24471c401b8036 0x34c2578109020a) (w 0x36940a1809a804f 0x50c2144043823e 0x424082808b1c72 0x125402a83cd0086))) (q (q (w 0x10e03b809701a6 0x3ec7984027804e 0x3424783817d04c2 0x15544ed88f70376) (w 0x223441c8059867e 0x162013c01b004e 0x6c013883b1136 0x228c0358096804f)) (q (w 0x9c4438895002e 0x174442a40278036 0x1dc1d380970a0e 0x5c3298f19002e) (w 0x6c013884f10a2 0x2c7a013c0330037 0x704274888b1606 0x174329810b05be)))) (q (q (q (w 0x16600b88890d6e 0x148c01388610049 0x39a012c01b058e 0x2252013c0211f5e) (w 0x2144432806b80e6 0x6c1638523004a 0x96001810e8037 0xf402281a918d5)) (q (w 0x1ce00b80750242 0xb4406e81c10045 0x1d403980f3118e 0x9441e833f0946) (w 0x328403f40238036 0x22944ec800904b2 0x1b64062801902be 0x3c9c190879500de))) (q (q (w 0x9441e80170ca6 0x51454740098046 0x128c429813302be 0xaca00cc0090036) (w 0x643d5885301ee 0x38e2004c01b0012 0x1d4090803d008a 0x5ba00cc0650216)) (q (w 0x23401b82f501be 0x6e0098e39007a 0x6a004c0190011 0x226c035401b965a) (w 0x26004885110ca 0x38e402680dd006d 0x9606e8e388047 0x37c06e82451c71)))))))) (q (q (q (q (q (q (w 0x44004403d80ca 0x8e05c80228013 0x6e00080e10035 0x2d40cd83d51c71) (w 0x36475e841b00c2 0x1366f48094808b 0x4b4075805f010d 0x22030c07500bf)) (q (w 0x9ac1df406b95ae 0x1be02e80870396 0x80203bc017107e 0x3f479a81b30eb2) (w 0xce42fe8635086a 0x17c42d088d3124e 0x222203fc6bb0a9a 0x1edc0108ecd00ee))) (q (q (w 0x2c03f88b5107e 0x1de00b854d1d2e 0x1ad407780e91c71 0x22bc41f807f81b6) (w 0x2102043c01700aa 0x37fa030c06f00c2 0x1ee402e81d30102 0x1fc423406f8f52)) (q (w 0x34c0378061117a 0x1862a68e9700aa 0x15344578441107d 0xad471e406f802e) (w 0x153463c888a80ff 0x23606e83c08103 0x153401084410101 0x18603b806100fe)))) (q (q (q (w 0x3bc03a817b0149 0x130c2f883ed00aa 0x1fda03bc01710aa 0x74c35a82df011a) (w 0x20cc02e807710ae 0x44035800900c2 0x21c18f883e80c3 0x1e2a03bc0170a9a)) (q (w 0x1eac4c58833001a 0x3f44a9830705aa 0x17f45f88c930d86 0x3aa446989270482) (w 0x2c35d854d0bea 0x18400480770c1a 0x214037400d80d6 0x2c0a035c0171112))) (q (q (w 0x1c21289270882 0x194c2a684c30bea 0x24006804100d6 0x2403e801100c2) (w 0x362fa80068013 0xf6402b81050049 0x11f420d807500e6 0x4d43db4025802a)) (q (w 0x2400a88891afa 0x5c44b8053002e 0x5c5a780528083 0x15401840538082) (w 0x2e8c00a87b280af 0x23a00ac00900ae 0x1740148eab01a6 0x154251800904f2))))) (q (q (q (q (w 0x9200ac015002e 0x24163802582ca 0x2400c802480af 0x390405d818a804b) (w 0x254a030c33f0012 0x11142ad804b034e 0x276449788d31802 0x1aec16a8c2f068a)) (q (w 0xb9c010889b00a6 0x242bc802500c2 0x1efa010c0150016 0x244488d7d0176) (w 0x36ba00ac0150042 0x15c01a402181a2 0x9600a801110ba 0x4401280191065))) (q (q (w 0x6a00ac015006a 0x6600880650d6e 0x31a00dcb4f0029 0x17407780ed0fee) (w 0x34c35d8ad70076 0x130c00480110eb6 0x5600a801b004b 0x11200dc04d0835)) (q (w 0x11f40698075168e 0x11f406780c90036 0x8dc3dc401b802e 0x2400a802b0176) (w 0x2404418836c8057 0xc4c01ac00911a6 0x5432986ff0056 0xae19f86d906d2)))) (q (q (q (w 0x234c41785071e91 0x225c306842713f6 0x194c37f833f0056 0x2436c8369002a) (w 0x17d40a0402b802e 0x148c41f8a0504f2 0x5c00a86530012 0x1eda015c00b0056)) (q (w 0xc4431986310dc2 0xd449783130602 0x84199805909b2 0x1adc007810b0002) (w 0x5432980090db2 0xc440a64001802e 0x109c4fd85370602 0x9c30685f5110a))) (q (q (w 0x2c00a86d9112e 0x5c01582c70a46 0xb1c29186ff0002 0x5432986d90056) (w 0x252000c00b06d2 0x1c434685f91d22 0xf5c55c81db0112 0x1adc02e80091cd6)) (q (w 0x28401780368017 0x1eac0048df701a2 0x79c18382fb001f 0x442a88590c1a) (w 0x4400b8003002a 0x35400587b88043 0x194007803d006e 0x5430681e705f6)))))) (q (q (w 0x2fac29b862b060e 0x4020860d0bea 0x841638523002a 0x226425380228017) (w 0x14dc17d86290c56 0x2413d85f503ce 0x1834000889b10ca 0x5c00a800b112e)) (w 0x3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1040470),(1,1491011),(2,2089172),(3,6980034645),(6,62129185677397),(8,193),(9,1540229),(11,229),(12,17047412919),(13,16175079637),(14,134154714120339),(15,15033417824),(17,14295728262),(18,8523538496),(20,14295646341),(22,117661972283478),(24,134155519828125),(25,118211795746999),(27,12617810068),(28,14295474325),(31,2089175),(33,14430150813),(34,132505916842192),(35,240187571662421413568224395268),(36,140203907670151),(39,1108012517093990535),(40,954832396678258773),(42,2007253),(45,53330743664669),(46,1499315),(47,1085494518084771976),(49,139649050722388),(51,963839597006733376),(52,1122437),(54,100065558036534),(58,137),(60,134152365383828),(61,18611342133929470888028653979716567105),(65,15235055764),(69,1098986623591415942),(73,14295908485),(74,14631420108),(78,990909030104359046),(79,12282159236),(84,81371444584540),(86,53332152680477),(87,139647976980564),(88,1122439),(89,14295728306),(90,14765695123),(91,117112082014301),(93,1843357),(94,9076897068139576213652),(96,14161313940),(97,14295687332),(100,15101239501),(102,5460745209757303578709),(103,15101288661),(104,1286293),(105,1745045),(107,16577233044),(110,1351813),(123,105563586043937),(158,123709353992340),(195,7047507517102942773384),(204,61578758774869),(223,140200014872726),(233,15503646887),(242,11208532105),(248,1148550411231936725),(275,100064014549046),(280,123153758814294),(282,8456593494),(283,15503990999),(295,125352782102614),(298,131949851967574),(307,85770363387932),(308,14228111444),(315,1098976171250950205),(361,1196169),(400,62126769496081),(423,1112489724348448852),(434,14295867549),(457,1153061707440627872),(486,121510330744989),(525,1704134),(592,959328850017034300),(602,16107044928),(660,6752310062980900307046),(709,53332152950839),(879,15101280465),(903,1098998719897116820),(937,7858979570274506940476),(1081,47833118335026),(1221,62128917241873),(1282,1080989267109191734),(1308,50583239688252),(1349,53332622934081),(1447,8523538497),(1458,819740898450972726),(1489,4362526749),(1574,117108727062664),(1611,1026937276561686660),(1630,6778691661),(1697,508966138433806372),(1712,83017289097266),(1764,127007553347720),(1791,1040435979809603750),(1797,1148550411634393254),(1820,9798992004),(1824,4362584093),(1846,132505447014536),(1877,100615448461398),(1902,4169450606599229415441),(1911,132506654990502),(1932,1080989267780247616),(1953,131956832239721),(1970,1144040764491153513),(1974,1080989265364328476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2720568 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2004c0dd030d 0x60008025169e 0x228c0188ba30f6d 0x22dc00280550b16) (w 0x2e0008017049e 0x20fa007c0751899 0x482005c0170016 0x34c05982891ac2)) (q (w 0x401182270162 0xcf40b5836d05f6 0x2a2a00ac001044e 0x99c06880cd00f6) (w 0x9a428b805b197a 0x17c411a8003002a 0x99a00ac0010016 0x405d80219746))) (q (q (w 0x411380150462 0x50c1ea808a802b 0x11ac022841b07ee 0x3c03a870f012a) (w 0x8e01c805506ca 0x962c580bb003d 0x1efa013c001002a 0xa2400d82770942)) (q (w 0x1c19e88731c82 0x7c2f8802b80aa 0x1c13480270b16 0x400585f1002a) (w 0x281476e8788804f 0x3c0118175108e 0x154018801f002e 0x17c400a800704d2)))) (q (q (q (w 0x3e00080270016 0x7c3a9801b108d 0x3c3d48b6500b6 0x9a4001802700da) (w 0x5400585f1000e 0x3aac0df400b8002 0x34c01480791142 0x402e80550066)) (q (w 0x1400c802c801f 0x3e0008369001e 0x30c04f834f0179 0x128c02a802901a6) (w 0x1a00ac00100ba 0x5413480051eca 0x2c2e58369001e 0x82003c001002e))) (q (q (w 0x28e2005c0010086 0x145c00983a705f6 0xf5c00f8c9707e6 0x5c134823700ea) (w 0x1c45f800b0002 0x2e00088491142 0x24c090804f1c71 0x35c060808300ea)) (q (w 0x18c0578055003a 0x400388bf04d2 0x12a41d58046801f 0x3428b805b0332) (w 0x22dc251848900a2 0x2c00780170002 0x2e00080031092 0x5d412a83210f25))))) (q (q (q (q (w 0x99a006c0010046 0xcf4092800d1c82 0x20ec00080d300ea 0x36005803f000a) (w 0x272007cf6d0055 0x667058eef079a 0x62010c0010049 0xb4c24c801d03ca)) (q (w 0x6602a805f0092 0x162c00f801b001d 0x5c00280210f6e 0x3d0c015400f8002) (w 0x1b7c6e48017115e 0x6c06480cf012a 0x16c00f401b80ea 0x1c00781370036))) (q (q (w 0x1e22007c001000a 0x5d4423801f1316 0x1d409280190176 0x400284a300da) (w 0x4940af80ac8033 0x6e251806d00ea 0x7604a86df1b91 0x6c00f80c9019e)) (q (w 0x210403a80190f52 0x340018007001e 0xe000800b000a 0x34c03a813d0039) (w 0x54002400b819e 0x4a006c001117e 0x37fc04f80690012 0x17400681d30a52)))) (q (q (q (w 0xc1b480070002 0xc008885e8007 0x2b43d540078002 0x9a4001802301ee) (w 0xfc03380110002 0x400184b5000e 0xbec35180b28013 0x34c0548753016e)) (q (w 0x5c42a86531e32 0x400482690006 0xb4c73640098022 0x159c2c48095016a) (w 0x1bd40f883930ada 0x12d4008800310a6 0x9a400180070012 0x67401b400d8002))) (q (q (w 0x18343a98d4305f6 0x3c64069800b10ae 0x5c00188550ca6 0x24134800310a6) (w 0x60088001001a 0x1c00084a30009 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4019 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4101,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1228,(R u100 Z2056 100),(R u57 Z2927 57)⟩,⟨Z532,(R u62 Z1504 62),(R u101 Z2320 101),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u76 Z820 76),Z1646,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2795⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),Z2112,(R u121 Z2943 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1529,(R u62 Z2346 62),Z3501⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3941⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z2839⟩,⟨⟨Z466,Z4154,Z466,Z466⟩,(R Z1338 u92 92),(R Z2169 u108 108),(R u57 Z3117 57)⟩,⟨Z705,(R u15 Z1561 15),(R Z2381 u126 126),Z3641⟩,⟨Z936,Z1757,(R Z2589 u116 116),Z3960⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4081,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1197,Z2025,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u76 Z498 76),(R Z1392 u92 92),(R Z2220 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z779 15),Z1597,(R u15 Z2401 15),Z3704⟩,⟨Z988,Z1811,Z2639,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4024 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4116,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1235,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨(R u76 Z547 76),Z1511,Z2330,Z3322⟩,⟨(R Z827 u79 79),(R Z1653 u92 92),Z2465,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z2806⟩,⟨⟨(R Z429 u137 137),Z4136,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1305,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨Z650,Z1540,Z2351,Z3521⟩,⟨Z921,Z1729,Z2541,Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R u101 Z1986 101),Z2850⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,Z1353,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z720,Z1566,(R u15 Z2386 15),Z3651⟩,⟨(R Z959 u20 20),Z1782,(R Z2593 u116 116),Z3984⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4085,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1214,(R u100 Z2042 100),Z2899⟩,⟨Z502,(R u21 Z1458 21),(R u37 Z2278 37),Z3258⟩,⟨(R u15 Z786 15),Z1606,Z2413,Z3774⟩,⟨Z1027,(R u100 Z1851 100),(R Z2644 u116 116),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u101 Z1901 101),Z2766⟩,⟨⟨Z399,Z4120,Z399,Z399⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨(R Z564 u79 79),(R u62 Z1515 62),Z2336,Z3384⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u92 92),Z2476,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2814⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1551 u126 126),Z2366,Z3547⟩,⟨Z925,(R u100 Z1749 100),Z2553,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u101 Z1996 101),Z2858⟩,⟨(R u76 Z486 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2209,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z727 15),(R u15 Z1572 15),Z2390,Z3666⟩,⟨Z970,(R u100 Z1796 100),Z2606,Z3988⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4089,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1219,Z2046,(R Z2908 u116 116)⟩,⟨Z510,(R u85 Z1481 85),(R Z2299 u173 173),Z3262⟩,⟨Z793,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2425,Z3816⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R u100 Z1867 100) u116 116),(R u60 Z2649 60),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R u62 Z2771 62)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨(R u76 Z602 76),(R u62 Z1519 62),Z2342,Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2484 u108 108),Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z1958,Z2829⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1333,(R Z2165 u108 108),Z3105⟩,⟨Z684,Z1557,(R Z2376 u126 126),Z3613⟩,⟨Z929,(R u100 Z1753 100),(R (R Z2565 u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,Z1182,Z2009,Z2863⟩,⟨Z492,(R Z1388 u92 92),Z2216,Z3211⟩,⟨(R u15 Z734 15),Z1584,(R u15 Z2395 15),Z3694⟩,⟨Z980,(R u100 Z1800 100),(R (R Z2616 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1223,Z2051,(R u57 Z2923 57)⟩,⟨Z528,Z1496,(R u101 Z2311 101),Z3300⟩,⟨(R u76 Z816 76),Z1636,Z2435,Z3825⟩,⟨(R u21 Z1049 21),(R u37 Z1875 37),Z2700,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4020 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,Z1230,Z2057,(R u57 Z2928 57)⟩,⟨(R u76 Z541 76),Z1506,(R u101 Z2322 101),Z3317⟩,⟨(R u76 Z821 76),Z1647,(R (R Z2459 u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2798⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1282,Z2117,(R u121 Z2944 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1532,Z2347,Z3505⟩,⟨(R Z904 u20 20),(R u101 (R u65 Z1703 65) 101),Z2511,Z3942⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R u37 Z1970 37),Z2840⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,Z1339,Z2170,(R u57 Z3118 57)⟩,⟨Z713,Z1562,Z2382,Z3644⟩,⟨Z954,Z1758,(R Z2590 u116 116),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4082,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1202,Z2031,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u76 Z499 76),Z1393,(R Z2221 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z780 15),(R Z1600 u79 79),(R u15 Z2402 15),Z3742⟩,⟨Z1016,Z1817,(R Z2641 u116 116),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4025 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),Z2753⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4117,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨(R u76 Z548 76),Z1512,(R u62 Z2332 62),Z3325⟩,⟨Z830,(R Z1654 u92 92),Z2469,Z3903⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2811⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨Z651,Z1543,Z2356,Z3524⟩,⟨Z922,Z1732,Z2547,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4065,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z2853⟩,⟨Z479,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨Z721,(R u15 Z1569 15),Z2387,Z3661⟩,⟨Z967,Z1785,Z2594,Z3985⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4086,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1215,(R u100 Z2043 100),Z2905⟩,⟨Z503,(R Z1470 u157 157),(R u37 Z2281 37),Z3259⟩,⟨(R u15 Z787 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3795⟩,⟨(R Z1036 u92 92),(R u100 Z1857 100),(R Z2645 u116 116),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4029 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u62 Z2767 62)⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,(R u57 Z1251 57),Z2086,(R u121 Z2936 121)⟩,⟨(R u76 Z592 76),(R u62 Z1516 62),(R u62 Z2339 62),Z3412⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u92 92),Z2477,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2815⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2152,(R u121 Z3039 121)⟩,⟨(R Z669 u69 69),Z1553,Z2368,Z3560⟩,⟨Z926,(R u100 Z1750 100),Z2560,Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u101 Z1997 101),Z2859⟩,⟨(R u76 Z488 76),(R (R Z1367 u59 59) u155 155),Z2211,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z728 15),(R u15 Z1573 15),(R u15 Z2391 15),Z3668⟩,⟨Z971,(R u100 Z1797 100),Z2607,Z3989⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4090,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1220,(R u100 Z2048 100),Z2909⟩,⟨Z512,(R u85 Z1482 85),(R u101 Z2304 101),Z3263⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3817⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u60 Z2652 60),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2776⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u62 Z1520 62),(R u62 Z2343 62),Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),Z2485,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),(R u37 Z1959 37),Z2830⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R Z1335 u92 92),(R Z2166 u108 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z698,Z1558,(R Z2378 u126 126),Z3632⟩,⟨Z930,(R u100 Z1754 100),(R (R Z2567 u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4074,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1190,Z2011,Z2872⟩,⟨Z495,(R Z1389 u92 92),(R Z2217 u108 108),Z3231⟩,⟨(R u15 Z743 15),Z1586,(R u15 Z2398 15),Z3697⟩,⟨Z982,(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179),Z3995⟩⟩,⟨⟨⟨Z291,Z4094,Z291,Z291⟩,Z1225,Z2052,(R u57 Z2924 57)⟩,⟨(R u15 Z529 15),Z1500,(R u101 Z2313 101),Z3310⟩,⟨Z817,Z1640,Z2439,Z3854⟩,⟨(R u21 Z1052 21),(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4021 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z4114,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1231,Z2061,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z542 76),(R u62 Z1507 62),Z2325,Z3318⟩,⟨(R u76 Z822 76),Z1648,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R Z2803 u126 126)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,Z2124,(R u121 Z2945 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1537,(R u62 Z2348 62),Z3517⟩,⟨(R Z906 u20 20),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u37 Z1972 37),Z2841⟩,⟨⟨Z476,Z4160,Z476,Z476⟩,(R Z1340 u92 92),Z2188,(R u121 Z3143 121)⟩,⟨Z718,(R u15 Z1563 15),Z2383,Z3645⟩,⟨Z956,Z1763,(R Z2591 u116 116),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4083,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1205 u20 20),(R Z2033 u36 36),Z2888⟩,⟨(R u76 Z500 76),Z1447,Z2222,Z3247⟩,⟨(R u15 Z781 15),(R Z1603 u79 79),Z2409,Z3756⟩,⟨Z1018,(R u100 Z1845 100),(R Z2642 u116 116),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4026 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u101 Z1896 101),(R u62 Z2764 62)⟩,⟨⟨Z363,Z4118,Z363,Z363⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨Z554,(R u62 Z1513 62),Z2333,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u92 92),Z2471,Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2812⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z654,(R Z1548 u126 126),Z2359,Z3525⟩,⟨Z923,(R Z1734 u36 36),Z2548,Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u101 Z1988 101),Z2855⟩,⟨(R Z480 u12 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u62 Z3168 62)⟩,⟨Z723,(R u15 Z1570 15),Z2388,Z3663⟩,⟨Z968,(R Z1787 u36 36),Z2600,Z3986⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4087,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1216,(R u100 Z2044 100),(R Z2906 u116 116)⟩,⟨Z504,(R u85 Z1475 85),(R u37 Z2287 37),Z3260⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2416,Z3800⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2646,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),Z1905,(R u62 Z2768 62)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,Z1256,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R u76 Z593 76),Z1517,Z2340,Z3415⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R Z2482 u108 108),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1132 21),(R u101 Z1941 101),Z2823⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1320,Z2161,(R u121 Z3040 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1554,Z2370,Z3598⟩,⟨Z927,(R u100 Z1751 100),(R (R Z2562 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z2860⟩,⟨(R u76 Z489 76),Z1379,Z2214,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1580,(R u15 Z2392 15),Z3670⟩,⟨Z972,(R u100 Z1798 100),Z2610,Z3990⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4091,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1221,(R u100 Z2049 100),(R Z2910 u116 116)⟩,⟨(R u15 Z524 15),(R u85 Z1487 85),(R u101 Z2307 101),Z3298⟩,⟨(R u76 Z814 76),Z1634,(R Z2432 u79 79),Z3820⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u60 Z2658 60),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),Z2791⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨(R (R u76 Z613 76) u108 108),Z1521,Z2344,Z3495⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R Z2486 u108 108),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z2837⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,(R Z1336 u92 92),(R Z2167 u108 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z699,(R u15 Z1559 15),(R Z2379 u126 126),Z3635⟩,⟨Z932,Z1755,Z2586,Z3956⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4075,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1191,Z2019,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u76 Z496 76),(R Z1390 u92 92),(R Z2218 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z748 15) u143 143),Z1588,Z2399,Z3701⟩,⟨Z983,Z1808,(R (R Z2619 u59 59) u179 179),Z3996⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1226,(R u100 Z2054 100),(R u57 Z2925 57)⟩,⟨(R u15 Z530 15),Z1501,(R u101 Z2316 101),(R (R Z3311 u124 124) u126 126)⟩,⟨Z818,Z1641,Z2444,Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),(R Z4017 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4023 u20 20),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z4115,Z333,Z333⟩,Z1232,Z2064,(R u121 Z2930 121)⟩,⟨(R u76 Z546 76),(R u62 Z1510 62),Z2329,Z3321⟩,⟨Z823,Z1652,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1296,Z2135,(R u121 Z2980 121)⟩,⟨Z618,Z1538,(R u62 Z2349 62),Z3519⟩,⟨Z920,Z1712,Z2537,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z2849⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,Z1341,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z719,(R u15 Z1565 15),Z2385,Z3649⟩,⟨(R Z957 u20 20),Z1765,Z2592,Z3983⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z1213,(R Z2034 u36 36),Z2889⟩,⟨(R u76 Z501 76),(R u21 Z1449 21),Z2276,Z3256⟩,⟨(R u15 Z785 15),(R Z1605 u79 79),Z2411,Z3765⟩,⟨Z1021,(R u100 Z1848 100),(R Z2643 u116 116),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4027 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z2765⟩,⟨⟨Z395,Z4119,Z395,Z395⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨Z558,Z1514,(R u62 Z2335 62),Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,Z2475,Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u101 Z1938 101),Z2813⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1550 u126 126),Z2362,Z3545⟩,⟨Z924,(R Z1735 u36 36),Z2551,Z3948⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),(R u101 Z1995 101),Z2856⟩,⟨(R Z481 u12 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2207,(R u62 Z3178 62)⟩,⟨(R u15 Z725 15),Z1571,(R u15 Z2389 15),Z3665⟩,⟨Z969,(R Z1788 u36 36),Z2604,Z3987⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4088,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1217,Z2045,(R Z2907 u116 116)⟩,⟨Z505,(R u85 Z1478 85),(R u37 Z2290 37),Z3261⟩,⟨Z792,(R (R Z1630 u64 64) u160 160),Z2420,Z3810⟩,⟨(R Z1038 u116 116),(R (R u100 Z1866 100) u108 108),Z2648,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u62 Z2770 62)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R u76 Z596 76),(R u62 Z1518 62),(R u62 Z2341 62),Z3420⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2483 u108 108),Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z1957,Z2824⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,(R Z2164 u108 108),(R u121 Z3041 121)⟩,⟨Z671,(R u15 Z1556 15),Z2373,Z3604⟩,⟨Z928,(R u100 Z1752 100),(R (R Z2563 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u101 Z1999 101),Z2862⟩,⟨Z491,Z1384,Z2215,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z731 15),Z1583,Z2394,Z3689⟩,⟨Z979,(R u100 Z1799 100),(R (R Z2615 u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨Z284,Z4092,Z284,Z284⟩,Z1222,(R u100 Z2050 100),(R Z2911 u116 116)⟩,⟨(R u15 Z525 15),(R u85 Z1488 85),(R u101 Z2310 101),Z3299⟩,⟨(R u76 Z815 76),Z1635,(R Z2434 u79 79),Z3823⟩,⟨(R u21 Z1046 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z2670 u20 20) u36 36),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u37 Z1911 37),Z2792⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1527,(R u62 Z2345 62),Z3500⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R Z2487 u108 108),Z3917⟩⟩,⟨⟨⟨Z87,Z4057,Z87,Z87⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z2838⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,(R Z1337 u92 92),Z2168,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z704,Z1560,(R Z2380 u126 126),Z3639⟩,⟨Z934,Z1756,(R Z2588 u116 116),Z3957⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4078,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1196,Z2020,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u76 Z497 76),(R Z1391 u92 92),(R Z2219 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1592,(R u15 Z2400 15),Z3703⟩,⟨Z985,Z1809,(R (R Z2620 u59 59) u179 179),Z3997⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4096,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1227,(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨(R u15 Z531 15),Z1503,(R u101 Z2317 101),(R (R Z3312 u124 124) u126 126)⟩,⟨Z819,Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),(R Z4018 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
