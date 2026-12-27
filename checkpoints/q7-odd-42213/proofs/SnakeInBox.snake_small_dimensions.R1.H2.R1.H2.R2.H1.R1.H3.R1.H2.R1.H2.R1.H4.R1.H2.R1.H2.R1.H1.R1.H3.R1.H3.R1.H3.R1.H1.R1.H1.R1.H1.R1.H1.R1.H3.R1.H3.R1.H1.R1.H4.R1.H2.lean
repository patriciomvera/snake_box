import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 990910679573102740) (lf 3309873)) (node (lf 11745222791) (lf 34638307680279) (lf 69825364451415) (lf 3490145)) (node (lf 10268893319) (lf 1441187619047702576) (lf 1941613) (lf 10200834072)) (node (lf 15100813457) (lf 1794255) (lf 17249050817) (lf 14228455508))) (node (node (node (lf 4630814725) (lf 15033417824) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 8255168603) (lf 3440955)) (node (lf 15944596496403) (lf 35738222026805) (lf 9445746397716005191888) (lf 3506535)) (node (lf 7969714099905612644488) (lf 811075) (lf 13503516619794991923246) (lf 10201579544)) (node (lf 1351717) (lf 15906480325) (lf 3350935) (lf 125356405981236))) (node (node (lf 11208302727) (lf 12953460911) (lf 68725987057741) (lf 3490121)) (node (lf 83417800140907063963435012) (lf 95509714830349899919622172) (lf 130307766132933) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 1026932878448541828) (lf 811059) (lf 10470015004)) (node (lf 56628540137479) (lf 14966972559) (lf 3375385) (lf 16912449590))) (node (node (lf 92919001325701) (lf 1482805) (lf 139103322218709) (lf 3408215)) (node (lf 117108525670533) (lf 139100905906333) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 53328528777241) (lf 7047094341) (lf 1711436586065559612) (lf 15033720928)) (node (lf 10994736881380318609442) (lf 5704933395) (lf 3178789) (lf 1597526)))) (node (node (node (node (lf 1597573) (lf 15033172054) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 1540282755446358086) (lf 3391797)) (node (lf 7674566190327676371080) (lf 1396149973036711958) (lf 15101321435) (lf 3309923)) (node (lf 10330320810210796666888) (lf 1441187618913386528) (lf 13429720636300764741676) (lf 10200989720)) (node (lf 123705863938201) (lf 1679437) (lf 2105569) (lf 1376358))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 14967070875) (lf 3350935)) (node (lf 46731190509587) (lf 68723570860085) (lf 9445746396616225063072) (lf 3309933)) (node (lf 972865490711117960) (lf 5704884293) (lf 15906709681) (lf 98966515908636)) (node (lf 10773348923200854310916) (lf 5436465223) (lf 3547567) (lf 138550545711156))) (node (node (lf 13355901063) (lf 106114751766673) (lf 51132995575837) (lf 3244363)) (node (lf 99516071190675) (lf 103916399665309) (lf 129757943210180) (lf 3391869)) (node (lf 8117288054694580748428) (lf 6912925767) (lf 1908953) (lf 12080930868)) (node (lf 95668787273890) (lf 6510223437) (lf 3490073) (lf 116561118134336))) (node (node (lf 15944059559941) (lf 1387141674136125476) (lf 139103053717709) (lf 3539287)) (node (lf 7822230220957683957892) (lf 69823350956091) (lf 7047274597) (lf 98965710602256)) (node (lf 53328528744465) (lf 1477224662940811272) (lf 140754468831452) (lf 1335398)) (node (lf 1925293) (lf 1531274456545771588) (lf 3211559) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 1925206) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 15101272277) (lf 3522869)) (node (lf 1543675923) (lf 1531963) (lf 53332690051153) (lf 3424613)) (node (lf 1261025489527668744) (lf 1153027620231151792) (lf 16980484301) (lf 116558433779736)) (node (lf 123708011454617) (lf 5436448781) (lf 3162371) (lf 1376382))) (node (node (node (lf 1105927) (lf 16912449638) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 68725987057755) (lf 3506497)) (node (lf 46731190542357) (lf 68723839311925) (lf 59930162520101) (lf 3309935)) (node (lf 10537361555) (lf 6778560517) (lf 1071986469257216176) (lf 116558702215196)) (node (lf 125906229469349) (lf 7449731143) (lf 3211529) (lf 1597494))) (node (node (lf 1677795333) (lf 11879653521) (lf 105181121531399715726917660) (lf 3457359)) (node (lf 117110136283283) (lf 106115557138589) (lf 1062977070777794724) (lf 3539325)) (node (lf 14966546575) (lf 56630687883271) (lf 8389615675) (lf 12886237248)) (node (lf 128104447385737) (lf 15101206735) (lf 3277083) (lf 12885737536))) (node (node (lf 112710479126669) (lf 1387141674136010772) (lf 9298167940976811344076) (lf 3277149)) (node (lf 30238247673863) (lf 69823216705591) (lf 1908905) (lf 13087408144)) (node (lf 10805813401) (lf 647245) (lf 1153060608667254972) (lf 16912769148)) (node (lf 1532067) (lf 1531274456545656852) (lf 3162411) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 15033221216) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 123159866671256) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 8254873627) (lf 1585320401457348640) (lf 3359079)) (node (lf 119307817394325) (lf 1153027620096835744) (lf 9298226494919463764140) (lf 10201382936)) (node (lf 417827) (lf 14027432133) (lf 3252619) (lf 13087703092))) (node (node (node (lf 4764917767) (lf 1032299) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 68725718605853) (lf 3375433)) (node (lf 29139004465157) (lf 33538661785629) (lf 13134568226422340206628) (lf 3391859)) (node (lf 51129505521691) (lf 125908377247941) (lf 1007715) (lf 10469818396)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 3227925) (lf 15301640246))) (node (node (lf 92918464454791) (lf 3557187603) (lf 139103053766869) (lf 3473749)) (node (lf 99516071190661) (lf 139101174472861) (lf 61029808365607) (lf 3441023)) (node (lf 999903581619536014) (lf 4765294601) (lf 68727732019293) (lf 14228414548)) (node (lf 1044931881915957384) (lf 15101206673) (lf 3440925) (lf 12885934144))) (node (node (lf 1215997189231337478) (lf 12148048020) (lf 69825498701915) (lf 3375457)) (node (lf 47832446984199) (lf 12953575611) (lf 876643) (lf 125353990062096)) (node (lf 10805780625) (lf 1679555) (lf 1720444884026638398) (lf 1376310)) (node (lf 4094042157) (lf 120960776315076) (lf 3309867) (lf 14227783764))))) (node (node (node (node (node (lf 1106053) (lf 15772319828) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 52232641470535) (lf 3277107)) (node (lf 927837190414786694) (lf 30239992635415) (lf 69825364418639) (lf 3514795)) (node (lf 1253401) (lf 1441187619047702560) (lf 68726792429645) (lf 10939990040)) (node (lf 15101075617) (lf 1925327) (lf 17249050849) (lf 1376342))) (node (node (node (lf 9463472261) (lf 15301656676) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 8255135771) (lf 3277117)) (node (lf 29138736029715) (lf 35738222026781) (lf 9445746397716005191840) (lf 3539303)) (node (lf 972865490711134356) (lf 1614019) (lf 13503584176538449985582) (lf 10469269532)) (node (lf 55528894341157) (lf 15906611405) (lf 3416479) (lf 12080431156))) (node (node (lf 13355786375) (lf 11879702673) (lf 53332555702301) (lf 3539273)) (node (lf 83418980732527781374738436) (lf 106115557187765) (lf 130307766132901) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 1026937276495052932) (lf 679987) (lf 1376291)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 3408153) (lf 1032246))) (node (node (lf 92919001391241) (lf 33538661834773) (lf 123709890928797) (lf 3424599)) (node (lf 117110136348821) (lf 9298023808194401632412) (lf 13208364209916567142438) (lf 85771570872336)) (node (lf 53328528777233) (lf 7046995977) (lf 14020088513050138345532) (lf 15301640227)) (node (lf 1433773) (lf 6107619411) (lf 3227941) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 15301640278) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1540282755446358038) (lf 3424565)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 15101321423) (lf 3342691)) (node (lf 1261025489527685140) (lf 106115557105825) (lf 13429788191944845393964) (lf 105563317338136)) (node (lf 106113677893777) (lf 5436448837) (lf 2105537) (lf 1376363))) (node (node (node (lf 11074183301) (lf 15301853284) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 122060556427418) (lf 3375425)) (node (lf 46732801122323) (lf 68723570860061) (lf 6913040483) (lf 3342701)) (node (lf 1270064574820999186) (lf 6778626117) (lf 17248919729) (lf 10469425180)) (node (lf 99517413531813) (lf 6376005711) (lf 3383707) (lf 12080627764))) (node (node (lf 7305658333200028598407) (lf 12953460909) (lf 68725718556701) (lf 3260747)) (node (lf 117108257235091) (lf 139100906021045) (lf 129757943210148) (lf 3416479)) (node (lf 8117414157133615939732) (lf 5839052807) (lf 17181769944) (lf 442403)) (node (lf 95668720124038) (lf 5436448785) (lf 3522841) (lf 12885606464))) (node (node (lf 24740957921293) (lf 1387141674136125460) (lf 121510330736797) (lf 3391835)) (node (lf 1237015) (lf 35738356211759) (lf 1908965) (lf 9664118800)) (node (lf 53330676293657) (lf 1477237857080344584) (lf 140754468831420) (lf 1925155)) (node (lf 1433763) (lf 1531274456545771540) (lf 3227943) (lf 835651)))) (node (node (node (node (lf 1597587) (lf 16912449622) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 123709622493337) (lf 3359031)) (node (lf 1812111379) (lf 4228358203) (lf 53332690051105) (lf 3457381)) (node (lf 88520954929301) (lf 1153027620231151776) (lf 16980484269) (lf 10201251864)) (node (lf 1335331) (lf 6241755205) (lf 3187075) (lf 12080037940))) (node (node (node (lf 2617319431) (lf 1032294) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 53332555816989) (lf 3522881)) (node (lf 29138736029701) (lf 35738221912093) (lf 59930430971973) (lf 3342703)) (node (lf 12550643867) (lf 55531042086981) (lf 1153052362329948336) (lf 10469687324)) (node (lf 125905424130181) (lf 7449862223) (lf 3244303) (lf 14227767350))) (node (node (lf 1677860873) (lf 12953460881) (lf 105181121517887267174711324) (lf 3375445)) (node (lf 86321931657349) (lf 139101174472885) (lf 61029942616135) (lf 3359103)) (node (lf 855771900466610318) (lf 113263053914246) (lf 8523833435) (lf 1597475)) (node (lf 1044931881915957412) (lf 14027448465) (lf 3293467) (lf 12885778496))) (node (node (lf 95118293049477) (lf 103915996881045) (lf 9298167940976811278492) (lf 3211615)) (node (lf 47830433718279) (lf 69823216672815) (lf 1925227) (lf 116557896908816)) (node (lf 10805813393) (lf 745549) (lf 1720444884832075870) (lf 1032227)) (node (lf 1925307) (lf 121510599237829) (lf 3195179) (lf 16913031292)))) (node (node (node (node (lf 2483101701) (lf 15033262176) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 6376104027) (lf 3506487)) (node (lf 10403094675) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3408231)) (node (lf 119307280490633) (lf 565315) (lf 1957999) (lf 10201423896)) (node (lf 811043) (lf 14832771277) (lf 3260675) (lf 116560312827956))) (node (node (node (lf 4765048839) (lf 1925246) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 53332555767885) (lf 3408201)) (node (lf 46731190509573) (lf 68723570810925) (lf 13134550210374361710628) (lf 3506547)) (node (lf 33537051025429) (lf 117111747289221) (lf 1007699) (lf 10469859356)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 3277077) (lf 835638))) (node (node (lf 92919001325703) (lf 3959873587) (lf 121510733455517) (lf 3490133)) (node (lf 117108257235077) (lf 103915996946589) (lf 61029808136231) (lf 3473791)) (node (lf 1318945) (lf 7047094343) (lf 68726792364093) (lf 704547)) (node (lf 1044931881915941000) (lf 1008921229322190992) (lf 3490077) (lf 14227767363))) (node (node (lf 9731956871) (lf 103366241058964) (lf 53332690001999) (lf 3408225)) (node (lf 10256632912558071889926) (lf 12953575599) (lf 1007723) (lf 138548129792016)) (node (lf 12953329817) (lf 1794253) (lf 14093884496544365527102) (lf 12886278208)) (node (lf 3288702989) (lf 120960776315028) (lf 3326251) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 52232641470487) (lf 3309875)) (node (lf 26940249612297) (lf 34638307581975) (lf 12913153249393756520526) (lf 3539297)) (node (lf 18143619768341) (lf 11806208975238779502624) (lf 68726792429613) (lf 11275534360)) (node (lf 88521223381137) (lf 1794243) (lf 17249050817) (lf 15033761888))) (node (node (node (lf 11074084997) (lf 15301697636) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 104576584825608357357961242) (lf 3277119)) (node (lf 46730922074131) (lf 68723839311931) (lf 9445746397716005126304) (lf 3178861)) (node (lf 972861642219094152) (lf 1630403) (lf 16040714415) (lf 10940022812)) (node (lf 55528894275589) (lf 14832738445) (lf 3449251) (lf 12080472116))) (node (node (lf 13355835527) (lf 106114751766697) (lf 68725987057693) (lf 3162443)) (node (lf 83418980840616371454885892) (lf 106115557187741) (lf 128108474179749) (lf 3219847)) (node (lf 121508719763613) (lf 5839118407) (lf 1666398938913718322) (lf 1376419)) (node (lf 10847144907794593103878) (lf 1712209) (lf 3424537) (lf 12885450816))) (node (node (lf 684626317392527492) (lf 29140480991253) (lf 123709890863261) (lf 3473751)) (node (lf 117110136283269) (lf 1564735) (lf 13208364209366475784230) (lf 10939924496)) (node (lf 53330676293661) (lf 7047094281) (lf 1711436585126035516) (lf 15302156388)) (node (lf 1417379) (lf 5839151123) (lf 3309861) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 835670) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 1540278906820018198) (lf 3473717)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 123160269373646) (lf 3375461)) (node (lf 1261021641035644936) (lf 141300197728433) (lf 16980484325) (lf 10201096216)) (node (lf 123705863938193) (lf 6241787981) (lf 17248821441) (lf 1925288))) (node (node (node (lf 13221666949) (lf 876646) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 1810525) (lf 3408193)) (node (lf 15944596496389) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 1270064576834273307) (lf 6778691653) (lf 1153052362330144976) (lf 105563585773596)) (node (lf 125905692598437) (lf 7449747535) (lf 3457287) (lf 12885426230))) (node (node (lf 1122313) (lf 106114751733905) (lf 68725718491165) (lf 3293515)) (node (lf 99516339626131) (lf 139100906021021) (lf 127558718357668) (lf 3441021)) (node (lf 8117414157133615890572) (lf 6912794631) (lf 8523849851) (lf 1335350)) (node (lf 92919941079177) (lf 53331750395921) (lf 3162395) (lf 123158187999296))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 139103053717661) (lf 3490139)) (node (lf 30238247673875) (lf 69823350956087) (lf 15638241449) (lf 105562780467216)) (node (lf 53330676293649) (lf 1477237857751449608) (lf 140754468700348) (lf 1335403)) (node (lf 1532079) (lf 1531270608053633044) (lf 3309863) (lf 1597542)))) (node (node (node (node (lf 873787397950718084) (lf 1032278) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 14564368537) (lf 3408183)) (node (lf 3422724115) (lf 4094124083) (lf 1585320401457348688) (lf 3506533)) (node (lf 84122774184073) (lf 9445602264933595480224) (lf 139104127590605) (lf 123155503644696)) (node (lf 303139) (lf 7315497029) (lf 3195139) (lf 105565196386356))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 68725718605909) (lf 3547567)) (node (lf 46730922074117) (lf 68723839311917) (lf 59930162274341) (lf 3482023)) (node (lf 14698127515) (lf 55531042021381) (lf 1153052362061512880) (lf 123155772080156)) (node (lf 125906229436549) (lf 100949364644900102929432590) (lf 3391763) (lf 704566))) (node (node (lf 9739988966106397196292) (lf 3691421747) (lf 123709890978005) (lf 3391829)) (node (lf 99516339658901) (lf 106115557073053) (lf 61029942616103) (lf 3383707)) (node (lf 999887088542466190) (lf 13356253318) (lf 8523833403) (lf 1335363)) (node (lf 8560081976655523119240) (lf 15101206733) (lf 3326235) (lf 15772155968))) (node (node (lf 918828891648401540) (lf 12617949348) (lf 1826911) (lf 3318163)) (node (lf 47832447000599) (lf 11732417495893935570990) (lf 893035) (lf 9664380944)) (node (lf 12953329821) (lf 12175328519692063703106) (lf 1720444884832075838) (lf 1335422)) (node (lf 1053944579064430754) (lf 121510599237781) (lf 3244331) (lf 1032259)))) (node (node (node (node (lf 2483200005) (lf 15772418144) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 6241869851) (lf 3522871)) (node (lf 84672462880915) (lf 12819341499) (lf 1585320401323032608) (lf 3424615)) (node (lf 119307817394313) (lf 581699) (lf 69826438291535) (lf 15771828248)) (node (lf 1351843) (lf 15906513101) (lf 3293443) (lf 12080300084))) (node (node (node (lf 79187223900077411688054791) (lf 16912466044) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702697) (lf 68725987057749) (lf 3424585)) (node (lf 46732801187861) (lf 68723570810909) (lf 13134568224772871192612) (lf 3539315)) (node (lf 51129505521685) (lf 125908377182341) (lf 1007667) (lf 15771861020)) (node (lf 1368103) (lf 13893165199) (lf 3211543) (lf 876598))) (node (node (lf 84122371432581) (lf 3691405331) (lf 139103053766813) (lf 3539285)) (node (lf 117110136316053) (lf 139100905971885) (lf 13208364209916567371846) (lf 3506559)) (node (lf 18143888220177) (lf 5436399625) (lf 1711436586065690716) (lf 1335382)) (node (lf 385069) (lf 5839167571) (lf 3522845) (lf 14228676692))) (node (node (lf 11745239183) (lf 103366241058964) (lf 69825498701911) (lf 3440993)) (node (lf 10256777027746147745798) (lf 1581121) (lf 1941739) (lf 9664708624)) (node (lf 15100813465) (lf 1925325) (lf 2105597) (lf 1376323)) (node (lf 7315267629) (lf 118761551593620) (lf 3178801) (lf 125358553464916))))) (node (node (node (node (node (lf 1335429) (lf 14228111444) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 52232641372183) (lf 3375413)) (node (lf 44533509398537) (lf 1396149973036711974) (lf 12913288357932669026382) (lf 3228003)) (node (lf 13745439023113) (lf 1441187619047604256) (lf 68726792233005) (lf 98966247473176)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 141304224555201) (lf 15302197348))) (node (node (node (lf 13221568645) (lf 15772450916) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 14967087323) (lf 3309887)) (node (lf 29139004465171) (lf 33539064504349) (lf 9445746397715736690848) (lf 3244397)) (node (lf 972865490711134344) (lf 1613893) (lf 131407344681134) (lf 11275567132)) (node (lf 10773132750418740527108) (lf 1695823) (lf 3514795) (lf 15772057652))) (node (node (lf 11208417415) (lf 11879686313) (lf 68725718556749) (lf 3195211)) (node (lf 86321931657363) (lf 139101174472891) (lf 130307497435301) (lf 3375485)) (node (lf 6936696433977169445004) (lf 6912860231) (lf 2105561) (lf 12080021539)) (node (lf 96218610196615) (lf 6510223439) (lf 3473689) (lf 13087801408))) (node (node (lf 756688309476966532) (lf 33538661720085) (lf 139103322218653) (lf 3490135)) (node (lf 6641530511650192507012) (lf 35738356244535) (lf 1908841) (lf 11275468816)) (node (lf 35736342700049) (lf 1477237857751449668) (lf 141304224522429) (lf 835619)) (node (lf 1532077) (lf 1744981) (lf 3326245) (lf 15301640259)))) (node (node (node (node (lf 1597575) (lf 876630) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 1540282755446259734) (lf 3506485)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 1843297) (lf 3391845)) (node (lf 1261025489527685128) (lf 869299194305052832) (lf 15906676909) (lf 13087473688)) (node (lf 123708011454621) (lf 7315529805) (lf 17248821441) (lf 16912810108))) (node (node (node (lf 13221798021) (lf 1925222) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 53332555817045) (lf 3440961)) (node (lf 29139004497941) (lf 35738221977629) (lf 1876069) (lf 3285391)) (node (lf 1270064576834265106) (lf 5704818693) (lf 1153052362330144944) (lf 13087506460)) (node (lf 99517145063557) (lf 6375989319) (lf 3178761) (lf 548918))) (node (node (lf 1677795335) (lf 12953460905) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 117108525670547) (lf 106115557138605) (lf 129757741613220) (lf 3506557)) (node (lf 14966546583) (lf 56630687948871) (lf 8389615707) (lf 12885426211)) (node (lf 97318121808009) (lf 6510223377) (lf 3195163) (lf 125357211287616))) (node (node (lf 95118293082253) (lf 11363464594523139899412) (lf 139103053652125) (lf 3178845)) (node (lf 47830433718291) (lf 69823350956079) (lf 15638241449) (lf 9664225296)) (node (lf 10625756950164750401552) (lf 1477237857751433224) (lf 139104060407996) (lf 16912449571)) (node (lf 1925295) (lf 12544200348022960848916) (lf 3326247) (lf 1925187)))) (node (node (node (node (lf 872488965) (lf 125359358771296) (lf 872488965) (lf 872488965)) (lf 3288719399) (lf 15101272217) (lf 3424567)) (node (lf 1812127763) (lf 4228341787) (lf 12986944728738600452128) (lf 3539301)) (node (lf 119307280507017) (lf 1153027620231053472) (lf 139104127590573) (lf 125354526933016)) (node (lf 319523) (lf 7315628109) (lf 3227907) (lf 12080144436))) (node (node (node (lf 2617434119) (lf 16913358972) (lf 2617434119) (lf 2617434119)) (lf 1369121227842879504) (lf 51133398294557) (lf 3178821)) (node (lf 46732801155093) (lf 68723839311901) (lf 13134568226422340206660) (lf 3359091)) (node (lf 1286173) (lf 97926681115943859833552900) (lf 1153051262549885104) (lf 125354795368476)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 3178773) (lf 15033172022))) (node (node (lf 84122371432583) (lf 3959857203) (lf 123709890977949) (lf 3424597)) (node (lf 117108525703317) (lf 139101174472877) (lf 57731273252903) (lf 3408255)) (node (lf 999903581619568790) (lf 7047012421) (lf 2072701) (lf 14227767331)) (node (lf 1044928033423917192) (lf 14027432081) (lf 3391773) (lf 138551351017536))) (node (node (lf 1171471) (lf 12617949332) (lf 53332690034775) (lf 3342687)) (node (lf 47832446984211) (lf 11732696719620923932718) (lf 909419) (lf 123154966773776)) (node (lf 15100813469) (lf 1695949) (lf 1720444884831944766) (lf 12080971828)) (node (lf 3288703013) (lf 119311307415701) (lf 3260715) (lf 1597566)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 6376087635) (lf 3391803)) (node (lf 1220629) (lf 1548349) (lf 123709890961569) (lf 3457383)) (node (lf 720660063086346376) (lf 680003) (lf 69826438291503) (lf 138548666662936)) (node (lf 1368227) (lf 14832738501) (lf 3326211) (lf 123157382692916))) (node (node (lf 10134560903) (lf 106114751783057) (lf 53332555767837) (lf 3457353)) (node (lf 46732801122309) (lf 68723570745373) (lf 13134568226422339960868) (lf 3252619)) (node (lf 51131384569877) (lf 954875284410613892) (lf 811091) (lf 138548935098396)) (node (lf 56628540203047) (lf 16040845519) (lf 3277079) (lf 1925174))) (node (node (lf 92918464454789) (lf 92484965266054652776169490) (lf 123709890928845) (lf 3359063)) (node (lf 99516339626117) (lf 139100905971869) (lf 13208364209916567371814) (lf 3539327)) (node (lf 35736342732825) (lf 7047012361) (lf 1711436586065690684) (lf 15033172003)) (node (lf 876603) (lf 6107603027) (lf 3244321) (lf 704579))) (node (node (lf 13892722831) (lf 34638307680295) (lf 69825498701903) (lf 3473761)) (node (lf 10268893331) (lf 35738356260897) (lf 1958123) (lf 85772107743256)) (node (lf 12953329809) (lf 1695939) (lf 17249050849) (lf 1597608)) (node (lf 4094009381) (lf 120960574849172) (lf 3211569) (lf 14227914836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102241fc3490811 0x19f2420c34f08f6 0x9f2421c5c50d82 0x15da422c0df035e) (w 0xf7420548478a9a 0x157429d83e89093 0x213629d85769097 0x103a427c6cb0d1d)) (q (w 0x21462e085ab0cbe 0x2dc1354853821e 0x1b5432f485584aa 0x184a42cc63910af) (w 0xa242e0885b8daa 0x2dc42ec2550216 0x218636586c890bf 0x12642ae88638cf6))) (q (q (w 0x219e281844110cb 0x16442c985e10351 0x3d408545e18002 0x1434016834090d3) (w 0x21ae2b483f907f6 0x102c436c8570b81 0x15dc29e828890df 0x16942d386d90c36)) (q (w 0xe1a438c6630cce 0x102a439c48b0912 0xf741f548758a86 0x21e636a86d290ef) (w 0x40400a487b8d8e 0x2bc135487d81fe 0x22062a182af10ff 0x220e3d4850d0f41)))) (q (q (q (w 0x221640f81830fad 0x7d2443c17d024d 0x49a444c2f905f6 0x1b2c2eb488b82f6) (w 0x223606e83fa8baf 0x197c447c6d50ca5 0x16ac35b85449123 0x18b2449c6530d6f)) (q (w 0x1b1432348958d96 0x226636a8678912f 0x227624d889b8da6 0x182a44fc89107d9) (w 0x1a0424d48a18d82 0x1f32451c6310b4e 0x2296093817d1116 0x229e34f86b50cc9))) (q (q (w 0x12ea454c85b0c0d 0x1b2c32a48ab8a7e 0x1322457c67b115b 0x226432f48b18a1a) (w 0x1272459c4971133 0x22d632a85a30cf6 0x1a0245bc8990811 0x22ee31888b98d06)) (q (w 0x4ba45ec8950c11 0x15ca097c4230532 0x1b0432b42998a9a 0x50c1f785d90847) (w 0x169c307826c8bb3 0x14ec2b948bf8cb6 0x230e2a685749183 0x6ac0d8882703e9))))) (q (q (q (q (w 0xbb42bb48c5833a 0x18aa464c54d118f 0x1b142e748cb8daa 0x233631583068b9f) (w 0x18aa07dc5bd01f5 0x37439845bd90b6 0x5c408f48cf8e52 0x234e12281f491a3)) (q (w 0x55246ac24f0631 0x95413648d782e2 0x1e0406e877691b3 0x176e2d385da91b7) (w 0x23763d580dd100d 0xdd42fc86750c99 0x6ac13e48df83c2 0x238e169856c91c3))) (q (q (w 0x10b4472c29f0ad9 0x7842d085fa91cf 0x23a642684088bf7 0x482475c2df0ad9) (w 0x35c3cd412182e2 0xfea467c8cf01aa 0x1b2c30448ed88da 0x11bc288857091df)) (q (w 0x23ce341860e91e3 0x22fc1f648f58cb6 0x196247bc255117f 0xfb447cc6930d6a) (w 0x4c404e48fb8976 0x23f616f8276813b 0xfc2465c8cb0da5 0x1a0c32d48b5916a)))) (q (q (q (w 0x1e7c0c8879491ff 0x240e12781da9203 0x24160c481870f99 0x241e0ce819f03ad) (w 0x7d2484c5010ae1 0xbee17d82f90412 0x1a62485c0eb110d 0x243634686998daa)) (q (w 0xfb2487c5530aed 0x17e40f049118a86 0x244e23388ea8bf3 0x102a48ac24f062d) (w 0x1f8443e4917909a 0x11140a149198eba 0x1f743ac887c9237 0x24762de830290fb))) (q (q (w 0x184e2d586130515 0x9ac450c8a10d99 0x2bc22282bd0ac2 0x248636086cc923f) (w 0x1b1a450c8a10ac1 0xbb42b0828710b6 0xbb414349238a9a 0x249e3158302924b)) (q (w 0x24a6176891d050d 0xc0c44ac8950d91 0x24b606981289257 0x9a2214c4290919) (w 0x123615e84451142 0x14841ba88970d59 0x1b6433388e8925f 0x185c30d85a50b4e)))))) (q (q (q (q (q (w 0x23a6176847d050e 0x1b64498c6c10cc5 0x150c46384091267 0x23a623e88e90a7a) (w 0x19f431ec6c10c79 0x126c49bc36d126b 0x1b6436086169273 0x24ee2bb82870c2f)) (q (w 0x17d449ec6bf0b2d 0x83c0ed493f8002 0xb2c16e81f49283 0x449e864885bb) (w 0x1b242b0493d86ea 0x218c2b049438b46 0x9a24a3c49d128b 0x11f4204494984aa))) (q (q (w 0x1954365863a9297 0x253e1768306929b 0xa1a4a8c5150995 0xb840fa495384aa) (w 0x226c2bb4955859a 0x167e2d0859e92af 0x6c4265852b03b5 0x25660b688b48b43)) (q (w 0x1a3c1f4853f096d 0x1252347c5a30caa 0x257636e895b9172 0x1b1a4afc3270991) (w 0x1a0c333496190ae 0x211a4b2c61b12c7 0x1b6424c856105fe 0x16ac2d286790d8e)))) (q (q (q (w 0xf74204865f0cc6 0x254a331c43d0a9a 0x2f41f5496785da 0x15342b04969887e) (w 0x218e431849c92d7 0x126445dc8bb0605 0x22de45b849892db 0x10224b7c32d0f9d)) (q (w 0x24ac2b0497187ba 0x25d645e830292e7 0x251424c497784d6 0x14d4104852c928b) (w 0x25ee44c849892f3 0x25e629689790a31 0xa2a4bec8950abd 0x954207897f92ca))) (q (q (w 0x1a0c320498181ea 0x172e2d485ca8c83 0xc6418b82d51111 0xb14189498382ea) (w 0x260c12281f51112 0xcb41f8498582ea 0x262619683e8930f 0x1b324c5c0b10e51)) (q (w 0x15741f8898d8846 0x132c2668501064e 0x158429d83ea931f 0x169c366865b1323) (w 0x169e305860f0b4a 0x165e2cc85970001 0xfaa2ccc29f10a9 0x150c2d2c5a50cae))))) (q (q (q (q (w 0x169c2b0826b0d9a 0xfac448894a8c17 0xf6c296465787ba 0x196e1e2852c87b7) (w 0x14bc29a839d0a31 0x264e1e28534873b 0x182a4cac32d0f41 0x1ee24cbc0b70562)) (q (w 0xe542ae4999865a 0x18762d4861c9337 0x267624e893506d1 0x184246cc0b711b1) (w 0x24fc0f045a98b52 0x24fe49a849c8c23 0x14f42d3c5a704d5 0x265c15880b7133f))) (q (q (w 0x17d62fa81e0932f 0x12da4d0c98d07d5 0x19241ba49a38a72 0x269616181f48c93) (w 0xb6e16d82c903e9 0x15824d3c3cf0df9 0x195436483e90a76 0x15f441e46558b46)) (q (w 0x26ae09a842a9353 0x22d24d6c04d0221 0x1b2c2e148b5887e 0x213c31d49af8c12) (w 0x26ce01582769363 0x9b24dac20b04ed 0x1ad431f49b7816e 0x262a4dcc5c70c7f)))) (q (q (q (w 0x25341f6498b816e 0x26f629e88c69377 0x1cb24dfc0530dcd 0x15da4e0c16b02c2) (w 0x22b42e149c38a7a 0x271e21d83e8938b 0x16462c985910001 0x10322c9c8570c0d)) (q (w 0xf7407a886910da 0x272621f849890db 0x10324e5c1610931 0x3d412a897f92fe) (w 0x198e23e8662939b 0x273e1f589c50215 0x27460ca8199136d 0x10324e9c17f061d))) (q (q (w 0xfac32985ab0cbe 0x171636085c48b57 0x275e08589d58c5e 0x276623e897b1295) (w 0x4424edc3dd1295 0x10b41fd49dd80a2 0x16043bd49df813e 0x278e33c849893c3)) (q (w 0x10324f2c33d0999 0xbb44b949e78a86 0x11144f149e98a9a 0x2cc08849e382c2) (w 0x27b6098814a93d7 0x27be135853d0ac1 0x168e2d186090d92 0x9aa2e6c6c30b99))))))) (q (q (q (q (q (q (w 0x182608585c911e6 0x103c364c8990935 0x23ce4dc810e9133 0x27c63c1847d0f21) (w 0x27be367860f13dd 0x27ce05e843f0cad 0x2324fac05d0111 0x15f429a49f780c6)) (q (w 0x27ee2c587d893f3 0x169e15e80bd0b4d 0xfaa4fec04d06d9 0x25d413449ff813e) (w 0xdd444b867292eb 0x27d603689f4912f 0x1a0434186310611 0x25942064681893a))) (q (q (w 0x2692501c28f1403 0x9444fb49a5859e 0x281620b854a93ef 0x20aa503c8a904d5) (w 0xe842654a098996 0x26341f44a0b899a 0x283e1968a0d8aca 0x169a4ebc9d70611)) (q (w 0x1b5434645a78896 0x21dc4c685608dab 0xaf405e844b1423 0x137429c857a9427) (w 0x103429f84dc942b 0xc4c11f89a4942f 0x2c43954a19862e 0x2c422588769437)))) (q (q (q (w 0x104423083f8943b 0x15ac2618274943f 0x27c08444c38a96 0x288e03e808c9443) (w 0x1b62512c44b07d5 0x25341b74a278d82 0x1a464908690929b 0xfaa490c9b304e9)) (q (w 0x7d24d9c8491122 0xfb2514c2c505aa 0x26842b04a2b92de 0x28b62a689a18896) (w 0x9d2517c8a70819 0xc620f3c1e70372 0x26c41b54a31831e 0x147428f88de9363))) (q (q (w 0x28d629f84e09467 0x49a51bc85906d5 0xd242d54a398082 0x9413c45ab87ba) (w 0x138251dc0d90252 0x199c2a086830d42 0x158a333c40d1406 0x28f61f78563931a)) (q (w 0x1a7251fc8f9096d 0x223c3694a27944e 0x1e643d388728da7 0xc64125888890e7) (w 0x1ad434f488f8626 0x29061e884a68d3f 0x1a4a521c89107d1 0x35413e46938d6a))))) (q (q (q (q (w 0x22241118316948b 0x2222523c2cf134a 0x292618983190492 0x222411f807d045d) (w 0x292416789a5148e 0x292e51a840c948f 0x197a526c50d0ad5 0xcb420684bb0daa)) (q (w 0xff232fc4ab0692 0x167c00046d581ba 0xa7c17283128b3f 0x294603d808c949f) (w 0x137a529c1ed05c5 0x26d413c4a558956 0x26ee4dd836a936b 0x1382319c6350c65))) (q (q (w 0xc5a52bc3490956 0x1a7252cc1831112 0x11d4251469d8d82 0xb5c16381f48d83) (w 0x297605e8a2494b7 0xff24d9c3dd1365 0x36c0948a5f804e 0xb3c125831894c3)) (q (w 0x2996196882894c7 0x674014820d0371 0x7260cf81c88053 0xd4a106c4ff0a4d) (w 0xc8c19f4353864a 0xd061918340867f 0x72a1a1c3230685 0xc941aa41cb833e)))) (q (q (q (w 0xd5627e8518864b 0x6da0dcc19d0371 0x6740dd41b7833a 0x142e27a850a8377) (w 0x70a284c4f50a11 0x65c0e241c3832e 0x97e0cc825e838b 0x69a19bc31b066d)) (q (w 0x13dc29141a7832a 0x148627b85208a33 0x6a2256c4f90959 0x6144fa41a9832a) (w 0x149e2748a568a47 0x29220f3c1f103cd 0xe1443549f582fe 0x28ce27b8a3290d7))) (q (q (w 0x1782523c17f148d 0x167400045e1832a 0x16562ca80008b3b 0xf2000c59b0001) (w 0x16d404c403d8b5a 0x166e2f881e08133 0x7822d6c5f303c1 0x180c12f41e18bee)) (q (w 0x97e302825e8b6b 0xa6a2f8c61f0535 0x19141ba429b8c42 0x17de32383748be7) (w 0xdd2301c64b06e9 0x193c1ba46058c9a 0xed632883b486eb 0x109230fc66b0849)))))) (q (q (q (q (q (w 0x1a1c25644258cda 0x191634584ac8c43 0x1512256c6890959 0x1af42a246478d72) (w 0x151635d85448c97 0x17c204cc6cb0131 0x1b2c30f45f18d96 0x191e36586468c3f)) (q (w 0xed201ec6b50079 0x1a0c2e443b58d6a 0x109634184248b93 0x166a2eec6350bb9) (w 0x1b0c2f9459b8d86 0x165636285948be7 0x17da2d6c6c50b59 0x1afc2dc45f78d8a))) (q (q (w 0x178e35f85e28b73 0x18822f5c6bf0bd5 0x1abc00046218d7e 0x78635781e08003) (w 0x174a301c6af0c05 0x19d42ce45d38cea 0x181633a86048b3b 0x17522f3c6290bcd)) (q (w 0x18a42f745d58c52 0xdfe1bf80148bdf 0x52191c3230029 0xde400a46298ea6) (w 0xe161c2801486f3 0x5231ac77f0029 0x1f7400a464d8fd2 0x19463e380148c9f)))) (q (q (q (w 0x52335c7f30029 0x1f8400a466d8fee 0x1a0e3d880148ceb 0x52343c7ed0029) (w 0x1f9400a46898e1e 0x1abe3cc80148d17 0x5235ac6f10029 0x4c1c340158e5e)) (q (w 0x2600483868027 0x18a2007c00f070d 0x66c32243878326 0x12b60cd84ac8c53) (w 0x18d2310c19b0c41 0x1d9432646358e8a 0x19363ac864e8c8b 0x19aa327c7510ca1))) (q (q (w 0x1dd433646518ee2 0x19b63ae86748cd7 0x1a1a33ac74d0d05 0x1c0c34446838ed2) (w 0x1a263b0868a8d0f 0x1ad2345c7490d5d 0x1c9400a46af8dca 0x1ad61bd886a802b)) (q (w 0x197a2d0c4ef0b41 0x95c308465f89d2 0x940dc46b984b2 0xa2235dc279136a) (w 0x1afe36f86bd8c3a 0x237a361c1b104f1 0x12ec27a81fd072a 0xd243d146c58972))))) (q (q (q (q (w 0x1b96196882a8d97 0x1ca2378c1af04f1 0x1762387c2b1056e 0x21222ecc33500d2) (w 0x11b42b8472590e2 0x79c01582748e5f 0xf841ef893c8057 0x1d4e05883f083cf)) (q (w 0x12ea3bfc93f06dd 0x27c29f827d0342 0x22b442783f107d2 0x22b4488826a8f33) (w 0x267c30547b191de 0xae01582768c17 0x8fe124823f03e9 0x243a124c0ed0b2d))) (q (q (w 0x25c09547c788f2 0x184612d8610812f 0x1f1c3eec89b0931 0xa223f0c42f08f2) (w 0x1fa607687e584ba 0x12623f6c42f07d1 0x150c14447f388f2 0x16ee00085ba8fef)) (q (w 0x16723f9c4330fe5 0x1b6c2b940a18142 0x3c009864e8db7 0x3c335486b8012) (w 0x1d8a487c83b0012 0x24460ca819b0972 0x20d2124c0f10491 0x24fe27a84fb0abe)))) (q (q (q (w 0xa4c17b81e10c49 0x189627d855c85ef 0x15d24cfc5510ac1 0xfa2524c2190436) (w 0x142a52bc31f0636 0x299e27a85f30d4a 0x67c27f822905b9 0x189627a862494d3)) (q (w 0x267a535c1f90ac9 0x16ec0624a6d854a 0x16ee01c84e0818b 0x29be10d821714a9) (w 0xebc538c3b309b9 0x16ee01b85ba94e7 0x192253ac4ab096d 0x13dc2b94a77878e))) (q (q (w 0x15542bb4a7989f6 0xe5c25b4a7b85d2 0x29fe25585ba94fb 0x15ca540c5010ad1) (w 0x2a0e23f849b075a 0x157a542c2e90605 0xbc19149a39346 0x2a2628981b8950f)) (q (w 0x42a535c1fd14d5 0x3943284a8b8b92 0x2a1e0ce8a86951b 0x1a3a435c7d510d5) (w 0x12da1c5c38b071e 0x1482547c4f509f2 0xa945424a918d66 0x24007866c950b)))))))) (q (q (q (q (q (q (q (w 0xdba549c8110026 0x127249ac49b126a 0x29ec46f4937926e 0x2a561ef83e894f7) (w 0x2a5e2e2862f0605 0xa224eac9d50221 0x26f642d8879137a 0x15da54cc33106d5)) (q (w 0xbcc2fc4a9b90f2 0x2a7e1728310953b 0xfec1fe839f0681 0x2a8e00280d11543) (w 0x211a495c92b12d5 0x15344a247dd8fba 0x2a9e30e86a2954b 0x25ce22282b712e5))) (q (q (w 0x19224bec97d0605 0x1fb2554c47f08f2 0x4c48747ed87be 0x1b7c2bc490f9076) (w 0x2ab64278a8e9557 0x291c50c822d1349 0x126250cc17f13ea 0x9040fa4a47888a)) (q (w 0x67413a424b8496 0x444421849a955f 0x1e6414f86549087 0x38c07280149563) (w 0x2ad6168827c9567 0x2ade315885b0511 0x26f2559c0d11565 0xbb446689bd85da)))) (q (q (q (w 0x2ae645783ea919b 0x226c2b94abb8932 0x1f4045489b8932 0xb6c13b4abd8486) (w 0x2a2413a4abf81c6 0xc1a490c56b1242 0x140c25b4a6f94de 0x29cc24d4a898656)) (q (w 0x1a5447f83e89583 0x140c199884a9587 0xa1a425c861115a 0xa2a562c2eb037e) (w 0x16741248ac78382 0x1372564c5f90bea 0x2b041d6c3ad0752 0x16402f864e9583))) (q (q (w 0x2b3635685189597 0x8e04680230115 0x157a045c1bd03b1 0xf3c24d4acf8562) (w 0x2722569c16915a3 0x8ac04149c982ca 0xe04244815702aa 0x3fc08086348107)) (q (w 0x2b562c1856882ab 0x28f256bc50d0ad1 0x15d251ec5390a7e 0x134256cc9630dba) (w 0x215c2054adb8a02 0x14ec2054add8cf2 0x2b7656e849895bf 0x211c2a689430dad))))) (q (q (q (q (w 0x25124a1c445057a 0x1740944ae18a76 0x2b9642b884895c7 0xb6418982fb0ad5) (w 0x40409342fb9306 0x6e2573c05702f2 0x4a20dcc02f098a 0x2b72574c123007e)) (q (w 0x1592575c9450a76 0x290c41f486390c6 0x28d441f4a43865a 0x2bb633c8494946b) (w 0x1e44577c3490cc5 0x17408f4af18f12 0xadc4b5405d81a6 0x14041e2853295e7))) (q (q (w 0x1d4e19687528a67 0x8fe162823f1305 0x1372162c9570931 0x13824abc40f114e) (w 0x8fc4fa4af5914e 0x6e64da81b8847f 0x13a457bc32d11f5 0x1a6450b4af98956)) (q (w 0x2b942e04a1790ae 0x289e513857495cb 0xcb457dca3f07d9 0x2bfe1f18adc95fb) (w 0xc22580c43108ee 0x2c1615a8b0394d6 0xa243f481bf0c21 0x3d42064611851a)))) (q (q (q (w 0x2c2612a826a960f 0xfea545ca8b0c1d 0x27a2585c3f9005a 0x24b2586c44b02be) (w 0x934377492d80c2 0x2c3e026805303b2 0x42a52bc43d14ad 0x2c44364b1182d6)) (q (w 0x11f417688709627 0x2c5e278877c962b 0x276621f816513b1 0x2c6618f831d160d) (w 0x238a4e4c47d1391 0x23d41354b1b8b02 0x2c7e42b894a963b 0x1292209c4131119))) (q (q (w 0x9f2590c58307b2 0x940944b238362 0x2c9e026836a964b 0x4a2594c0bd04d5) (w 0x11b42b74b2b82f6 0x2cb62f181a88adf 0x276a35ec6bd0cd1 0xfa43ef865310ae)) (q (w 0x2cbe18d831f063a 0x1a5a489c57f1225 0x5ec1894b318b52 0x105c0c881229667) (w 0x5e4031811e966b 0xfec1cf83fc966f 0x2cee55b83029673 0x61c0914b3d8562)))))) (q (q (q (q (q (w 0x2d062c4854a967f 0x2d0e20b858d0a95 0x21525a2cb170a95 0x14342654b478562) (w 0x254419f84cc9693 0x2d2e0c484a292a3 0xfb25a6c8c90f89 0x2d3e18d831f016e)) (q (w 0x15f42c58b4d0fe1 0x11f44a589630dba 0x2d363fa831f063a 0x197c3f34b518fbe) (w 0x27c13c81a10362 0x3d418d831f07da 0x22b45a787970efa 0x10443ed8b190cc2))) (q (q (w 0x152a5a7c4170e1a 0x2d125a9c58909d6 0x122c2504b458b12 0x2d5e029810e96ab) (w 0x146c37782510a69 0xd9c26e83c5079e 0x1bbe190831b063a 0x7625acc47d1191)) (q (w 0x9543234b5b80b6 0x2d7e0af830296bb 0xc5a5b0c101023d 0xfb25b1c1d3044e) (w 0xe641fc4b65963a 0x2da6176828896cf 0x2db607a8b6b84aa 0x1faa5b7c4f10a95)))) (q (q (q (w 0x2d143d787df169e 0x2d3e1588268968b 0x20fa555c61d1555 0x2d443d74b7188fa) (w 0x2c5c2a58b450fc6 0x2b5c2168b2e96a3 0x1df437784e90fce 0x18fc34f8a570fe2)) (q (w 0x252c3308665115a 0x2d342a487f50fd6 0x2d4420a87df0fb6 0x1f8c3d7831f063a) (w 0x10642a54a57968a 0x9e25a8c3e7165f 0x6c45b9c4cd07ee 0x1bbc27487e716eb))) (q (q (w 0x214a377c54b0fd6 0x93c587831702b6 0x1fd423e8b150f8a 0xc7418f89cd037a) (w 0x187412a828905ca 0x1f6c37787970cd2 0x18fc34f8b1716a2 0x1f8c5a68b190cca)) (q (w 0x1c343d780f5168a 0x1c4047431d94ae 0xc743be408f87ae 0x1bbe4e2810c863b) (w 0x1f7a386c1a103b5 0x1494297431d863a 0x1f6e0b283028f5f 0x1fae25b842d1501))))) (q (q (q (q (w 0x9e24e6c2650c8d 0x5f40914a5781ba 0x6c406482789503 0xfde1fb84cc961f) (w 0x21a258bc2b10605 0x21d41454b19816e 0x24009864c968b 0x19325a6c803001e)) (q (w 0x24ea5a8c0c901b2 0x153449489230926 0x6c413a492385da 0x234e11c88d296ef) (w 0x2de61cb841b06e9 0x2dee17882f311bd 0x1324105802f036d 0x3d45ab41b78996))) (q (q (w 0x70a5bec1690f5a 0x2dfe26e84e1043e 0x2e0605580bf0b3d 0x1a1a32ac43d0ca9) (w 0x1c74004800f0026 0x3d443a82889707 0x7d25c2c85710b6 0x167c5bc4b87853a)) (q (w 0x1584135855f003a 0x1ae41354b8984d2 0x48608081208d73 0x2e2e20a80cb07f9) (w 0x17d25c6c2bb0ac1 0x8042b24b2d965a 0x218447782bb04d2 0xbb423e8916971f)))) (q (q (q (w 0x1d9c1a488e89723 0x2c1a474c1970ee6 0x1c043ab896307ba 0xd2420b84110c36) (w 0x1dcc3b3875f124a 0x2e4e0cc819711d2 0x2d3e0ca8199169d 0xc4c11289850e85)) (q (w 0x1dac0c9829f0632 0x1d0a4c2c0bd0e46 0xfc07f838700c2 0x24ec23e875a807f) (w 0x6640cb874b05da 0x1dba5cac54d0e9e 0x1dcc2c58b950afa 0x1d7c20b8a80972b))) (q (q (w 0xc02540c09f172a 0x2e443b94b958c56 0x186c4b1858b0e9e 0x65c145861d0dbe) (w 0x5f40944b978332 0x2e5c3af84171733 0xfc075874b0eb6 0x197a01fc09f1502)) (q (w 0x229c207465f87ba 0x1d0a540c3490a4e 0xadc4a24b9789e2 0x2a5c0854b9b888a) (w 0x28be51784e0952f 0x65c5cec34909c1 0x105436a4b9f8336 0xcb436a87569743))))))) (q (q (q (q (q (q (w 0x66c0ca84bb064e 0x2e9619684ba9747 0x2e92378c0e50de1 0xe1a5d3c19b032a) (w 0x102a1c3c0c901b2 0x139c5cf48c19182 0x13bc5d187629753 0x2ea434d884f0e86)) (q (w 0x15fc2a584e70ece 0xe1c0914ba38eb6 0x3ac485805b02fa 0x242e20b8ba2870f) (w 0xf7417283491405 0x127c07a87570626 0x238c3ad87670822 0x6640cb82d30a96))) (q (q (w 0x15fc48587010e96 0x152c5c9875a9747 0x2e8e5d1874f1753 0x2eae2bf874b09ce) (w 0x2e8e2bf8ba30e95 0x287a5d6c0f50515 0xf7425d8757064e 0x1a844278963160e)) (q (w 0x1d6c29383490d36 0x1d0c27787630ece 0x242c3808bab1746 0x1d2c0cd8195032e) (w 0x1d9c23e8a809217 0x106250fc1970ee6 0x13bc0d8854b16e6 0x1d2c07a8a1f0ec6)))) (q (q (q (w 0x1d6c485875f0206 0x2e8e0d88b4896e7 0x199434f85270ec6 0x1d5c23e834912e2) (w 0x152c20a87730ece 0x2dcc380875b09e2 0x242e485875f032e 0x1d0a5b9cb9f0ecd)) (q (w 0x15d2485c57d1216 0x2ebe1768bab8c2e 0x2c1a5d8c3a1067d 0x15341ee86470cc2) (w 0x1c0420887730eae 0x66c0cc8b430a96 0x1634485876f0e96 0x2e5c3ad87670692))) (q (q (w 0xa3c1c387429767 0x65c20b877305da 0x2ecc3a7874b0332 0xe1c5d68700870f) (w 0x1d6c3a58199032e 0x2ed62738b72870f 0x1a7c5da85891751 0x2ecc3a783870c32)) (q (w 0x191a1c3c75b0e96 0x2ea60cd819907ba 0x2eb60cc81971759 0x2ece30c869f16e5) (w 0x2ed62a6847d0ae5 0x106450f8b750ec5 0x152c3ad810301ea 0xe1c3af858b0e86))))) (q (q (q (q (w 0x25c250fc74b172e 0x10543ab8ba90cc2 0x11f41a48a1f0e02 0x152c3b987670a9a) (w 0x2e5c485876f0b16 0x242e3ad83870ebe 0x1d7c48588e90e9d 0xe1e3a5875b070e)) (q (w 0x157a474c43d10ed 0xf3c24e490b8a12 0x2dd60ae8110943f 0x35c13782bd0e45) (w 0x1d1c0ca8199013e 0x2ecc1454ba9870e 0x2cfc2a580eb09ce 0x6640cb84150b16))) (q (q (w 0xaf4391874b0e9e 0x6545d48b4f04d2 0xe1c3a388ef0eae 0x2d3c3a34b3f8332) (w 0x5d418c4ba9870e 0x152a5d9c58b049e 0x2ecc3a14bb78822 0x9a4057829f0e46)) (q (w 0x1c045d4874f04da 0x1d1c0ca8199167e 0x1dca59fc8ef070e 0x1a6c5b94ba98a9a) (w 0x2eb43a54b73967e 0x1d3a5d9cb3f0c2a 0x2ee63b989670b16 0x1c0420a854b0e96)))) (q (q (q (w 0x18545b984e71766 0x1d1c0cb8757167e 0x259c3b94b3f870e 0x65c5dc4b738e9e) (w 0x223a5d9c3870e8e 0x1b1c0bd8561053e 0x15344b386b70e9e 0x6640cb843d0ee6)) (q (w 0x1d1c0cd876b0326 0x2ecc59f83dd070e 0x1d7c5a18b729767 0xe1c3a381971766) (w 0x2e9e4868ba696e7 0x13ac3b187670a4e 0x2dca5d9c4e7032e 0x61c4c24b73972e))) (q (q (w 0x2f401f874f0e46 0x6641368269169e 0x2cfc1c38747032a 0x1d2c5b9861511de) (w 0x23644548bac930b 0x2d3e1c38747032a 0xe1c3a3860713a1 0x2dcc5d486b696e7)) (q (w 0x1c041ee819b0332 0xbea4c2cb3f130a 0xd244f9872302f6 0x1dcc3b384170ebe) (w 0x1dac0c98bb30a96 0x26143b783870e8e 0x64e3a58b4f0e02 0x1d9c3b18ba7173d)))))) (q (q (q (q (q (w 0x152a17dc4e709de 0x1d3c3a182fb1726 0x1c020c9c74b0326 0x6644e8826d007e) (w 0xfe1c38747032a 0x181c42d89670e95 0xe1c3a38197007e 0x64c2c0874f0ee6)) (q (w 0x15b201fc9850ede 0x2d0c380419388ce 0x216c4b38bad0e9e 0xa7c04f82710c0e) (w 0x15b41fd874b0ee6 0x65c2bf841108c2 0x1d5c1c38747032a 0xbee4c2876f007e))) (q (q (w 0x1c0423e83491301 0x10543a587730ece 0xe1c3a381970a96 0xbec3af803f0eae) (w 0x1c8e2b7872285f7 0x26143b7857d05f5 0xa7c280872285f7 0x9b41348911015e)) (q (w 0x1a8c34d85a9109e 0x13bc3b187670a4e 0x1d1c0ca8199032e 0x1dbc01f8757070e) (w 0x1c8e17d84e7130a 0x12ec04f832707f9 0x1a6c2d4884f04da 0x1c0429384150d46)))) (q (q (q (w 0x13bc39187630ece 0x66c0ca8199032e 0xbec27383870e8e 0xfe3a1803f0eae) (w 0x288a0cac46d0ad9 0xee425441978476 0x66e2a986468333 0x252a11dc38d08a5)) (q (w 0xbee54183a90a76 0xe1e23a83c50935 0x4a201fc03f0eb5 0xeec106445380c2) (w 0xcfa380c52f0a6e 0xb645264723805e 0x12b619084ac8e87 0x18a2310c3210c41))) (q (q (w 0x3745a843218642 0x1d1e2be8ad68c53 0x1ad23a5c4f516f1 0x111c42546b588b2) (w 0x1d5e2bf854a8e9f 0x2d8a3adc16512e5 0x2ec2ec475f8472 0x1d5e20887568bb3)) (q (w 0xdd21c5c38d0715 0x2823b1c42f0876 0x652050c03f015a 0x27341f6476785be) (w 0x17d451986208ed7 0x15cc10182210526 0x1b74312855d108e 0x258c43086470c3e))))) (q (q (q (q (w 0x3dc04988490cc2 0xfc1ee831d04ba 0x88414985f48127 0x157442385730406) (w 0x258c43086dd0c4a 0xd2c07c840d0cc2 0xc742db85b90b22 0xa4c54e45b9807e)) (q (w 0x18942ae88470406 0x19844b188610dba 0x80c2fa461f807e 0x1b5c3638a790aba) (w 0xa4c17986470d6e 0x10923b7c03f0502 0x98c1ba80c10276 0x1b7443086470c4a))) (q (q (w 0xc843b785770dae 0x187c20483450692 0x3d42cb859d0b3e 0xfc2dc831d01f2) (w 0x166c35285088277 0x211c101829305e6 0x218436e86250aba 0x4ec424866112c6)) (q (w 0xcbc19683dd0126 0x1ada049c03f0652 0x3dc140859f0642 0x102c423834b0692) (w 0xc7442b88790812 0x24c1f5413b807e 0x4ec36386530ac2 0x24e1ee832d065e)))) (q (q (q (w 0xbcc10185fb1521 0x15841a283490526 0x211c2b98a790aba 0x215c43c86cf0812) (w 0x24c1f4865311fe 0x9b2049c03f07ba 0x25341f4413b834a 0x98e1ee832d0407)) (q (w 0x26ca140c47d0fb1 0x10963d6870b01ea 0xa601481770299 0x1dea2dcc57d11d5) (w 0xa04212461f89e2 0x9dc3e5809f01aa 0x11b43e687c905be 0x10962dc842d08ce))) (q (q (w 0x37436a81b914ad 0x215c5a241b9882a 0x149c3e745b990b6 0x7640ed81bd0362) (w 0xdb428d89928dab 0x1f3c25584e912ae 0x13456580d10d86 0x2df437682510daa)) (q (w 0x19942e5863f0d3e 0x1f441a4840f0cd2 0x1f2c14080f50ef6 0x187c3d687570f9a) (w 0x28aa140c70b0afa 0x2c1c33088ad1746 0x1f443e5834907ba 0x1f24058861f0f5a))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c212872d0502 0xe7c39142818ef6 0x14343a384c90996 0x22b44c487cf0dab) (w 0x10fc1ee894b0cc2 0x1f643e687c90692 0x1f2c20b84150fa2 0x1cb430f82810a96)) (q (w 0x1032140c57d084a 0x10961a483e501de 0x187e1368b310975 0x16aa391cae50215) (w 0x2634512475781ea 0x1dbe29e85430ac2 0xa561498295050d 0x131601784c50681))) (q (q (w 0x12ac3b9c34909b9 0x23ae077840a9097 0x1024077834f1279 0x121a488c03f1092) (w 0x1032339c5f70ce6 0x2a9c145493d8692 0x974145494d8a4e 0x266c1f4425d81ee)) (q (w 0x25ce43088ad088e 0xfc2c885b70181 0x261606c8ae28183 0xe14191847307fd) (w 0xd041ff499386f2 0x67406e89929337 0x40407f86889327 0x7460e88b2a93a3)))) (q (q (q (w 0xb4c3788b5b1325 0x73c094499385a2 0x2a8c4c9430b8616 0x37420a830b0362) (w 0x3740e68b2a8617 0x9da0e6ca57082a 0x744185499381ba 0x105452b81cd1326)) (q (w 0xac449141cd81ba 0x66425141d184aa 0x3dc07c80c08333 0x1194252430b81ea) (w 0xad42b0492387aa 0x95455b83009327 0x8445c34a8385da 0x235c0a4814b0456))) (q (q (w 0xdc07e421182ae 0x237a07ec289050e 0x8ae01f84810906 0x235e24d838d0931) (w 0x1b12519c03f1465 0xfc2c846c5807e 0x601f80008b23 0x79a2cac03f0b29)) (q (w 0xfc2cf41e7807e 0x165e01f85968b3f 0x17e22cec03f0b39 0xfc2fd45f9807e) (w 0x17d601f85f48bf7 0x16b22cdc03f0b35 0xfc0f045ad807e 0x29ee01f8a7a83c3))))) (q (q (q (q (w 0x31246fc03f11bd 0xfc17b40c5807e 0x92601f824885ef 0x1842548c03f1591) (w 0xfc5bd4611807e 0x1ae601f86b8953b 0x2e02551c03f1711 0xfc5964ab7807e)) (q (w 0x2b261e28536807f 0x1c4a565c3c711bd 0x13bc4114ae3882a 0x2cae2be880495cb) (w 0x712596c8d706e9 0x19c259fc59d0bda 0x70a11dc23b0c06 0x2442dd859d0bda))) (q (q (w 0x2d3e57187f8968b 0xdd25a8c3cf0df5 0x14c25adc3ed156e 0x16742f24b63841a) (w 0x11dc2178aba96e7 0x2bde2558af69577 0x1a225bcc0f50e45 0x20740098009001e)) (q (w 0x2df62cf837496f7 0xccc04880390752 0x10244248495003e 0x24c445c83eb07d2) (w 0x1b5c36c86dd115a 0x2e0a1d4c47d07ba 0xd9a5c0c46f08ba 0x291a5c3c3c7068a)))) (q (q (q (w 0x28a45184a4782ca 0x9bc2588a3c9463 0x194c2d486b7147b 0x28f21f7c3ef0cba) (w 0x2eac4a94a3d8a82 0x2e260df851f05e6 0x74a5c9c50311bd 0x1cc25cbc1d9004a)) (q (w 0x12da5cfc0b7015e 0x19bc22749b19362 0x742f0444f8be6 0xc525d1c26904d6) (w 0x12fa104c2130412 0x165407d426784ce 0x11ec23b864881f7 0x2ca61578b28862b))) (q (q (w 0xa225d3c32916f9 0x1e325d4c25501ea 0x87c0e24bab849e 0x153423e8092838b) (w 0x2ece4568988975b 0x2ee607b80f916f9 0x1dca5ddc5cb0219 0x3d42dc4bbd8a82)) (q (w 0x2f0607a840e977f 0x15be41b856f0e79 0x2c1a5e1c1a10995 0x191a5e2c28b0a86) (w 0x34c08f4bc787ca 0x2f2e07b840a9793 0xc2a023c0471471 0x233200fc3e9003e)))))) (q (q (q (q (q (w 0x233623e816b01ea 0x28e623e8b15081d 0x30421b84490c91 0x231426540c18b2e) (w 0x13f40f981ef104e 0xabc158856e83df 0x237a21bc4fd053e 0x88446f456f85d6)) (q (w 0xd9c2c4865a904f 0x1e9c0f784e9065a 0x199430e863f1752 0x1efc1768b070cd2) (w 0x1c7440883dd0692 0x13fc20884171006 0x20ec5d587d509fa 0x15f41ed48c5905e))) (q (q (w 0xd24331883704a2 0xe0c1be84ff1022 0x20bc5d587d509fa 0x231441d8803103a) (w 0x21e4426883e86fb 0xf6e315838390ae 0x204438e88cd0f7d 0x231440e837d082a)) (q (w 0x20ec5d587d50462 0x22f645e830086fb 0x233440ec5891039 0x1f54118854b1022) (w 0x20ec1be87bf1756 0x159c0a282e2918b 0x22340e7812904ee 0x7cc0f48a5701ba)))) (q (q (q (w 0x2a8a0a2c54b1756 0x13cc2a688c90906 0x20da279c2550fde 0x23bc43084f30afa) (w 0x18b407b80f910f2 0x10dc1808a830c56 0x1efc17681450f4e 0x2eac3ea82311022)) (q (w 0x15f42a541458a96 0x1d2a279c37d086f 0x25ac0e0851d156e 0x15d4463826b0abe) (w 0x21e4477886112a6 0xc04315862d10b6 0xac42a682ed04aa 0x8c43f784f3106e))) (q (q (w 0x514401882f0faa 0x231438e87bf1076 0xb8a279cbab06fa 0x159e13a827901aa) (w 0x224a3a5c1f303d2 0xadc512844b0ede 0x1cf604f80d50e7a 0x4a413b817105c5)) (q (w 0x15343a581cf0e7a 0x1f540f981e9106e 0x12ac2be83dd1756 0x204427987a703de) (w 0x1c742a581451006 0x20ec417837d118a 0x73e21e8996828b 0x292a0f4c3491469))))) (q (q (q (q (w 0x1e320f7c35101f2 0x5ac1834145828a 0x514278878c83e7 0x153c21a855c828b) (w 0x215c34c81e885c7 0xc1e48e8ba883d3 0x13f427f81450a5d 0xdf2279c58b06fb)) (q (w 0x1afc2bc473d8afa 0x3d41768b1510ea 0x10b44ad474b88fa 0x1efc46483fb0dba) (w 0x20dc3ea841501ba 0x13cc39e8531078a 0x11f427e84ff028a 0x200a27ec83b1022))) (q (q (w 0x20dc3ea84fd15de 0x2044279873d105e 0x6840e944fd9076 0x6f42d4878d04d2) (w 0x232412a81d10dbe 0x11f43df82b1028a 0x20dc27987d51022 0x13f43d3883b0e7a)) (q (w 0x17b20a2c37d103a 0x24ea27ecb7f0b3a 0x2c5451c887509b6 0x3d4176874b08fa) (w 0x1efc408881d09ff 0xdf441d854d105e 0x1cf441b84f30faa 0x9c20a2c1450e3a)))) (q (q (q (w 0x13c40a2437d8342 0x14fc3b941458f1a 0x1b64498869d107e 0x1ec2279c47d176a) (w 0x35c2394531816e 0x1afa38ec3f907fa 0x232435fc87110ea 0x262239ec2ed01ea)) (q (w 0x1e362ae874b931a 0xfb2022c04506a5 0x28c54847a7865a 0x1f5623e8bc08f7f) (w 0x1c32076c0ed0215 0x1c361b784bb009a 0x1fbe23f851d0ae5 0x200e05b832d0f61))) (q (q (w 0x204619684351529 0xd241f184810811 0x20be2cd86a4903b 0xf241958a7d0939) (w 0x13c2ca85fe906f 0x165a41dc23700a2 0x3cc2cf489387ca 0x10ec46f48c581de)) (q (w 0x24760b58b16919b 0x12724adc4451395 0xcc5e249cb8876 0xd9a01ac0f5006a) (w 0x17e251ac3ab075e 0x25ca525c2ef05d2 0x141446f4a7d87ba 0x9e0138400952b))))))) (q (q (q (q (q (q (w 0x2f22551c1bd1739 0x3e42cb4aef80c2 0x7be0e081ee973b 0x2eae10e822109bd) (w 0x16fa5e0c0db0249 0x22aa07ec0fd0002 0x2fc2cb45bf865a 0x37c06686449157)) (q (w 0x77c2da86b6819b 0xd3c53840df89f6 0xec414c45b59222 0x1922488c4830812) (w 0x42cb80df0b6a 0x634c885707ba 0x37e301867108a1 0x157a2dac3dd0f4d))) (q (q (w 0x154448546038a0a 0x15442af46718d4a 0x29c617685749217 0xfb420683590219) (w 0x784311435987ba 0x167412f42c18582 0x153453e837484bf 0x9c2311c4810906)) (q (w 0x180a5e2c2ad0346 0x35447e4603856a 0x242e152890a91fb 0x2f2627d84f90d6d) (w 0xec45e6c55306e9 0x15da5e7c5790aee 0x17ca5e8c5550526 0xe4c228866f068a)))) (q (q (q (w 0x111c21a864888a3 0x2f4e3a187288cdf 0x2b525eac00300e9 0x3dc3f24ad58a1a) (w 0x4fc09e83028fcb 0x7d60a281f4827f 0x260a444c1451111 0x5141ce4983828a)) (q (w 0x25560a28954873b 0x269216dc14505b5 0x51451449a5828a 0x25e60a289789453) (w 0x27d2447c145111d 0x51452c49f5828a 0x296e0a28a5a94b3 0x2216ec14505b9))) (q (q (w 0x5140074009828a 0x4e0a28012801f 0x286255fc145157d 0x5141254a19828a) (w 0x8fe0a2823e8497 0x842469c14511a5 0x5145184211828a 0x28c612d86b6828b)) (q (w 0x3ee18e809101f5 0x1cd2518c5511461 0x1a2a5ebc1870322 0xbac2fc4bd98012) (w 0x2f76179822a97b7 0x24009800f0d05 0xb440c788d497bf 0x2f8e448893c97c3))))) (q (q (q (q (w 0x2f960ba81830e69 0x2f66009800f17b1 0x13b40d6850f0995 0x2f9e5c78ba28a1f) (w 0x240648080bd17ad 0x19ca5ebc05b0395 0x108629c842114e6 0xdc61b88373090d)) (q (w 0xdce44488d3061d 0x121e00480130c69 0x23525f4c8d3062d 0x16ec5bf48d585a6) (w 0x2fb6158856497d7 0xc025f7c53d04d1 0x2e8e1348ba303ee 0x2fc615082ad0bf1))) (q (q (w 0x1e7a5f9c2b70e4d 0x15825fac715016e 0x59c3714bef97de 0x3e41a5840c97ef) (w 0x2fee0ce827897f3 0x27f25fec4ab0975 0x2f438349fd878a 0x12924c5c98b0dfe)) (q (w 0x2dc38b4bff82ee 0x1c33a4c018f42 0x1cc33a4c038022 0x52c099813103ea) (w 0x1cd2039cc03029a 0x1c9a601c17102fa 0x111c3394c0582e2 0x15b2603c41b087a)))) (q (q (q (w 0x34c3444c0992aa 0x91c0fa40d3818e 0x25540394247847a 0x4cc0fa40738e9a) (w 0x25540a6814b00de 0x302e55b83ec80df 0x3ea606c4ab16fd 0x11744354c0f817e)) (q (w 0x286e50d870890d7 0x9a2108c1310421 0x121a608c2ad0346 0x215c41f4487801e) (w 0x140425c4c138d1a 0x2d45fc859e982b 0x4cc1b94c17814a 0x1d260cc14b06e7))) (q (q (w 0x51c18783a5049a 0x1d61b988891832 0x2f820a3c58711a9 0x16c5b043738b1e) (w 0x84607f8210874b 0xc64122c2451111 0x234c52c48d59666 0x23545b0c2d7058e)) (q (w 0xcbc5d34be18b0e 0x306e1a48818974f 0x307605280b50b3d 0x307460fcba707d9) (w 0x308e18d8ba69843 0x66a612c0110421 0x5f45f043218642 0x2f4601811e97c3)))))) (q (q (q (q (q (w 0x8041344c27813e 0x160c1e884a49853 0x30b652483009857 0x30be2c7824f1305) (w 0x2ac05f85970cdd 0x1022618c3ed07d2 0x1c5a619c349146e 0x30de38f8c3595ae)) (q (w 0x15e261cc5eb0c91 0xc8261dc953038a 0xcbc1968ba70b3e 0x30f611c8a288643) (w 0x297422582bd0ac5 0x30fe16d82768ac7 0x310649e88a70a4d 0x310e0c484170245))) (q (q (w 0x2ae2622c39301bd 0x2ae61ee89c9087e 0x26862a682b71341 0x311e278823d172d) (w 0x263a0c9c57f0325 0x312e2708c498a72 0x112c626c74b12d5 0x305c1f64c4f856e)) (q (w 0x186c456862312c6 0x23ea60bc3dd0c2a 0x9d413b81a1013e 0x2114470807498a3) (w 0x1bbc1f6407585a2 0xfb44e288688ddf 0x5b450f484587ba 0x271611e81da91c3)))) (q (q (q (w 0xc1250fcaf5160d 0xf6425442338466 0x314e19980de95eb 0x2122615c48b1855) (w 0x262262ac47d162a 0xd625f1c3dd17c6 0x186c45685c912c6 0x27c13c4c578c2a)) (q (w 0x316e14f827498b3 0x317628684ed0995 0x2dda522c2df1489 0xe7c19f4b7785ba) (w 0x76c1118b76873f 0x3dc5d34b7783ae 0x57c1768a9698bf 0x318e1a4886c98c3))) (q (q (w 0x310c1d280ff0ce9 0x1582621c17d01aa 0x24b4621474b8e96 0x221a621c41702fa) (w 0x2d02443c05b0202 0x319620b8b4189e2 0x153c2a885051725 0xb6c3a58a0f042a)) (q (w 0x2e4e06a827d053e 0xb940ad824f061d 0x211c24c87ad053e 0x153423e8c4f0e96) (w 0x1eea633c43d07ba 0x2e4c0d084bb0956 0x18ec5c3874d063a 0x262432c86931562))))) (q (q (q (q (w 0x1f0a5c9c43d07ba 0x1b5c5c9872b18ce 0x1edc21e8ab10cf6 0x319425787c11332) (w 0x271627889c49727 0x272633c0d504f1 0x5c41d2868901fe 0x2eb2634c1af01aa)) (q (w 0x319c6348bad887a 0x20ca634cb9318ca 0x1a4c635c4bb0956 0x208421e89890cb2) (w 0x319c0d083dd065a 0x2352634cc6518d2 0x1f3414f817b0b16 0x1cd42258c4f0e96))) (q (q (w 0x15341ee8bad0ec2 0x31b602d866a989f 0x1bf262dcc5b0e95 0xd244194c6f84a2) (w 0x179c0d3801b06d6 0x2a2425d83750a0a 0x316c29c854f096e 0x262432c8693063a)) (q (w 0x2ac431d8b8707ba 0x31aa2f3c32d087a 0x196434985e70342 0xcb4410843d1312) (w 0x31946348c4f07ba 0x16c32845e79726 0x641854ab180c2 0xf7432f8af71866)))) (q (q (q (w 0x11f463381a11062 0x207c2578a65063a 0x20c2185c83d026e 0xf7423e8c4f907e) (w 0x194c42b8c5b907a 0xc2c39f843f1312 0x31945c985e7103e 0x1404506430b87ba)) (q (w 0x1334265843d064e 0x2c8c621829f0f6e 0xf743dc84ef0362 0x3fc32245e781aa) (w 0x3543618816941b 0x6c44154b23975a 0x179c6328b2318ce 0xd2462545e78616))) (q (q (w 0x1a640eb87bb037a 0x289433a865300b6 0x112c361809f01b2 0x1cac27781b1161e) (w 0x2292512c3dd0f72 0x20ac02d89a10202 0x22961ee87370c8a 0x13bc2668bb10995)) (q (w 0xf9c2478417114a 0x205c5d6882a9647 0x1cd4225898e9727 0x20ca4c7cbad0a9a) (w 0x19ac02d81d71546 0xfac32986991892 0x13bc4c78821087a 0x32406c8b231726)))))))) (q (q (q (q (q (q (q (w 0x28941ee8279013e 0x48a4c7c30b0bce 0x2292506c3a5141a 0x5f4506809f0192) (w 0x6bc5c9848f082e 0x179c512898f0362 0xb6c13e45e78616 0x16842a548a581aa)) (q (w 0x20f24c7c4ef082e 0x263c40f843f0cae 0x1b0c04f88310692 0x75c11188a50e7e) (w 0x6c45878ab103b6 0x179c3b8882909de 0x165c18a430b8616 0x241c4e282dc8bcf))) (q (q (w 0x13c42be854b0236 0x317a08dc27904ea 0x210449e836708ee 0xf745fc8349107e) (w 0x28d400c80c0914b 0x23fc4b8836b1312 0x1a3434a88570c82 0x197c25d80f701f2)) (q (w 0xf74255834915ee 0x2b0c25d40c1865a 0x27244578988931f 0x2d1429348af887e) (w 0x12ec05d868d0d32 0x1cac2558af70cbe 0xcb418e83dd0f76 0x319445788188177)))) (q (q (q (w 0x30441987d10e72 0x40c18e83dd0176 0x85416f82d30342 0x674185827705ba) (w 0x2cca05dc30b0236 0x1f442bb858105ca 0x194c55c847d10f2 0x20cc39c88190a72)) (q (w 0xcb457b88fb07da 0x3541398c6507ba 0x46c0d080bb013e 0x276440b40bb8616) (w 0xb7c3e7873718ca 0x20ac1ee827705a6 0x2862457c8230692 0x58c3e786f90afa))) (q (q (w 0x11f421f88b702ca 0x35439b8c65102e 0x20ac4118349115e 0xf7408d819d0176) (w 0x241c5bb40bb8616 0x1844a8411b8362 0x2ec27781b10236 0x75a05dc30b07ce)) (q (w 0x229c425411b837a 0xd9c28d865a8617 0x148232dc3491096 0x1ac42ba82db042a) (w 0x10d43028a9d0e72 0x2c1c3a583450896 0x20cc3b487190a9a 0x1414281865b0f76))))) (q (q (q (q (w 0xc741ee89a30a02 0x2c1a358c32d053e 0x1c7c41886f98692 0x1a4c36786b10f82) (w 0x215c34c88790c7e 0xfb4329865911fe 0x13c42c483dd065a 0x2ec13c809f04ea)) (q (w 0xc040fe86108d63 0xcbc4b7803105da 0xfb42af82d1019a 0x187445688610e6e) (w 0x19a4330844b0c66 0x153407a893d0eae 0x20a441587171046 0xa7c18e83dd0f72))) (q (q (w 0x2dc43dd40cd813e 0x2062308c7c30f6e 0x1c8237cc7150df2 0x2eb421e88330eae) (w 0x215c30886f918b6 0xf7419683ed0ca6 0x9e404f80cd0d62 0x1c62066c0bb04ea)) (q (w 0x185414446118182 0xd2c0278a368d63 0xb6c10a8b3f17f2 0xf7460b828d04ee) (w 0x2eec33446f981ea 0x111c21a8000914f 0x3cc04880b50d1a 0x197c57b84bb131e)))) (q (q (q (w 0xf7438487bb0956 0x1cf2000c32d063a 0xb443e882ed0df2 0x29405a82770e72) (w 0xa3a37cc09f0162 0x2a742f78575038a 0x1204282850306ea 0x2c1c42484bf068a)) (q (w 0x215c43c869317f2 0x194c32c85410c3a 0x1be41f688fb0cba 0x3d432f88330a9a) (w 0xc741ee80010c22 0x619681a1033a 0x1c7c41880f50cbd 0x2ec0d080010f82))) (q (q (w 0x7046104001819a 0xa3424184810c46 0x1f3c17688c70fd2 0x1b7450e873706e6) (w 0x19844b1861d115a 0x3d42a6893d0cd2 0x20a438b882b1046 0xc741ee80010f72)) (q (w 0x2e4c41440cd8176 0x606680010f72 0x57c0ed85cb1359 0x1eb412381a10cba) (w 0xb4c1658af707da 0x244c6288a1b0e56 0x1d3419683dd09e2 0x3363dd84ab0e12)))))) (q (q (q (q (q (w 0x10640e2c4f1086d 0x3361f380cd051f 0xdce058815f1089 0xdcc3e88183028d) (w 0xcb438c89130e72 0x1674354850a828f 0xd9c07b801b071e 0x18fc5fc893d06d6)) (q (w 0x194c32c820110ae 0x68462c83ed15f6 0xcb42ab83dd0182 0x2ec0a383490956) (w 0x31641f64373863a 0x197c33081a1115a 0xd241b980f5160e 0xcb405d83dd028e))) (q (q (w 0x2ec1f380cd051e 0x244c39b40cd8002 0xa7c63041478162 0x2c6c2b687370f9e) (w 0x20ac07a857f1226 0x51c4118757085a 0x3343dc8717051e 0x605d83e70002)) (q (w 0x1334265802d1761 0x13bc0d8802d84f2 0x61f380010177 0x3361a881c10ccd) (w 0x1a2a1b9c035021d 0x31943cf443781fe 0x17be5d687aa897f 0xc6225fc707097e)))) (q (q (q (w 0x18460c18a590416 0x1e8c3658a371279 0x31040d0811a8ccf 0x1e7a08dc3dd0cbe) (w 0x12fc3c945ef8bde 0x188a25fc0010f52 0x33402886610b3e 0xf743d18667127a)) (q (w 0x1cf460b87e501ea 0x1eac3c9831d05da 0x18743f446f98002 0x24f40668669174e) (w 0x1be43d180f507ba 0xbb439e84830902 0x1e4c25f87a9063a 0x1ca237cc0010f56))) (q (q (w 0x19844568a1d185e 0x1e543d1893d115f 0x1ea43a483dd0df2 0x43c984bf01ea) (w 0x43d487930bde 0x17be51f83e8897f 0x75a37cc4170389 0x6840de804d09e2)) (q (w 0x265432f8c410cce 0x23ee3d183dd0f42 0x63428a88730949 0x262c1e286e90ad2) (w 0xfb41b38053085a 0x3d42bf866707d2 0x199431f8661115a 0xf743658707160e))))) (q (q (q (q (w 0xc9c44184c88a2b 0x23ec2778515095e 0x1e4c37c870701ea 0x145600084bf0aae) (w 0x1d8a333c00111f5 0x18fc4c486e9970e 0x1984332859f115a 0x30441f8c330036)) (q (w 0x3e43d180c187ba 0xc7423e866701ee 0x1e8428a879f0f26 0x43d58001132a) (w 0x13240d9839e8df3 0x155c441874718ba 0x1be41f384ef095e 0x199a1cfc001097e))) (q (q (w 0x43c9839f01ea 0x1be63f583e88ccf 0x1e4c07a8c550f29 0x10b40b08adc8fd7) (w 0x1fac2c0874717a6 0x3d433387ab08fa 0x12fc28a879f073e 0x6000879307ba)) (q (w 0xf744c4889117f1 0x14e4367855c873f 0xccc1f485ef11fe 0xd2c51b43338a06) (w 0x1b2c58344bf97f2 0x285228ac65310ae 0x19944b1869f0dba 0xd3c241851d0812)))) (q (q (q (w 0x21ce63287b68ccf 0x12ac32d85010bdd 0x18fc3298699065a 0x17be1ee89890cb2) (w 0x20a45328b270235 0x24f4332863f0692 0x57c631411b87ba 0x2abc28988889123)) (q (w 0x93c16983110ad6 0x27f429a48fb8502 0x1a7c5de828892a3 0x24f433486650c3a) (w 0xc4c28b8888932b 0x60c5b085178ad6 0x1984456876a9347 0xcb41ee893d0cbe))) (q (q (w 0x99425d476b8956 0x22b4427864707da 0x258c5fc8c3084cb 0x185430d8483115a) (w 0x95417682890e4a 0x27260d288f6935b 0x19bc1ba8597156e 0x25c24fec435088e)) (q (w 0xd144648a0d9266 0x3e44fe8a258906 0xf744d649fd81ee 0xcb41ee89fc935b) (w 0x28d61778c2c93fb 0x9c45e281a50d72 0x18b436b865d0b52 0x43235cc3ed0f62))))))) (q (q (q (q (q (q (w 0x1ae42e180f3009e 0x1ae61ee832d1006 0xbb442a88a91751 0x120c1a789569153) (w 0x3d462b8ba8946f 0xc9c56d4a3f85da 0xac44308531159e 0x19a433085a906fa)) (q (w 0x9aa551c0b70562 0x24f43104ab190ea 0x120432389630c92 0x185430d83290906) (w 0xf7414489ad0e4a 0x26b6176854d04aa 0xfa561c8ef17cd 0xa241348a6d05d6))) (q (q (w 0x18742d48861171e 0x95415886690cc2 0x18cc2d48ba2807f 0x25ac21a8ba695b7) (w 0x2b6c32e86d11862 0x26b407c80f7144a 0x95415883dd05da 0x12b40f78ab6935b)) (q (w 0x1a7c4b1860504d6 0x23bc311864714fa 0x186430d84830902 0xbb414487250c2a) (w 0x95415883dd0a9a 0x172447f835883df 0xd66303860f10ae 0x263456744ad90aa)))) (q (q (q (w 0x132c193850107da 0x23fc60f4623899a 0x12b607a84ac8e4b 0x28fc3e0498d816e) (w 0x40407f866a947f 0x18ec5c3837495ef 0xe7c32a854f156e 0x10f4199832d0e96)) (q (w 0x2c8e305833387ba 0x25864b589611091 0x2cce3dc8c4d0f85 0x2eb430583331055) (w 0x10f415883dd1666 0x10f423e89608667 0x1b3460785a492c3 0xf74331896b0072))) (q (q (w 0x157a01cc43d0562 0x218432382690962 0x27f43a545a591de 0x169430a828913fb) (w 0x208412a854d05da 0xac41ee87b7102e 0xccc0004b33863a 0x16240008b33063a)) (q (w 0x289e5138a548667 0x258252ac3af180d 0x20fa01cc2b10072 0x2f455c430b8616) (w 0x290e1ee8a429667 0x1341a2816d1271 0x47c3b18b510df6 0x404f8ab7166e))))) (q (q (q (q (w 0x2f3c4ed4b458fe2 0x69436e88570b3e 0xfb447b88ff0ca6 0x1fc41ee843b168a) (w 0x3dc07582ed08fa 0x1cfc0b88c5501f2 0x2cce19680011666 0x125410f83c914f5)) (q (w 0x30442bc87c7170e 0x21e431f867b124a 0x1964456861d0b52 0x2ccc4c4865d0ca6) (w 0x9543f883dd065a 0x20f4176847d0002 0x1f044148589103e 0xcc4bf49258666))) (q (q (w 0x2122019c34b097e 0x1d8c18a8b8710b2 0x2ac05f8ab70b2e 0xb9c2b744bf8876) (w 0x187431f8289170e 0x23dc32e86590346 0x10ec21784bf07da 0xf7412a832d0066)) (q (w 0x12fe47a8b288067 0x2d122b7c25512d2 0x1fc400080bf0bce 0x167c37445e78876) (w 0x23dc32c81a50c7e 0x3e40b885e707da 0x1cfc3f8803301ee 0xf7400087c10ade)))) (q (q (q (w 0x227c41f4033865a 0x237a2f3c3dd065a 0xb9c17588ef178a 0x273c2e18393075e) (w 0x21144368b7910be 0x1fc43e080f51632 0xf7405b8abb1052 0x249438f816b0002)) (q (w 0xcce2c48333103e 0x2bba1c9c04d184d 0x26b441046e982e2 0x1edc00084af10b3) (w 0x249618e83330b12 0x27160eb89c50395 0x3fc33580610366 0x72a53dc4ef0202))) (q (q (w 0x29ec1994abb8446 0x3ac49282b112c2 0xac44b087210002 0x3ac0008925039e) (w 0xe601c87c292c3 0x2d6401b8adb0dbd 0x9540e88c5505da 0x10f4158860b0156)) (q (w 0x19ec1a58ac294f7 0x5b41e7849d126e 0x2cdc08f86fd009a 0x2ac53d874102e2) (w 0x9542b7860b013e 0xc7415883dd0072 0x12bc561c1cf087a 0x29ec3904b338002)))))) (q (q (q (q (q (w 0x73c4b08b330e12 0x12bc000831d124a 0x13461949258666 0x2e9c3b183e892c3) (w 0xa8456287c70bf6 0x187445686dd055a 0x19a4330896315b6 0x276c33380f701f2)) (q (w 0x9541ee82ed1472 0x2292599c3490002 0x194c32c88570c7e 0x20c459989a8914b) (w 0x207c3e087f1095e 0xcce19989250b12 0x1f32492ca130e69 0x18745d44b378b16))) (q (q (w 0xccc2c48b36968b 0x2dc610e82f6966f 0x1eb2417c82f0a11 0x1f5c5bbc7d9175a) (w 0xcce2c58b370666 0x7bc14485a50c29 0x9542a682b107ba 0x27f44d641ef85da)) (q (w 0x16962a682b107ba 0x156425b49fd83de 0x12ac196876b17c6 0xf7449e8661109e) (w 0x95425f8a5c8ed7 0x25ac43d8b58966f 0x2e1e1ea84a890f7 0x157424a851b0a65)))) (q (q (q (w 0x14ce2a6847d176a 0x1c2a4eac9d50605 0xc74000870913fa 0x183c241872493fb) (w 0x24f4138840901e6 0x1eec0d08349084a 0x26b43dc8aa30c46 0xac44cb86b9086a)) (q (w 0x153418e84f107ba 0x2f744244623816e 0x215c15482bb1752 0x19743298b650c3a) (w 0x2dc1ee8a2b12de 0x258235cc0f504aa 0x133411581d7064e 0xaec0d082f3037a))) (q (q (w 0x2ea414587d10552 0xd6462b885511b2 0x2dc27883dd0d72 0x1ae607a800104aa) (w 0x1ae422387570fa1 0x2dc18e86230f5a 0x188e63289fd0002 0x12b20f7c0f503dd)) (q (w 0x1f0c256c0b70562 0x431187210fb2 0x1a6c3b9462398ca 0x212452a83ea8d73) (w 0x183c42b88ff160e 0x3d44e747258c0e 0x196c2808afa8ee7 0x28fc41e49618956))))) (q (q (q (q (w 0x319438f896f816e 0x188e31187d70002 0xe4e57d83931361 0x1c9607a83dd0e49) (w 0x211432e82ff1689 0xf74196898d07da 0x2a2461c4845816e 0x26b623d847717d6)) (q (w 0xdc413286990841 0xdac619863b0c72 0x2adc6138677009a 0x3ac2d280f916ca) (w 0x1dac1a482550956 0x1c543db8819065a 0x4158831d07ba 0x10f41588b2284cb))) (q (q (w 0x1086278865a86e3 0x18ec34d83710f76 0xcb450786550a02 0xac418e833307ba) (w 0x996132843d0002 0xdc618e88590f6d 0x2b0c075803f1279 0xc7453d83dd1066)) (q (w 0xac421e860b017e 0xe453d87210002 0x41328371063a 0x7bc39288548073) (w 0xe405b81cf0f6e 0xc7431180010562 0xc540d285968073 0x290c544898f01ee)))) (q (q (q (w 0xe7c19684ab0ed6 0x10f44c486590d26 0x2ddc3e6403f87ba 0xca01cc6230072) (w 0x13c408d85ef01d6 0x1c7c3eb8623103e 0x20c425780390666 0x2ccc41e40338072)) (q (w 0x207c3e080331062 0xe43eb87f10c46 0xa8417588cc8067 0x273c1d78477055a) (w 0x21b45bc898d10be 0x2dc0b587c101ea 0x207c3f887d70066 0x41ee86230072))) (q (q (w 0x206463287188067 0x235461e89828073 0x112c15e83ee8237 0x996116839c83df) (w 0xc5c18c82d51452 0x2f448087350543 0xb563b082fd04c2 0xa8617e89050541)) (q (w 0xb5415081ef0e69 0x7be3b084af049e 0x26ea08dc17b0235 0x2cd4093809f009a) (w 0x1bfa0c8c4170322 0x17bc61782a18896 0xf740c8870309e2 0x1dac0758349065a)))))))))) (q (q (q (w 0xcb41c942d58072 0x17bc2ac81ee86e3 0x1edc12a837109e2 0x1dac07582d50e2a) (w 0x12ac1ee832d0692 0xcc19980010072 0x61c51483188073 0x1c342808ac883df)) (q (w 0x93c299883285ab 0x22b433d88ff0d9e 0x10f44c4865310f2 0xe4019833307ba) (w 0x1dac4d68a4286e3 0x4255803f0692 0x196434986530d32 0xdc421e83dd1312))) (w 0xb5201cc039063a 0x112c15e8563147a 0x1a4c31f865d0b52 0xfe19683ed0cb2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530676),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,462799306899207946952516221462738133770261),(17,7674638256168252850309),(19,8117540287059636330629),(20,564568668108900889777277214868),(21,1026924081684324520),(22,1044961021859897508),(25,76169410946612560596230229),(26,103374594950219900188172295),(28,5111585681636342446498303785476120),(30,128450951049373550557331463),(31,23386613323324345032898299354653342995324386648084),(34,13826056335),(35,972869339471618183),(46,5903665252851260727429),(55,626464157218677832465591206033),(57,626464157218668823616464928822),(58,58337349278957948743426196),(65,68010157747887788702957702),(69,1044931881915711527),(71,7563957791726800871560),(73,314474553411778489919564587063),(75,1270064574820999191),(76,126033542186047456325828627),(78,86321730322579),(80,14942159953224739758086),(93,125908309942441),(96,649855940775864581857919540781274698720377047815135838214),(98,207993875794555023565875363844),(102,257522661221316971963724513287),(105,8264848494286016135264),(111,2515281263158786803703400460992540),(118,10330424396850718212115),(125,1992356458997481521156),(126,51509329287318229683920247373133037572),(141,9445602253386978402457),(144,7969700589106596216967),(151,155039394127890),(157,11363649242107861958661),(159,11806335077677747380245),(162,77379554359460933263442077),(163,626466576951970492645053243413),(170,92369245626500),(200,4564020051923737094077017393512516),(201,139103321948317),(202,1153060607123488925),(203,7674633757517434462344),(204,9445746396616225054880),(205,15385156568508619440178),(211,1315079681447600132),(212,1315106069726666756),(219,8707908163811224748200),(220,1049455823313764505),(221,1026919682631049348),(225,1324087980348203014),(226,16980312233),(228,11678318759),(229,11678310534),(230,8265100717857529208985),(231,4612122914324849532953),(232,38388006895667805359087654),(240,1806001728584532012),(243,262468981064678267941168398340),(244,15237479035876493942822),(247,77378373691277921869865113),(249,11806353092076257017881),(250,102266259734690),(257,31435465893740974772355080),(260,9445800424966601416864),(262,16040706222),(264,549711874340253388804025647251),(277,2576128491667288936085707345477676),(281,96716463925156081618386961),(285,20605184100368234344513846969725632540),(287,1153027618351849617),(290,869299743322611874),(291,102266461036706),(292,14647012062339038109700),(293,106115355779234),(302,1396163716931960851),(303,163425616602537183589726994436),(305,31435797966662248050589704),(306,633901471001066598317803561132),(307,881445952805698018997334089749),(320,139101107298368),(327,1139533865255510168),(330,1396149423549374502),(332,1720444885033402462),(333,126941712344346214680379418),(336,5756068766866458976280),(352,307041168638452088749129302044),(354,38387896215219308503482400),(365,851279847053607069),(366,1139514621721690274),(369,1711436585126027349),(379,38085074315869460290191404),(381,7748752081750438496603893685411872),(387,215421214167891416914290016281),(389,33249297426095927156465746),(394,119687567288493311217205314),(398,67),(400,4649878254950370722153936976326051671744593926),(401,887298196832829572),(402,1630342),(409,77682781830419692210806869),(411,11953940565911115702276),(415,116561924366468),(416,125358017388676),(417,125358554259588),(425,13826056326),(426,1135037413527748780),(428,11400479697451006214164),(441,6937351691901245574968838457573383),(442,15053020595190753755202),(444,923326993851793540),(446,1387199398966370324),(447,932334193106534532),(449,15237582618667923464254),(450,986377388634980484),(451,1585389678407458848),(453,15385052987366054699085),(462,77380550686333686760472748),(466,761196308224704647),(468,63639366426696328461942222926344003650),(470,13208337187768711651407),(474,128452427041132916653998094),(493,11843381709105365966910),(507,8560320693827206938773),(521,1013430876733087897),(528,59489606075621616033284312422329016388),(529,3449173),(530,1540287703248216083),(532,123160269275291),(539,6641517000300547833908),(551,2150173130585465956269840052797468),(552,20605184107796781495978786224519790620),(553,7969754636150751002757),(579,119860593524904),(582,37783433305389451108974621),(598,37782141979267693317365785),(607,12581062299975925776413),(609,9445872502353593598133),(610,128106796458149),(633,38388006954236044213231703),(638,59485062437019034444379789088444694532),(639,314473646016451012195346997273),(644,1639370194458083372),(645,1639378441399271468),(647,15369347241),(650,103067567341871923831668761),(651,77380587539267994372030624),(652,1648386740299874350),(656,1648378493358686254),(657,7674552683927042113669),(659,1612345298226176038),(664,15384967400829514850329),(665,63478344985966285969106876704465059927),(674,1927607717301207090),(689,37783433354946641343717405),(691,76169411023214990511603865),(695,29319587441478195374104605),(712,1751936540138848260),(713,2810165),(714,1769950938648330244),(715,1787965337157812228),(716,11364045576467592421401),(717,1751958533056086060),(718,1823994134176776196),(719,1842008532686258180),(720,1157551010463686792),(721,15385147558008749203476),(723,562996686222671901),(724,3547445),(725,3800443658184345960468),(726,1769972931565568044),(730,1531279404482338836),(732,15237433991081509568534),(733,13208337187768711176199),(734,2629943),(735,13134550210373489418276),(738,3449113),(740,3514649),(741,3547417),(742,3186971),(743,3219739),(745,3318043),(746,3350811),(747,3416349),(748,2048751176628746425861783922286597),(749,3514653),(750,3547421),(752,30225580658762184805892100),(753,3252517),(755,3800484194429417725972),(757,3252519),(760,126035017979635242799349786),(761,14352044320389790793794),(762,1783483730447679532),(763,14499618272979467206722),(764,1819512527466643500),(765,1842030525603495980),(769,14020088513049668362285),(770,14942340130748496445506),(772,18135842874288826065534996),(773,4612100396326377136148),(776,9445746381770133381282),(777,1860016886029533206),(779,3137847),(782,3547447),(783,257522057164172478927826354196),(784,218259904036963),(786,208915598762076),(788,815235655193903188),(793,3547457),(794,92368775725188),(798,3449161),(799,3481929),(800,3514697),(802,1026900988382969956),(803,1878068121400131634),(804,14610298737421724516418),(805,1945622115810689074),(806,954843394345042004),(807,864771401797632064),(808,1134987379439861884),(810,15385147560759206117436),(811,38386973855493776128655380),(815,3800484190580992409622),(817,38388006895679902000398401),(819,38387232159450403762200638),(821,80273342496894),(822,80273342496854),(823,119688268305299409180672066),(824,960756323050454903268911308844),(825,311992929976338370547801489474),(826,80273342496822),(832,29319845686888028388589600),(833,80273342496870),(835,684627416702812184),(836,1008886589873487968),(837,810728206269186100),(839,126034501659974905484714052),(840,3121509),(841,3481957),(844,3383655),(846,3449191),(847,3481959),(855,657604719426961424),(856,1873531533537984534),(858,1153060607526371541),(859,1860053722890649650),(860,15348186522466875359319),(861,1026920232118288521),(862,1544768760739938326),(863,115759333124481663594061846),(864,9445746396616224669791),(865,125906229469332),(866,484579372508127609298420768501293839138852),(868,1544788004810915872),(869,98961885552692),(873,3137877),(874,139103792046292),(877,1909596069181636702),(882,125352781979717),(884,761194658957279365),(887,25692699239097478362071048),(888,117110136447109),(892,59157542465595766421746567067290189892),(896,1153051262549622958),(903,810733703222796349),(910,623989487689483388551498858649),(913,28412966877236173258014740),(919,9445872506201682968733),(926,38388006882169101775986713),(929,1153060608197271709),(931,16980418780),(933,37783433323425292444385340),(935,1878069770868924493),(937,12544240884268098887705),(939,31133234447846164322787348),(941,4612235510912603635741),(943,77379812613877415105822880),(945,123314344747336099095494722),(947,1153060607123431581),(951,37782326446705681365180436),(953,227807264501402406704774324244),(959,31435650392705808942235656),(966,37783433354955438108090450),(972,1032498818955718821412696924228),(979,1531279404348096532),(983,9445795942808591663279),(984,15384967400829514850324),(991,28317776302989068642130713966038496449290116964356),(995,1720444883154198590),(1002,103367843486942513972305945),(1005,11806353092076257116189),(1006,38388006895683750760792096),(1008,4685909893919564873760),(1010,1396163717401862163),(1012,1396149973036507155),(1013,475423381433378575594667016217),(1014,1531277205727518788),(1015,14093884496543895789647),(1017,12987079838376621506589),(1019,1396161518378606614),(1025,15385039467769401614361),(1032,1531292599561445461),(1038,1540300898462031959),(1043,2251609936497372893390938420232236),(1047,32947139744644019507281964),(1051,881519697280694527872081698848),(1053,163422896224259102404061036553),(1055,1540287703718486098),(1056,12618036870511105556559),(1057,29319919473846178935898120),(1058,30528587061579918269128729),(1059,1720444885033271358),(1060,1540282755446382614),(1061,13208364209916567396439),(1062,1720444882952806462),(1063,3416421),(1064,1265563178176659478),(1065,28412966809682178847457288),(1066,11363577188362450542617),(1067,3383639),(1069,3383607),(1070,18740379584583234373206036),(1071,25691961310803128658108438),(1072,3416445),(1073,37782916796576829731733536),(1074,37783433354953239219109920),(1075,37783433323428041827393568),(1076,10330568524683647590420),(1077,76472712479359561232523328),(1078,26297272838392927807021076),(1079,1265563178176757782),(1080,12655038443398636167190),(1081,92919000989750),(1082,1540282755446104086),(1083,1531274456680013844),(1084,3383679),(1085,314474552489432276284576596023),(1086,954847243776589908),(1087,11363464594523139842073),(1088,11363568183911840456729),(1089,1067452076055625780),(1090,1134995625105686592),(1091,1013428674756812935),(1092,106115691282594),(1093,972883632652992648),(1094,990910679572979865),(1095,1153027620096721056),(1096,255041945365604211558688432148),(1097,14647106653327127003140),(1098,3121473),(1099,12950091770787864870978),(1100,29319919505397767626555414),(1101,38387896273767753061204000),(1102,1724931989905735712),(1103,1544781406935744532),(1104,1391681012522254396),(1105,1445708813008764960),(1106,56660493513272687749864098435200204855),(1107,1544748417559986184),(1108,314463067251302467504370524185),(1109,119989023840511190087385094),(1110,3416405),(1111,466904795867859785632683696486491961589785),(1112,139103792046276),(1113,12654903335411828523040),(1114,29319587432472643843104788),(1115,29319919527919614859722784),(1116,3514721),(1117,1589806406750928928),(1118,1391648023146627120),(1119,25692699239112873404039188),(1120,115465033918161135642271766),(1121,1720444885033402430),(1122,15089828501747556081668),(1123,14093884496543291547703),(1124,14093884498192558989367),(1125,3137857),(1127,689132662241525788),(1128,707149264204234888),(1129,869296994543542434),(1130,77378373745318368619266201),(1131,1585320401457225760),(1132,11363577185613537116185),(1133,756688860037677108),(1134,689132665060360244),(1135,262470492037476332793191841836),(1136,1585320401322909713),(1137,1153060607593291957),(1138,140754468700221),(1139,140754467659837),(1140,12544348973408069525524),(1141,12617996332616565071891),(1142,1139529467276009620),(1143,3416373),(1144,1153060606586618013),(1145,1481701871268839432),(1146,2793781),(1147,25692699239113973116993556),(1148,2924885),(1149,1153060604975849536),(1150,139100368904345),(1151,3514709),(1153,1044941227764777096),(1155,127554691555464),(1156,1153060607593250925),(1157,1711436585125814331),(1158,2941285),(1159,119860593524862),(1160,115465033918169381509677135),(1161,139103321890973),(1162,1153027620230996128),(1163,115465033918152339079282710),(1164,84122774044758),(1165,703187724824897537175839735820),(1166,96718677692073663508422681),(1167,37783433305389451108917273),(1168,9445872501801958678696),(1169,9445746397714998100125),(1170,554644290319050844056945598517),(1171,1855518784765788192),(1172,38385793119740276106379296),(1173,38388006873149807692054560),(1174,7969754636151019479173),(1175,274854729019115366590001463342),(1176,3449175),(1177,3137879),(1178,31435650401713008196976648),(1179,31435650392705809076453384),(1180,31435650401713008331194376),(1181,38387896201690914952200230),(1182,1540287703248683030),(1183,208924121587772),(1184,8744801622820511883400),(1185,38388006895683748747452445),(1186,37783433305411993916112928),(1187,37783433305410893599178784),(1188,1387141674270367780),(1189,12618144956902162448454),(1190,31133566489222998084861974),(1191,11806488200064608370720),(1192,812166045805359907566521221190),(1193,1396149973036736550),(1194,1139514621251829917),(1195,272378244514564324466885181462),(1196,240188176051521727690019340305),(1197,12987070831177568067609),(1198,1724931989905834064),(1199,129757943210053),(1200,3992279883542383455266974376597525552658153492),(1201,3514711),(1202,2810167),(1203,11437553318590417379366),(1204,12544222866021097578525),(1205,1711437685778513980),(1206,29319919527907518889558048),(1207,76166901820111819163213849),(1208,1540282755446382662),(1209,15385147574503101579341),(1210,19647332235247982129479712),(1211,19647332235247982129446932),(1212,77380550686333686760734924),(1213,1544788004811014176),(1214,37783433354935644885319712),(1215,26297162157928486757777430),(1216,28412966809694825110355993),(1217,1153027619291414685),(1218,7969808679346279424133),(1219,1531279404817883156),(1220,1531279404817883218),(1221,810733705034899477),(1222,3210116307782828728345),(1224,114860497212360430753120276),(1225,14020088513049064382509),(1226,272378244514514778272236494870),(1227,4612100396326712680473),(1228,125350030385206),(1229,8412706206641256824964),(1230,29319845686890777704398856),(1231,1711436584052031547),(1232,38388006841633956350369812),(1233,77380587539285586893676706),(1234,869298644079460514),(1235,79173293711441),(1236,17248010364),(1237,122060556427421),(1239,2531609),(1241,3468402264857574031380),(1242,12148121748),(1243,11363577184513824161817),(1244,2695449),(1245,31435207625806546081054728),(1246,15237582613718174720022),(1247,92368640614409),(1248,864776896871931929),(1249,1720444882952634419),(1250,1044928033289470086),(1251,12544222866021097775172),(1252,250089580634885929502739955717),(1253,12986944723789992796192),(1254,126035018141776923609833493),(1255,27808430166941764950343700),(1256,1008890439305035872),(1257,869299194305052817),(1258,19647332235236435579535368),(1259,19647258394216945212899348),(1260,314466089639728564460327542813),(1261,12618144956902162473030),(1262,1261025489527668741),(1263,118761550749717),(1264,141304224088128),(1265,15200680120022714261529),(1266,1044961021926867077),(1267,1540278906014556182),(1268,38388006873149807557795872),(1269,10330415389651463372805),(1270,8117414157133615890579),(1271,15790975927630359339028),(1272,11275083871),(1273,38386973832974677473402909),(1274,1153027620096721041),(1275,7674606730971398152334),(1276,1139541563179401392),(1277,17248010304),(1279,1531305793096949842),(1280,1400667318371532822),(1281,215426352397781691466688806934),(1282,140753059455129),(1283,1400652473018236948),(1284,1062977066415145060),(1285,127558718431396),(1286,1724930340168572998),(1288,37783433282890147018801172),(1289,4612235505416387600413),(1290,7748766872050519959116362566647870),(1291,124825649627337670324174870),(1292,1153027619626958993),(1293,702645110458204181),(1294,12544348967910376710169),(1295,2109625644049759195788039638269977),(1296,10330847735215691055112),(1297,7674638264415596716168),(1298,38388006850642805812371511),(1299,314473646274736963223181312038),(1300,869298643609600157),(1301,102767107247278954608328724),(1302,38388006841633956014825492),(1303,257522661627167870579594543126),(1304,15237573608719084118071),(1305,314470321470415540720478142508),(1306,115464222261428487545389103),(1307,314470019275912684101796749334),(1308,38386973832966430800666646),(1309,972877036053012613),(1312,9445746397715736682656),(1313,3800484194429753286741),(1314,1139510222534189209),(1315,12987070831177568362525),(1316,1720444884831576111),(1317,14905541226988472623148),(1318,140754468774076),(1319,1153027618216861757),(1320,7674638256168252801159),(1321,9298023808193663434908),(1323,117110136406169),(1324,9445746381770133438626),(1325,1139516821281816738),(1326,12544348966810663952413),(1327,972894627433619589),(1328,972894628239057029),(1329,1153027619627049120),(1330,1135032458745126981),(1331,37480722203628425615786028),(1332,1139542110049312935),(1333,1711436584051941421),(1334,1711436584052072507),(1335,7261894951168312449307894763348000),(1336,14093884496544365289527),(1337,13208337187768711766095),(1338,13134568226422474448964),(1339,119687567288490562035482690),(1340,210015244607582),(1342,15385147574503235821645),(1343,13208337187768912502791),(1344,3800484194429417340950),(1345,38385793119740276307787798),(1346,11806488233050628382752),(1347,108312969494662),(1348,13134644787616005505101),(1349,1391629878721429524),(1350,76170185763930494244798588),(1351,1603340298196131908),(1352,3456759802610970293228846808983953707041439748),(1353,119860593524822),(1354,20771398479259925572409339057071931438),(1355,19647332235236435579551764),(1356,12101532542244747280389),(1357,1860056473280430142),(1358,2576128490155799620174094440783916),(1359,1153027620096835647),(1360,1026939476591673476),(1362,38388006895683750760775712),(1363,2941239),(1364,119688342092277903713206338),(1365,1400689310483333182),(1366,1878059875465732164),(1367,12617949347),(1368,846844077627690166491336065044),(1369,959366236432547868),(1370,869294244891959444),(1371,15089819494550180372486),(1372,38386973832974677137661972),(1373,11879637126),(1374,936844940499099788),(1375,959366238110498973),(1376,886471457437845056170932953120),(1378,11437445232199360462895),(1379,11437445226701466550279),(1381,2150175605558518084890695901233196),(1382,1765480330611507246),(1383,14020088513050138124341),(1384,1585320401456857105),(1385,1585320401456799761),(1386,139103590686940),(1387,140754468774108),(1388,1544804499364626494),(1389,71946493676246669305866396131615981574),(1390,29319919527919614859411478),(1391,1540298698834763798),(1392,37782510954696409440813088),(1393,119311306506264),(1394,128104446869604),(1395,118757524643975),(1396,972865490711117959),(1397,309514329740872988338164072470),(1398,1855536379099578448),(1399,6235720159176139391109),(1400,6198669012051983769665),(1401,14020097521897586565149),(1402,9445746396616224669841),(1403,84122774044798),(1404,3800484189481279455252),(1405,267426484283635822124312592404),(1406,32644834507279763442909204),(1407,29319919527921814218211350),(1408,4612122917624860639254),(1409,940931148534558564588571697184),(1410,114859759342597481028755488),(1411,12617964804669589348377),(1412,1387141674270367764),(1413,120960776315013),(1414,314474552046588806481530036249),(1415,1031423831812808851),(1416,10330613566177009647636),(1417,26297272838392927807053849),(1418,103670074941846170930438166),(1419,11806479192865823432736),(1420,84628017489329076144701465),(1421,139102986444981),(1422,1535760461839351828),(1423,15237582615368918777926),(1424,9335065933273747423377),(1426,7969736621752241520773),(1427,1477256001303920708),(1428,11363577191111095369757),(1429,141301472264276),(1430,8276094660117651752209828521984032),(1431,1153049062989791384),(1432,2924853),(1433,1884585850332614061993997495377808507850465335),(1435,37782068178780599597047837),(1436,118761551667348),(1437,19647332235249081641074710),(1438,309504657153557798708773650454),(1439,30830043577577798159613956),(1440,15101264041),(1441,127558449897625),(1443,93091900179186579986096153),(1444,139103792046244),(1445,77379554490089514531528857),(1446,981901280825409620),(1447,119302783664152),(1448,1134986279256858705),(1449,15369773272),(1450,9445746396616225063119),(1451,1261025489527685137),(1452,115457101809195093984813111),(1453,462801633109047799366691630839095225655302),(1454,15385134050509878386741),(1455,11806208975238779346969),(1456,77380587521253595929714850),(1457,8707908152267493474478),(1458,25692699239116721896177684),(1459,990910679573209293),(1460,11437553318590417354774),(1461,11437553318590417379350),(1462,93696436884977388666396697),(1463,17181638825),(1464,38085074315869460290175015),(1465,1319590975911280644),(1466,10330307299411780313096),(1468,28412966877248818111520788),(1469,1008926177124515936),(1470,262470492037476332790507159556),(1471,886453928013460644046087569414),(1472,9335047910074916995096),(1473,981897982155882520),(1474,15237433991081979469849),(1475,9445746396616225038496),(1476,4686022490505305563183),(1477,117111142949011),(1478,14020088513049064284205),(1479,15385147558008279416877),(1480,945889557857517472536567668758),(1482,1855518784765788208),(1483,1044931881915957381),(1484,1013428673683030152),(1485,37783433305411992103944221),(1486,119989097627488584571437060),(1487,954848886466486293),(1488,117111143178393),(1489,435612606965043340591911241923478046261254),(1490,13134550210374361849892),(1491,262470492295739758674184388614),(1492,11437373172956055117849),(1493,13208337187768711503919),(1494,4686035998007800537143),(1495,11474446838077608960055),(1497,1878056576125411410),(1499,140753059455189),(1500,2150158273491163044391432973639684),(1503,15237433991081509568537),(1504,7969952790685863182469),(1505,129757943210021),(1507,15385134050510213890067),(1508,227056332455986),(1509,12617996332616565317651),(1510,123315119627687931564097602),(1511,8276168942867201469388755357417534),(1512,1720444882952626235),(1514,918828891648401543),(1515,783719255103447177),(1516,981897982156111924),(1517,122105418783589787358388268),(1519,119860593524838),(1520,9335065917327406284953),(1521,3800484193329906098198),(1522,106113677393948),(1524,77378373754334914192621728),(1526,14020088505352482988085),(1527,114859316620739711664037924),(1528,14905446628856040955950),(1529,756690507694350397),(1530,8264952076524132671509),(1531,5756032705080064180249),(1532,1540278906819895303),(1533,12148039828),(1534,13134550211474074664996),(1535,9445746397716005126301),(1536,8412526029114077519893),(1537,88520954478620),(1538,92369782513692),(1540,9445872497402972487837),(1541,1012737713966424133435226759174),(1542,886453928013460645695355011078),(1544,11363649248705133297709),(1545,1607841698129043538),(1546,13135149190774271000612),(1548,4462608014484391613100841847988372),(1549,123151745474631),(1550,15089819494548301324294),(1553,32039855016569794759639046),(1554,67103500276666613709832339),(1555,46246947236024010383204373),(1556,11363685274753373192237),(1557,1139534415548506272),(1559,1013416030373167261),(1561,31435871762645741942112264),(1562,9445872497401495584792),(1563,9445723841228517965848),(1565,63476925073653995207123740383540322310),(1567,815247200938598548),(1570,2515281263158786803703399991230492),(1571,96218610188421),(1574,38388006913697049289048124),(1575,12618707921699460538450),(1577,168797668312490710580357389383408701423644),(1578,38386973832974677137874966),(1579,11474266673745844420628),(1582,139103590228132),(1586,15100879001),(1590,6235688627930359955582),(1591,97318121488400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c132c1e304c9 0x74a0a2c18f028a 0x1ce20c7c19d033e 0x2dc1ee854d007e) (w 0x258441984f1049e 0x152c20c818f028a 0x12bc1f384f1049e 0x18fc32986990206)) (q (w 0xf7419683ed0cb2 0xe40198333016e 0x56c18c40398002 0x205c6328716807f) (w 0x93c0c78c2e828b 0x132c0d0826e85ab 0x158c32e85010b52 0x1bfc1b8ca5d057a))) (q (q (w 0x1c2412a82d51316 0x13c413083dd18ca 0x2f44c187348727 0x260a1cfc24f031e) (w 0xdc439a43af831e 0x1edc12a839f075e 0x13c412783dd0726 0x1c845a1882086e3)) (q (w 0x13c40a283710a9a 0x19e436e853286e3 0x198442b896310c2 0x2eb441f87ba8727) (w 0x10f41c9847d07ba 0x93c1d74393849e 0x68403181da873f 0x16a41e7826f0dfa)))) (q (q (q (w 0x25a415e865d114a 0x9541cf8741017a 0x41ee87c31066 0x152c1f38419049e) (w 0x123c199803309e2 0xccc00083710726 0x9be18e80390066 0xdc640b8b430e2d)) (q (w 0xaf41728be50625 0x315c4c68289053e 0x2dc3dc825501ea 0x140430884ca8727) (w 0xf7416a872b0ac6 0xb56127818f0a9a 0x315c14f8a9f1751 0x93c16a80f5131a))) (q (q (w 0x152c20c8001016e 0xccc1f3839309de 0x9bc08180390066 0x56c18942d58002) (w 0x21b41c9c29f05ca 0xd244c68c570512 0x1f0c419825501ea 0xccc00082d5016e)) (q (w 0x14ca16ac26f0066 0x19ec3298879049e 0xfac47f86cf115a 0xe7e1ee80b7087a) (w 0x10642a584ef1055 0x40c16a848f073e 0x41f3803904de 0x76201cc0330666))))) (q (q (q (q (w 0xc5c113822d12a2 0x1cfc31f818703de 0xd2441f89f30cca 0x11f4278824f1062) (w 0xf7438f8c65103e 0x1dc401983330002 0xe4c42a426f8072 0x16a43e08ba91632)) (q (w 0xb5632e861d0b96 0x3d40d08359136d 0x13bc3e084cd04aa 0xb541f6832714ca) (w 0xe4019833307ba 0x20f4000826f016e 0x6c1b540338072 0xab431f85e10073))) (q (q (w 0x23dc1f68b650cb2 0x17a461d426f84aa 0x181c2ca885b10f2 0x95447b826d065e) (w 0xab40d442d585da 0xfaa199c26b04da 0x22b459483ed18a6 0x1144206439391de)) (q (w 0x258c59483ed07d6 0x185430d88ef115a 0xe7e12a83dd0512 0x27221d7c19b0dad) (w 0x136c58f43ef866a 0xfa42bc8c3b0ca6 0xc021d4c3dd0752 0x18cc427850b04ce)))) (q (q (q (w 0x1b7c36b81dd042e 0x1d8c3338c3b167e 0xf744b383a90876 0x1aac17680330aae) (w 0x3e42ca85e9156e 0x405580bf18aa 0x276c21d8bce842f 0x22b44b186df07d2)) (q (w 0xf7430a861b0c3a 0x1f1c36987ec84cf 0x2adc1768267042e 0x85e0008c5501f2) (w 0x30ea133c6bd1091 0x21e44ed857909b6 0x16544b385e910ae 0x197432981a50c3a))) (q (q (w 0xbb41ee83ed11ee 0xea662a80f701f2 0x11460e0835112fd 0xea210bc32d042d) (w 0xb9c5ed43a9865a 0xb1c4448be88a17 0x14ce0bd88d505ae 0xe7e24082ed073d)) (q (w 0x1eba2b1c42d15ad 0x29341668955048e 0x17ea2d2c4ed0a1a 0x16a442a42338466) (w 0x212413382ff0cd2 0x3d412a80b716f2 0x2ca44d78b1885ff 0x21522f0c25502be)))))) (q (q (q (q (q (w 0xbac47785fb055a 0x273c2e1876305ce 0x5ac588847b10be 0xa4c0ff82c08bdf) (w 0x10fc0b089ce83ff 0x80e21682028583 0xca311c0f5073d 0x3194384465b8afa)) (q (w 0x105c40c46778f6e 0x13c438c86bd8a96 0x2dac30d8963127a 0x1c3605b867707ba) (w 0x1cd41e582030421 0x105c34486f70ec2 0x134030805b00c6 0x27c6018c270246))) (q (q (w 0xb845ea4203817a 0x4d42b680830292 0x5dc6158b211706 0x80c5fa86ff08ce) (w 0x3e455b83750712 0x9841ee870d01d6 0x11d418e80bd013e 0x196c33b84810906)) (q (w 0x405b847d0066 0x19a430e8b6a8107 0x20c5d38bf901f2 0x120c18e80ab07ba) (w 0x2dc23e86770902 0x105c25340838002 0x1a2404e87348293 0x48c030805b082e)))) (q (q (q (w 0x2f404f8c03184e 0x13640cd80de8407 0xfa41b38a15071a 0x18fc34f86dd12ce) (w 0x19944b1861d115a 0x199c4b886690cc2 0x155c1ee87190692 0x99c0758203063a)) (q (w 0x19dc12a808305da 0x405b80bd0066 0x37c1968c3681bf 0x2f437f84670aae) (w 0x99c075820317ea 0x19dc12a808305da 0x98401980b70cb6 0x65c37540df8002))) (q (q (w 0x10b41e283cf00e6 0x30cc1f48367009a 0x18fc33088ad0692 0x1ce1ee883f0cca) (w 0x1cc19388b11331 0x13c43958171074a 0xcfc26440738f76 0x1d1c28686e908de)) (q (w 0x2ccc4118ae50e72 0x1cc62a80eb042e 0x2f404f803307ce 0x37c0418001063a) (w 0x1c6410b8b3280e7 0x2dc18e80730e12 0x1ce06f80830002 0x20e2d28b8115ad))))) (q (q (q (q (w 0xdac1b383cb00a9 0x167c31d85af06ea 0x9bc1f783930b22 0x37e12a831d174e) (w 0xe7c07c80f7080e 0x41ee84830902 0xc7403980330aae 0x66e27886bc832f)) (q (w 0x191c2bd84d912cd 0x258c2a9861d0dba 0x25c406f86690cc2 0x66c06fc3490cce) (w 0x65c13380f901ee 0x40c439825505da 0xcc2ab800107ba 0x19da101c0730cb6))) (q (q (w 0x10b456a4197832e 0x22b41f683eb1332 0xfb40af8c448423 0x172c456810b063a) (w 0x24f42d586690cc2 0x12ac199421787ba 0x17942f68b7f0a82 0x18fc1b580510b3a)) (q (w 0x194c32c85a90d32 0x3cc5d383ed0cba 0x1eec1a4821701de 0x1cc2ab800107ba) (w 0x12042418033063a 0x40cb8623032e 0xcc18e80730aae 0x3dc06f8718832f)))) (q (q (q (w 0x954176826701f2 0x155c00083dd0cee 0x65c101803300e6 0x80e17f87ba81bf) (w 0x102433082110f6d 0x37c17f82030692 0xcc00083dd032e 0x158c3dc40df80e6)) (q (w 0x1eec1a485e70cae 0x1cc32d819788fa 0xea2101c0df0066 0x3174411421188fa) (w 0x84459982d50342 0x80c62a80f901ee 0xc74039800107ba 0x1ce06f847d0066))) (q (q (w 0x37e456884f0df1 0xcb41ee893d0cc2 0x1cc3e142038956 0x20846328720842f) (w 0xb56039883284df 0x3ac31d8b27023d 0x12ac196820301be 0x243a170c34907ba)) (q (w 0x2b5c2d2845d08de 0xb84199c82b0eea 0x15bc3a08171013e 0x85c13782d50e42) (w 0x4019865b00e6 0x1404210439387ba 0x37c57d863b0d36 0xea61ee84ab065a))))))) (q (q (q (q (q (q (w 0x15bc3a083930666 0xcc32d807304de 0xb541ee8001042e 0x119c472898c84df) (w 0x17ba16ac5e10e82 0xbfc05b831d07ba 0xb54410433381ea 0x1cc10b826f0666)) (q (w 0xce32d80330002 0x1ce255832d01bd 0x37e3b285330f9d 0x1d1c2d2846f10d5) (w 0x67462e42178a66 0x1cc06f821704df 0x196c1a4894b0cc2 0x14cc396421787ba))) (q (q (w 0x1cc06f826f042e 0xf744f9894b0cc2 0x85e1a480010cb6 0x85c3ec87750a65) (w 0x1da429942178cb6 0xa3c32d82170fa2 0xc4a10bc48f07ce 0x268c38b42d59112)) (q (w 0x4130898b0752 0xcce32d87190e06 0xccc1c9c2d90325 0xcce10b870b0e2a) (w 0x1c3b280e905c1 0xf9c0bd85330022 0x1d8429940e984c2 0x196c07484ef1686)))) (q (q (q (w 0x31943e640e98002 0x85c19980e90753 0x14cc0c9876081d3 0x85c07483a905b2) (w 0x2f82074c3330cb6 0x3a43e888190ed2 0x28aa074c333042e 0x6840eb831309de)) (q (w 0x23640de804d053e 0x22b4145810d10aa 0xb9430e85cb0b52 0x99c0ad86690cc2) (w 0x2dc1ee87230816 0xc4a10bc0f504aa 0x5d44c18245848a 0xea616c87750667))) (q (q (w 0xd243ab849310d9 0x65a210c0b7042e 0x10843e18421016e 0x11f41d48738832f) (w 0xf7407a82170582 0x65c3dd87d1016e 0x15b42d48598832f 0x26cc205842d0cd2)) (q (w 0xc6210bc0b707ba 0x60c5b08245848a 0x1d5c473898c8583 0x196c07480b70753) (w 0x60c12244218002 0x20643b4898d053e 0x3a40cb84210fa2 0xb02122c65b0002))))) (q (q (q (q (w 0x65c12287b70e9a 0x1eb432d80e90002 0x3e422840e9848a 0x1c9c3a18786832f) (w 0x27cc4a5866100e6 0x642122c34907ba 0xf74101832d01d6 0x13ac3c341918692)) (q (w 0x1c143c28b430322 0x1e220c8c0e9048a 0x3a43bd819101d2 0x80e07487908323) (w 0x5ec18c41918322 0x10861698776848b 0x145a228c9210eed 0x1dda08cc4c30232))) (q (q (w 0x462237c42104ee 0x10842288777155e 0x644074846f0e0a 0x3a44f080e90ef6) (w 0x11f407a82168233 0x85e453893c8323 0x46407481910ef1 0x56c28b44218b02)) (q (w 0x3d4490809f0e46 0x1d143bc82d304ee 0x3a423e84210eee 0x1e22210c5810232) (w 0x3a405b87790752 0x248208cc5810232 0x145a1d4c58105a6 0x238c1d484c3093e)))) (q (q (q (w 0x1ddc3a2878505a6 0x160407484210232 0x3a6074877b0406 0x15ea08ccafd1049) (w 0x1b5c20584df050a 0x9da101c6610d36 0xb4c471842d13fe 0x80c4568b5d0f4a)) (q (w 0x13dc27d83dd08fa 0x20b441c858109f2 0x2d7435c42038f7a 0x13e427b84fb07ba) (w 0x83c0c182d48843 0x1e9416982750ad6 0x1ef4101881b0842 0x1db43e98581105a))) (q (q (w 0xd7c58340e981d2 0x194c2e58857021a 0x80e19683ed0cba 0x1c643b485330f11) (w 0xb5c0dd42d58b02 0x3a427482d48843 0x139c36a878685ab 0x123c1f3841888a3)) (q (w 0x14ca237c5810a96 0x114423780df04de 0x160407484e707ce 0x1b541b840df85aa) (w 0x139c1f382d501be 0x23ec1d440df81d2 0x20cc2c081910f46 0x2c4101426f8f76)))))) (q (q (q (q (q (w 0x9bc40c83930e72 0x3a41ee87bb01ea 0x23ea101c4af01be 0x13a4101426f8b02) (w 0x6c43c4420381d2 0x6443d182d304ea 0x6463dd88330b02 0x64440c89a30f11)) (q (w 0x6462c087691046 0x135c189815b10d9 0x2ea4145829f05ca 0x95462b835904d6) (w 0x1ee216ac0b701ea 0x6441f382d50daa 0x37c10184e70b02 0xb4c52640df81d2))) (q (q (w 0x6462c087870eee 0x64436a826f0f41 0x37c07484e707ce 0x139c36a40df8406) (w 0x1f4427480e88323 0xa043ca420381be 0x80c0c887ce84df 0x37e07483e701be)) (q (w 0x2222040c08103e9 0x234c0ec40e985ae 0x26bc1384191920e 0xb5612885368407) (w 0x288a1acc5110a6d 0x88c29742438486 0x232c4e142238452 0xdc617689290606)))) (q (q (q (w 0x15f428681b71499 0x57c39a41b789d6 0x15cc1748a328727 0x15f452644518aee) (w 0x19844a5879088df 0xf74274834900e6 0x522249c57d0f12 0x10240be83c508ea)) (q (w 0x1cc31d866106ce 0x1e143c484e90692 0x1de442287050926 0x15f406f83dd065a) (w 0x6dc3c340738eee 0x16745f8407380e6 0x127e4b2883e8927 0x9aa28bc4671811))) (q (q (w 0x158e12a82ed117a 0x30fa0f3c31f03cd 0x674308456f97f6 0x1666225876e8af7) (w 0x3322d2c17b11a9 0x13ac36a40cd81f2 0x24e2a680928b57 0xc822d7c1751831)) (q (w 0x38c13b431b8636 0x2c2c1a0432185be 0xfe41d0854b0982 0x15fc23085690822) (w 0x1796274884a8983 0x1d22f3c0c71849 0x161c160407582ea 0x161e0ad86c08583))))) (q (q (q (q (w 0x17b640c8ab90e71 0xf7440b89d90e6d 0x16ac3d387868bdf 0x11f441f8661115a) (w 0x18463c483dd07ce 0x1e9c2b8850d0f0d 0x1c9c45682df08ce 0x21b4583815f0cc2)) (q (w 0xd2406f877907ba 0x18443c2857f0f12 0x1f945b981a68c47 0x6c57e861d0402) (w 0x2be425589bb0cba 0x3341a4832d0f4e 0x16ac3c340cd87ba 0x105c2a584e7019a))) (q (q (w 0x1e142bf86230e0a 0x1de417687890c22 0x1cc13087910efa 0x192a066c0df07ce) (w 0xe7c30e84fb09f2 0xf7412a82ff1752 0x3d462a831d05da 0x1c0c2be8082834f)) (q (w 0x13e408c40838e2e 0xca08cc03309ea 0x2c1c1af82ff951e 0x194c32c88570d26) (w 0xf7419687a70dde 0x13a4019435f81ea 0xe7e06f88391066 0x16ac41544f9819a)))) (q (q (q (w 0x44227cc4f907ce 0x1eea308c16700a6 0x37c019862389d2 0xb561ec82d48c8f) (w 0xf9c32385ab0f71 0x13bc08c46478f7a 0xfb208cc3dd09ce 0x3d41ee821706c6)) (q (w 0x1e9400085150f46 0xf742ab8647034e 0x84438a41a781be 0x66a10bc31d0e0e) (w 0x13a43d182110afa 0x69c3238217063a 0x196434982ff01be 0x37c1ee832d0f4e))) (q (q (w 0xf9c2d588228337 0x3dc4738ada8423 0x99c33481970cae 0x1e8423e89db04aa) (w 0xf9c2be85ab028a 0x37c176831d07ba 0x66c32382110692 0x51606684f9034e)) (q (w 0x2cfc37f82150a2d 0x9541f780f71652 0x1c0c5b5896717f2 0x18742d488570e0e) (w 0x13a432e86530d7a 0x37c08c83dd0f4e 0x123c32381a7063a 0x10b443b419b8afe)))))))) (q (q (q (q (q (q (q (w 0x9ac30788ff15ae 0x1c5c12a846f053e 0x1c6c019819b0e0e 0x191c0a2857f140a) (w 0x33408c84f9034e 0xe7c415414581be 0x68452285ec8337 0x14840ee8a67097a)) (q (w 0x125421d85f70d5a 0x15e41a2835b0a72 0x252c3e38a79118e 0x21e4196855708fa) (w 0x22b433d86590d26 0xc7406f82ed09d2 0xf743d3865310ae 0x188c274828f1032))) (q (q (w 0xbfc1f380bb0336 0xcb43d386590d26 0x17ba0d3c0df07ba 0xa3c411834911fa) (w 0xf9c05d819b034e 0xd7c38c41a781be 0xbfc06f862309d2 0xcb43d386590d26)) (q (w 0x1cda0eec0df07ba 0x1ee438b88231122 0x15fc502891303ba 0x4640a280bb034e) (w 0x3361f380df019a 0x42a08ccaa709c1 0x184c2e0414582be 0x7760588726834f)))) (q (q (q (w 0x8460b2816b0dfd 0x25fa10bcc550f21 0x99e07a8a1f0a82 0x37c3bc80f5042d) (w 0x30210bc7850e0a 0x1e1c07c832d09d2 0x2443c587890ef2 0x11f41308103063a)) (q (w 0x1de2048c3e70b56 0x1e4406f809118aa 0x33410b80730f0a 0x19ec5d988228123) (w 0xf7445b84990692 0x51e0a387168183 0x119c16f802904f5 0x105c35d8b988053))) (q (q (w 0x85c0ee8704842f 0x244066809f0052 0xa61f385ab00e6 0x1ce3d180bd0e71) (w 0x216c42b85c506e5 0x2b12048c62b0c5e 0x776176851f1556 0x1e8a10bc0b70fd5)) (q (w 0x1e9400082ff89d2 0x13a438c435f8052 0x2dc1b9c71b0066 0xa40668c0106be) (w 0x2fc456d435f81be 0x2dc10b87aa873f 0xa41af84af0106 0x2fd406f82fd1316))))) (q (q (q (q (w 0xbfc6004083819a 0x2dc01487a50002 0x220c2b44217819a 0x262c25784670aae) (w 0x20c05b82170afe 0xdcc06f4217819a 0x85c61a82170052 0x262c041857f08ce)) (q (w 0x16ac0cd4083819a 0xa210bc02907ce 0x27434142ff8c8e 0x5c40758aef074a) (w 0x27c40c807318aa 0x7741cf866880e7 0x205c412847d1296 0x27612a819705da))) (q (q (w 0xcc17081710e75 0x37c014809f09d2 0x272170c0cd017a 0x65c2ce82e10b56) (w 0xc741ee83e70692 0x95406680bf0156 0xbfc03980df05fe 0x37c0148083019a)) (q (w 0x1e82039c57d042e 0x42d587a309d2 0xa41f380730f4a 0x1ce014808318ca) (w 0x20e01483e7051d 0x2760b2843f0181 0x1cdc060c4e90001 0x11f404e873b0e72)))) (q (q (q (w 0x1af40608816813b 0x15f447e809d1036 0x66c1f380bb04c2 0xa403983e70176) (w 0xa4278808301be 0x1c6405887388107 0xcc07a871a813b 0x2740a384e90cbe)) (q (w 0x244c13c8a1b0342 0x37c066809f140a 0x20c2bf83e70176 0x1a6a041c02900e6) (w 0x20942f2832d155a 0x139c01984f7105a 0xf9c06f80bb0106 0x1de2014c02900e6))) (q (q (w 0x3542b7407385da 0x27616e856c8107 0x42a060c101086d 0x2a2c13640cd90de) (w 0xf9407780cc81bf 0x51e428810a819b 0x66e22c8469090d 0x126a10bc0cf11d9)) (q (w 0xec441342e185f6 0x1b4070814c85f7 0x5641dc808c80db 0x83c0dd414d80fe) (w 0x7d217fc1d3172e 0x119c3984225844a 0xacc2fc435f88c2 0xf9459f42a38546)))))) (q (q (q (q (q (w 0xdce06789ec8567 0x16e420582f30565 0x3d418e8857170a 0x9c40fb83088567) (w 0x16142b642ad855a 0x6521cfc2d908da 0xec207419585b2 0x13c1a588528763)) (q (w 0x11b44d543ef81e6 0x11be07a8b90886f 0x16e4159803b0fa9 0xee23e80f510ae) (w 0x3d42dc83b10565 0x185c48b42b390ae 0x11f41768b6b162a 0x12f60b38b568763))) (q (q (w 0xc5a270c3e30815 0x16dc06144ef9112 0x2f2a061c31d0b22 0x5cc03744f987ca) (w 0x126c3f98a7680df 0xf94205451591ae 0x1a2207dc0c301f6 0x222205c0cb01b6)) (q (w 0x89c52d408980f6 0x152a113c3170632 0x2e409d41b98372 0x42c4d78b088a2f) (w 0x58405786088a73 0x2ac22a0c25501ea 0x170c2e088ef10ae 0x10a40ac456f8216)))) (q (q (q (w 0x53603e814d02a6 0x10a639385410e09 0x22222dbc7450495 0xb1c2db83170e8a) (w 0x14a418c42c785ae 0x152c0bd82c70ad6 0x2a4401d42c7882a 0x16e45c2813b043a)) (q (w 0x170c2e088ef10b6 0xa9c07a80cd0216 0x10a405781610572 0x1e2c39387870e0a) (w 0xc7412a879113e2 0x6dc1638779032a 0x80e10181108077 0x74c5cb84210ad5))) (q (q (w 0xfcc264421d85fe 0x712153c50d0e8e 0xb9c3df42b9882a 0x16a45d48b111822) (w 0x19a4028861d0b96 0x5ac12a840f10a6 0xdb2210c34901ea 0x14fc08c442991e6)) (q (w 0x6e208cc97f0516 0x150c08c41b9882a 0x130c1d4411984ce 0xfd413b426785a6) (w 0xa0416982670ada 0xa0607a853884cf 0xea622c846916f5 0x462192c3250785))))) (q (q (q (q (w 0xf8c5be411981ea 0x11665038ba88787 0x2d52234c4150a95 0x122c25344c387a2) (w 0x150c49e452987a2 0x13c4127821c8a73 0x16de12881d8843b 0x12722f6c24114b5)) (q (w 0x21a22f7c3c90886 0x13e4061460982c2 0x185e55787488c27 0xb82311c057023d) (w 0x1482170c87910ae 0xc5a290c5730442 0xf241ba457382b6 0x192e00e80c28c8f))) (q (q (w 0x195e0bc807d13ed 0x20b232fc0f71739 0x2b3233bc4f70bca 0x179429385f7043e) (w 0x28c2cf421f8cee 0xd7420745f78166 0x165c2f783150936 0x1eac071807486bb)) (q (w 0x1d63ba87d90e82 0x100e29f840309b9 0x215c2dc84d7081d 0x1ab61e8848689bb) (w 0x12920c1c1830ef5 0x28415146b98302 0x1af63fb893c8d77 0x29d41b3838f14cd)))) (q (q (q (w 0x167432f8ac68d83 0x1b56173850b0bea 0x2a62374c0cb18d9 0xd4420746ef80a2) (w 0xf9447546f981e6 0xd2421284fc8e1b 0x1c8e2308ad489fb 0x1a6450b828509c5)) (q (w 0x1c9612689d289c7 0x28605089dd0b39 0x1cee0f881ed0139 0x1dea3a1c0a10bf1) (w 0xabc4b642c7858e 0x1e44393816505da 0x25d23b1c78513e2 0x11a23b5c2af02ca))) (q (q (w 0x15f4163476f8afa 0xf8c1d787c6858f 0xcac1d38bb8875f 0x12e453a8487034a) (w 0x12ac3c585010a22 0x10b423687628f5f 0x1a341d787af0ad2 0x12ac17683b10706)) (q (w 0x1e244f887870f22 0x1ddc18e82550f0a 0x15f420a86b509ce 0xb1e3bc82c70ede) (w 0x15f43c2803b0ef5 0x774210403b8eee 0x1e1c38289f10f22 0x95418e87890f16))))))) (q (q (q (q (q (q (w 0x1ddc163803b0f0a 0x215c34c84fc8077 0xb1e02780510cf2 0x10861a489390936) (w 0x13f611b859b0bf9 0xee260803b0ef1 0x166e01d81b90e09 0x1e443bc80f51471)) (q (w 0x166c13383490f0a 0x2a9c144403b8076 0xea133c5430806 0x2b7a01dc7890afa) (w 0x11f407a84ff162a 0xee260803a8807 0x166e0b2816d0dc5 0x15da039c0730f21))) (q (q (w 0x1b022fec55505e2 0x15e43338a330656 0x13a41a485fd109a 0x15e61c1868d0c72) (w 0x1b0419583311771 0x1b6434e85e50a3a 0x18e43468c110af2 0xec41d783830c0e)) (q (w 0xd2412a847d05da 0x12921d7c4e90956 0x23e453a418d831a 0x2a3a2bcc32d130e) (w 0xaf44a24667865a 0x1b060b086b5888a 0x30a3b1c501159d 0x165c324866f0872)))) (q (q (q (w 0x162440f40c3863a 0xe561ca85088873 0x1dbe17981bf144d 0x29643d7c2c30495) (w 0x29723dfca63111e 0x1e723f5c0bd163a 0x7623f6c79b0052 0x29d2032cb9700ca)) (q (w 0xa43c147f3865a 0x209e17e81828fef 0x1d623fbc7f70f01 0x2d32422c75d0052) (w 0xbda425ca930052 0xe440a182b7057e 0x1a1424c849d08fa 0x42c2e185cb0bae))) (q (q (w 0x150217bc1610886 0x640854443857a 0xd4408c4019821e 0xa94115484d8382) (w 0x642cf4851856a 0x18bc42d85c50fd2 0x304c3f948598c56 0x184c07d485f87ba)) (q (w 0x6d60da89e481f7 0xa7c15b88cf04ed 0x2a6c315461384c2 0x24f420f821e90d7) (w 0x213c42b86991512 0x10a42e185c10756 0x13a42558853021e 0x11d414c43ab8692))))) (q (q (q (q (w 0x6f4540441f8a36 0x1a8432086ee90df 0x14f43b184d090e7 0xac4138826b0342) (w 0xddc1cc8b6289a3 0x116612a84588ec7 0x23bc42b88811279 0x2bc0a285c30b82)) (q (w 0x220e278890290ef 0x2112448c9a504ed 0x13c40c748458982 0x63e127818e914b) (w 0x7c40ce81e50acd 0x44278863483cb 0x2e520f8c00d000e 0x11f41d783830562))) (q (q (w 0x319445287610462 0x1db43aa82ed0e8a 0x7940148628875f 0x1d740ce800d04f2) (w 0x1dd41d7874c83cb 0x794345875d0c9e 0x1da40088007001a 0x1f940e08ba2875f)) (q (w 0x18cc30e85a912ce 0x153412a855f0da2 0x1a0c3ba874d05da 0x140428687710562) (w 0xebc3b284eb0996 0x1d743278755033a 0x1c00681e50d16 0x113a0f2c7030022)))) (q (q (q (w 0x225c24243af872e 0xeb41a38366889f 0xeb659c8340868f 0x12160ce850d099d) (w 0x95405580bf01f9 0x133e05588aa81fb 0x7922b3c16315a1 0x440f88635031e)) (q (w 0xd4a0f8c00d000e 0xb4c30b4353876e 0x13c40c743b78e92 0x1a2e12983168c2f) (w 0x9ea381c19d1415 0x7ca3aac7491566 0x2c1a2dec2890b7a 0xe6c25145938b26))) (q (q (w 0xac415b87548737 0x1d560ce800d053e 0x12da3b2c4550945 0x10d42b047699212) (w 0x1f9612a8b3c8edb 0x225e05280b50b39 0x1082452c46307f1 0x101629f840501ea)) (q (w 0x103238ec4150e39 0x36433648a78a76 0x18433648ab8192 0xd340f348b180b6) (w 0xcb41b7836b0716 0xe2e051859486df 0x22f62558bab14dd 0x164e1ee859310a9)))))) (q (q (q (q (q (w 0x131659c84c507f9 0x2336477886117dd 0x20f23f5c2bd0fd5 0x16fc1f448d3887a) (w 0x2e822dfc8ad109e 0x6bc1d6c415075a 0x201c46e87910362 0x70442c48d58f56)) (q (w 0xdd42858303051a 0x216c26e847b0c0a 0x2184535816b01ea 0x170c2e0821905ee) (w 0xadc58089d7152e 0x1f640b58445028a 0x2d042c580f51042 0x152c4d488150f86))) (q (q (w 0x20cc3fa883909ce 0x1a1456086c485ef 0x172c17582e7109e 0xadc54b89d70b86) (w 0x27ec0b084ab028a 0x3d43fa81611602 0x27ea46cc8150f86 0x236435185cb1622)) (q (w 0x1f0c07a85891042 0x20cc0d089a9102a 0x38c3a08b6f05ee 0x20ac0d78aa1013e) (w 0x1bbc1ae42f78362 0x172432088b90212 0xd2427487f51072 0xd76212816101ea)))) (q (q (q (w 0xcae25d832b043d 0xecc1f1835d0d2a 0x1a6450b8b07081e 0x13a425587f510ae) (w 0xd7640a80f50692 0x26940fa82f90e49 0x93427881d9038e 0x1f6402680530dfa)) (q (w 0xd742e08b110212 0x3d441587750062 0x10444108161102a 0x8a450c806485f3) (w 0xb4c11c858b073a 0x1963ba84f11122 0x2c44426835d0b81 0x34413b80650fb2))) (q (q (w 0x104441082f90cd6 0x1c8407a882b09d2 0x2a2410f4065902a 0x2c0423d884f0d32) (w 0x2c440a385c30b82 0xd2427484ab02d6 0xc8441e807501ea 0x1eac3fa80650e82)) (q (w 0x1c8441584111042 0x162c50c4065902a 0x1d63ba83cf0dfa 0x4640de84f10321) (w 0xd2441584e9009a 0x1dd444881ed102a 0xf8c19541ed813e 0x1a64583840f14e6))))) (q (q (q (q (w 0x18ec31c884f10ae 0x1f6403a81ed06da 0x104441087ab0fea 0xd2441584e90956) (w 0x87a03ac81501ea 0x170423b81ed8d32 0x43c42983c70792 0xbe61a484e90852)) (q (w 0x14c37e84f10b6d 0x4640de82f9009a 0x3d4032807502d6 0x104441087210fea) (w 0x20541a4882b09d2 0xbdc41987c3100e 0x6840d881af0356 0x235439087ab100e))) (q (q (w 0xf24220849c80cb 0x814107870080eb 0x1943c8420583c6 0x25244d7810e80cb) (w 0xac44ba42f781ea 0x49c37481228657 0x36c592435d95ee 0x1a8e20a817d06ba)) (q (w 0xc9c1a4842d1339 0x56c40a83cf07f6 0xd7437e80cb1716 0x16c01280630cd6) (w 0x9620a8833009a 0x4941fe802f15ed 0xd7611a850a805f 0x1114246812f0281)))) (q (q (q (w 0x8d428589a90ba6 0xc2430785db04aa 0x9c4477862d0606 0x22c12e412f855e) (w 0x166c184812f0462 0x216c3168ae70dfa 0xabc138860711de 0x2bdc3a0888b0fb2)) (q (w 0x32c06d866b01ae 0x1f0c40a802f013e 0x9420a81a11072 0x9627886a31042) (w 0x94017c4f108d1 0x27c06f40258f22 0x9540d08549098a 0x22e40a87c301ea))) (q (q (w 0xa7c15885af0fb1 0x110418a412f8eea 0x165c453840f0ac2 0x16a402788570da2) (w 0x4bc4a482f70c0e 0xffc2638569107a 0x3d40d087f51072 0x229c2ae412f835a)) (q (w 0x181c2d488570da2 0xac419987d8846b 0x140411a8949053e 0xfcc23684c9107a) (w 0x6843ba812f085a 0x31bc0ec412f81ea 0xbe40de804d00a6 0x1d04097882b129a))))))))) (q (q (q (q (q (q (q (q (w 0x27c05180af0166 0x152c208882101be 0x6843fa83490116 0x1f0c07a82551066) (w 0x2262045c721102a 0x43a097c47b078e 0x69e02781c1034e 0x14fc34f821b09c9)) (q (w 0xbac50186190b7a 0x8d607a81bf158a 0x1f643a0823f0df9 0x1dd40b5816102d2) (w 0x12245b3890e847f 0x56c25184a90332 0x66611f88210822 0x1f6437e824d0af5))) (q (q (w 0x118c3a0815f02ba 0x66611f88210332 0x93418b820b1111 0x22a105c17f13ea) (w 0x27ec045c7210332 0x20820ccc791004a 0x9760b5823f8b12 0x24f211fc23f0115)) (q (w 0x7f44d48acf0a76 0x28c01a8b3f0daa 0xa2c085810f0032 0x215c42d825501ea) (w 0x1b4430785c90c0e 0xc0c18482190b52 0x20e44a488ef0c5a 0x68440a87210fea)))) (q (q (q (w 0x664390808b04ba 0x1943c887c3004a 0x2cc2494035900e 0x69c06f82350146) (w 0x20cc07a82550692 0x8fc3e18035102a 0x20e4045819904ba 0x1c843c881a10fea)) (q (w 0x964038065004a 0xd6235845b0011 0x179a032c45f170d 0x14fc3b4408b82e2) (w 0x213c29883ed053e 0x35c3a040df915a 0x8fe22d83fa8333 0x9c212ec3e50785))) (q (q (w 0x25da0fcc1f903ee 0xbae12a815f015e 0x30c46483b30ae9 0x74053803710f2) (w 0x25dc59d844d0c56 0x24a44f483030656 0xbb4175854d04aa 0x118c1fd40a7856e)) (q (w 0xbde23e8aa485d7 0x10b422288cf07f5 0x231c3c942f987ce 0x31943bb43338a9a) (w 0xfce11681f48787 0x1c1a22dc8b90d29 0x1eac3d182b90806 0x12363bb87a90fda))))) (q (q (q (q (w 0xa9c3d0886f0439 0xae4278870701ea 0x1eac23e87a3038a 0x12343ca85810fda) (w 0xea10ec7a90f26 0x1ea43f6821d036e 0xd661eb8358843b 0x39a10ec21d0f39)) (q (w 0xf545ec43d78006 0x13043f6448d87a2 0x87610e879f0f52 0x2c1a249c4f10eed) (w 0x10443cd83dd115e 0x1d24365854b0f26 0xf0c383821d0b1a 0x124e3bb84930f3a))) (q (q (w 0x14dc29a821307e5 0xd341b54213853a 0xfce0d08ba4869b 0x2dba263c47d1365) (w 0x13963bb84c98b16 0x215c22283c515d9 0x146c3ea87290a6a 0x13cc1a489830e0e)) (q (w 0x11f4000879b082a 0x1e943c987a30f3a 0x139410e87ab0e92 0x14c6278824f0b16) (w 0x152610e8bad0f25 0x1ca22cdc7ab0f3a 0x13744c1867912b6 0x1c1c3d180f508fa)))) (q (q (q (w 0x1e6c20a87930f3a 0x1d2412785310b36 0x162c272821d0f56 0x139635f884689bb) (w 0x14c644782411451 0x1dda2cdc98302ea 0x3d427244dd89ba 0x124c3cf44e588fa)) (q (w 0x296c526449389ba 0x13c2cb42418482 0x30409144dd80a2 0x1c3c4c58a108183) (w 0x123422a84570f36 0x1e542a683c3085a 0x1eac3ce821d0926 0x11f4199448d8f3e))) (q (q (w 0x16be42088de8667 0x10b423e895d16b1 0x87424683c50f56 0x1e743c984930f2a) (w 0x16ee2dd8ac6891b 0x271a120c5850481 0x14842bb45bd8652 0x11fc1e384948a43)) (q (w 0x179e0d688888ba7 0x1236253848d0945 0x147441f88930c91 0x36c52f461988fa) (w 0x9e06d80268d47 0x2f4446f82b505e9 0x15342bb82990442 0x19217ac6050c4e)))))) (q (q (q (q (q (w 0x2c1eb45778b1e 0xf5e12486488017 0x8ea313caa90a29 0x8ee30282b50546) (w 0x1ad2151c4dd0c91 0x2cc1c546b58a9a 0xb8623e82e08717 0x81e14e82070449)) (q (w 0x89638980af0e65 0x186214ec1651735 0x103c19883e314fe 0x1a7454484bb107e) (w 0x1b5c36c884f1262 0x13cc1a484ab08fa 0xcc401c46bf89d2 0x2a2401b83e30c32))) (q (q (w 0x149c41f85e5081e 0x11f41a486bf09d2 0x18f449886d7109e 0xe625586d90d3a) (w 0x1b6434e831d0cee 0x16de03185b68cef 0x1c4a29fc53f0c3d 0x166235fc7110052)) (q (w 0x1faa2ccc5a7017a 0x24cc46345a787ba 0x117c24346e992e2 0xe3c46f445588aa) (w 0xc2418185650432 0x2dd222fcb0514da 0x4043114701815e 0x6361ec818c8c47)))) (q (q (q (w 0x126424d84311595 0x7f42af472591ae 0xa623a4c2b50602 0x25aa110c8470442) (w 0x28041464769912a 0xea23f6c3dd01ea 0x104445243a988c2 0x16de27885b68feb)) (q (w 0x82a113c19f044d 0x81c109419d833a 0x82e15e8598840f 0x1efa109c51d146d) (w 0xe843b1458f8b1e 0xeb606e83ac8b33 0x16fa097c345025d 0x3c40d345bf865a))) (q (q (w 0x3f618e80fc834f 0x37a18fc31f0809 0x29e417a40df816e 0x1016312845e85eb) (w 0x117e38f80b70f51 0x189622b848917fd 0x17cc51988510ce1 0xdd2338c51f09ee)) (q (w 0x3d4462825f1792 0x77c56780f301de 0x23141ba84f509f6 0xdd4240852083bf) (w 0x294a12fcbcd0d66 0x106c2b044fb83c6 0xa43fe441b8a9e 0x162457a45219016))))) (q (q (q (q (w 0x43c0788c1c8ec7 0xf244e540f18222 0x167c60e80ec8f53 0x13e0788051009e) (w 0x21fa076c1f70971 0x115c5a540f1857a 0x12e606783fa83ef 0x135c26a8ad9160d)) (q (w 0xa24527826a89ab 0x12243b244d784aa 0x79c26e834c8ecb 0xf7c1f083470c92) (w 0xf7444f893c869b 0x21be632878e8f7f 0x21bc38f80f50f81 0xd8c086487f9026))) (q (q (w 0x20a405d845f0f7e 0x19a42e5871f09d2 0xd8e40283dd127a 0x1f5c05b888509ad) (w 0x16a41b180330002 0x20c449e86690c3a 0x21bc38f84390f82 0x123c41a880507ba)) (q (w 0xd8e43f88130f1e 0x99e17682671329 0x1e3c1b184111681 0x4d422b842a86c7) (w 0x10e626d88c0826b 0xb8222fc4e91051 0x135e2e085cb0d0a 0x1b52437c9830e7d)))) (q (q (q (w 0x3e451746d5958a 0x127c4b3487f86a2 0x6f424fc7c11062 0x1c7c3c783dd0b6e) (w 0x26a423e858b0fae 0x97a442c363103e 0x20fc1a283571816 0x215c43c85bd13b6)) (q (w 0x126c33d8679115a 0x3e423e83dd079e 0x207c3f888350762 0x221437d87c106c6) (w 0x162c4d4865b0fae 0x21ba12fc78f106a 0x1f5c1278771087e 0xd8c40f88350066))) (q (q (w 0xd1418d45bd8f1e 0x276c5fc883f09f2 0x19e4456885707d2 0xf142de84970cf6) (w 0x93c48a8319040e 0x1dc441a80330fae 0x11f43c784f107ba 0x125a103c363103e)) (q (w 0x215c33d89db06b6 0xc6e23e8653115a 0xd5c1b088b313b5 0x11f41ee831b07d2) (w 0x6f407c803c8637 0xfb42db8077156e 0xd845a889f706ea 0x1b241e283c706ca))))))) (q (q (q (q (q (q (w 0x10bc1ee87f1106a 0x954103831b0876 0x1e3c12f847d0f82 0x19941b1881f0e3e) (w 0x2d6a01ec661115a 0xf41a5834506ae 0x1fc441a8661115a 0xc6c21d842f07ba)) (q (w 0x97c3e08255040e 0x11f46278363103e 0x20f41b1881f07ba 0xcc0bd87d6807b) (w 0xf43c7871f106a 0x10fc0b8873e8067 0xcc1b1881f0636 0xce38f803d107a))) (q (q (w 0x67201ec4f10f1d 0x93401e81db0b16 0x58c3eb86fb00c6 0x1e3c38f803302ca) (w 0x127a03bc363103e 0xd8c40f83dd08fa 0x1bec2db883d037a 0x207c3c7871f02da)) (q (w 0x46a019c03306c6 0x1dc401987d70b16 0x1dc39f878f0e3e 0x2cba03bc96f0067) (w 0xf403b87d70b16 0xd8c1f380330206 0x20c405d845e8067 0xcc000821d07ce)))) (q (q (q (w 0xeb2019c8350f1e 0x20143618a57035e 0x207a01ec78f0066 0x37401e407786c6) (w 0x5e4311403d9026 0x201401988128237 0x308a01ec03d040f 0xfc41f583df07c2)) (q (w 0x88623e8220849b 0x97e28184470f19 0x2cea18dc47d0e79 0x2421a5c2a504b6) (w 0x279c144409181ea 0x10021abc85b10ae 0x11341ba433b8676 0xc0c4f4809110b2))) (q (q (w 0x5dc0ad87290e1e 0x11d42418481091a 0x1eac07a82ed0e7a 0x1e5c3d284110f26) (w 0x1c1c2498795043a 0x29c2048c5890786 0x1fb430e84d30dbe 0x3d41ee84d5051a)) (q (w 0x15343d1835b85da 0x1e940008793043a 0x2443cd84930f2a 0x1ddc3d583c30e0e) (w 0xe0423840918f3a 0xc6c3d5436186ee 0x1e7c24987950f26 0xd9610e879d0122))))) (q (q (q (q (w 0x18ac31888b905c1 0xadc222868085c3 0xe4199438182ca 0x8743cb87a50f46) (w 0x1e7c3ce84930f2a 0xcce3d087ab0122 0x1e5410e86630f55 0x1b2c048879f0926)) (q (w 0x56c06043c38f3a 0xbe41fe82c5067a 0x1e4c2a6847d05da 0xf0c3cd88cf0f56) (w 0x874048879f0666 0x1c1c3ce84930f2a 0xbdc3d540c186ca 0x124c3ca82b702ca))) (q (q (w 0x1e7410e80c1088a 0x1e7a060c0910f3e 0x10543cd80910a92 0x1ea2060c0c10f3a) (w 0xd1449c43338cf6 0x1d3c1994345878e 0x11dc1f188b68667 0x180c3488a7486cb)) (q (w 0x11f401c84510a0a 0x1c1a1e1c4e90a9a 0x1e742a680c109fe 0x8743c987ab0f46) (w 0x2443cf84930f2a 0x3061e3849a8123 0x19c210ec16d15a1 0x153442387490902)))) (q (q (q (w 0x101424e43df8a3a 0x15721f0c445056e 0xe3e2208495071e 0x1120e5c0410395) (w 0x32413b4045877a 0xc4c3d78316877b 0xac12543e38b16 0xae12782d30482)) (q (w 0x1d741698585048a 0x92e3ae85a4848b 0x8b40c8811d062d 0x152c05d839d0452) (w 0x93c63284f1039a 0x92c16189a5059e 0x6462c582450eba 0x2420e6c9a50121))) (q (q (w 0xcc425b422985a6 0x9160688a8c845b 0x155412d82f10be1 0x9f61fb827c8497) (w 0x2c5423e88751675 0x3d41d842cf82d6 0xfae298898285a7 0x2dc21fbc4db0fa9)) (q (w 0xaec263828b1792 0x95458480f51752 0x16a430e83dd087a 0x2dc47486530cba) (w 0x10be1248aa8880b 0xb1221dc51b0739 0x113623e8add0a76 0x3ea09ac4890269)))))) (q (q (q (q (q (w 0x9645e3401d803a 0x9661d1835481f7 0x2b3a1aac03d0e3d 0xa440443a38a7a) (w 0x11c64bd840e88bf 0x1f0a246c4670ae1 0xad42fd449388fa 0xe8e1d1826a892b)) (q (w 0x125e39880290e65 0x212429d829d0189 0x172c56e80190216 0x19e442b870d0d0a) (w 0x192200cc16b0932 0x28c08384dd025e 0x127e0b186b4818b 0x210a25bc29d0e55))) (q (q (w 0x232c42344c780a6 0x101226ac91d09a7 0x10160148033039e 0xca27cc7eb0e81) (w 0xf8227fc02911d2 0xa5c46f43e18836 0x106e20a83fa852f 0x2ad2270c47709c1)) (q (w 0x512298c09101c6 0xd419d414581ea 0x18c458140358012 0xad42e185c910c2) (w 0xd2e173834a8677 0x23a201bc03701f9 0xac44568c55003e 0xc745ac887b0dae)))) (q (q (q (w 0x2daa00fc43d07ba 0x25ac368861d006e 0x3f615882ed03a2 0x9541448037050d) (w 0x1fea143c61d006f 0xe6c0a4445f88be 0x9dc048439b882e 0x1e6414f86548a7b)) (q (w 0xcb43c04549887a 0x15c60b288b48aab 0x11322d2c46d0e65 0x2fcc3c7444d85da) (w 0x1cca2fdc77b0b7b 0x1132311c7cb056e 0x1f2a226c0f502d6 0x253a32dc7c90052))) (q (q (w 0x172443c86311492 0x237c1ba804f0b82 0xb1415a82a508fe 0x153419987e11256) (w 0x10cc57f404f887a 0x15343ad433388ee 0x204c39987cb05da 0x170409f810a8867)) (q (w 0x14fe29f88be827f 0x19c630d85c90219 0xc8a340c1cf0ff1 0xfe4585842b0136) (w 0x15345d78b6a8137 0x5d42c583ea8857 0xfe14f803e87d7 0x2f0a361c74507d5))))) (q (q (q (q (w 0xac44be832b0a02 0x1b2626e810e8657 0x1b2e15d8c290abd 0x29c4b5813d04d5) (w 0x9e209ec2b704aa 0xbb43f2470781a2 0x27a40af8bf68e1b 0x95417689768e1f)) (q (w 0x1d3e05e85b48e53 0x1dea0fbc48903ed 0x5223adc74507d6 0x1ba423a839b0d5a) (w 0x7dc3c8854d0eb6 0x123c0148077082e 0x1de40c487890692 0x1d5c3bc41498b12))) (q (q (w 0xb440484189816e 0xb4601d878283ef 0xd2407a816108e1 0x1e0c3bc870513e2) (w 0x162c3c484eb08d2 0x58c34586e68737 0xaac519468b82b6 0x251443383650a0a)) (q (w 0x211c172868b10ca 0x27c41a484f30072 0x162c3c5877d0f06 0x13a422287910a9a) (w 0xe6c3c340398f12 0x1e0a01cc4450072 0x1e043c88779175a 0xe639387850072)))) (q (q (q (w 0x1fdc25782d10f1d 0x66c2d542d18f1e 0x90429b852f0776 0x1e1c27587470a1a) (w 0x162c3a2878f05a2 0x90436180388483 0x15dc29484868073 0x104417e81830eca)) (q (w 0xe2120c0390b16 0x1d3c3c142d1904e 0x954135860f11fe 0x162c447829f0ef2) (w 0x2441f58727017a 0x2d4c3c382d10b1e 0x1d1412087810072 0x244225818885a3))) (q (q (w 0x1d141f5858f0e4e 0x1e3c20b87050f12 0xe416887f70f06 0xe40c182410f02) (w 0x6e4048403985fa 0xcd40d2861e8307 0x236c30487048313 0x17b418941b9813e)) (q (w 0x2a7417a4241862e 0x8c03342d1908e 0x8e0228353011a 0x11603683730c69) (w 0x124046838702b1 0xc22021c07b0086 0x1263928237054a 0x8c40b980430045)))))))) (q (q (q (q (q (q (w 0x8ec181830905ca 0x1dec0b581030092 0x1114393843d0072 0x181430083cf0dce) (w 0x1e2c220877d078e 0x38c04840238862 0x155c2fd82b10087 0xce43c340498ef6)) (q (w 0x1714304877880cf 0x256a036c7830c5e 0xcec46f868508f6 0xb9c0dc83330b96) (w 0xc2410c877901ea 0x844222806d0606 0x236c07187050e4e 0x1e2c3be809f0092))) (q (q (w 0xf9c3c180390ef6 0x100c3c8406d8122 0x1de401c877b0f12 0x3d43bc407b8f06) (w 0x1c1420a8b388373 0x1e3c1c4806d00f6 0x8ee21282a280f7 0xce421484e90f0d)) (q (w 0x158426e83ff0922 0x4bc20788a70c92 0xd241c4878b0efa 0xce426842a3884a) (w 0x18fc1b5878709ce 0x171c01081a511de 0x2cc4f582030b86 0xdd432488c509ba)))) (q (q (q (w 0xac41c4878b0efa 0xffc27480668043 0x8442083c7063e 0x1dec0b582b10546) (w 0x10941a4846b0072 0x10c41b240678f12 0x231426e89ea834b 0x302151c3750c92)) (q (w 0xa8c36440c188f6 0x172c45c80c10c92 0x109403386d10d9e 0x6941c4878b0efa) (w 0xe43bd816b0692 0x31408740678f12 0x3bc01042a38216 0x218433c80c10546))) (q (q (w 0x19a433088570b96 0x1df41a481a500ce 0x5ac3c483890f16 0x165a010c0390ef6) (w 0x3cc0778315002e 0x42c088895b1236 0x27bc2e1867b0bb6 0x5e22280af0b46)) (q (w 0x222033c77d09b9 0x21c373807102e6 0x19c18a849b078a 0x3bc1c4878b0efa) (w 0x21040ef4087809a 0x9c421885430036 0x23bc43085a304d6 0xac4315862d10ae))))) (q (q (q (q (w 0x7e412b85f48113 0x19c34285a904d6 0x24741848219010e 0x5c39387890112) (w 0xe43bd82b102d6 0x3bc3be878b0712 0x95c10c85ae80cf 0x10c448e83090a86)) (q (w 0x215c318826b055a 0x17042e488ef0b46 0x21e0b582b10b86 0x21c08580670221) (w 0x27c07080cf0c6a 0x5ac00b87270042 0xe243c4878b0efa 0x8601c877b0562))) (q (q (w 0x11dc23d81fb052d 0x291c48d81410432 0x19ec2ed83030612 0x11142d189ef0c5a) (w 0x48431a40678562 0x35c23580350972 0x1e2c3be80670e4e 0x1dec1bd838906ee)) (q (w 0x8438284150072 0x38604f8b38819f 0x1c1420a804d019e 0x105407041218042) (w 0x7b2070c0210e0a 0xdac49a863908f6 0x69427483c3079e 0x15c1a487870dce)))) (q (q (q (w 0x100431a83270672 0x35c23580350972 0x38403380cf0e4e 0x1dec3c5877d0242) (w 0xdec1c483770072 0x8438284150f12 0x35c59c40358f06 0x105401a81650e4e)) (q (w 0x1e3c03d80210e0a 0x863c180390ef6 0x843c08af10f05 0x8601c877b0f1e) (w 0xd601c8af10ef5 0x9da02bc7830f1e 0x21a43bc407b853e 0x19742e5816b019f))) (q (q (w 0x1e0c01c877b09fe 0x48606a809081c3 0x291a0a0c2b10c15 0x1c9c2fd816507c2) (w 0x21040a0809101aa 0x18cc42b867b0d9e 0x197432988ad11fe 0x1df41ee843d09fe)) (q (w 0xe43bd87890f1e 0xe440a140d5813e 0x27bc33d85db093a 0x59403381df8b46) (w 0x12406b8727088a 0x1df406a878111b6 0xe43bd878f0f16 0x5a033c783013e)))))) (q (q (q (q (q (w 0x5e0b5844503be 0x50c24e839100d9 0x1e2c3be8445002e 0x1243c1877b02d6) (w 0xe404f80e10f02 0x172c34285c30bae 0x21c22085a2802f 0x5c393406d8b86)) (q (w 0x1df4036809101c6 0x1e0c3bd87890f16 0x27c07087810092 0x27c3c180cf0072) (w 0x1c1401c877b02d6 0x1de200bc78f00ce 0x55438280678e7a 0x33e23a87830f22))) (q (q (w 0x1de206acae1116d 0x386158879110f6 0x1e241a4807b01a9 0x33c091407b8122) (w 0x1b9c38284150a46 0x1ec0ad816d02d6 0x11cc1e083b901c2 0x1e3c2168427090e)) (q (w 0x8424780390ef6 0x33e23a8783002e 0x5ac38284151119 0x38604880390ef6) (w 0x8c0a781510095 0xb6c562814b008a 0x5cc12187790392 0xe43bd87890e8a)))) (q (q (q (w 0x1114393870508ea 0x18cc30e8679078a 0x26fc3348857012a 0x51c324804d09ba) (w 0x110444c8853081e 0x2c0403d8349025e 0x38420d87050372 0x1e243c5877d0122)) (q (w 0x314429402388ea 0x21c08840458ade 0xcdc1b4404b82d6 0xd1433e84e90c7a) (w 0x18dc1ba83c70182 0x12c05985910b3e 0x110402280ef07de 0xd240b581a501aa))) (q (q (w 0x18643c8407b8562 0x19e433f83b510ae 0x8641e380c100f2 0x247418485b30c92) (w 0x41c044805309ba 0x114077807b00a2 0x69406a83ef0882 0x1054382834902d6)) (q (w 0x11d43c4878b0efa 0xe43bd82b107ce 0x153c2188944808b 0x8c02283fa80f3) (w 0x1e0c00b878f019e 0x8c01a87808047 0x62011c7830f1e 0x249a00cc47106a2))))) (q (q (q (w 0x27c403340358706 0x1e0c01c877b0f22 0x10b400b841b0e0a 0x1163c7843d0f02) (w 0x114158887b0f21 0x1dec3c787830ef2 0x26140aa40678072 0x105403380910246)) (q (w 0x5b4373815b002e 0xe43bd816b0e0a 0x1c1408d863480f7 0x1dec0b686e702d6) (w 0xf4c29140878072 0x1ec1b0808b010e 0x5c011848f00fe 0x5b437381650e4e))) (w 0xe43bd816b0e0a 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,138549740609633),(12,1393936787362131596195041318706865191025582102),(14,6936816843473492732752789715984390),(15,314474552489409757186928074780),(16,138552223793249),(17,1135020916825923617),(18,11073994836),(19,8117540287059971874949),(20,16979255381),(21,1139516820744970402),(22,1044961021859897508),(23,140751783927961),(25,138546787311701),(26,314467903286721401288892317728),(27,767548819398283230912360677397),(28,1581224),(29,1139536064345866327),(30,138550613057660),(31,1153027619290587169),(33,117108525670452),(34,138549740183645),(35,972869339471618183),(36,7859177758897701101629),(37,1393940871747516479141375800033539079272562696),(39,1416267478904474746425413662598719055214149657),(43,138549740183637),(46,5903665252851260727429),(50,9445746394417000456352),(51,138549740183605),(54,3133424859191373293143475735843297000618663956),(55,76472675441733133644497041),(57,11274821695),(58,1585335794821341216),(59,16912449632),(60,4612122919274396745760),(64,837764099563708551),(65,99517480542361),(71,7563957791726800871560),(72,1474612),(73,38388006882171852031696951),(75,1270064574820999191),(76,126033542186047456325828627),(77,549711876443434445572976844934),(78,9445872497403442348194),(80,1002816059063645395572853194758),(83,314474552821352054828417941533),(93,125908309942441),(97,20771337599837721755763337266649415684),(102,3468379716618840866835),(105,8264848494286016135264),(111,69291202203611429338598374844767051801),(116,1139516821416157346),(118,107598382910851810972803117),(120,11363757328498918924313),(125,15385134050510213914643),(126,172884213550892417266390324625393731174421),(140,31435871731111196889497625),(144,86321931657268),(151,436896997912608790),(154,15101288605),(157,11363649242107861958661),(158,7708078258839841491549495354630173),(159,8357145066439554520052684552347670),(160,4612100396326712680468),(162,84628017399257081986621460),(163,28412966809682178847457300),(164,8301791524228627619925),(166,554654568070324189892155941000),(170,92369245626500),(193,1153038613870747700),(196,257522057164249040121491521541),(198,9445746397716004708497),(199,127556302217379),(200,869294245227470934),(201,139103321948317),(202,1153060607123529885),(203,3800421137435417001991),(204,959350843269693468),(205,1139532216055480488),(206,1153027618821677201),(210,4612122917624860950560),(211,3800277004653611393031),(212,1315106069726666756),(218,1044961021927006341),(219,139103590318248),(220,92364815409175),(221,1026919682631049348),(225,1324087980348203014),(226,16980312233),(229,11678310537),(230,869298643609600052),(231,4612122914324849532953),(232,38388006895667805359087654),(238,38387195225417763256680495),(240,1806001728584532012),(242,12886237208),(243,32039670540121858879045636),(244,15237479035876493942822),(247,77378373691277921869865113),(248,1335320),(249,11806353092076257017881),(250,102266259734690),(251,106115556941876),(255,307041168638461097597651427356),(257,18135842811238431282331656),(258,140753059029157),(259,16913170556),(260,9445800424966601416864),(261,68725181423645),(262,16040706222),(264,702645111263600673),(265,38387232159456451411697686),(267,1139529467276009619),(270,1585320401457127441),(271,7261414630130764430353781572075586),(272,14093884498192760496175),(273,1153051262549614759),(274,702645110525304853),(275,9445872482559699771552),(276,139101174472756),(277,2576128491667288936085707345477676),(278,13134568226422340206597),(281,67963271918039928197478668086364340241),(282,2089328375840462830992616904319001),(285,56826647010265992777517147403539652617),(287,986407079945412756),(288,9445872482560639254688),(290,9298118379386046562428),(291,102266461036706),(292,14647012062339038109700),(293,15385156547615750807578),(294,102762605791365006471888902),(300,1135037413527888044),(302,262469585527588075255755751428),(303,4612235513112969232461),(305,31435797966662248050589704),(306,77380550659309887489966255),(307,2576138397908276694651119149178902),(311,139101106339892),(318,70126147123832480853303460),(320,26296350433634148407255060),(323,1072082069062486778537545236501),(327,1139533865255510168),(330,1396149423549374502),(332,1720444885033402462),(333,126941712344346214680379418),(334,4612235510914549817373),(336,5756068766866458976280),(339,1139538264443265237),(342,96725429056282854917668884),(345,1022576859608056048777141886980),(348,139102516486297),(352,1139534413736255650),(354,38387896215219308503482400),(355,7159948112750666827515162131636233),(359,2576106206327918440218564071989270),(360,519972560685190729869383577904118933987372),(361,38386973832963681350492185),(362,9445795942809799565457),(365,851279847053607069),(366,1139514621721690274),(368,11843381705806361255968),(369,1711436585126027349),(373,1013428677709635732),(379,38388006895682650913603616),(380,65289853261284844677865524),(381,2251609936497299083896645445173292),(383,71637415128336662732808358),(387,215421214167891416914290016281),(389,33249297426095927156465746),(394,119687567288493311217205314),(397,38388006895679900658098201),(398,67),(400,139102516584605),(401,887298196832829572),(402,8781650092566124806278),(405,4706086042368613403800877134135328),(409,3579078225696647258134),(415,116561924366468),(416,125358017388676),(417,125358554259588),(419,108210962388052657274740804),(421,4611978784842451255318),(422,32704756601788517444756623521200286777454201348100),(426,138550612819992),(427,15237402456538739040278),(428,9445872504002122743953),(429,2576168108771450962651477491245081),(430,122105418783589787157012497),(431,1139534415614607388),(433,16913277052),(439,567645488522145479256512805552442396704772),(440,38386863053417298511839264),(442,15053020595190753755202),(444,923326993851793540),(446,1387199398966370324),(447,932334193106534532),(448,4612122911576070422557),(449,15237582618667923464254),(450,986377388634980484),(453,14499438108649850052614),(455,114860939934234693262360653),(457,8264843959344669401113),(458,1639370194458026028),(462,77380550686333686760472748),(463,139102516682909),(465,940927521757171778295085572116),(466,761196308224704647),(468,1139532216055480416),(469,20937876489859058136802284616439480328),(470,1026937825176789124),(471,2211045119104011747347490360803356),(472,38386973832963681350492182),(475,139101174259764),(478,103366240968851),(491,2150158270771006118240176891420676),(493,11843381709105365966910),(495,34897589168445561679320240218884658893547415019582),(497,869299193835176096),(501,12953338013),(503,423386195876323335),(505,13134824931601100324949),(507,6936898554770341732061924385153049),(513,38387195238940657437827097),(514,3579060210200169848857),(517,8265100695865148883040),(521,1013430876733087897),(527,1720506464261365885),(528,141574580437472461531079393264546506604569),(529,3449173),(533,38388006954214600514904086),(535,21103644608692608973194863281422131204),(537,76169410888077309842735159),(539,1139532766214004893),(540,7748727257969004527485739950465046),(541,77380550659309886483300463),(545,37782510923150869070585881),(550,38386973855493774786355225),(551,262472306053458114634320543810),(552,63473212966837899587181743815665393708),(553,7969754636150751002757),(554,1013431426489106600),(556,26296424243129542303227924),(557,2924897),(559,139103255036000),(564,140753059356825),(567,945889557857517472536567668761),(568,29319919527919614054105110),(578,139103590449315),(579,119860593524904),(582,9445872506202488275101),(585,53332690001974),(586,123617277219031559224901678),(587,139102449270812),(591,38388006895683748143276049),(598,37782141979267693317365785),(603,47152719200481452363358262),(606,1261043631469543441),(607,12581062299975925776413),(608,16980386005),(609,1153045214430691535),(610,1049457474728665236),(611,29319919473846178935898129),(612,14497095849),(615,14647097636781151133702),(617,1445725307763671102),(618,314474552489441271389002047513),(619,10367642179909597126688),(622,1787965337627672585),(624,1540284404982276118),(625,1022571721747150195295640870967),(626,38388006895679900456771609),(631,9445602257235940229280),(633,38388006954236044213231703),(636,47152756107473800789401650),(637,1135012671898640540),(638,3910970979345934680080),(639,1531277205459083284),(644,1639370194458083372),(645,14905446628856175190060),(647,15369347241),(650,8032705751221024315005588545470493),(651,11363649242107862032389),(652,1648386740299874350),(656,139103523471460),(659,1612345298226176038),(664,959372834509135924),(665,9445872482559229968537),(668,1540287703248429078),(670,12617678900),(671,257522056684557133011378012180),(672,29319661129369800717606937),(674,1927607717301207090),(676,1032496701269499159556506951748),(682,116559507660869),(689,38385793119740276307787796),(691,1585320401456832529),(695,232759023736076107084845989908),(696,29319587432472646057697300),(697,1153027620231053345),(700,32644834516288612434878484),(701,1153045212618424485),(707,9445746396616224137249),(713,26297272838395678129823769),(714,1769950938648330244),(715,1787965337157812228),(716,1044947826713690286),(717,140750441693341),(718,1823994134176776196),(719,1842008532686258180),(720,1157551010463686792),(721,15385147558008749203476),(722,1139532216054497308),(723,4612077878327770497053),(724,3547445),(725,16980418772),(726,1769972931565568044),(730,1531279404482338836),(731,92919873872017),(732,15237433991081509568534),(733,886458763716739102561779728391),(734,1134999475543613501),(735,15385052987366524493860),(738,3449113),(740,3514649),(741,3547417),(742,3186971),(743,3219739),(745,1585336894333091919),(746,3350811),(748,2048751176628746425861783922286597),(750,3547421),(752,26297272815874931079487513),(753,3252517),(754,1612349146651205719),(755,8449478085501760348322),(757,3252519),(759,1585320400316006429),(760,126035017979635242799349786),(761,14352044320389790793794),(762,1783483730447679532),(763,15089733919008555704326),(764,1819512527466643500),(765,1135012670489198653),(766,1720444882952609847),(769,14020088513049668362285),(770,14942340130748496445506),(776,1261043631469527057),(777,6678410474150959783997),(779,12953395363),(782,3547447),(784,218259904036963),(785,864776898751414333),(786,1153045214363517085),(787,8032705751221024314995692940820509),(788,815235655193903188),(793,3547457),(798,3449161),(799,3481929),(800,3514697),(802,1026900988382969956),(803,123314344747334449559617602),(804,14610298737421724516418),(805,25388807397082652290990086),(806,954843394345042004),(807,864771401797632064),(808,1134987379439861884),(810,15385147560759206117436),(811,936844941103145105),(813,139102449565760),(815,14647106643980540108804),(817,38388006895679902000398401),(819,1603340298196131925),(821,80273342496894),(822,80273342496854),(823,119688268305299409180672066),(824,1400633229484130312),(825,311992929976338370547801489474),(826,80273342496822),(827,115759333264102050753159255),(832,64077680562490220864774169),(833,80273342496870),(835,684627416702812184),(836,1008886589873487968),(839,126034501659974905484714052),(840,3121509),(841,3481957),(844,3383655),(846,3449191),(847,3481959),(849,972894627769163909),(855,657604719426961424),(856,1873531533537984534),(858,38388006895683748143300637),(859,1860053722890649650),(860,9445746397716005126289),(861,2150098845719558013830939430526982),(862,103374595022295088895549462),(863,139102449238040),(864,37783433305411991298613273),(866,484579372508127609298420768501293839138852),(869,114859316620756203868667949),(873,3137877),(874,3456759802611396243640586916833859183545827332),(877,1909596069181636702),(882,125352781979717),(887,12101532542244747419653),(888,117110136447109),(892,12618036868861837647879),(896,10330415388002196004872),(897,127558718431395),(899,117110136406163),(902,38388006751547119590703126),(903,3164412463288981648804749706190873),(910,76170591758968490332553369),(913,139103590686933),(916,38385793119740276307656724),(919,9445872506201682968733),(925,1153060607593242805),(926,38388006882169101775986713),(929,381133864561177878004133271037390616674310),(931,16980418780),(932,114859759342613973703311405),(933,37783433323425292444385340),(937,12544240884268098887705),(938,959356339216719933),(939,31133234447846164322787348),(943,77379812613877415105822880),(945,1013430876934242449),(946,9445746396066469290144),(947,1153060607123431581),(948,1445725307763654716),(949,29318849481636657039179805),(950,14020088513048997437500),(951,314473646274736963223181254703),(953,227807264501402406704774324244),(959,31435650392705808942235656),(972,1032498818955718821412696924228),(979,1531279404348096532),(984,15384967400829514850324),(991,3800421139085556629524),(995,1720444883154198590),(1002,103367843486942513972305945),(1005,11806353092076257116189),(1006,38388006895683750760792096),(1010,37781330218940160975044630),(1012,1396149973036507155),(1014,26297272838396777641328665),(1015,14093884496543895789647),(1017,13134568226422474448981),(1018,123709353918621),(1019,16980279464),(1025,15385039467769401614361),(1032,1531292599561445461),(1038,1540300898462031959),(1047,32947139744644019507281964),(1051,881519697280694527872081698848),(1053,163422896224259102404061036553),(1055,1540287703718486098),(1056,12618036870511105556559),(1058,16980385955),(1059,1720444885033271358),(1060,1540282755446382614),(1061,1139530566720929996),(1062,3837386685925652897799),(1063,3416421),(1064,21104029996757999467943174895263260718),(1065,28412966809682178847457288),(1066,11363577188362450542617),(1067,3383639),(1069,3383607),(1070,18740379584583234373206036),(1071,32644834516288612569112661),(1072,3416445),(1073,37782916796576829731733536),(1075,37783433323428041827393568),(1077,1445725307562344510),(1078,26297272838392927807021076),(1080,12655038443398636167190),(1081,13245230674814739619845),(1083,31133049881308641494245398),(1084,3383679),(1086,954847243776589908),(1087,257522661627167870578587910151),(1088,11363568183911840456729),(1089,106114214822024),(1091,1013428674756812935),(1092,106115691282594),(1095,1153027620096721056),(1099,14942245541958624911366),(1100,29319919505397767626555414),(1101,38387896273767753061204000),(1102,1724931989905735712),(1104,1391681012522254396),(1105,1445708813008764960),(1108,314463067251302467504370524185),(1109,815235655193903190),(1110,3416405),(1112,761192459464155222),(1115,29319919527919614859722784),(1116,3514721),(1117,1589806406750928928),(1118,886461786031288140784654999584),(1120,115465033918161135642271766),(1121,1720444885033402430),(1122,15089828501747556081668),(1123,14093884496543291547703),(1124,14093884498192558989367),(1126,15385147558008749203492),(1128,707149264204234888),(1129,1134976381840236629),(1135,262470492037476332793191841836),(1136,1585320401322909713),(1143,3416373),(1144,1153060606586618013),(1146,2793781),(1148,2924885),(1150,139100368904345),(1151,3514709),(1157,1711436585125814331),(1158,2941285),(1160,115465033918169381509677135),(1162,1153027620230996128),(1164,84122774044758),(1167,37783433305389451108917273),(1169,9445746397714998100125),(1170,554644290319050844056945598517),(1171,1855518784765788192),(1172,38385793119740276106379296),(1173,38388006873149807692054560),(1174,7969754636151019479173),(1175,274854729019115366590001463342),(1176,3449175),(1179,31435650392705809076453384),(1180,31435650401713008331194376),(1181,38387896201690914952200230),(1182,1540287703248683030),(1183,208924121587772),(1184,8744801622820511883400),(1185,38388006895683748747452445),(1186,37783433305411993916112928),(1187,37783433305410893599178784),(1188,1387141674270367780),(1191,11806488200064608370720),(1193,1396149973036736550),(1194,1139514621251829917),(1195,272378244514564324466885181462),(1196,240188176051521727690019340305),(1197,12987070831177568067609),(1199,129757943210053),(1201,3514711),(1203,11437553318590417379366),(1205,1711437685778513980),(1208,1540282755446382662),(1209,15385147574503101579341),(1212,77380550686333686760734924),(1214,37783433354935644885319712),(1215,26297162157928486757777430),(1216,28412966809694825110355993),(1219,1531279404817883156),(1220,1531279404817883218),(1224,114860497212360430753120276),(1225,14020088513049064382509),(1227,4612100396326712680473),(1229,8412706206641256824964),(1231,1711436584052031547),(1232,38388006841633956350369812),(1235,79173293711441),(1236,17248010364),(1242,12148121748),(1244,2695449),(1246,15237582613718174720022),(1247,92368640614409),(1248,864776896871931929),(1250,1044928033289470086),(1254,126035018141776923609833493),(1256,1008890439305035872),(1258,19647332235236435579535368),(1261,12618144956902162473030),(1263,118761550749717),(1265,15200680120022714261529),(1268,38388006873149807557795872),(1269,10330415389651463372805),(1272,11275083871),(1274,1153027620096721041),(1276,1139541563179401392),(1284,1062977066415145060),(1286,1724930340168572998),(1289,4612235505416387600413),(1291,124825649627337670324174870),(1292,1153027619626958993),(1294,12544348967910376710169),(1296,10330847735215691055112),(1298,38388006850642805812371511),(1302,38388006841633956014825492),(1304,15237573608719084118071),(1305,314470321470415540720478142508),(1306,115464222261428487545389103),(1309,972877036053012613),(1312,9445746397715736682656),(1313,3800484194429753286741),(1316,1720444884831576111),(1317,14905541226988472623148),(1318,140754468774076),(1320,7674638256168252801159),(1323,117110136406169),(1324,9445746381770133438626),(1325,1139516821281816738),(1328,972894628239057029),(1329,1153027619627049120),(1332,1139542110049312935),(1336,14093884496544365289527),(1340,210015244607582),(1342,15385147574503235821645),(1344,3800484194429417340950),(1345,38385793119740276307787798),(1346,11806488233050628382752),(1347,108312969494662),(1348,13134644787616005505101),(1352,3456759802610970293228846808983953707041439748),(1353,119860593524822),(1354,20771398479259925572409339057071931438),(1360,1026939476591673476),(1364,119688342092277903713206338),(1371,15089819494550180372486),(1373,11879637126),(1374,936844940499099788),(1375,959366238110498973),(1376,886471457437845056170932953120),(1378,11437445232199360462895),(1383,14020088513050138124341),(1385,1585320401456799761),(1387,140754468774108),(1393,119311306506264),(1395,118757524643975),(1396,972865490711117959),(1397,309514329740872988338164072470),(1401,14020097521897586565149),(1403,84122774044798),(1404,3800484189481279455252),(1408,4612122917624860639254),(1411,12617964804669589348377),(1412,1387141674270367764),(1414,314474552046588806481530036249),(1415,1031423831812808851),(1416,10330613566177009647636),(1417,26297272838392927807053849),(1419,11806479192865823432736),(1421,139102986444981),(1429,141301472264276),(1430,8276094660117651752209828521984032),(1432,2924853),(1435,37782068178780599597047837),(1437,19647332235249081641074710),(1443,93091900179186579986096153),(1444,139103792046244),(1446,981901280825409620),(1447,119302783664152),(1448,1134986279256858705),(1449,15369773272),(1454,15385134050509878386741),(1455,11806208975238779346969),(1460,11437553318590417354774),(1461,11437553318590417379350),(1462,93696436884977388666396697),(1463,17181638825),(1470,262470492037476332790507159556),(1473,981897982155882520),(1476,4686022490505305563183),(1478,14020088513049064284205),(1479,15385147558008279416877),(1483,1044931881915957381),(1487,954848886466486293),(1490,13134550210374361849892),(1494,4686035998007800537143),(1499,140753059455189),(1503,15237433991081509568537),(1504,7969952790685863182469),(1508,227056332455986),(1515,783719255103447177),(1519,119860593524838),(1521,3800484193329906098198),(1522,106113677393948),(1526,14020088505352482988085),(1528,14905446628856040955950),(1532,1540278906819895303),(1534,13134550211474074664996),(1537,88520954478620),(1538,92369782513692),(1540,9445872497402972487837),(1542,886453928013460645695355011078),(1544,11363649248705133297709),(1546,13135149190774271000612),(1549,123151745474631),(1553,32039855016569794759639046),(1555,46246947236024010383204373),(1557,1139534415548506272),(1571,96218610188421),(1574,38388006913697049289048124),(1586,15100879001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec3bc801f0f21 0x5943c087830072 0x8fa00fc0390ef6 0x8c243801f082a) (w 0x5940b587270e0a 0x8401c877b0f1e 0xf34431401f802e 0x1a8c0aa40218a06)) (q (w 0x301420a81290246 0x62011c1370f02 0x1c1403381b913e2 0x1dec3be80570046) (w 0x5c3c187890072 0x5e00f80450f1e 0x6601c80730ef5 0x27c400c84d30fb5))) (q (q (w 0x1c9c01c877b0f22 0xe43c780170bf6 0x1c455e8954802f 0x30ac3128b4d11e2) (w 0x6043ac83d90b06 0x264200cc13706be 0x50a00fc65d0da2 0x8e225801f0bba)) (q (w 0x242022c1ab0121 0x9e4048405784ea 0x1c6161809080cf 0x24203dc0dd0121) (w 0x984073408784f6 0x22e06480908113 0x24204ac0d10121 0x39404840c181b2)))) (q (q (q (w 0x3260d78090818b 0x242067c2c90121 0x6c404840d18596 0x36613081ba81ab) (w 0x24206ec2730121 0x168404840e185be 0x39616d809081c7 0x242073ca630121)) (q (w 0xb740484107936a 0x50e51d80908237 0x2420a5c7990121 0x2afc048414f94d2) (w 0x55650c809082a3 0x2420d5c4130121 0x1bc404841af8c52 0x6ee52b80908363))) (q (q (w 0x2420e4cb0f0121 0x2c6c04841df8ece 0xb6016809083db 0x24205dc0bb0121) (w 0x23f404841f98642 0x6de13081b683f7 0x24210cc26105fd 0x274048423f8e76)) (q (w 0x90e3098090813b 0x2420dac1b50121 0x9840054257875a 0xf601e80908017) (w 0x242130c3550121 0x22ac048427387c6 0x6460c8809084eb 0x242041c0830121))))) (q (q (q (q (w 0x914048427784fa 0xae0158090848b 0x24213cc3bd0121 0x1c1c048427b8a92) (w 0x9f62448a928123 0x15d442383b3089d 0x14c38042978a9a 0xb0e338828a8547)) (q (w 0xa7c16c822504d5 0x1fcc47c87528593 0x15ac2b68501085a 0x5fc15186f48597) (w 0x93c1f583170e66 0x1d744a982e50b16 0x216c30785c90f06 0x67437a42d98c0e))) (q (q (w 0x17240de82a303a6 0x162c127860f05b2 0x29320cec78309e2 0x81410180d9053e) (w 0x74c5cb804d0342 0xb24188420383b2 0x170442d895305ca 0x89c0bf86f50546)) (q (w 0x20240b08203037a 0x67407888130582 0x162c12782550eba 0x894399878309e2) (w 0x1d742c5859b0206 0x6762a6891e81e3 0x2032101c2190ad1 0x125210cc7ff0052)))) (q (q (q (w 0x14ec14e4227854a 0x23bc43083a28547 0xb660bb89228593 0x14ca076c1fd01d9) (w 0xa401941fd8b02 0x76c5eb81d28067 0x9541578b3a85b7 0xabc2d2881285bb)) (q (w 0xe5c28442df8562 0xb9e1588561159e 0x161412080e9111d 0x1ccc246881281d3) (w 0x90614f82af0562 0x38a17acc650f05 0x1bd2071c1c91162 0xcac0de816d0b6e))) (q (q (w 0xbd4404825503a2 0x38c278854d05da 0x10f407e814081c7 0xf3403481e681fb) (w 0x11fc51689470046 0x1bd439986230062 0x5e40b88275058a 0x203c093812502b6)) (q (w 0x3244e240698a9a 0x202403489190202 0xbd42a384f105da 0xf3c4ac40698f96) (w 0x1a403186f5065a 0xbd4071880b1012 0x1da418240698f96 0x1bd4041816d0c46)))))) (q (q (q (q (q (w 0x1f2c1188251047a 0x18c0bc81288107 0x238403486f5013e 0x13a4196827b0cf6) (w 0x38c4058547101a 0x1a617a88090f96 0x1a43fc81b104ad 0x1fe2034c7cb01c6)) (q (w 0x202403482f9087a 0x2a82034c2f50a8e 0x1fe40b880d7125a 0x151c03480fd0866) (w 0xbd4404810301c6 0x1fe2034c5570f96 0x202408180fd005e 0x1314033402f85ea))) (q (q (w 0x40c571807b08d2 0x14bc4a0839c81c7 0x15d437a851b00c6 0x20c33d86d711c2) (w 0x13a4196827b09e2 0x1fe405d843d1016 0x1534034802f01c6 0x1f2c2ab880d05da)) (q (w 0xbe40a82f51012 0xdbc0d0804d1389 0x26242e984bb074a 0x1a1434b861502e2) (w 0xdc39986430cba 0x27c05e80bf050e 0x12ac1768103101e 0x2024196880d09d2)))) (q (q (q (w 0x23d44c3406985ea 0x1a612a806904d6 0x1a5c0de861d12cd 0x140412387f30406) (w 0x15b42b48733059a 0x15f43ae842d087e 0x202c274881509e2 0x16ec1264083901a)) (q (w 0x1a6c1d388ff006e 0x1a3c42586950c2a 0x1404288845d0fe6 0xabc2b5856d0e66) (w 0x9540418069053e 0x13c42be8103101e 0x205417682f51012 0xcb440684e90956))) (q (q (w 0xde1f385ab1016 0x15ac04f85010af1 0x195a034c4e90a7a 0x238424e86f5078a) (w 0x38e04f80668107 0x22b42df83f10342 0x1a408d80830cf6 0x7ec399843f02ca)) (q (w 0x202c274832d006e 0x20343ae857d0b56 0x1f2c1f382f51012 0x204a01bc02f1026) (w 0xbc01b87f90572 0x220a01bc7b5005f 0x196434984bb0342 0x12ac19684e9130e))))) (q (q (q (q (w 0x2452034c43d101a 0x93c0c381ef04ca 0x3f63af82da8107 0x196408e869307e6) (w 0x1ccc05e83f100d2 0x93c2c584f10106 0x10f419684e90322 0x2024081875d169e)) (q (w 0x12ac2ab803705ea 0x7f2034c80d1016 0x1a208ec0370eba 0x132448a80fd0bce) (w 0x1d74127858b09e2 0x5ec08e8813006e 0x1f2a01bc783006e 0x10e4159406985be))) (q (q (w 0x11f407a8bbf0faa 0x230207ec87910ae 0x47643c885708fa 0x17e2092c0170f09) (w 0x18420c3c59d0bfa 0xc9c04f83691372 0x26fc1a483f907f6 0x6041e287050dce)) (q (w 0x1e2425184a102fa 0x10443c180390ef6 0x1c3c3bc41918b12 0x129c0be81810e0a) (w 0x10b422a846307a2 0xe43bd85890322 0xbac2fd41c98822 0x104401c81c90092)))) (q (q (q (w 0x642024c7910aae 0x126024836308c2 0x1e0c3c484030ef1 0x61a0c8c0390ef6) (w 0x1dac43c80b90346 0x3e40ee862b0e52 0x9543c387db01ee 0x60c0db82af05ba)) (q (w 0x1c143bc80730afa 0x5943c889f10322 0xe43bd877d0f16 0x1e1400b87890f06) (w 0x1d1c01d41878092 0x61c393846d0f06 0x1260248785002e 0x66c1dc83bf0a59))) (q (q (w 0x124275850d0e8e 0x61e3c1803b0afa 0x2c24134813d0039 0x7042d488611262) (w 0x24ec36f86d70db2 0x1e44039854d108e 0x11d43c183e70f16 0x1dec15887890092)) (q (w 0x9540c3878f0072 0x7608181830ef2 0xe43bd873d0f21 0x1e0c3bc804908ea) (w 0x61c3c7801d0e0a 0x61c00b87850b12 0x12620b8b52803b 0x24c43c183dd107d))))))) (q (q (q (q (q (q (w 0x211a09ec01d0f02 0x1e043c1803300e6 0xf6435c4183803a 0x4f436c8182830f) (w 0x60e01c877a827b 0x184209ec791027a 0x4f43c44191816e 0xca41e48366827b)) (q (w 0x25cc36e83de8337 0x19844b1862b0d8e 0xd24133893d06ae 0x15341ad82ed07ba) (w 0x1e043be80f50066 0xe43bd8789003a 0x6dc0a48704836f 0x5c3c28781095e))) (q (q (w 0x1e0c3c8801d0fee 0x128a0dbc779027a 0x1c1420b817d0b12 0x15843668423143a) (w 0x6dc39385fb0896 0x5c3c287910a9a 0x1e0c3fb80330072 0x743c0813d08ea)) (q (w 0xd245898778827b 0x124382815f0f06 0x1e24393801d0f02 0x1ca201cc0390ef6) (w 0x5243c04049855e 0x6de01c8783003a 0x153c17189930a11 0x21841f483291846)))) (q (q (q (w 0x225c33086a9115a 0xf743ab8b07014a 0x1cc14641c98692 0x18743bc81c90382) (w 0xf740dc893d0cd2 0x12bc3be878b0f06 0x119422b8487074e 0xe4233878f0f12)) (q (w 0x6dc382813d085a 0xe60c1801d0f02 0xe43c28557002d 0xe617687da802f) (w 0x7400b85ab0f1d 0x195425a88cc802f 0x218421e82b117da 0x1e1c274878880e7))) (q (q (w 0x1374337413d802e 0xfa41b58347014a 0x22b431f869f0b6a 0xf7401986610cca) (w 0x1de2052c3490956 0xd2438280a5160e 0x1e2c2aa813d0292 0x1e043c483dd0efa)) (q (w 0x5c3c38783003a 0x29600e87f7024a 0xf74058815f0ee5 0x1e42092c0330896) (w 0xf7400b8787189a 0xcc22580290b7a 0x294393801d0f02 0x8e400bc7830306))))) (q (q (q (q (w 0x2961608016803b 0x1d64052413d908a 0x5263338824814b 0x2d7a043c0c9010d) (w 0x6439881450d76 0x18ac2e084bd0de6 0x200407a831d06ae 0xbb440340198052)) (q (w 0x46442681bf0032 0x205200cc0290692 0xb2c24b418385da 0x1fe410c84e90326) (w 0x13a409e865b0032 0x1afa0c9c4c10432 0x1304290819318ca 0x130440341938b06))) (q (q (w 0x1afa0dbcb5f05da 0xbb435e41b98982 0x215c26087ff100e 0xa7c0db862b10b6) (w 0x125a0dbc02901ea 0x6dc0dc41c98982 0x6de0c980e10392 0xa40db84c10f91)) (q (w 0x11241a641b7827a 0x4443a987a700a2 0x172c34c864111fe 0x13a434b868d0d2a) (w 0x2c6058832d0956 0x91c278822303a5 0x1fcc5d285010342 0x1fe427484ab0162)))) (q (q (q (w 0xc742bf84c1101a 0x1f2c0af875d101e 0x1ccc389811b027a 0x3440db875d1016) (w 0xbc058c19301c2 0x11840d5402f827a 0x50c43e812281c3 0x105c44381af02fa)) (q (w 0xbc01480b101c2 0x2c6260865a805f 0x2dba070c0f5028d 0x9f20a1c57f0822) (w 0x6040c383591856 0x64414886f5048e 0x170c56287e91522 0x203c18e80df0c2a))) (q (q (w 0x68c25581890eba 0x13a412a832d0a7e 0x12fc39940df816e 0x37c216846707e2) (w 0x1fe419680b70306 0x319427886bf0032 0x14842bf821909d2 0x95409e80b10286)) (q (w 0xf9449e4019805e 0xbe18e86d5050a 0xca058c019002d 0x6b400b40df975a) (w 0x5f627680168287 0x1db20c1c9df0ac1 0x13a43f941898a9e 0x201c01488148327)))))) (q (q (q (q (q (w 0x58e0b188628347 0x1882031c063002d 0x192425880c3032e 0x2524567896b0312) (w 0x23bc4308a7d16ba 0x9541ee82b10a9a 0xda2061c0ab017e 0x308c0b783cb010a)) (q (w 0x120420385df0c92 0x2dac5fc88c70cbe 0x198436b83030602 0x30c31686150c76) (w 0xf7415880bf0156 0x28945d6854d1426 0x2b3c3a48394810b 0x1b4435287a707da))) (q (q (w 0x16a42f988ff0c5a 0x10d4223860f11de 0x289404281411612 0x2161ee82b10a9a) (w 0x30e37980290de9 0x1bd20b7c4eb0161 0x183c2e4819105aa 0x1fe405d824110aa)) (q (w 0x5c00c850d0e46 0x1c4c09e816f0f96 0x663da857d006e 0x22e441b83d70519) (w 0x11e423f885b109e 0xdc4315862d0c62 0x2b429e829f0072 0x2ee176816b013e)))) (q (q (q (w 0x17bc02882490c4d 0x172445c81110216 0xa5428e86c482df 0xe44a787c709be) (w 0x1b7434a86a1117a 0x2ec0b786310c36 0x13a425582ed02d6 0x14f41fa856c8177)) (q (w 0x2b41eb810e8313 0x1343e385ef1582 0x21e42e288b902de 0x18bc31881d90d32) (w 0x46c01c823d0c56 0x2ec0de8189053e 0x1ccc17684ab09d2 0x77c2a588151016))) (q (q (w 0x1d743ef880f01aa 0x64404816b0afa 0x5c3da880d09e2 0x2ee0d080370e26) (w 0x15f414f80690ad9 0x3052034c0bb05fa 0x13a430685690d26 0x203440584ab04d2)) (q (w 0x1a43da82550afa 0x15f456b81a10176 0x18b401c88148357 0x1ccc13881ad91de) (w 0x1a40d5846d044a 0x6440481a10176 0x2022034c0370f6a 0x2ee3da8019035a))))) (q (q (q (q (w 0x9aa0d5c1c5002d 0x95416f82250176 0x11b439980370f6a 0x1a40d583f500ce) (w 0x74c0e3866c8177 0x8fc04e82470362 0x13c42be875d0122 0x266c6238954813b)) (q (w 0x24a404f8225037a 0x15b4288829f0e52 0x1d743a388150ad2 0x64404816b0afa) (w 0x27412a80370e26 0x5c3da80690176 0x1a4147801680d3 0x15b2034c019006e))) (q (q (w 0x3c43da409d8afa 0x1a43e5809d0452 0x14f204ec0370e26 0x10641fa80f10452) (w 0x1c4c00c81c50f6a 0x27403487cb006e 0x32400b4019802e 0x2760ed801680d3)) (q (w 0x5a043c087002d 0x16c00b4045808a 0x2ee06a801680b7 0x5a043c0c1010d) (w 0x132400b40c998ca 0x9cc073888881ab 0x162c08181f102f6 0x3c612a85a681cf)))) (q (q (q (w 0x1cac08181f10b35 0xf7451641ad8b16 0x39c0d680bd057a 0xfac27c40bd8f86) (w 0xf7408181f101be 0x6b607380bd04aa 0x2f607380f10179 0x163405e859b0e81)) (q (w 0x6b408181f11042 0x31941f58924817b 0x6b4073810303e2 0xdc00b80bd0a9a) (w 0x2f40198036817b 0x3c620a80d4817b 0x7c429941ad840e 0x5c0d685810206))) (q (q (w 0xb940ad8208835b 0x211c35a852f073a 0x19dc398847d0a36 0x2d3c04187fb09e6) (w 0x13242788c65049e 0x40c0f880e7100e 0x13a42c581ad0aae 0x5c05e87ff0ffa)) (q (w 0x5ec2774083895e 0x143c127810303e2 0x162c04187fd002e 0x60c5844083817a) (w 0x20a05ec8ef10c2 0x114c00b408381e2 0x5ee0eb801681e3 0x60e2228161128d)))))))) (q (q (q (q (q (q (q (w 0x6b610883930e29 0x202401e83dd1341 0x1bda0d7c7fb08be 0x1c520d8c6e102d6) (w 0x1720dbc16702da 0x13c4296405d830a 0x7ac2c4820d002e 0xe841cc83770646)) (q (w 0x6e60ea8016830b 0x10445a981850681 0x13ac381833e830b 0x6141a18323030a) (w 0x7262788016830b 0x1aba0e8c1f10645 0x1340ea825100a6 0x13c40e8819f150e))) (q (q (w 0x2b4a0cfc323002e 0x94431f86af0cfe 0xd041a4859906d6 0x13c40e881eb064e) (w 0x67c1918683002e 0x19b40c2868908fa 0x1a0a0cfc3230eea 0x67e0cf864509d2)) (q (w 0x5ac2a682ed12f9 0x1a2426585010eea 0x63c3a88755030a 0x2d24328832303e2) (w 0x1d34543819f09d6 0x1c0c19f80170646 0x6160cf832309d6 0x19ac20180b10d11)))) (q (q (q (w 0x1d4433686830cea 0x19440c2848503ca 0x19420c7c0170c2e 0x3d433a419f873e) (w 0x10b423e834908e2 0x19ac0c283ff0cda 0xde41bf838517be 0x67c00a8161031e)) (q (w 0x4f6328813d0d12 0x19b401d81890389 0x4f40448229149a 0x19442c28103033e) (w 0xec0418b828077 0x63c1bc838506fe 0x194415c80168077 0x19d4201866a827b))) (q (q (w 0x193c20886890313 0x2f7c09e86870076 0x63c1bc837f070a 0x19d4226866a833f) (w 0x67c1fc842d0752 0x1a1c01d864f030a 0x63c1bf8651027a 0x19441c2884b0cda)) (q (w 0xee0c7837f06f2 0xca09ec1b70361 0xedc015418f8cc6 0x67e53e80328057) (w 0x20ba0d8c4e910bd 0x24c01941b789ea 0x716274830a8127 0x1dba0e8c2b10485))))) (q (q (q (q (w 0x70443f41d58a3e 0x76e27b892e83af 0xca0f2c2ed059d 0xac416441e7944a) (w 0x7be2a68a3483d7 0x2f8c0c985591399 0x52400b80010956 0x213c5fe87bf095e)) (q (w 0x13a41ee893d0cc2 0x5a000c32d0066 0x94400b4149849e 0x80e11e801683fb) (w 0x5a030c061002d 0x16400b405f80be 0x71e0e3801680b3 0x5a0d9c1b3002d))) (q (q (w 0x76400b41d383a6 0x1b6158806c802f 0x13320ecca7905a1 0x24345d242098176) (w 0x58a106c4ab0a4e 0x8220b1c2bd088a 0x37c336420982fa 0x1c74326866b0cea)) (q (w 0xe142ab818506f2 0x324344810303e2 0x66c10f41f18076 0x84615889e88337) (w 0x7c40c2808907f9 0x22620881850fea 0x7c434387d50ce9 0xc5a10fc6830692)))) (q (q (q (w 0x1abc17282530316 0x19e436e8ad3108e 0x5410f885712c6 0xec2a6847d0d82) (w 0x19b42c581f10d0e 0x224344864f0cd6 0x7c40c48686802b 0x1a0c0448689002a)) (q (w 0x141c43140158cda 0x164a044c3c90882 0xd2433a886d007e 0x2dc33681490b16) (w 0x7c434380150c9a 0xd242c9403f8d06 0x1934158866d0d06 0xec0f88687002a))) (q (q (w 0x5601f864f0cea 0x19d401fc0f50001 0x1a1c0c282090c8a 0x626341801503e2) (w 0x14bc1ce820f03a5 0x2a040c5c51b037a 0x5242c584e909e6 0x19ac201847d0c9e)) (q (w 0x6140e482090c8a 0x1a0c00a803b0aae 0xee0f8868701ea 0x16240c2c1c90a95) (w 0xec34482098822 0x19b433a81890c9a 0x62652484fc8077 0x2cc086801b04d9)))))) (q (q (q (q (q (w 0x1c6404187d08037 0x40407f803a841f 0x88e0308bc0843f 0x6ea112c231002d) (w 0x11c11242398176 0x1ec08981150ac6 0x19a023c09f0816 0x2984543815b0fca)) (q (w 0x2a841fe80050006 0x20840e882ed008e 0x3ac0e481ab103e 0xf9c3db80830f9a) (w 0x88c5504005895e 0x2ba4013803a808f 0x35c10b846d0252 0xabc40f87351806))) (q (q (w 0x20c3e687290562 0x11a013c7b71042 0x207a002c817000a 0x48c60180a70356) (w 0x20841fe833d13a2 0x206c013809f000a 0x9e04187cd0f6e 0x48c093805b0815)) (q (w 0x11c53089d0808f 0x11c0ad8026808f 0x1ec11c8004804f 0x2ec0164005804e) (w 0x6bc39a402782fa 0x1d2a023c09f0242 0x14f4601829f0896 0x20842a680470246)))) (q (q (q (w 0x3ac3fd80830f9a 0x206401388170002 0x143fd83dd0066 0x49c02d80d2804f) (w 0x34c07841138246 0x300c089810113a2 0xf740138b370e6a 0x1edc00287fb0066)) (q (w 0x5ea002c0830f9a 0x6cc013c09d1576 0x205c0be810113a2 0x206407581170002) (w 0x34e00284150ff6 0x20c3e6804700cd 0x2160428032808f 0x1f8c02380f185da))) (q (q (w 0x20c3e681031036 0x1edc00284150ff6 0x2cc45d240479042 0x205c13484ab09d2) (w 0x1140a182b104aa 0x20401d41138342 0x55c0ac81310266 0xb9404288208103)) (q (w 0x215c4b884750102 0x9a439a8c030c0e 0x1f8c1588255166e 0x1f34081881b0ec2) (w 0xf7440c83490106 0xe3433940818066 0x153c1b383471312 0x190447f89710a9a))))) (q (q (q (q (w 0xa0c42b86990d6e 0x2e94106868d0d2a 0x12ac2748001065a 0x44c04080bb102e) (w 0x20c3e6881b0fc6 0xcc1ee88190692 0x34c00284150ff6 0x205a023c0470342)) (q (w 0x1eda040cc2715f2 0x6cc0404047808e 0xf7440c81a100d2 0x34c00284150ff6) (w 0x9a002c04700c2 0xc03080050392 0x9fc0174003808e 0xbe2598564800b))) (q (q (w 0x1040fa80450139 0x6543a04047838e 0x4c01d4081815e 0x1f22004c009001e) (w 0x213c0c9400f814a 0x5f405d8b488027 0x11e02381d2810b 0x22052c3d10011)) (q (w 0x122c00440d380ca 0x18400a41138eca 0xc404401580b6 0x6a42f186a680c3) (w 0x1fc004411585ce 0x154412d85f080ff 0x17fc2e785ad0256 0x3401d4117846e)))) (q (q (q (w 0x1c52003c011000e 0x3fc00a400d80c2 0xe542b240118252 0x18621e88610caa) (w 0x20ea07fc2a9133d 0x5f40dc412b80a6 0x36c0f841338176 0x23c03f808c81b7)) (q (w 0xf4c004407f82e6 0x1fe0fe808f00fe 0x9b2046c00701d1 0xab2047c26b03fe) (w 0x1fa074c6330b52 0x2cc217407f82e6 0xbb4394870d09aa 0x1c620a1c16b0562))) (q (q (w 0x1c820abc73901ae 0x4c401d41598332 0x45619781148263 0x131a0bdc86b0605) (w 0x23a0ccc3cf02d2 0x234c403408f8b52 0xf1c44e87ee8343 0x1374124810e8353)) (q (w 0x6ce1508710835f 0x22220e8c8a11611 0x1c07241f1800e 0x73600381cc81cb) (w 0x29620fac00713e9 0x1c52d41ff800e 0x46e003811a841b 0x30220a8c00702a1))))))) (q (q (q (q (q (q (w 0x1c0374217800e 0x26e003809a80df 0x552111c00707d5 0x1c0234155800e) (w 0x48c0638014800f 0x4143584015824e 0x84417681d1017a 0x11e15882550a9a)) (q (w 0x1ce2063c2af0071 0x72c04e41058446 0x73c418412383a6 0x17dc2b741278ffe) (w 0x72e1f7812f06ea 0xdd426e85f70095 0x5ac0d2847b062a 0x19cc424404b8692))) (q (q (w 0x164c303834f10ae 0x74601982b1168e 0x6c26c80fb1521 0x95414585fd0d96) (w 0x6e14c88610a9a 0x167430d89630df1 0x181c36585f91522 0x2cc05180fd0d8e)) (q (w 0xbcc23e854d04aa 0x139207dc4e505e2 0x220441f40fd85ca 0x170c2e088ef10ae) (w 0x3a45258382844b 0x137428a86850cf2 0x11f411281110142 0x3bc07980af02d6)))) (q (q (q (w 0x1b44f540a190ee 0x72c46285f700a2 0x6a41f7844106ea 0x5ac2a6847d05ee) (w 0x220420440518562 0x170c2e088ef10ae 0x28c365811680db 0x116410d88ef10c2)) (q (w 0xbb4541842b0c2a 0xac412a80f516da 0x14e413541178a9a 0x170c2e088ef10ae) (w 0xebc2af410d821a 0x4520e5c54d12d6 0x1ec440182710402 0xac4477886103d6))) (q (q (w 0x24440ed8298822b 0x198436b81ef107e 0x138459641db8c5a 0xd4442b86850bee) (w 0x214c2e085cb09ae 0x1074096410f821e 0x16741f280990272 0x2660f085f90ba2)) (q (w 0x83206cc20501b1 0x4b61898317003a 0x4e60b288a3018d 0xf2405c855316f9) (w 0x4e4024817b05c2 0x11f40b282af018e 0xec407c80f705da 0x5b445d821c8093))))) (q (q (q (q (w 0x11f41ed87da8173 0x32e06580da818f 0x22da037c46d00dd 0x36e0b284450546) (w 0xac458b835d0611 0x142c32f82dc8273 0x18b44778b8f0a2e 0x8418a86050272)) (q (w 0x11dc22282af04aa 0x32c094413988f6 0xb5c0f840cb95ce 0x20c2094c12d03ea) (w 0x32a096c7190886 0x5e4065c063082a 0x78640387210dfa 0x7ae3ec80830e41))) (q (q (w 0x1f5a065c0cb0dd9 0x1f3a0f7c71f0106 0x1f220fac7170106 0x3a100c7110106) (w 0xdc389400f8982 0x83600c8812840b 0x460b880110029 0x5c606b8015882a)) (q (w 0x191a06bc0d70021 0x69c09788990bee 0x86e12a80f501c2 0x165c02580890be9) (w 0x8d41a580b30146 0x95407a8281034e 0x24da025c16b0562 0x52044c4410792)))) (q (q (q (w 0x5609b871902ae 0x4dc39081590021 0x12040b381168023 0x45e07a873d0e1a) (w 0x20620abc6811011 0xf241b44127824e 0x11dc18a8c2300aa 0x19ec41f884111c2)) (q (w 0x16c41ee863b0cc2 0x2e3c03040558b2a 0x133c355805500e6 0xf7412a8197156e) (w 0x2fc05581cf0562 0x181c5e481d080ab 0x9545a380f5063a 0x265c21a844707ba))) (q (q (w 0x674111873280c3 0x104440487b504aa 0x8343e5881501aa 0x50c220821080e7) (w 0x11fc0d440ab82d6 0x1cc05587b4817f 0x1f7c407820d0ff2 0xc0c2c388c88157)) (q (w 0x2f4216862d0dae 0x10443da82ed008e 0x153405588090b12 0x1fe4039820d0562) (w 0x78c0914047902a 0x724039c57b03fe 0x50e0a4858b0157 0x1f2c06a81030832)))))) (q (q (q (q (q (w 0x14d20acc04707ce 0xf640fe818d083e 0x170c36b81910dea 0x265c08a8733085a) (w 0x72405b854d0416 0xf9c0ac81570b12 0x11e40a8047041a 0x15040abc1950e71)) (q (w 0x8643e887bb0afa 0x56602388191062 0x382086c0f50219 0x1bb423e808d02b6) (w 0x63602386f70df6 0x6f42d4837d0371 0x11f43ea89810cd2 0x4a60bf81288323))) (q (q (w 0x7f40c880770f9a 0x4340268053031a 0x11c0ac83490392 0x4a40cc86ea821b) (w 0x1f043db87ad08fa 0x214a086c10d008e 0x1cd4029816908fa 0x5a4087417f8dc6)) (q (w 0x1f4c376847d00a6 0x5fc11180470f9a 0xd2407a80af063a 0x4a439f410f808e) (w 0x2b5c3e741698446 0xb94117851b0bca 0x21c403e81bd0d3e 0x1bc23689810cca)))) (q (q (q (w 0x1f5c396847d0faa 0x3d41a481690f9a 0x27c08781fd008e 0x654395406f815e) (w 0x1bc3e087ad021f 0x4360ac810d015e 0x5662be858b0fad 0x1f240b4c41901a9)) (q (w 0x63607a885c82ff 0x1f042b5851303e1 0xb940238159031a 0x55e0ab88308323) (w 0x55c037810f0f81 0xc440ad8191015e 0x43414f81490632 0x584047410d82b2))) (q (q (w 0x3840df866910e2 0x3d40378981081e 0x1eb423e834904aa 0x4343e687d10fa6) (w 0x257a037c159008e 0x18f43dc83690a1a 0x159c49c867d09d2 0x23e0b08053079e)) (q (w 0x3d402681bd0585 0x20404e81d304aa 0x52441e80250f86 0x5643ec80470392) (w 0x1be081817f00de 0x215c08e83f70b71 0x3c1b1408188fa 0x4b4082400f80de))))) (q (q (q (q (w 0x11c2ab81031032 0x386172857280df 0x2f92082c4590502 0xaf418c831101fa) (w 0x1b1c49f40fd853e 0x3d42ab808101f6 0x3ec111873481f7 0x1bc07e8105015e)) (q (w 0x1be0a4831d008e 0x124c36082230e55 0x11c2a6806f0f6e 0x187436e801a80df) (w 0x19844b185c10c0e 0x3d43ea80810cd2 0x11f41a4801b9712 0x1f343e887d30f5a))) (q (q (w 0xc74023854d00de 0x88c3a0406f801e 0x11c41087c30886 0x1be037800f0fb2) (w 0x1eb42a6847d0035 0x1f443e987c50692 0x162c3e680470fb2 0x2e7a00dc00f00de)) (q (w 0x52407e81050446 0x10443d98807008e 0x1f22037c58901aa 0x6c2c4806f176e) (w 0x1062007c1c9001e 0xf9c08180d50156 0x6fc04c401b8292 0x198419782a90576)))) (q (q (q (w 0x1efc2c9886d12fe 0xcc1a48757127a 0x9540cb80f5016e 0x1f4c3e887c507ba) (w 0x3c00d80470f5a 0x1f3420287ac8037 0x3c00d85890b16 0xf4c192400f808e)) (q (w 0x2403e80590a4a 0xd6421b821700fe 0x11d403b846d03fa 0x103c08b87350dee) (w 0x7241a48877097a 0x206c40c85c901ea 0x258c30e86df08de 0x3c0238b6d0c36))) (q (q (w 0x258c36f846f0ff6 0x3c5b6861b0c3a 0x4ec415401b808e 0xab41458ad7000a) (w 0x23bc42d88570c62 0x6342e185c10b92 0x1d040b58b1108da 0x95441e88391042)) (q (w 0x11c07a883310ee 0x138c3034005801e 0x2b5c41584e91822 0x2fc428c83070a16) (w 0x4bc2fb859d0d66 0x5ac2368235034e 0x20f441c88210e82 0x3d443b834904aa))))))))) (q (q (q (q (q (q (q (q (w 0x28c059800f008e 0x20cc18e8807000a 0x2c0410d40058036 0x20841a4804b02d6) (w 0x3d418e88331072 0x1400780470097 0xab409540058036 0x170430381f30222)) (q (w 0x11f40b583830c56 0x17c02c81308037 0x6c172814d02a6 0x3ac375817300fa) (w 0x5ac0a38199019a 0x284395834908fa 0x11c3de87b70f76 0x80c10a800f063a))) (q (q (w 0x1a3407683088037 0x12ac27481e90c56 0x17c56b87b880bf 0x2fc40e180351496) (w 0x28c1c5859d0bd2 0x85c10a801b0166 0xfbc050872b08da 0x5ac3de87bb063a)) (q (w 0x11c3db847d001e 0x143d987c10f86 0x11f403c80508037 0x1ef43dd8047063a) (w 0x1f0c00782b102d6 0x1600287b70036 0xd7a00dc4610ad1 0x6c10c8ad710ee)))) (q (q (q (w 0x3d400780b10a1a 0x2f430a401b808e 0xd61588b6d0a9a 0x56c0b387630df9) (w 0x118c1fd809f0502 0xd441988770e82 0xac402380f50822 0x45c4034035801e)) (q (w 0xd43ff880110ee 0x123c007801b00ee 0x6e02380f5000a 0x5dc09a84c301a5) (w 0x1b4308403588c6 0x12840c084750dd6 0x1d0a02fc0af0952 0xbbc17485c301d2))) (q (q (w 0x25ac49585a30da2 0x26a036c0af0562 0x2c1ea80090912 0x10b41fd84c300be) (w 0x21dc07780f300da 0x1ef418e81030692 0x1dc3dd80350e56 0x3c023848f0982)) (q (w 0x1cac0af84110f86 0x6c3d98411006a 0x182002c00f000a 0x49c40d85e1022e) (w 0x73c01483e70f6e 0x2e023800f0066 0x6e01982b11151 0x1b5c08889110475))))) (q (q (q (q (w 0xf7408a85c30cc2 0x10d4223854d016e 0x1baa014c033132e 0x76c0b38475030e) (w 0x1eec3de81150052 0x10b422384350036 0x2dc1ee854d132e 0x3c02380330562)) (q (w 0x2e002800b063a 0x2c3e184ad0065 0x16002800f008e 0x2e3e082d300ed) (w 0x20643dd812d022d 0x16240058103105a 0x11c00780050afa 0xa607a870c8037))) (q (q (w 0x1edc1a481a500a1 0x2c18e80290f7a 0x11c002857d0b12 0x1eda00dc01b001e) (w 0x5ac0af881b022e 0x15f4007800b0036 0x2e02380050b12 0x2c4d4804b0f85)) (q (w 0x11c0028589001e 0x44c5208008800b 0x2620880650eca 0xcc03b84c10f65) (w 0x5dc004400b8f6e 0x11dc03c400f8b12 0x1eec02487388037 0x83c41987ff002a)))) (q (q (q (w 0x14102831d105a 0xa6153854a802b 0xd635a80e11285 0x88c37f802903de) (w 0x152c20a870b0292 0x14102847d0392 0x127c0ad80ca808f 0x105406b872d0d6a)) (q (w 0x11f42c581590e16 0x7a2025c005040a 0x226433c8383050a 0x56c37083cf0ace) (w 0x11f41a4808d0252 0x1c240f782230dfe 0x52411186ff006a 0x10540fa870b09d2))) (q (q (w 0x11f4025854b008e 0x540e4820103d6 0x252201ac005040a 0x11e12a826b0c96) (w 0x1cbc2ce85010459 0x13a4023829f17e2 0x11b456b87170956 0x11a437f871b063a)) (q (w 0x11a025c0050392 0x1a34025871f0562 0xe0c07b80f90c0e 0xbb41d881dd0092) (w 0x1c84384847d04aa 0x72418e84690e36 0x141028035002a 0x35c024873e8097)))))) (q (q (q (q (q (w 0x1c7c41a84150f82 0x14102831d1352 0x181c02340518afa 0xec41c180f701f2) (w 0x11f406d82b105da 0x11e00282050692 0x11c38481710e55 0x8141a4847d01b6)) (q (w 0x4e4504405f800a 0x1d040b180db0a02 0x1054008816d079e 0x1f0c41c802503c2) (w 0x72418e805f0e42 0xd402580510692 0x460028205002a 0x1740fe80d90139))) (q (q (w 0x16ac10e86f300c6 0x1cc459588050cf2 0x124023838301d6 0x1ecc23e82ed0762) (w 0x4440388010e22 0x81418e8015006a 0x2c2008c1c9000a 0x1bfc05380770e46)) (q (w 0x1c24004800f02b6 0x35438d870b0e42 0x3420885890192 0x1c42004c011000a) (w 0x4400680090192 0x1540a04009800a 0x7ac41988390692 0x37c019843d063a)))) (q (q (q (w 0x460048005040a 0x11ec34c863f0335 0x290c329865908ee 0x7d41a484e91312) (w 0x10f41ee831d041e 0x8840db40158066 0x1b7407f8b8d0aba 0x19844b1886112e6)) (q (w 0xf740f589db0a9a 0x141028033087a 0x11f400a40358012 0xd2401a84af1486) (w 0x814019843d041e 0x1eea00ac009000a 0x63c3e140358022 0x5410280350692))) (q (q (w 0x4600480050022 0x1624385814900e5 0x4400680c90392 0x3c43904015800a) (w 0x34064871b063a 0x81400480150022 0x340648709000a 0x5ba002c0050022)) (q (w 0x74a004c31d02c2 0x460de86fd03fa 0x72a00ac3d50149 0x37c3e4403596be) (w 0x12626d8a70808f 0x8e2025c0050109 0x12c01e4051800a 0x914033403d800a))))) (q (q (q (q (w 0x5240e9809d0082 0x12e00280bb02fa 0x80c0e380590265 0x100c41e4055800a) (w 0x1f5a02cc0771062 0x8343e080590096 0xa201ec03d0e3e 0xa601e817d0afa)) (q (w 0x24201ec0050a61 0xd5c493404b800a 0x6d4020803a80b3 0x1060a4809d03a6) (w 0x1405d804b02fa 0x21e415f81d880bb 0x2244ad8679128a 0x153423e80bf034a))) (q (q (w 0x17e22281610692 0x10c27d852b0245 0x15c2a580670996 0xa42ab80bb02fa) (w 0x19617e8061800a 0x2aa426e80e313a9 0x216c45c87e900ea 0x5ec181862b0c62)) (q (w 0x203c40a854d05da 0x1405d816b0052 0x2ec0be8277053e 0x104440487b5063a) (w 0x196002820500ca 0x15c1868071000d 0x1a036c0050a96 0x7603881cd003a)))) (q (q (q (w 0x5f402580410f95 0x10603280050176 0x1b8402ac05501c9 0x11f406380b90dfe) (w 0x6d4025803b05da 0x5f405d8277053e 0x104400680510e32 0x1043848721000a)) (q (w 0x19617e806100a2 0x1440d680550279 0x6d405d804b0076 0x16202ac00502fa) (w 0x3d417681e51836 0x33c101800680df 0xe02038c00501ca 0x48c11881fd134e))) (q (q (w 0x2084038874109f6 0x104413b80290aae 0x12c01d82fd00c2 0x140be81b50176) (w 0xa7c020806f00e7 0x9dc208805500ca 0x5f417e80610176 0x1c43954055800a)) (q (w 0x1cc1a4847d01b6 0xec02a87bb0f6e 0x12c13b81b50822 0xa405d817d00c2) (w 0x15600282fd0082 0x154028805d0e15 0x2044f1872c80a3 0xec13b847d00e2))))))) (q (q (q (q (q (q (w 0x6d43e880610fb2 0xa405d805d0096 0x10402880f500aa 0x182014c00509d6) (w 0x2ec025803b00da 0x106002817d036a 0x104401d801d0f99 0x1040258277036a)) (q (w 0xa400280bb02fa 0x1743d6401d80aa 0x11c200ec055003a 0xb2014c161088a) (w 0x140be80bb003a 0x1c4c07387ca803b 0xcc106402d800a 0x12e00280568083))) (q (q (w 0x14f2028c00500cd 0x140214055800a 0x15e002808a8087 0x30202ec0050129) (w 0x140624061800a 0x19e00280d080cb 0x8a2036c00501b9 0x14083406f800a)) (q (w 0x1ce002811a80e3 0x53a03cc0050295 0x140a8407d800a 0x20600281ba80ff) (w 0x9ba042c00503bd 0x140f64089800a 0x24600281f88117 0xbe204ac00504ad)))) (q (q (q (w 0x141304099800a 0xae002802a8137 0x48204ec00502a9 0x1403d40a1800a) (w 0x28e00281f680f7 0x9e2052c00503f5 0x1403440a7800a 0x116002804480d3)) (q (w 0x1a043c005010d 0x17343524005800a 0xa2414d8509012e 0x8ac12d82a51216) (w 0x1b1c30e819f0e92 0x198449881bf0c56 0x24f43f683570cd2 0x3d42a682ed0692))) (q (q (w 0x1cf4240812507ba 0x175404b8b68800f 0xdd412d82a50496 0x6bc31340ab91be) (w 0x22e400485ef015a 0x19401d40098fd2 0x1a4028405d80ba 0x1714004406580ca)) (q (w 0x18ac317863110b6 0xec1e28a508013 0x27c02b80610ae2 0x7f40318179023e) (w 0x5d40f8830e80af 0x18602281490146 0xf2022c0450245 0x1ac011403d80c2))))) (q (q (q (q (w 0x116c03a4023857e 0x216c05540619512 0x25f4315862d0a0a 0x7541ba82270606) (w 0xa7c02a406180c2 0x8342a6816b02f6 0x1ae01b871305da 0x11e423f84e900c1)) (q (w 0x1f7c09b804300d6 0x8342a6816b101e 0xbb4405880d0956 0x18600e80370e26) (w 0xbb4030804f0ff1 0x1c4c0b5880f0fbe 0x74405820d006e 0x1ed201bc7cb0f6a))) (q (q (w 0x25ac36886330072 0x8343998623088a 0x4a01bc0370f96 0x23240bd86d70ab6) (w 0x2aa009c2ed0a9a 0x18f434e8603068e 0x1b5c36c861d10c2 0x10d422382970dbe)) (q (w 0x754176832d0956 0x184201cc54d09d2 0x1fa40c481af016a 0x18542e186d7129e) (w 0xad403c85f50c5a 0x15344f4829f054a 0x2022027c2ed065a 0x10c5504037806e)))) (q (q (q (w 0x17d41248a2080c3 0xaac19885cb00aa 0x1dfc342829f057e 0xf3c029849d0306) (w 0x11140b0809d0dea 0x1ed401e81d50e66 0x13a42c580d50832 0xdc17e802d0106)) (q (w 0x1534407880d0fbe 0x74405820d1012 0x1f403681d2805b 0x7f41ac89f91336) (w 0x10b41e286e10ada 0x19e424c849b043a 0x19438c81ad0706 0x15f4044846905da))) (q (q (w 0x244016847d0392 0x20c201bc09b003a 0x4fa035c7d70806 0x26f439c882d0012) (w 0x224201844d05da 0xb407a831d08fa 0xdc03580911382 0x1f42b64009805a)) (q (w 0x10b41e289f9002e 0x126424d81fd00c6 0x125c10e81650186 0x1c441c180a50cf2) (w 0x2cac20182ed0392 0x2410387ff0f92 0x26016804108fa 0x7242be84690e11)))))) (q (q (q (q (q (w 0x1b6a00bc7b30136 0x17940e2869f0a76 0x1bac0fe89f90a36 0xd24210808f078a) (w 0x1ee439584ab09d2 0x2444e087bb063a 0xb423e81c90f82 0x1040048017003a)) (q (w 0x2602080090f66 0x5e00e806500c1 0xde22280990dfd 0x218404a8af30dfd) (w 0xb423e88c90dae 0x7400b803700ca 0x1c5c33b8718806f 0x11f44648037082a))) (q (q (w 0x2a8201bc01d005a 0x105403d808100d2 0x2400e80370e16 0x9fc12e8544806f) (w 0x1b7454486ef108e 0x19944b1884f0c7e 0x84c3ea81c10cc2 0x12ac27483491502)) (q (w 0xc6c3e787d30fa2 0xb423e803701ea 0x7418e80090a9a 0x92c2ea8096806f) (w 0x28cc2078375054a 0xd2440e86030a3a 0x1ff440084e909e6 0x22e41c780df0ffe)))) (q (q (q (w 0x1b6436e88611262 0x11f4464829d0dae 0x11c00e831d0a9a 0xde0048037005a) (w 0x80c274843b09e5 0x1fc03887b90a8e 0x7242ab87bb002e 0x12dc00bc01d0086)) (q (w 0xb43d6854d08fa 0x1eea021c0370012 0x11f400e87b91486 0x10c01687b3087a) (w 0xbea004c009006e 0x226c2388293057e 0xccc57588670fba 0x153423e8161088a))) (q (q (w 0x1264216808a806f 0xc4417283830cf2 0x1bc046802b02b6 0xbf42c5820f08fa) (w 0xe740f180448057 0x13cc28d81490392 0x83c274802b0136 0x742c582fd03ea)) (q (w 0x22c1fa80548057 0x11606a804380de 0x58404e8b511131 0x10c418873f0692) (w 0x11f42c580d5007a 0x255a023c02b01ea 0x6ac10340618316 0xb404180470832))))) (q (q (q (q (w 0xd2401440478012 0xa600e88230e6e 0x12ac27480611501 0x1ce2030c01d0692) (w 0xa4030882d006e 0x162c0a481c9007a 0xac07a855708fa 0x20c0238169063a)) (q (w 0x1f02014c02d0012 0x1043d980d50086 0x17a01bc0290012 0x13a4395895b058e) (w 0x5c18e87b90956 0xac00e847d0f76 0x5c0418168802f 0xb40048029006e))) (q (q (w 0x6fc35d81448013 0x46402c884d0b82 0x3d41a484e906ae 0x1f8c006881705da) (w 0x6b439a88191036 0xb42be80850006 0x1edc00e8009103e 0x1143e640038012)) (q (w 0xe004881f0006 0x21e41ab80490519 0x2400680f510b6 0x15200bc2ed005a) (w 0xc0c085829f013e 0xbb4016800d01ea 0x2142014c0090f9a 0x72c2748a8903aa)))) (q (q (q (w 0x206c3f1802902be 0x120c40b84ab07ce 0xb4006873d0902 0x1a342e086c70c56) (w 0x243e68819002e 0x1edc00e80030a9a 0x62c29340178012 0x13a41a48699142e)) (q (w 0x9641ff4029803a 0xf1419380710a6e 0x4241b6836b013e 0x14c01485c10c72) (w 0x1cd404e86f702ba 0x3d40a481c9007a 0x162c0018557001a 0x2064274802d0692))) (q (q (w 0x7400b8009102e 0x2062001c0090f6e 0x205c00680f50002 0xb400480030ff6) (w 0xe00487b7003a 0x1482004c01d1015 0x7400188290982 0x5e0a187ce801b)) (q (w 0x7400180c90e2d 0xae10480028053 0x1f9c01580070ff9 0x240148823104a) (w 0x743dc801d001a 0x1e00e8003002e 0x262ae86910325 0xc247801900ed)))))))) (q (q (q (q (q (w 0xf640fe8536801b 0x13c28081670dea 0x123c0e480390012 0x7542c4880f0fbe) (w 0xc3da80070a9a 0x3c3fc81430f96 0x814406800d026e 0x2c343fc40098006)) (q (w 0x50c20887cb0c46 0xc3da8589030a 0x81400680090e66 0x26003880d09d2) (w 0xd5c14684db1185 0x24a006c85b10f2 0x2401980070026 0x28c43158a84801f))) (q (q (w 0x1204428897d152a 0xbb41ee84ab001e 0x24019854d03aa 0x211a007c00709d2) (w 0x52009c033141a 0x10b40d984a5026a 0x4c23a88510e96 0x75412f800f02b6)) (q (w 0x50c38582ed03ce 0xcc1ee84e90a9a 0x1c6c38887090692 0x32400480070e32) (w 0x162418e81850822 0x2c41b1400f8006 0x2e00e848f0016 0x4e3dd80010f65)))) (q (q (q (w 0x22b436e881108a1 0x1024282866112c6 0xd240d883dd04be 0x1c39e87bb0f66) (w 0x5e2a6831d0012 0x75454488510069 0x13a431586c70d1a 0x3d417684ab001a)) (q (w 0x123c3d987ff1002 0x1c2a6831d0006 0x3600484810906 0x146c4c486d314e1) (w 0x542528979085a 0x1ce40bb813505b2 0x1c07a81250002 0x241ee80030b12))) (q (q (w 0x21cc6064001803a 0xdd407985eb118a 0x4c1a484e90c92 0x97c00087bb0f7a) (w 0x120c240800d07ba 0x614208801708ea 0x3c2c481c9063a 0x24005854d0aae)) (q (w 0x1eb2000c0070006 0x43e887c9007e 0x614208800f0286 0xc2c48009000e) (w 0xe03480268003 0x1e23d834f01b5 0x142c3198a310465 0x13fc011801f0ca6))))) (q (q (q (q (w 0xdd4302859f0152 0x10f41ee80210bb2 0x260b282b70036 0x1984430802f0ca9) (w 0x3e41a881d7081a 0x2e21e83dd0956 0x40b380530755 0xf9c0128080801b)) (q (w 0x284468400f8002 0x1bf437280568027 0x4c3a080070012 0xec018805b000f) (w 0x20e404380a715ee 0x20ac02088330956 0x324410800f100e 0x98a004c01d0002))) (q (q (w 0x18c37e83cf09d2 0x74000882b009a 0x12ac41c80068027 0x104004829f0016) (w 0x68c0d080131056 0x324410800f100e 0x1e00e80011066 0x1c10f81010005)) (q (w 0x201c0d181a10026 0x7244108205001e 0x20cc3e1831d0192 0x12001c0010e42) (w 0x17403980670406 0x20f40e480510096 0x3400840058002 0x3d427483490232)))) (q (q (w 0x20cc18e81c9102a 0x1400187c31056 0x740008807004a 0x400e882a800b) (w 0x20cc01f8814800f 0x43e180070002 0xe0018005000f 0x172002c0010fb2)) (q (w 0x14409181d3038e 0x9400281c90292 0x7aa002c001100e 0x1400380010006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h120 h122 h123 h124 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R Z2169 u122 122),Z3550⟩,⟨(R u79 Z343 79),Z1353,Z2394,Z3762⟩,⟨(R u79 Z543 79),(R (R Z1628 u28 28) u64 64),Z2753,Z3920⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),(R u124 Z3303 124),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4140 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u37 Z2290 37),Z3593⟩,⟨Z460,Z1501,Z2482,Z3791⟩,⟨Z613,(R u37 (R u1 Z1678 1) 37),(R Z2829 u56 56),(R Z3939 u127 127)⟩,⟨Z883,(R u101 Z1937 101),Z3328,Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1217 120),Z2343,Z3658⟩,⟨Z480,Z1524,Z2579,Z3861⟩,⟨Z694,(R Z1761 u100 100),(R u57 Z2927 57),(R Z3960 u127 127)⟩,⟨Z956,(R u101 Z1999 101),Z3432,(R Z4063 u91 91)⟩⟩,⟨⟨Z181,Z1288,Z2367,Z3718⟩,⟨Z503,Z1546,(R Z2618 u59 59),Z3895⟩,⟨Z790,(R u36 Z1830 36),(R (R Z3181 u58 58) u64 64),Z4000⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),Z3488,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3564⟩,⟨Z401,(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3773⟩,⟨(R Z587 u44 44),(R (R Z1632 u28 28) u64 64),(R Z2776 u56 56),(R Z3924 u91 91)⟩,⟨Z816,Z1905,(R u124 (R u120 Z3307 120) 124),(R (R Z4027 u20 20) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u101 Z2317 101),Z3613⟩,⟨Z466,Z1507,Z2487,Z3816⟩,⟨(R Z617 u92 92),(R u36 Z1723 36),(R u120 Z2898 120),Z3944⟩,⟨(R Z906 u20 20),(R u37 Z1959 37),Z3339,Z4048⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2347,Z3665⟩,⟨Z488,Z1532,(R (R Z2588 u113 113) u122 122),Z3874⟩,⟨Z719,(R u36 Z1773 36),(R u124 (R u123 Z3086 123) 124),Z3984⟩,⟨(R (R Z984 u91 91) u115 115),(R u36 Z2022 36),Z3437,Z4068⟩⟩,⟨⟨Z258,(R (R Z1310 u28 28) u58 58),Z2372,Z3724⟩,⟨Z510,Z1557,(R u36 Z2650 36),Z3901⟩,⟨Z795,(R (R u36 Z1840 36) u44 44),(R (R Z3205 u122 122) u125 125),(R Z4004 u115 115)⟩,⟨(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),Z3500,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4128 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),(R u124 Z2261 124),Z3570⟩,⟨(R u1 Z408 1),Z1447,Z2437,Z3778⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1654 u92 92),(R u120 Z2793 120),Z3929⟩,⟨Z822,(R u37 Z1909 37),Z3317,(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4152 u115 115),Z88,Z88⟩,Z1182,Z2332,Z3618⟩,⟨Z472,Z1513,Z2548,Z3824⟩,⟨(R u79 Z645 79),(R u36 Z1728 36),(R u120 Z2908 120),Z3950⟩,⟨Z924,(R u37 Z1970 37),Z3352,(R Z4052 u91 91)⟩⟩,⟨⟨(R u36 Z156 36),(R u120 Z1227 120),Z2353,Z3684⟩,⟨Z495,Z1538,(R Z2593 u122 122),Z3879⟩,⟨(R u79 Z765 79),Z1785,(R u57 Z3112 57),Z3988⟩,⟨Z1031,(R u120 Z2045 120),Z3446,(R Z4072 u115 115)⟩⟩,⟨⟨Z288,(R (R Z1314 u28 28) u58 58),Z2376,Z3746⟩,⟨Z520,Z1566,(R u124 (R u120 Z2691 120) 124),Z3905⟩,⟨(R u79 Z804 79),(R u37 Z1873 37),(R Z3210 u122 122),Z4014⟩,⟨(R u85 Z1069 85),(R (R Z2143 u44 44) u58 58),Z3517,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4134 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),(R (R Z2271 u100 100) u107 107),Z3577⟩,⟨Z429,(R u21 Z1467 21),(R (R Z2458 u44 44) u64 64),Z3784⟩,⟨Z604,(R Z1658 u92 92),Z2804,(R Z3933 u115 115)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z3322,Z4037⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4160 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,Z2339,Z3652⟩,⟨Z476,Z1517,(R Z2563 u58 58),Z3835⟩,⟨Z675,Z1755,(R u57 Z2923 57),(R Z3954 u115 115)⟩,⟨Z932,(R u101 Z1986 101),Z3415,(R Z4057 u91 91)⟩⟩,⟨⟨Z173,(R u57 Z1245 57),Z2361,Z3712⟩,⟨Z499,Z1542,Z2607,Z3883⟩,⟨(R u79 Z775 79),(R u36 Z1822 36),Z3166,Z3996⟩,⟨(R Z1040 u92 92),(R u120 Z2057 120),Z3454,(R Z4078 u127 127)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2385,Z3758⟩,⟨Z532,(R u79 Z1582 79),(R u37 (R u21 Z2719 21) 37),Z3910⟩,⟨(R u79 Z808 79),(R u101 Z1890 101),(R (R Z3236 u59 59) u64 64),(R (R Z4018 u20 20) u91 91)⟩,⟨(R u21 Z1078 21),(R (R Z2164 u105 105) u122 122),Z3524,(R Z4114 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),Z2181,Z3559⟩,⟨(R Z349 u69 69),Z1355,Z2399,Z3763⟩,⟨Z565,(R (R Z1629 u28 28) u64 64),Z2770,Z3921⟩,⟨(R u79 Z813 79),(R u101 Z1896 101),(R u120 Z3304 120),(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4141 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u37 Z2296 37),Z3602⟩,⟨Z462,Z1503,Z2484,Z3792⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1692 65) 101),(R Z2830 u56 56),Z3941⟩,⟨Z901,(R u101 Z1939 101),Z3331,(R Z4043 u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),Z2344,Z3660⟩,⟨Z481,Z1527,Z2580,Z3866⟩,⟨Z697,(R Z1762 u100 100),(R u57 Z2928 57),(R Z3981 u20 20)⟩,⟨(R Z957 u20 20),Z2009,Z3433,(R (R Z4064 u91 91) u127 127)⟩⟩,⟨⟨Z184,Z1294,Z2368,Z3719⟩,⟨Z504,Z1550,(R Z2619 u59 59),Z3896⟩,⟨Z792,(R u36 Z1834 36),(R Z3183 u58 58),Z4001⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),Z3491,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4125 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3566⟩,⟨Z403,(R (R Z1365 u28 28) u59 59),(R u79 Z2417 79),Z3774⟩,⟨(R (R Z588 u28 28) u44 44),Z1646,(R Z2777 u56 56),Z3925⟩,⟨Z817,(R u37 Z1906 37),(R u124 (R u120 Z3308 120) 124),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R (R Z2325 u105 105) u125 125),Z3614⟩,⟨Z469,Z1510,(R u57 Z2490 57),Z3817⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1724 36),(R u120 Z2900 120),(R Z3945 u91 91)⟩,⟨Z920,(R u37 Z1960 37),Z3341,(R Z4049 u127 127)⟩⟩,⟨⟨Z139,(R u120 Z1223 120),Z2348,Z3666⟩,⟨Z489,Z1533,(R (R Z2589 u113 113) u122 122),Z3875⟩,⟨Z720,(R u36 Z1774 36),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z3985 u91 91)⟩,⟨(R (R Z988 u91 91) u115 115),(R u36 Z2024 36),Z3439,(R Z4069 u107 107)⟩⟩,⟨⟨Z261,(R (R Z1311 u28 28) u58 58),Z2373,Z3735⟩,⟨Z512,Z1558,(R u124 (R u120 Z2684 120) 124),(R Z3902 u91 91)⟩,⟨Z796,(R (R u36 Z1842 36) u44 44),(R (R Z3206 u122 122) u125 125),Z4006⟩,⟨(R u85 Z1065 85),(R (R Z2140 u44 44) u58 58),Z3501,(R Z4089 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4131 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),Z2262,Z3572⟩,⟨(R u1 Z411 1),(R u21 Z1449 21),Z2439,Z3780⟩,⟨Z592,(R Z1655 u92 92),(R u120 Z2794 120),(R Z3930 u107 107)⟩,⟨Z830,(R u37 Z1910 37),Z3318,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4153 u115 115) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,Z2333,Z3619⟩,⟨Z473,Z1514,Z2553,Z3825⟩,⟨(R u79 Z647 79),Z1729,(R u120 Z2909 120),(R Z3951 u107 107)⟩,⟨Z925,(R u37 Z1972 37),Z3385,(R Z4054 u91 91)⟩⟩,⟨⟨(R u36 Z159 36),(R u120 Z1228 120),Z2354,Z3707⟩,⟨Z496,Z1539,Z2600,Z3880⟩,⟨(R u79 Z771 79),(R (R Z1814 u100 100) u115 115),(R u57 Z3117 57),Z3990⟩,⟨(R Z1037 u92 92),(R u120 Z2047 120),Z3447,Z4073⟩⟩,⟨⟨Z290,Z1331,Z2379,Z3752⟩,⟨Z521,Z1571,Z2700,Z3907⟩,⟨(R u79 Z805 79),(R u37 Z1875 37),(R (R Z3232 u59 59) u64 64),(R Z4015 u127 127)⟩,⟨(R u85 Z1073 85),Z2154,Z3519,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u37 Z2278 37),Z3578⟩,⟨(R u65 Z437 65),Z1470,(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨Z606,(R u37 (R u1 Z1666 1) 37),Z2806,Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),Z3323,Z4039⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4161 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2340,Z3653⟩,⟨Z477,Z1518,(R Z2565 u58 58),Z3840⟩,⟨Z677,Z1756,(R u57 Z2924 57),Z3955⟩,⟨Z934,(R u101 Z1987 101),Z3417,(R (R Z4058 u91 91) u115 115)⟩⟩,⟨⟨Z175,(R u57 Z1248 57),Z2362,Z3713⟩,⟨Z500,Z1543,Z2613,Z3884⟩,⟨Z777,(R u36 Z1824 36),Z3178,(R Z3997 u107 107)⟩,⟨(R Z1041 u92 92),(R Z2059 u100 100),Z3456,Z4081⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1339 u89 89) u122 122),Z2387,Z3759⟩,⟨(R Z533 u15 15),(R u79 Z1587 79),(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R u79 Z809 79),(R u101 Z1891 101),(R Z3237 u59 59),(R Z4019 u20 20)⟩,⟨(R u21 Z1079 21),(R (R Z2166 u105 105) u122 122),Z3525,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2183,Z3560⟩,⟨Z370,Z1358,(R Z2404 u15 15),Z3764⟩,⟨Z566,(R Z1630 u64 64),Z2771,(R Z3922 u20 20)⟩,⟨Z814,(R u101 Z1898 101),(R u120 Z3305 120),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2299,Z3610⟩,⟨Z463,Z1504,Z2485,Z3810⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z3942⟩,⟨Z903,(R u101 Z1940 101),Z3333,Z4044⟩⟩,⟨⟨(R u65 Z127 65),Z1219,Z2345,Z3661⟩,⟨Z484,Z1529,Z2583,Z3868⟩,⟨Z713,(R u36 Z1770 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3982 u20 20)⟩,⟨(R Z959 u20 20),Z2011,Z3434,Z4065⟩⟩,⟨⟨(R Z189 u100 100),Z1296,Z2370,Z3721⟩,⟨Z505,Z1553,(R Z2620 u59 59),Z3899⟩,⟨Z793,(R u36 Z1837 36),(R (R Z3184 u58 58) u64 64),Z4002⟩,⟨(R u85 Z1061 85),(R u57 Z2080 57),Z3495,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u107 107) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3568⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),(R (R Z2429 u107 107) u127 127),Z3775⟩,⟨(R (R Z589 u28 28) u44 44),Z1647,(R u120 Z2790 120),Z3926⟩,⟨Z818,(R u37 Z1907 37),(R u124 Z3309 124),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2329,Z3615⟩,⟨Z470,Z1511,Z2511,Z3820⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z1726 36),(R u120 Z2906 120),Z3946⟩,⟨Z922,(R u37 Z1961 37),Z3345,(R Z4050 u91 91)⟩⟩,⟨⟨Z141,Z1225,Z2349,Z3668⟩,⟨Z491,Z1536,(R (R Z2591 u113 113) u122 122),Z3876⟩,⟨Z723,(R u36 Z1775 36),(R u57 Z3106 57),(R Z3986 u91 91)⟩,⟨Z1018,Z2026,Z3441,Z4070⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),Z2374,Z3739⟩,⟨Z515,Z1560,(R u120 Z2686 120),Z3903⟩,⟨Z797,(R (R u36 Z1843 36) u44 44),(R (R Z3207 u122 122) u125 125),Z4007⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3505,(R Z4090 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4132 u107 107) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u124 Z2265 124),Z3574⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),(R (R Z2456 u44 44) u64 64),Z3782⟩,⟨Z593,Z1656,Z2796,Z3931⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3319,Z4035⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,Z2335,Z3620⟩,⟨Z474,Z1515,Z2560,Z3830⟩,⟨(R u79 Z648 79),Z1732,(R u120 Z2910 120),Z3952⟩,⟨Z929,Z1983,Z3403,(R (R Z4055 u91 91) u107 107)⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1239 57),Z2356,Z3708⟩,⟨Z497,Z1540,Z2601,Z3881⟩,⟨(R u79 Z772 79),(R (R (R Z1815 u100 100) u107 107) u115 115),(R u57 Z3118 57),Z3991⟩,⟨Z1038,(R u120 Z2051 120),Z3449,Z4074⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2382,Z3756⟩,⟨Z522,(R Z1574 u15 15),(R u37 (R u21 Z2710 21) 37),(R Z3908 u107 107)⟩,⟨(R u79 Z806 79),(R u37 (R Z1888 u5 5) 37),(R (R Z3233 u59 59) u64 64),(R Z4016 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2156,Z3521,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u37 Z2285 37),Z3579⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1475 85),(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨Z609,(R u37 (R u1 Z1672 1) 37),Z2823,Z3935⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3325,(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z113,(R Z4167 u127 127),Z113,Z113⟩,(R u120 Z1215 120),Z2341,Z3654⟩,⟨Z478,Z1519,(R Z2566 u58 58),Z3841⟩,⟨Z684,Z1758,(R u57 Z2925 57),Z3956⟩,⟨Z936,(R u101 Z1997 101),Z3424,(R Z4059 u91 91)⟩⟩,⟨⟨Z178,(R u57 Z1251 57),Z2365,Z3715⟩,⟨Z501,Z1544,(R Z2615 u59 59),Z3885⟩,⟨Z788,(R u36 Z1825 36),(R (R Z3179 u58 58) u64 64),(R Z3998 u107 107)⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z3458,Z4082⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1340 u92 92) u122 122),Z2388,Z3760⟩,⟨(R Z534 u15 15),Z1606,(R u101 (R u85 Z2736 85) 101),(R Z3917 u127 127)⟩,⟨(R u79 Z810 79),(R u101 Z1892 101),(R u124 (R u120 Z3301 120) 124),(R Z4020 u20 20)⟩,⟨(R u21 Z1080 21),(R (R Z2167 u105 105) u122 122),Z3545,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),Z2188,Z3563⟩,⟨Z372,(R (R Z1363 u28 28) u59 59),(R Z2406 u15 15),Z3769⟩,⟨Z567,(R (R Z1631 u28 28) u64 64),Z2773,Z3923⟩,⟨Z815,(R u101 (R Z1904 u69 69) 101),Z3306,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4143,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R u101 Z2304 101),Z3611⟩,⟨Z465,Z1506,Z2486,Z3813⟩,⟨(R Z616 u92 92),Z1712,(R (R Z2858 u115 115) u127 127),(R Z3943 u20 20)⟩,⟨(R Z904 u20 20),Z1958,Z3337,Z4045⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1221 120),Z2346,Z3663⟩,⟨Z486,Z1530,Z2586,Z3873⟩,⟨Z718,(R u36 Z1771 36),(R u124 (R u123 Z3084 123) 124),Z3983⟩,⟨Z968,(R u36 Z2016 36),Z3436,Z4066⟩⟩,⟨⟨(R Z191 u100 100),Z1305,Z2371,Z3722⟩,⟨Z506,Z1554,Z2647,(R Z3900 u20 20)⟩,⟨Z794,(R (R u36 Z1839 36) u44 44),Z3200,(R Z4003 u115 115)⟩,⟨(R u85 Z1062 85),Z2117,Z3496,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4127 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨Z405,(R Z1367 u59 59),Z2435,Z3776⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1653 u92 92),(R u120 Z2792 120),Z3927⟩,⟨Z819,(R u37 Z1908 37),(R u120 Z3310 120),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4149 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,Z2330,Z3616⟩,⟨Z471,Z1512,Z2541,Z3823⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1727 36),(R u120 Z2907 120),Z3948⟩,⟨Z923,(R u37 Z1969 37),Z3351,(R Z4051 u91 91)⟩⟩,⟨⟨(R u36 Z150 36),(R u120 Z1226 120),Z2351,Z3670⟩,⟨Z492,Z1537,(R (R Z2592 u113 113) u122 122),Z3878⟩,⟨(R u79 Z763 79),Z1782,(R u57 Z3111 57),Z3987⟩,⟨Z1027,(R u36 Z2029 36),Z3443,Z4071⟩⟩,⟨⟨Z287,(R Z1313 u58 58),Z2375,Z3742⟩,⟨Z516,Z1562,(R u124 Z2688 124),Z3904⟩,⟨(R Z799 u15 15),(R (R u36 Z1844 36) u44 44),(R (R Z3209 u122 122) u125 125),Z4013⟩,⟨(R u85 Z1068 85),(R Z2142 u58 58),Z3506,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4133,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1130 21),(R u124 Z2268 124),Z3575⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),(R Z2457 u44 44),Z3783⟩,⟨Z600,(R Z1657 u92 92),Z2797,Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z3321,Z4036⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4159,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1205 u20 20) u56 56),Z2336,Z3632⟩,⟨Z475,Z1516,(R Z2562 u58 58),Z3833⟩,⟨Z671,Z1737,(R u120 Z2911 120),Z3953⟩,⟨Z930,(R u101 Z1985 101),Z3412,(R Z4056 u91 91)⟩⟩,⟨⟨Z172,(R u57 Z1242 57),Z2359,Z3710⟩,⟨Z498,Z1541,Z2604,Z3882⟩,⟨(R u79 Z773 79),(R u36 Z1821 36),Z3158,Z3995⟩,⟨(R Z1039 u92 92),(R u120 Z2053 120),Z3452,Z4077⟩⟩,⟨⟨Z300,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2383,Z3757⟩,⟨Z528,(R Z1577 u15 15),(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨(R u79 Z807 79),(R u101 Z1889 101),(R (R Z3234 u59 59) u64 64),(R Z4017 u20 20)⟩,⟨(R u21 Z1077 21),Z2158,Z3522,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u37 Z2287 37),Z3591⟩,⟨Z459,Z1500,Z2474,Z3789⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1677 1) 37),Z2824,Z3938⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z3327,Z4041⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2342,Z3656⟩,⟨Z479,Z1520,(R Z2567 u58 58),Z3854⟩,⟨Z690,(R Z1760 u100 100),(R u57 Z2926 57),Z3959⟩,⟨Z954,(R u101 Z1998 101),Z3427,(R Z4060 u91 91)⟩⟩,⟨⟨Z179,Z1256,Z2366,Z3716⟩,⟨Z502,Z1545,(R Z2616 u59 59),Z3886⟩,⟨Z789,(R u36 Z1828 36),(R (R Z3180 u58 58) u64 64),Z3999⟩,⟨(R u21 Z1057 21),(R u57 Z2070 57),Z3471,(R Z4083 u107 107)⟩⟩,⟨⟨(R u79 Z335 79),Z1352,Z2390,Z3761⟩,⟨(R u79 Z539 79),Z1609,(R u101 (R u85 Z2742 85) 101),Z3918⟩,⟨(R u79 Z811 79),(R u101 Z1894 101),(R u124 Z3302 124),(R Z4021 u20 20)⟩,⟨(R u21 Z1081 21),(R (R Z2168 u105 105) u122 122),Z3546,(R Z4117 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
