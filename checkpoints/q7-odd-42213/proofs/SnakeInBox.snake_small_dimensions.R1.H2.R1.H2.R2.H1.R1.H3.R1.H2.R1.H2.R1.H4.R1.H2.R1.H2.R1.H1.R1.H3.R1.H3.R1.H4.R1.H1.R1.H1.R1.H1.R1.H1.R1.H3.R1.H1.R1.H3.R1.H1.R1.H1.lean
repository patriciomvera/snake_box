import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9224227824150620029082) (lf 1153061709118423230) (lf 141838207991812)) (node (lf 14161191059) (lf 14631420108) (lf 3539287) (lf 14161191059)) (node (lf 720662262378037388) (lf 69825498701911) (lf 1474612) (lf 720662262378037388)) (node (lf 15906218149) (lf 8389500973) (lf 15906218149) (lf 15906218149))) (node (node (lf 4764803079) (lf 69823216672815) (lf 3293443) (lf 4764803079)) (node (lf 12147957909) (lf 53331750412361) (lf 3219847) (lf 12147957909)) (node (lf 53328528777233) (lf 140202699612375) (lf 2064508) (lf 53328528777233)) (node (lf 3691421747) (lf 139654017433774) (lf 3691421747) (lf 3691421747))) (node (node (lf 22541666230281) (lf 13490495621) (lf 3490077) (lf 22541666230281)) (node (lf 118207768879239) (lf 1728659) (lf 100065759117336) (lf 118207768879239)) (node (lf 1026919682362613892) (lf 140752589553824) (lf 126459138850916) (lf 1026919682362613892)) (node (lf 846776247694688404) (lf 8523849851) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 110511187435657) (lf 127008023044231) (lf 3359031) (lf 110511187435657)) (node (lf 1261025489527685128) (lf 122060220809366) (lf 138548935098396) (lf 1261025489527685128)) (node (lf 101716168335497) (lf 1071983720075411622) (lf 101716168335497) (lf 101716168335497)) (node (lf 136901614297257) (lf 139105067180221) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 872488965) (lf 33538661785629) (lf 141304358969569) (lf 872488965)) (node (lf 7748434236364146507923) (lf 15906513101) (lf 3440993) (lf 7748434236364146507923)) (node (lf 52231030448159) (lf 69825498701855) (lf 139650057355316) (lf 52231030448159)) (node (lf 4228243495) (lf 130307430383788) (lf 4228243495) (lf 4228243495))) (node (node (lf 13355786375) (lf 11732696719070832476190) (lf 3449251) (lf 13355786375)) (node (lf 1237015) (lf 53331750363153) (lf 3441021) (lf 1237015)) (node (lf 88521357598865) (lf 122609976598687) (lf 125357748158536) (lf 88521357598865)) (node (lf 12550856883) (lf 2056419) (lf 12550856883) (lf 12550856883))) (node (node (lf 84122371432583) (lf 47834058006599) (lf 3211559) (lf 84122371432583)) (node (lf 100615985488007) (lf 14161584277) (lf 123155503644696) (lf 100615985488007)) (node (lf 10847144907794660253702) (lf 129757741859012) (lf 138553901154406) (lf 10847144907794660253702)) (node (lf 1396146124410372118) (lf 17114833147) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 112710479126669) (lf 114912455614661) (lf 3522871) (lf 112710479126669)) (node (lf 828750302635262088) (lf 8255135771) (lf 109961766567966) (lf 828750302635262088)) (node (lf 828755251310133384) (lf 843817) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 136901614280857) (lf 140754468831420) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10000343173) (lf 139100905906333) (lf 141304291852512) (lf 10000343173)) (node (lf 29138736029701) (lf 14027448519) (lf 3285391) (lf 29138736029701)) (node (lf 7010483411371519295630) (lf 69825364418591) (lf 126456051843126) (lf 7010483411371519295630)) (node (lf 12819226791) (lf 8523735119) (lf 12819226791) (lf 12819226791))) (node (node (lf 13356032135) (lf 140200551833775) (lf 3178761) (lf 13356032135)) (node (lf 47830836387863) (lf 123709085556937) (lf 3383707) (lf 47830836387863)) (node (lf 10773348923201055662084) (lf 53332690051105) (lf 139651399532616) (lf 10773348923201055662084)) (node (lf 1482805) (lf 1728691) (lf 1482805) (lf 1482805))) (node (node (lf 110511187370119) (lf 12027736546106405347334) (lf 3260715) (lf 110511187370119)) (node (lf 6715326495144419672198) (lf 14094467220) (lf 138548666662936) (lf 6715326495144419672198)) (node (lf 127005875314855) (lf 61029808136231) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717107859607) (lf 17114816699) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 96217938911367) (lf 936859236700815496) (lf 3342663) (lf 96217938911367)) (node (lf 102815008792731) (lf 68725987057755) (lf 138549069316126) (lf 102815008792731)) (node (lf 1532077) (lf 827433) (lf 1532077) (lf 1532077)) (node (lf 1116994424494424216) (lf 1720444884831944766) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 13221798021) (lf 1564735) (lf 3195139) (lf 13221798021)) (node (lf 10268876947) (lf 14966972615) (lf 3424633) (lf 10268876947)) (node (lf 18144022470681) (lf 140202833862871) (lf 1835104) (lf 18144022470681)) (node (lf 8781505959783715618958) (lf 140203773452463) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 40133852209159) (lf 13758963909) (lf 3424537) (lf 40133852209159)) (node (lf 47832447049751) (lf 6107619411) (lf 1179664) (lf 47832447049751)) (node (lf 125906229502117) (lf 1585320401457250336) (lf 136353804124246) (lf 125906229502117)) (node (lf 1387141674136010772) (lf 2097401) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 92919001325701) (lf 127008023060679) (lf 3391797) (lf 92919001325701)) (node (lf 18143619751945) (lf 1540282755446358038) (lf 109961632350236) (lf 18143619751945)) (node (lf 819750800968704134) (lf 130857387704518) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 855785096552431766) (lf 1711436586065690684) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 7674638256168252833928) (lf 181425459019852) (lf 3342667) (lf 7674638256168252833928)) (node (lf 51131384569883) (lf 1826911) (lf 123156577386536) (lf 51131384569883)) (node (lf 7315234853) (lf 8120770601) (lf 7315234853) (lf 7315234853)) (node (lf 12685107355) (lf 141304358887615) (lf 12685107355) (lf 12685107355))))) (node (node (node (node (lf 1106053) (lf 1548349) (lf 1148555359906676926) (lf 1106053)) (node (lf 12013723795) (lf 6241787981) (lf 3318163) (lf 12013723795)) (node (lf 846764701413228692) (lf 53332690001951) (lf 109963242962996) (lf 846764701413228692)) (node (lf 15906349229) (lf 139104127590605) (lf 15906349229) (lf 15906349229))) (node (node (lf 4765048839) (lf 69823216672799) (lf 3326211) (lf 4765048839)) (node (lf 10537312389) (lf 6510223439) (lf 3375485) (lf 10537312389)) (node (lf 53328528744465) (lf 122610245099679) (lf 2080894) (lf 53328528744465)) (node (lf 3959857203) (lf 1007699) (lf 3959857203) (lf 3959857203))) (node (node (lf 40133852274697) (lf 15369609413) (lf 3490079) (lf 40133852274697)) (node (lf 100615985488019) (lf 14698602707) (lf 1245208) (lf 100615985488019)) (node (lf 1026919682631049348) (lf 15504023779) (lf 136354743648356) (lf 1026919682631049348)) (node (lf 1499191) (lf 8389615675) (lf 1499191) (lf 1499191))) (node (node (lf 110512261243017) (lf 963883583378350214) (lf 3408183) (lf 110512261243017)) (node (lf 1261025489527668744) (lf 118211594469526) (lf 92369580261406) (lf 1261025489527668744)) (node (lf 101716705222821) (lf 843877) (lf 101716705222821) (lf 101716705222821)) (node (lf 136901614297241) (lf 140754468946156) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1409359877) (lf 68723570810925) (lf 141304224751841) (lf 1409359877)) (node (lf 1220629) (lf 15906480325) (lf 3490145) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 69825364451415) (lf 1490998) (lf 86441664369572614550798358)) (node (lf 7449468967) (lf 138554371571884) (lf 7449468967) (lf 7449468967))) (node (node (lf 13355835527) (lf 105015911309471) (lf 3514795) (lf 13355835527)) (node (lf 30238247673875) (lf 6510223377) (lf 3506557) (lf 30238247673875)) (node (lf 1351717) (lf 140202699579551) (lf 126457259802696) (lf 1351717)) (node (lf 12282388627) (lf 2056403) (lf 12282388627) (lf 12282388627))) (node (node (lf 92918464454791) (lf 47833655336967) (lf 3309863) (lf 92918464454791)) (node (lf 118208171532423) (lf 1720516) (lf 125354526933016) (lf 118208171532423)) (node (lf 96218610196615) (lf 129757741858980) (lf 139653412798566) (lf 96218610196615)) (node (lf 101717107957927) (lf 16980599003) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 87420906365063) (lf 110514274869385) (lf 3211583) (lf 87420906365063)) (node (lf 17044376608787) (lf 16846151899) (lf 117658348077086) (lf 17044376608787)) (node (lf 828759099802173576) (lf 8121016393) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 136901614182553) (lf 2089087) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13221568645) (lf 851282596235411612) (lf 141304157634784) (lf 13221568645)) (node (lf 29139004465157) (lf 14966989007) (lf 3252619) (lf 29139004465157)) (node (lf 8191210140627843104918) (lf 123710025195735) (lf 136351656640566) (lf 8191210140627843104918)) (node (lf 16040452263) (lf 8523735087) (lf 16040452263) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 140200551833759) (lf 3178773) (lf 7305658333200028598407)) (node (lf 30238247673863) (lf 114912724066449) (lf 3441023) (lf 30238247673863)) (node (lf 125905692598437) (lf 1585320401457348688) (lf 123159664394326) (lf 125905692598437)) (node (lf 1387141674136125476) (lf 137454121795762) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 110512261111943) (lf 118211393167559) (lf 3309867) (lf 110512261111943)) (node (lf 1253401) (lf 1605780) (lf 86871887822876) (lf 1253401)) (node (lf 127004935774343) (lf 131407143526599) (lf 127004935774343) (lf 127004935774343)) (node (lf 855785096552530086) (lf 1144052860663316666) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 6493974569610265067656) (lf 110514207752328) (lf 3375433) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 53332555816989) (lf 1376296) (lf 120407194837147)) (node (lf 1532079) (lf 991305) (lf 1532079) (lf 1532079)) (node (lf 1531963) (lf 1720444884026638398) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1105927) (lf 69823216705591) (lf 3227907) (lf 1105927)) (node (lf 10537312403) (lf 16040714439) (lf 3449251) (lf 10537312403)) (node (lf 53328528793629) (lf 123710025162911) (lf 1867876) (lf 53328528793629)) (node (lf 97318524493969) (lf 131407143362735) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13745036271621) (lf 125907840344261) (lf 3490073) (lf 13745036271621)) (node (lf 47832446984199) (lf 5839151123) (lf 126453501706256) (lf 47832446984199)) (node (lf 125906229436549) (lf 1585320401323032608) (lf 138552827412566) (lf 125906229436549)) (node (lf 101716973625493) (lf 17181909176) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 110511187370117) (lf 118210990497927) (lf 3424565) (lf 110511187370117)) (node (lf 10330320810210796666888) (lf 1540278906820018198) (lf 117658213859356) (lf 10330320810210796666888)) (node (lf 1384489) (lf 130857387704486) (lf 1384489) (lf 1384489)) (node (lf 855784546461073558) (lf 1711436586065559612) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 10134659219) (lf 1695949) (lf 3359063) (lf 10134659219)) (node (lf 51131384602653) (lf 53332690034775) (lf 125355600674856) (lf 51131384602653)) (node (lf 11879686309) (lf 1941613) (lf 11879686309) (lf 11879686309)) (node (lf 16845873339) (lf 140204578824383) (lf 16845873339) (lf 16845873339))))) (node (node (node (node (lf 1204359) (lf 33539064504349) (lf 141304359002361) (lf 1204359)) (node (lf 14161207443) (lf 7315529805) (lf 3375457) (lf 14161207443)) (node (lf 846764701413228684) (lf 69825498701903) (lf 125356405981236) (lf 846764701413228684)) (node (lf 15906218125) (lf 139104127590573) (lf 15906218125) (lf 15906218125))) (node (node (lf 10134560903) (lf 69823216607263) (lf 3350935) (lf 10134560903)) (node (lf 12147925125) (lf 6510223437) (lf 3391869) (lf 12147925125)) (node (lf 88521357631633) (lf 140202699612319) (lf 117661166649416) (lf 88521357631633)) (node (lf 12282405043) (lf 1007667) (lf 12282405043) (lf 12282405043))) (node (node (lf 40134926082057) (lf 15369543813) (lf 3227941) (lf 40134926082057)) (node (lf 118208171532435) (lf 14430134419) (lf 109961363914776) (lf 118208171532435)) (node (lf 1368103) (lf 1876069) (lf 138553766936676) (lf 1368103)) (node (lf 1396149973036711974) (lf 8523833435) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 86321394720901) (lf 1646665) (lf 3424567) (lf 86321394720901)) (node (lf 828746454143238280) (lf 122060220711062) (lf 100066161770526) (lf 828746454143238280)) (node (lf 101716168319113) (lf 991335) (lf 101716168319113) (lf 101716168319113)) (node (lf 101716973658265) (lf 140754468946108) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 2483101701) (lf 68723570810909) (lf 141304291885304) (lf 2483101701)) (node (lf 29138736029715) (lf 15906480269) (lf 3514795) (lf 29138736029715)) (node (lf 86441664369572614550765582) (lf 52232909938719) (lf 109963377180726) (lf 86441664369572614550765582)) (node (lf 7449600047) (lf 1957999) (lf 7449600047) (lf 7449600047))) (node (node (lf 11208417415) (lf 140200551866551) (lf 3547567) (lf 11208417415)) (node (lf 47830433718291) (lf 123709085573321) (lf 3539325) (lf 47830433718291)) (node (lf 55528894308389) (lf 9371954918371161194702) (lf 136352864600136) (lf 55528894308389)) (node (lf 12550824083) (lf 1859795) (lf 12550824083) (lf 12550824083))) (node (node (lf 110510650499207) (lf 56630687948871) (lf 3195179) (lf 110510650499207)) (node (lf 118209782210711) (lf 1720468) (lf 126454038577176) (lf 118209782210711)) (node (lf 127005338443943) (lf 125909249589412) (lf 138555109113976) (lf 127005338443943)) (node (lf 101717107957911) (lf 16980598971) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 96217938927759) (lf 114362699792580) (lf 3277119) (lf 96217938927759)) (node (lf 10404369013426501148690) (lf 14967070875) (lf 123155906297886) (lf 10404369013426501148690)) (node (lf 163831125229612) (lf 991333) (lf 163831125229612) (lf 163831125229612)) (node (lf 833265998702641304) (lf 1720444884832075870) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 11074183301) (lf 1135011022429913260) (lf 3162371) (lf 11074183301)) (node (lf 10182728842672787832836) (lf 16040730831) (lf 3375481) (lf 10182728842672787832836)) (node (lf 8191210140627843072142) (lf 123710025195679) (lf 1638472) (lf 8191210140627843072142)) (node (lf 16040583343) (lf 69826438291503) (lf 16040583343) (lf 16040583343))) (node (node (lf 1122313) (lf 1144019321196232862) (lf 3375385) (lf 1122313)) (node (lf 47830433718279) (lf 1008921229322191048) (lf 3539327) (lf 47830433718279)) (node (lf 125906229469349) (lf 1585320401457348640) (lf 125358687682646) (lf 125906229469349)) (node (lf 1387141674136125460) (lf 2039929) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 92918464454789) (lf 127007486189767) (lf 3326251) (lf 92918464454789)) (node (lf 18143619768341) (lf 1761367) (lf 100066027552796) (lf 18143619768341)) (node (lf 127005875364007) (lf 127008828350631) (lf 127005875364007) (lf 127005875364007)) (node (lf 855785096552530070) (lf 2072701) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 7674566190327676371080) (lf 114362699792520) (lf 3244363) (lf 7674566190327676371080)) (node (lf 120407060603027) (lf 68725987057741) (lf 109962437656616) (lf 120407060603027)) (node (lf 12483674284) (lf 991273) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 141304358985967) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1006706695) (lf 69823216705567) (lf 3252619) (lf 1006706695)) (node (lf 12147925139) (lf 16040845519) (lf 3506553) (lf 12147925139)) (node (lf 53328528793625) (lf 123710025097375) (lf 1884262) (lf 53328528793625)) (node (lf 97318390276241) (lf 139654017630414) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 22541666164741) (lf 112713432342661) (lf 3522841) (lf 22541666164741)) (node (lf 87421443301511) (lf 1761491) (lf 85772107743256) (lf 87421443301511)) (node (lf 810742502202318980) (lf 123709957996704) (lf 125359358771296) (lf 810742502202318980)) (node (lf 846777897163571348) (lf 2039992) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 110512261111941) (lf 127007083520135) (lf 3506485) (lf 110512261111941)) (node (lf 1261025489527685140) (lf 1540282755446259734) (lf 126454307012636) (lf 1261025489527685140)) (node (lf 22542605918217) (lf 127008761233574) (lf 22542605918217) (lf 22542605918217)) (node (lf 101717107974313) (lf 1711436585126035516) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 10403094675) (lf 1794253) (lf 3424599) (lf 10403094675)) (node (lf 85837127663781805736280084) (lf 53332690034719) (lf 136350717116456) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 8389501029) (lf 15906250925) (lf 15906250925)) (node (lf 12550824091) (lf 1153061709118554334) (lf 12550824091) (lf 12550824091))))) (node (node (node (node (lf 9798992004) (lf 68723570860085) (lf 141304359002337) (lf 9798992004)) (node (lf 12013756563) (lf 14027432133) (lf 3408225) (lf 12013756563)) (node (lf 846764701413179532) (lf 53332689936415) (lf 136351522422836) (lf 846764701413179532)) (node (lf 1433647) (lf 130307497500845) (lf 1433647) (lf 1433647))) (node (node (lf 11208302727) (lf 11732412989545260630046) (lf 3416479) (lf 11208302727)) (node (lf 6641530511650192507012) (lf 6510223433) (lf 3416479) (lf 6641530511650192507012)) (node (lf 123705863954589) (lf 140202699579599) (lf 123158724870216) (lf 123705863954589)) (node (lf 12148170899) (lf 679987) (lf 12148170899) (lf 12148170899))) (node (node (lf 79791760605864921497911300) (lf 1630279) (lf 3309861) (lf 79791760605864921497911300)) (node (lf 118209782145171) (lf 14698569875) (lf 117657945423896) (lf 118209782145171)) (node (lf 56628540203047) (lf 130307497435301) (lf 139653278580836) (lf 56628540203047)) (node (lf 1396149973036711958) (lf 8523833403) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 95118293082253) (lf 12101424440460528091144) (lf 3506487) (lf 95118293082253)) (node (lf 828750302635278472) (lf 999917328870719638) (lf 1294366) (lf 828750302635278472)) (node (lf 792726454291169416) (lf 843849) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 136901614280873) (lf 139105000063164) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 141304291885280) (lf 2483200005)) (node (lf 29139004497941) (lf 5436465223) (lf 3539297) (lf 29139004497941)) (node (lf 87421577519247) (lf 69825364418639) (lf 123157516910646) (lf 87421577519247)) (node (lf 16040468655) (lf 8523735143) (lf 16040468655) (lf 16040468655))) (node (node (lf 13355901063) (lf 105015642808479) (lf 3383707) (lf 13355901063)) (node (lf 30238650343447) (lf 114912858284177) (lf 3359103) (lf 30238650343447)) (node (lf 55528894275589) (lf 1843297) (lf 138551887888456) (lf 55528894275589)) (node (lf 837769598330101906) (lf 1859763) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 92919001325703) (lf 56630687883271) (lf 3244331) (lf 92919001325703)) (node (lf 118209782145159) (lf 14094467220) (lf 136349643374616) (lf 118209782145159)) (node (lf 100616656707719) (lf 1892455) (lf 139654620758136) (lf 100616656707719)) (node (lf 105015777091751) (lf 17114816731) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 113810124972175) (lf 936859236700815496) (lf 3309887) (lf 113810124972175)) (node (lf 87421711769747) (lf 1126021967331868826) (lf 125354929586206) (lf 87421711769747)) (node (lf 1433773) (lf 827465) (lf 1433773) (lf 1433773)) (node (lf 1116994424628740248) (lf 1720444884832075838) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 13221666949) (lf 1135011022429847708) (lf 3187075) (lf 13221666949)) (node (lf 99516071190675) (lf 14027448463) (lf 3408249) (lf 99516071190675)) (node (lf 1318945) (lf 123710025162959) (lf 1753174) (lf 1318945)) (node (lf 16040452239) (lf 140203773452495) (lf 16040452239) (lf 16040452239))) (node (node (lf 22541666164743) (lf 1613893) (lf 3408153) (lf 22541666164743)) (node (lf 47832447000599) (lf 1728595) (lf 86871082516496) (lf 47832447000599)) (node (lf 125905424130181) (lf 12986944728738600452128) (lf 126458199326806) (lf 125905424130181)) (node (lf 1387137825643986964) (lf 3080313) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 110510650499205) (lf 113812943986823) (lf 3375413) (lf 110510650499205)) (node (lf 13745439023113) (lf 1540282755446358086) (lf 1277980) (lf 13745439023113)) (node (lf 127005875298439) (lf 131407143297191) (lf 127005875298439) (lf 127005875298439)) (node (lf 828762948696850582) (lf 1711436586065690716) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 7674638256168252850316) (lf 114362699776136) (lf 3293515) (lf 7674638256168252850316)) (node (lf 1286173) (lf 68725987057693) (lf 117659019165736) (lf 1286173)) (node (lf 4094009381) (lf 598057) (lf 4094009381) (lf 4094009381)) (node (lf 8254873627) (lf 141304358887647) (lf 8254873627) (lf 8254873627)))) (node (node (node (lf 2617319431) (lf 34638307647519) (lf 3260675) (lf 2617319431)) (node (lf 10268876933) (lf 1712209) (lf 3539321) (lf 10268876933)) (node (lf 53328528777241) (lf 140202833862815) (lf 2031736) (lf 53328528777241)) (node (lf 1466419) (lf 131407076245678) (lf 1466419) (lf 1466419))) (node (node (lf 40133852209157) (lf 15369576645) (lf 3277083) (lf 40133852209157)) (node (lf 100615985504407) (lf 1794259) (lf 92369177608216) (lf 100615985504407)) (node (lf 1026915284316102788) (lf 140752589668512) (lf 126458870415456) (lf 1026915284316102788)) (node (lf 828761849185206420) (lf 2056315) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 92919001391241) (lf 127008023109831) (lf 3522869) (lf 92919001391241)) (node (lf 1261021641035644936) (lf 122060220809414) (lf 136349911810076) (lf 1261021641035644936)) (node (lf 101716168335525) (lf 130857387475110) (lf 101716168335525) (lf 101716168335525)) (node (lf 136901614297269) (lf 141304224768237) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013707411) (lf 1794255) (lf 3490135) (lf 12013707411)) (node (lf 85837127663781805736230924) (lf 53332690001999) (lf 138549740404776) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 8389501005) (lf 12684992677) (lf 12684992677)) (node (lf 16845856923) (lf 1153061709118554302) (lf 16845856923) (lf 16845856923))))))
set_option maxRecDepth 65536 in
private def p2735175 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154621c849b0911 0x88c2a9c3c107e1 0x155e1d183f08aab 0xb7a2acc30305b9) (w 0x12c423d455b864e 0x157e25884608abb 0x68406e81c7086a 0x158e25384a48ac3)) (q (w 0x71a2b2c3af06b5 0x119c2b3c3f1074a 0x11fc214842b0966 0xe9c16c456988fa) (w 0x15b604d80068ad7 0x15be16582cd002e 0xf8c2b8c3ab0599 0x15d60d081c68ae7))) (q (q (w 0x12ba2bbc3c907c5 0x94c17244af8962 0x9041674579862e 0x6d22bec0a50af7) (w 0x2c42ac457f811e 0x16060f584f28ab3 0x102c28c45838a3e 0x28416645858a42)) (q (w 0x162620285208b0f 0xf241f2458b8a46 0x12c625884848b1b 0x116a2c7c4050771) (w 0x162c28f45918936 0x12c6258847a8b27 0xd722cac15106b9 0x1234245459784b2)))) (q (q (q (w 0xba40fb80ec8917 0x7de12c82e281db 0xfb2174c5830985 0x166e16b85998746) (w 0xb2a2cec4a7090d 0x96c172459f8472 0x168e203858c8b43 0x6da2d2c23905a5)) (q (w 0x10ac22045a78342 0x824102816c8857 0x16a624283388883 0x9e4229848308ed) (w 0x274003445382da 0x16b612d80068b57 0x11560b6842508a9 0x16be22c84a7092d))) (q (q (w 0x16ce2d385b1876e 0x9d22dac2bd0599 0x11622dbc273050e 0x123422e45b9894e) (w 0x16f604d82d28b77 0xdb426545bf8472 0x8b611681748b83 0x5aa2e1c3b103ad)) (q (w 0x3d4177416b82a6 0x155c16c40f5858e 0x3fe17b80fe8b8b 0x1ec00380170595) (w 0x171e15e82e1059a 0x6d42c8c5910951 0x23c17b820d07b6 0x172e24d84a88b93))))) (q (q (q (q (w 0xb4a2d5c0a50b55 0x169414045cd802a 0x174616682bf0b9f 0x28c16945d38b56) (w 0xb0414080070472 0x1a2eac56f057e 0x17442ebc09f0132 0xcde09083368ba3)) (q (w 0x176614f803504ed 0xb322edc2bd05c1 0xba41de45dd8116 0xa64176832c8bbf) (w 0x1742088c1150222 0xd32176c03104aa 0xafc140432d847e 0xb4c05180068ba3))) (q (q (w 0x132a2f0c56f0582 0x11640dc45e386e2 0x179e15e856e8bcb 0x13122f4c03104c6) (w 0x126c23e45eb86ee 0x12cc24d846488fb 0x126e249841a88cb 0xd241a681810715)) (q (w 0x424d84748bdb 0x12941ed449b84f2 0x12941ec45ef884e 0x17ce0d281be8be3) (w 0xbba16bc30105ad 0xe0c1a440f381e6 0x17de0d081c48beb 0x846107821102e9)))) (q (q (q (w 0x222211c4250845 0x6a41d94425834e 0x11fe246847e8bf3 0x6a40ba45fb88ce) (w 0x17fe1e583b28bfb 0x6d419d859d08b1 0x180609581b68b3b 0x146a301c2a70675)) (q (w 0xf5c1bd837d0692 0x156425883348c0b 0xf440ba4607823a 0x17ee2fd81c887a3) (w 0x182605b81a105ba 0x17c2305c37709e5 0x14022f8c37b084e 0x10f2306c50b0c12))) (q (q (w 0xaac19c443d885a 0x107420d80008c1f 0x44e07881128c23 0x4f2309c04101c1) (w 0x17f40ea46158032 0x10b423445fd82aa 0x185e0a6817488d3 0x5b2216c42d08bd)) (q (w 0x11d413c445f889e 0xf3c19280f288eb 0x116425384368c33 0x186e1b88528894f) (w 0x6ba30ec60b0a29 0xe141a54087810e 0x188608f84d68c3f 0x105620b84150001)))))) (q (q (q (q (q (w 0x2dc0d085fb05b5 0x17ee05482dc882f 0x146a303c3030c0d 0x188e095812d069a) (w 0x6da1ffc3c907fd 0x722253c0e3094e 0xc0428b46258342 0x17762ee80dc8c4f)) (q (w 0xbe431380310b8d 0x189e1bb85148b8f 0xa02314c1510c39 0xecc1e5862b8b3e) (w 0x38c2ec83388c5b 0x178416986210116 0x18b22ecc485086a 0x17662ec82390ba2))) (q (q (w 0x11ec16b82b70c59 0x95428b85d9085e 0xef40e5862904b2 0x171c1aa8031048e) (w 0x91c30645d98986 0x171c0a282590a2e 0x113c22081b48bc3 0xfc000841b083a)) (q (w 0x38c05580b30442 0x116421c81c9038a 0x10bc213842908c2 0xce424284870912) (w 0x14540d0808f054e 0x188426b850b0a02 0x145a0e2c5c7028a 0xc40e2856f057a)))) (q (q (q (w 0x514123860d0bc2 0x162c26185d90b8e 0x174a0e2c3b907aa 0x189c20dc03104aa) (w 0x77c1de441d838a 0xef221cc15903bf 0x1074279844183ce 0xe9c0e441c5838a)) (q (w 0x9141a6441d85b6 0x100c20783b8889f 0x7142d583570ae2 0x98c14c8191065e) (w 0x10720c8c0310836 0x85a14cc46108f6 0xc40c882bd0ade 0x6460b9816f038a))) (q (q (w 0x70410bc019000d 0xb3416983b10582 0x10e40c880310b56 0x135a0c8c0310882) (w 0x1754131441b8ade 0x3bc081441d8062 0x1186197840e8873 0x11ee0da83a507b5)) (q (w 0x11662138459094a 0x107620e82590bd1 0x122621d85bb0369 0x24401c82f50935) (w 0x129606e80e10676 0x146c06c86010695 0x8dc1bd837d04ce 0x1294198860507ae))))) (q (q (q (q (w 0x107412a8515054e 0x115c23984850946 0x172421784d7086a 0xe8c15d82ff0532) (w 0x105c30480b705f6 0x130c1aa8145048e 0xa660e285210342 0x23c17b820d0b39)) (q (w 0x107420d82a70c42 0x96412f82bd0a2a 0xc429082990a2e 0x142c0d081c50986) (w 0xb7425883388533 0x10be0e28460882f 0x1074230c2550c39 0x12960a884c30c42))) (q (q (w 0x10a4311845b0371 0xf6c14084a90472 0x1792214c3bf079e 0x121c11c84270c46) (w 0xbe419283350502 0x181c27384290806 0x135c04782f7041a 0x73c230841d04c6)) (q (w 0x145c21784a5077a 0xd541ab8031048e 0xa640a884f30986 0x10dc1df85ee839f) (w 0xbdc10680e30766 0x11431081cb011e 0x145420e83bd0836 0x73c12c825f057a)))) (q (q (q (w 0x130c1aa803109e6 0x714290829902a2 0xb040d583b2838b 0x26c0778088839f) (w 0x13ca044c2c10356 0x71428040ef82a2 0x11ea0c8c3b90322 0xef20e2c4ab08ba)) (q (w 0x7ac1de429983c6 0x7fc0fe83b283d7 0xe0410583d883ff 0x7e60fc8214864b) (w 0x135a10ac0a905b5 0xbb43134355841a 0x6441da83bd0b06 0x17b430a834a8323))) (q (q (w 0x64428c42ed8716 0xd5e1dc85230812 0xef2201c3770a4d 0xaf4167441b83da) (w 0x109e1c783ec883b 0x8d60b781710469 0xb7a214c34306b9 0xb14171442f862e)) (q (w 0xb8a230c0c708b7 0xa6c1d0447b857a 0x12a61a1835a894b 0xf621a0c2b10681) (w 0x1b40cc44ab86fa 0x666123835c80db 0x5540e94583828a 0xf6c2e584988b3b))))))) (q (q (q (q (q (q (w 0x80607882008933 0x4522ddc02906b9 0xebc0df45c785f2 0x108e21180008b97) (w 0x8b22e9c31305c9 0x4ec0df422d8462 0x175612e82748463 0x21a2ecc17d0695)) (q (w 0x14c0b5408783fa 0x7860f083bc82d7 0x20fec4210001 0x107c00044198832) (w 0x107e226816c8003 0x9e20b6c45102d9 0x11e413c442188ee 0x10ee246843a84f3))) (q (q (w 0x1062221c48d0885 0x128420f44198942 0x11162498444883f 0x5b2000c4910001) (w 0x120c0fe416d8922 0x1086241842083fb 0x1a0ecc5fd03b1 0x1146160844d8482)) (q (w 0x9da23bc2cd05a6 0x11a40e34479847e 0x60c1f24483896a 0xa2c1d58389091b) (w 0x12462b982cd05a6 0x5ac0b4817b0285 0x92c308416b82a6 0x124e16c82dd0576)))) (q (q (q (w 0x151a250c36d0a09 0xdcc294450586da 0xdb42a2452986da 0x15ce16080068a8f) (w 0x10022f0c15106b5 0x2ac30845e58792 0xa8c15282788bd3 0x17f61d582e28bdf)) (q (w 0x150a17ec2fd0669 0x1da300c37506e2 0x49426b406f80de 0xc241f940778972) (w 0x95c13746058446 0x156e129855a84af 0xfc2152c2a50675 0x2cc2f4421d843a))) (q (q (w 0x33606684e68bd3 0x1682303c0af038d 0x12bc2b345a18196 0x159e247848508d2) (w 0x11b2306c3c10955 0x7d40b6c22902da 0xf0e1e183da8453 0x1b21edc25905bd)) (q (w 0x8cc2f2406d845e 0x179621e849e88db 0x76a311c25906b1 0xaf40fb462982aa) (w 0x5760ae81c88c5b 0x722317c3c707dd 0x12bc1f84631815e 0x96c06782e28c67))))) (q (q (q (q (w 0x18de1e683e68c6b 0xfb21edc2bd07b5 0xcac2744639871a 0xe341f9463b8a62) (w 0xc8c19482808c7b 0x186e1bb861a8c7f 0x38c320c5510671 0x191612982808c87)) (q (w 0x146a323c3710a81 0xaf42be464986e2 0xacc11e82768afb 0x94c19482de847b) (w 0xd640c9815884a7 0x15c11e464b86ba 0x9d4009826c80af 0x193604e82ce847b))) (q (q (w 0x9ba1cfc195073d 0xf041f6426f804a 0x1676117859c8c9f 0x1a328c2950741) (w 0xce2025c04b00aa 0xc8416f4055860e 0xd641ab835a860f 0x8fc09f435787d6)) (q (w 0x48c1548338827f 0xd1e1a382d08553 0xb62013c0270b75 0x13ea258c3350962) (w 0x14400345bb86da 0x4a405e80e680a3 0x90409f40498092 0x4fe2e5834c817b)))) (q (q (q (w 0x6461ac819106b5 0xd22329c3430695 0x2f416946558686 0x195e0ab8428817b) (w 0x108a32cc3430321 0x124c32dc0ad016a 0xb2a249c47504f2 0x8fc165465d857a)) (q (w 0x3e607c810a8cbf 0xbc417d82b90961 0x198605b82da8963 0x71c1db855f0929) (w 0x19961a183b28cc7 0x199e16580170599 0x452334c08f01b9 0x904169466b832e))) (q (q (w 0x9541ac466d8146 0x12741db466f872e 0x19ce0c0813c8ce3 0x4c233ac23f059d) (w 0xd0c1964445888a 0x19e615e86668cef 0x16da303c1a10c0d 0x88c303467b84b2)) (q (w 0x19f611f82d28c0f 0xb7a33fc4090771 0xbc1704681857a 0x1a1615e868385be) (w 0xee2343c44308cd 0x32c173468987ee 0x1a3601682e28d17 0x382347c3870279)))))) (q (q (q (q (q (w 0xe7c20040438086 0x6840da439f87fa 0x100615e859e87fb 0x197a348c1230c1d) (w 0xe943314693857a 0x161e15e85868cc7 0x1a561a1815306b9 0x42e0858687038d)) (q (w 0x1a52343c31b0b41 0x10ec338469584c2 0x1a5e22b81b28ce3 0xe2a34cc2c10599) (w 0xb0433a469b830a 0x1a7e1a1834c8d3b 0x412350c31d0679 0x49c19e410580d2))) (q (q (w 0x1a8e20583b8867b 0x5a2352c3030669 0xb0c170416982a6 0xd3433983488d4f) (w 0x27c1694673875a 0x1a7604c869c813f 0x25e09a8097037d 0x722354c23303b5)) (q (w 0x63c1d046ab8ad6 0x86c11084528d5b 0x1ac61a185948d5f 0x18de0ba82110c6d) (w 0xac615682b10501 0x71a1ffc22d07fd 0x15742af80b70ad6 0x46608c86688d67)))) (q (q (q (w 0xf72183c2c3060d 0x16e410581b302f2 0x8c16d46b58ac6 0x1254234855d0392) (w 0x38a35bc0bb093e 0xadc16646b98bca 0x12a60aa84a88d77 0xb6235ec2590851)) (q (w 0x10407145998b32 0x6fe1d881be8083 0xcb235fc2bd0ce9 0xd4c17346c1875a) (w 0xd0c31143538766 0x1b1623283ee8d87 0x1b1e1e0830107d9 0x98a364c1bb05a5))) (q (q (w 0x1b361ad86cb8536 0x47435246cf8b2a 0x54c12e835c8d4b 0x85612382148da3) (w 0xd22369c28904ed 0x6a410046d58512 0xa36146869a8403 0x5aa04bc1e5012d)) (q (w 0x69c04b416b8006 0x5ae029816a812f 0x142a22dc07b08b5 0x4bc0db40cd819a) (w 0x157c2ae86aa825f 0x1aae05b80de8d37 0xb32056c0ad05b1 0xdcc29746d78b56))))) (q (q (q (q (w 0x1b6e1fa83b28db3 0xeda36ec3b10599 0xc2c1f644998932 0xc442cc43c5878a) (w 0xc3416c46df8162 0x11c4128430d8162 0x11c6203846c84a3 0xcd2370c3ad05a1)) (q (w 0x522141c3390506 0x14da225c1fd0896 0x1b8e29285350cee 0x10c22f0c3430bc1) (w 0x111a023c047082a 0x17da098c13103fa 0x51c1ca82210d8a 0x6140c18106828f))) (q (q (w 0x6d40078130830b 0x5cc109400f8366 0x9841ae413182de 0xbfc17d847483fb) (w 0x27e120809e8427 0xe560d080b7038d 0xd7a218c08b0b4d 0xc41ac4447848e)) (q (w 0x98434545a786b6 0xe061c084528d17 0xb72362c0b70d35 0x108c12846e5816e) (w 0x76c12385fa84a3 0x7241d386608bf7 0xd2c30a8348874f 0x5c03e80068c2b)))) (q (q (q (w 0xc6018868c802f 0x120a03ec3c107b1 0x15ae2b484838ad6 0x6ca330c3010dc9) (w 0xbc42f741b38346 0x109a346c3350672 0x7c1d344278782 0x11221d3c0b70042)) (q (w 0x252372c149083e 0x59a04ac4150866 0xc7c23841438286 0x139c2368522882b) (w 0x18f41af44338a16 0x11c60ab835c88db 0xca10ec3c70439 0x7d41f8463d80d6))) (q (q (w 0x81c0d943c7878e 0x1b9e1c2813c8367 0x4fa374c1a10d6d 0x92c16d413f826a) (w 0x66c03946eb8176 0x404083810f0422 0x2c408c407380ca 0x19c0788174821f)) (q (w 0x40e10881070206 0x5d208cc12709cd 0xca115c22f0456 0xfa2038c14b00e2) (w 0x6240a4414b82fe 0x5fe03d80068293 0x17821c9c39307dd 0x5d2376c6b1094a)))))))) (q (q (q (q (q (q (q (w 0x19aa089c22b0226 0x16541ad84a5045e 0x1bbe05486a88cd7 0xd6a366c6cd06b9) (w 0x4cc30f46f1894a 0x1bd61c281748de7 0xe2e1a5828b0715 0xfba1bfc37f0701)) (q (w 0xe341af418b8316 0x4cc2ec81668703 0x8a60c4822887df 0x76a2ecc3950392) (w 0x1bde0a886ed045e 0x126a114c20b0451 0xe02126c24f049a 0x8442d1424f848e))) (q (q (w 0x3e607d80f88937 0x37201dc03b0cb5 0x8441f240fb886a 0x18e631c81908b47) (w 0x1be60cb81110851 0x10a2325c6cb0c95 0xe8413186cb8326 0x184e09186128df7)) (q (w 0x183c2a881230081 0x8442c640418246 0x44a2c6c6590732 0x55437c4113853a) (w 0x183c08983a08c1f 0x65c08841138456 0xd24373834c8223 0x16ee1ba85ba832f)))) (q (q (q (w 0x14f227ac37509e9 0xe641ad460f86da 0x1be6378835c8dcf 0xd7212ac25506bd) (w 0x72c2b281750222 0xd942a041118352 0x5d430b86e68dfb 0x17d611d85f48dcf)) (q (w 0x4f2100c20102e9 0x5ec1a546ff8006 0x514127417b8c2a 0x18a61158628849f) (w 0xefe1d483bf0c71 0x7621ffc39907fd 0xebc08841d98456 0x39a088c1d90456))) (q (q (w 0x1bd205fc1e3017e 0x8ac10040e7879a 0xf8a0ecc3e7070a 0xdc07041e38706) (w 0xf9407383e8806f 0x32437d40e78422 0x8bc25481db0736 0x55c131420182aa)) (q (w 0x8ae1d0835b06b2 0x52e1c2814b0c3d 0x18a2117c3990951 0xd0c0a580e70222) (w 0xc3615c830c8223 0x1ca0ecc21103b1 0x1bcc0ba4073824a 0xea60ec83a9079a))))) (q (q (q (q (w 0xe821f4c1510cd5 0x1c413a835f052e 0xce12e81530066 0x1c61a1839706ad) (w 0x138a14bc3890c6d 0xdcc27a44e386ea 0x187e18a833e89eb 0x1a156c2ad0d41)) (q (w 0x8641f9462984ba 0xd7c1d7838d03b6 0xb6412380a906ba 0xc042ae84af05ae) (w 0xedc2f280dc85af 0x18e61b686fc8bcb 0x14aa1d4c22f0751 0xee4296466b86ca))) (q (q (w 0x11409684a68d43 0x150c351853c825b 0x149c20586a0894f 0x129e1b884a68a87) (w 0x2f22f1c5e3097d 0xd240cb8181002a 0xd0c05ec23f065a 0x4440e68200832f)) (q (w 0x14b2073c3bb01ce 0x7360cb811186ee 0x73c100c6670c51 0x5541e582bf06ba) (w 0xa5415986510502 0x26c34c43bb8b1e 0x324026863c8a5b 0xee231ec15704ba)))) (q (q (q (w 0x1a661ea85858b0a 0x2c419c855101b9 0xc0421945518606 0x10ce2a8864305f2) (w 0x1884273858d01cd 0xb542198117023a 0x1454153850b0d46 0x5ec03740e78d32)) (q (w 0xe14033822b0ca2 0x1bea033c34302de 0xf7c06481d90736 0x139c03386150226) (w 0x12e408b811d0c42 0x162c18080410c86 0x11415380e70b12 0xf5416a85150a16))) (q (q (w 0xd0c05e86a309e6 0x13cc32486990cb2 0x173422740418986 0x7343004045848a) (w 0x1792020c04109fa 0x12342bb40678162 0xdd4020406f8792 0xdd4279404189e6)) (q (w 0x39e0cb85ba817b 0x19603280a3020d 0x44e02081e10a3d 0x59a0bdc6ad02cd) (w 0x142a0e6c18102fa 0x54436741138226 0x6ac10085948457 0x50a100c3af0762)))))) (q (q (q (q (q (w 0x1ca0a1c6ad02de 0x5f41f340738146 0x6dc373812b02ce 0x5440cf83af0352) (w 0x7341f3417d8792 0x5440be81db045a 0x4dc227417d8792 0x15942fd41cd8686)) (q (w 0xfb410c838d06be 0xc0416b83a30aae 0x146a10cc4af0aba 0x1b9c37982d786da) (w 0x2a435483af0352 0x10f403380dd09ce 0x125410c8523093e 0x5f20d4c151076e))) (q (q (w 0x22627380890096 0x30c003804b00e5 0x139c25c80890192 0x6a408e81230c42) (w 0x864291849f085a 0x12e0a883b7092a 0x19c06e86ef09cd 0xe640cd806c80cf)) (q (w 0x188427384b90422 0x67c033811d0246 0x148c0258203036a 0x125421e842d0432) (w 0x140428c83b7093e 0x12e02081510226 0x1654095829b02f5 0x67c1d78565036e)))) (q (q (q (w 0x174003406782a2 0x6ac03380270456 0xdb42774067875e 0x19c37b82d680db) (w 0xedc24f842d082a 0x73416b406785aa 0x19c06480c3000e 0x126c03783fe80cf)) (q (w 0x111c16e4073880e 0x148c36f8311071a 0x2c408784d700e6 0x1574257806709ce) (w 0xedc24f8495087a 0x1040a881130a02 0x1432025c50b0096 0x14c019406786e6))) (q (q (w 0x15cc32f40338192 0x1704358825d039a 0x12c2608373098a 0x68c0da40738082) (w 0x44e1b984c48113 0x130403981e1099d 0x112a020c0410096 0x7d4372404b8576)) (q (w 0xff40c483a702ee 0x15741ca81c90d56 0x1254234843d085a 0x6842d983b7093e) (w 0x93c2cc4073816e 0x1ca0bbc6610d36 0x2dc0d085b302ba 0x11a421e86ab0a02))))) (q (q (q (q (w 0x1041a783b7093e 0x3c4082838882bb 0x6740cd81750c6e 0x41604d843881e3) (w 0x10a20bdc6a30a3d 0x66c07883430de2 0x414003815302ce 0x6dc101812b00ca)) (q (w 0x88402540f1836a 0x1574359869b05b2 0x12bc0bb404b816e 0x5de18080b70aba) (w 0x47425c80f109cd 0xd408b86210246 0x10d422b80df01ba 0xee42c7859302ee))) (q (q (w 0xf5428f817b0a32 0x1040d0815d016e 0x5ee2c7850881e3 0x147a078c0f10a01) (w 0x1040e181ed077a 0xb72020c15d01e2 0x2ec0e480f18046 0x10602084c28177)) (q (w 0xa0208cc11909ad 0x4c4376415d8522 0xbc1f4413189aa 0x5f61a186b10456) (w 0xd741ad829b0501 0xf2c16886170486 0x66e1a183ab079a 0xf920cec08b0921)))) (q (q (q (w 0xd0c0a581310336 0x91c1c6859a8263 0xd1a0cfc6b10bc2 0x9c1408167057e) (w 0x1bb4115829b031e 0x142c1a186b10bc2 0x78c10786170cfa 0x4c40cd83e507c6)) (q (w 0xb540ce83430296 0x10404783eb0116 0x52e0cb84f48263 0xa020b3c36f0a35) (w 0x52c28f418f8486 0x4c60988041033a 0x11da0a5c2370dc1 0x23c26b40338066))) (q (q (w 0xb540be85288337 0xbe40cd812707d6 0x14540cf8166824f 0x12bc2ae812702fb) (w 0xfac01983b7092a 0xdcc27440338116 0x9741d68594824f 0x49c0cec477059a)) (q (w 0x5f2093c08b0622 0xedc24a84af0aba 0x22c0198127033a 0x19f40b584768067) (w 0x22c01981ef00ce 0x10409883eb0822 0x39c27a40338a3e 0x44608884fc81cf))))))) (q (q (q (q (q (q (w 0x3241cd8235052d 0x170c1b0828103a6 0x8e41d883ad057e 0xb4c166815704ba) (w 0x137c088819708ee 0xcc0f880e70a26 0x10404783eb0116 0x39e35d82d88067)) (q (w 0xda019c0330a01 0xdcc28a4037816a 0x112c35d86b68223 0x11a41ca81c90442) (w 0x68405b83b7093e 0x234048808b06ea 0x104280834f0a3e 0x8c33040338066))) (q (q (w 0x2dc2ae869b0096 0x3c402541278602 0x12e2ae80b70d36 0xb4a078c1e10a15) (w 0xca098c52d089a 0x66416d416b81e2 0x13e20bec2b7075a 0x65c253419986ee)) (q (w 0x1a8c27c81990a86 0x65e0b58033076a 0x1574180808b01cd 0x13a40ec861a81cf) (w 0xefc0aa837709b2 0xc04257808f0432 0x39e07384f30162 0x8640ab813109ad)))) (q (q (q (w 0x39e047808b01ce 0x9dc166825d08a1 0xeec013813184ea 0xeb41208191000e) (w 0x145416682d30a5a 0x13cc30984b906ee 0x10d4047808b09ae 0x9c003419981ce)) (q (w 0xb4c00983ad0582 0x1452009c131059a 0xce414f8013054e 0x39c242819901aa) (w 0x10420d83010116 0x3560cb816b0066 0x59a019c6990065 0x39e33082470852))) (q (q (w 0x92c366814b04cd 0x11a40e4844b0036 0x61c0a680e70902 0x47425c84e70206) (w 0xce408b80d90c42 0x2dc04582d5054e 0x1214154826508e6 0xc041a7815b024e)) (q (w 0x3660d0808d0122 0xd64140839b0ca1 0x9a41d682bf0472 0x145400982cd05a6) (w 0xfac04580d90027 0x22c01980130c16 0x4e06a804107d6 0x1402019c2950501))))) (q (q (q (q (w 0xdcc28f40138026 0x36633e849081ab 0xf2403783ff0b45 0x54410086a880df) (w 0x14c433e850481cf 0x36428a41278a9e 0x35428c8127080e 0x366020808b0026)) (q (w 0x942093c0130a45 0xea429441318546 0xadc10a85948297 0x1c12082d10dc2) (w 0x52c07380c30192 0x167408140e78116 0x8cc36e81d48207 0x1dc1d881028297))) (q (q (w 0x90430982d10972 0x324003851509e6 0x7c40a580a90186 0x354047808b01ce) (w 0x12542ae849f087a 0x10406c819b076e 0x5f416640c3824e 0x3261db84950aba)) (q (w 0x38419c80210261 0x139c08e83030ab2 0x76c1fc835a81cf 0x2a416683b1075a) (w 0x544064806f02a2 0x23404880e680df 0x12542ae849f087a 0x3261db849d0916)))) (q (q (q (w 0x1bc06480b109c5 0x354045834f0186 0x49c02080d90336 0x1ba40c4844a80df) (w 0x6841ca82b70392 0x11a41a7850b059a 0x142a061c15b093e 0x24404580c3016e)) (q (w 0x1041db80bd011a 0x49a037c51f00de 0x1742037c06f0b1e 0xd0c33a85f50cde) (w 0x22c1b985030942 0x141c00985090082 0x4c0bd404180de 0xb62009c06f0082))) (q (q (w 0x130a020c30b0572 0x1ac03a40c38026 0xce143803280d7 0xb2a03ac093025d) (w 0x122406e4093857e 0x68405b811f011e 0x35615f83b28193 0x3ea06cc3830501)) (q (w 0xdcc33540e78d36 0x40e03d80a681f7 0x49e1bb83690a55 0x2e42b484830b89) (w 0x196a05cc3110446 0xbcc2f7403d807a 0xf12098c339066a 0x2dc334414b871e)))))) (q (q (q (q (q (w 0x2440468422829b 0x59e06184cc82a3 0x1a7411f862904e5 0x14540b5c1cd00c6) (w 0x14741b683730a36 0x59e05e836502ce 0x4c0bdc3650a39 0xd22009c16701a6)) (q (w 0x59e15a8289050e 0x5ec09a86770221 0x4e00980bd05ae 0x186205ec3650999) (w 0xa41364111857e 0xaec056417d84ee 0x65e360865e815b 0x1b420ccc2b104ed))) (q (q (w 0x18cc24a419b875a 0x2960528230833b 0x19520cfc1e90a01 0xdac29b41a9847e) (w 0x756112839283a7 0xd620ecc20d0191 0x1a0f1c39704be 0x3720f7c0cf018e)) (q (w 0x1a005c0e10016 0x92416e405980b2 0x7d610d862e83e3 0x10a41ad867f0949) (w 0xd640c983a08403 0xe9424c419386ba 0x84618b8682841f 0xb6a10ac3130d05)))) (q (q (q (w 0xf3c06a42198746 0x89636a85ec81ab 0x1062027c04f00b1 0x1340354059811a) (w 0x2dc10982d880d7 0xcea04ac0950c22 0x640a0421385ea 0x197a115c2d30cfa)) (q (w 0x540a0823f0ce6 0x8fc2f641418456 0xbfc15084168457 0x8ce046844a8463) (w 0xaf400c8015059d 0xd6414e82de802b 0xa6c14e82e48033 0x8de12f842e846b))) (q (q (w 0xb72125c2c10c99 0x7e408341098212 0xc4c35341018202 0x7e6191818e820f) (w 0xb72127c3690a91 0x2dc2ae86c50b06 0x67e0cf83bc84cf 0x1902134c003014d)) (q (w 0xa1e09186130556 0x1982148c56b0aa5 0x2dc14842978492 0xbac1d942918602) (w 0xb3403d807f05c2 0xeda03fc343057a 0xe430842a18d72 0xaac19b42a9807e))))) (q (q (q (q (w 0xedc331819c8557 0x1b2a0cec223015e 0xad61ce83a104b2 0x672028c05b00a1) (w 0x984171405b8612 0xae611f85bc833b 0x5fe342817f0bb5 0x193c0c683c7044d)) (q (w 0x108423783c107e2 0x9a600282688577 0x5e165801705dd 0xe7a021c1230085) (w 0x5fc2da42cf879e 0xb4615e866702ff 0x18b2169c1950741 0x1bca120c24103de))) (q (q (w 0x9ac34f42d98686 0xd0c0b0816506ba 0x166048805884d7 0x11c2035c2b300d5) (w 0x74421242db84ba 0x76a0dec1a5037a 0x7460aa84a9032a 0xb041d983d10df1)) (q (w 0x5c40b98343034a 0xb7404e81bc85bb 0xb041d981ff03f6 0x7020dec1a50686) (w 0xd2c0c181fb813a 0xd0c0aa81750272 0xb4a0aac1bd034a 0x2040ed83b307f6)))) (q (q (q (w 0xd7414d81a500f6 0x2061a1815506b6 0x4e41a581830381 0x74404286d682ab) (w 0x6f4040815502ea 0x2060d28343000a 0x1c09d844f000d 0xd0c1ad8157010b)) (q (w 0xb241a641838102 0x8b41d9813902aa 0x7440ed84a507f6 0x2140ab835d005e) (w 0x60c04081a50686 0x4e613084708103 0xe820aac2c30bfd 0xa020c1c3d304fe))) (q (q (w 0xd2206ac39701aa 0x7061c381bd831e 0x63c0de868f0d3d 0x5240e441d18686) (w 0x6343274149838e 0xb0c10a418d8aa6 0x6612f8018838f 0x8c20ffc3430401)) (q (w 0x4742a842018492 0x39e05b80e6842b 0x1522116c37509fd 0x614080423186ca) (w 0x8342bf4101851a 0x1a6034806a830b 0x1ae31c869301f5 0x1402124c32f0b09))))))))) (q (q (q (q (q (q (q (q (w 0xafc32f41df83be 0xb261a885988587 0x1532169c1e50779 0x5ac11842dd8db2) (w 0xb4c2a682dd0a8e 0x8b6116854c82d7 0x8b2169c16b077a 0x5ae0b582d303d2)) (q (w 0x38a0ebc1a503ad 0x84a01ec0dd007a 0xbfc17d82790bde 0xc040c641e98d1a) (w 0x8b615e85dc8427 0x9e616581410d81 0xb4e0ba83d10bf1 0xf5a126c00b0499))) (q (q (w 0xa1617a8333050a 0x156405880ad0499 0xcf2126c303023a 0x9fc16742dd863e) (w 0x576144815c859f 0x71e0e382110501 0x1a7a108c0130a49 0x9041394289831e)) (q (w 0xdc4279424184b2 0xb3e19082ce85c3 0x10c2051c0a30af5 0xc5407942e58256) (w 0x31606285da81e7 0x168406280a3000d 0x3d42d640a3857a 0x1552062c3cf0642)))) (q (q (q (w 0x83a07ac60708ca 0x83e0c2820d05ee 0x942175c1ab000d 0xa0c1478021049a) (w 0xc0c25885590672 0x127424584950aba 0x127c21e800b01c2 0x16bc1074021823a)) (q (w 0x41c322420f876e 0x6e2063c0c708c2 0x1f6105807d02f2 0x89a0bcc0130a6d) (w 0x1a7a113c41f08d6 0x6f2126c3430716 0x4f412640d981b2 0x7060e0828084a3))) (q (q (w 0xef433b823f0d91 0xa3e04982808507 0x1c022c3430089 0x6d4046800e85e7) (w 0xd0c0e782f2801f 0x6ac1628664839f 0x85e1a18139042e 0xee40e783f5081d)) (q (w 0x182a162c34305b6 0xcbc162851503c2 0x702179c3430322 0xbca0e0c3d1079e) (w 0xbce04080d30186 0xbce17982990985 0xe641cd82b50c4d 0x7040e742fb89e6))))) (q (q (q (q (w 0x78400c82fb0742 0xbcc28b8139057a 0x6461a181910a16 0x1a7c0c080150279) (w 0x7ba00ac0810caa 0x103a0e0c015048a 0x72c0c78155020e 0x70400a83b9077a)) (q (w 0xd6412f835706b6 0xfd425241558686 0x185410b816f0bfa 0xee404083430696) (w 0x64c0b784a48397 0x1464205867f05da 0xee411a81cb0516 0xd0c00a81c102aa))) (q (q (w 0x5628581910102 0x12940c18657039d 0xbb40aac16f02e2 0xee404083430816) (w 0x14cc061840e8307 0x60e14581828383 0x102c0c181550c29 0xa641dc83430382)) (q (w 0xb1420141558102 0x5542c7840909f2 0x11409e41558772 0x1a7c04086550302) (w 0x30c20585328307 0x5c41e981ce8187 0x98c13d827f05da 0x60c11f80810686)))) (q (q (q (w 0xd6c1ac835702ae 0xee4061818302aa 0x5404083430532 0x142c0f0850b0322) (w 0x1940828006802b 0x206296800680cb 0x113413941058cda 0x32e065819c82ab)) (q (w 0x3c427980150c91 0x55e32484f2802b 0x35c154820108e9 0x3c427940d7811a) (w 0x18409480be81e3 0x2fe22d82cc80c3 0x7ea094c43b0389 0x7c42494183834e))) (q (q (w 0x85430c84e68323 0xb2c166808b0066 0x9d41af819b053e 0x41412e805302a6) (w 0x834094814c8337 0x135c31082f7011e 0x1a7c0b180788253 0x59c0de818f051a)) (q (w 0xd428d834300e2 0x37c25c807706de 0x3dc05b832f0086 0xa9c10a84e70222) (w 0x148400a81290a2a 0x157c2ec81c480f3 0x10dc21a843b0d6a 0xa9c10a80b700f2)))))) (q (q (q (q (q (w 0xef4094819b0a2a 0x110428081a10a42 0x1e629180150b1e 0xe540e482290369) (w 0x68405b846708ba 0xcc401f819082c7 0x10ec23f80dd01be 0x1e417882f502c6)) (q (w 0x145415380b7042a 0x140429081290336 0x148c00a858f0882 0xadc3758094807f) (w 0x1e604582f5059a 0x44403b81010379 0x1a94273407781ee 0x146c1a1807100ee))) (q (q (w 0x122c021807906de 0x3dc05b843b08fe 0x542c785210252 0x1404048808d0116) (w 0x1b341d6856e8087 0x5140c4844b0036 0x10c23383950392 0x145401f808d0122)) (q (w 0x14040d081290336 0xd3c2c784410a42 0x5405b82d502b6 0x21c177403f8a46) (w 0xd7c01982748087 0x14c0a9803384e6 0xba2038c10504ba 0x1de1de815b076a)))) (q (q (q (w 0x1e61e681ad0cc9 0x17aa04ac0770bc5 0x2541de81ed0506 0x1dc25f80150386) (w 0x50433b8648812b 0x13cc0cf81b10c3a 0x148a04ac09500ee 0x1dc17041018cfe)) (q (w 0x35413e81d080ef 0x4a601385d481ab 0x13fa050c0a10a01 0x1a4003414186e2) (w 0xa0c0ab405780ae 0xca034c5010882 0x1872012c025005a 0x9841af402d8882))) (q (q (w 0x1404034802c8067 0x1c0a98032805b 0x5d41cc85228067 0xe3400a81f303ea) (w 0x57c37f815880d3 0x70c14d839b0852 0x55e01681b1002a 0x36415f83cb0cc9)) (q (w 0xb0403c40d9835e 0xc4130838080f3 0x199c17c800707e6 0x12d429182bd05a2) (w 0x139c303822308d2 0x145c15e85e70196 0x541dc84050a46 0x34c01681b100de))))) (q (q (q (q (w 0x2520acc52d012a 0xaac02341638c42 0x36c08680f9003a 0x110c07581b500ea) (w 0x119c08585b90876 0x15d42b384e708c6 0x2a417c863f02b6 0x100431683db03da)) (q (w 0x34c0e18515077a 0x101429181a10362 0x25404780150772 0x145200ec36f005a) (w 0xb4431f859f06de 0x135c00e822309ce 0x10142918517057a 0x1bc00a81630772))) (q (q (w 0xb404a80d30362 0x11a4303401d82b2 0x742c24047896a 0x1fc0c7401d87aa) (w 0x734037c65d000e 0xef400c81ed0d2a 0x30c29e82bd0686 0x540e183b90816)) (q (w 0xb40d8809501a6 0x17d40ab828e80eb 0xef41a18677047e 0x1406c407f85b2) (w 0x64c1d0826302e6 0x1e400340c38686 0xe6c37c817502a6 0x6c400a81c30186)))) (q (q (q (w 0x73416c8343005a 0x1a54037407980fe 0x73403c82bd0032 0xd0c1de865903da) (w 0x1d41dc84050a36 0x25406980150386 0x7600e802d0362 0x51437281870df1)) (q (w 0x74115406f869e 0x1b4c32a40758686 0x7b413580750476 0x25406980150386) (w 0x1d61de802d0362 0xfd436d83f70085 0x6c40e1840f06ae 0xb1c00e8015005a))) (q (q (w 0x199a021c2810772 0x9740038281057e 0x5840aa40798086 0x7b403c835d02a6) (w 0x34c00a81c30086 0xef401681b1012a 0x10c337840e8087 0x11b2021c01d0772)) (q (w 0x1c2348031096a 0x199c303822300f6 0xc8c29184f10b6a 0xb404a8015060e) (w 0xc616f82f9003a 0xd7c13a81610281 0xc4140829d0526 0x7dc1de801d0a8a))))))) (q (q (q (q (q (q (w 0x342018c25905be 0x9fc1298025017e 0x25400a80d30386 0x139a03cc25903ee) (w 0xc8c03fc52301ea 0xc403c8281060e 0xb412c82df05f2 0xc61d68095002a)) (q (w 0x1e61f5801d081d 0x25428b803f0a31 0x5e00b82cc817f 0x540e180bf03d9) (w 0xb40d8809501a6 0xee401883bd00f2 0x167c018c0750086 0x1d61fb85228087))) (q (q (w 0x1e62cb81610cf5 0x103c1f5803f0a2d 0xc400e809500f2 0x10a018c3b9077a) (w 0x106c28c8031075a 0xb40d880d30386 0xe82018c095002a 0x9fc161835f0286)) (q (w 0x1c412e815300a6 0x6a2021c66d020a 0x12ac1ec851b06f6 0x614106842d095a) (w 0x7b40d0804309ae 0x6c400a81c3077a 0xf0404a80d3005a 0xc4290867f0a46)))) (q (q (q (w 0x3b42e44031803a 0x2cc0048001087e 0x3fc07e80af0156 0x10ec21580e301ba) (w 0x61410682f708ba 0xb404780150342 0x13ba000c095023e 0x181c16582430c1a)) (q (w 0xc4c18c82810a46 0xaf411b82d10636 0x145c0168095002a 0x115c2af842d095a) (w 0x25400a81a1030a 0x148428c802d041a 0x20c0034009803a 0x1b6c1fb86850bb6))) (q (q (w 0xd0c02286590772 0x42904043857a 0xca000c009003a 0x2615e82cd0136) (w 0x2430380750771 0x4b421a84ff0abe 0x13c4054811d01ba 0x26c00380cb033a)) (q (w 0x1514166817f0116 0x14bc00a802d0342 0xaf404a801d0062 0x10c20740338cf2) (w 0xcbc00e80330772 0x15d2019c01d09c2 0x1a2400440438bd2 0x474291812d09e6))))) (q (q (q (q (w 0x1c06584e701ea 0x5fc045809b05f2 0xb40d0851b059a 0x145433c82bd002a) (w 0x202004c0950062 0x241de81ed0d2a 0x540e184d70cf2 0xb40d8809501a6)) (q (w 0x63c32e40098066 0x600080088067 0xbe418d831900fd 0x25400a802d05a2) (w 0x428c801d0a42 0xc428a40018a2e 0x106a022c36f0013 0x25406980150386))) (q (q (w 0x352038c02d0362 0x5bc21486f90536 0xc1288171035e 0x1401681b1003a) (w 0x416a80310c96 0xe00a81c30686 0xfc0bb83010b51 0x160008095002a)) (q (w 0x37430182f501ad 0x119c21d848b01c2 0x196400181450392 0xa9c258800509f6) (w 0x5405b802d0342 0x2540008009008a 0x1a4105841e8007 0x10d42dc84af07fa)))) (q (q (q (w 0x112402c80dd086e 0x6c013814907de 0x5140c486cd06b6 0x6841a783950392) (w 0x2dc16a8031005a 0xd0c00a80950002 0x61c0ff8518800b 0x1a410c832508be)) (q (w 0x10a41ad83ef048e 0x11fc23185630686 0x184401a8469096a 0x38401c80dd011a) (w 0x14233843b0016 0x2dc016800300e2 0x2540008009002a 0x7342b982cc8007))) (q (q (w 0x374045800302a6 0x2dc00284670876 0x1c404a8001002a 0x241bb80450a36) (w 0x114c23e82968007 0x86c259832505e2 0x128c2428333050a 0xc0414882210d8e)) (q (w 0x1615383c102ee 0xe34002803f09e5 0x5401683770cb2 0x1628d80950002) (w 0xac0ca85c70c11 0x10a437c8247005e 0x6c0a985a700de 0x81c26b852d000e)))))) (q (q (q (q (q (w 0x25400a820d0416 0x7341a18001005a 0x17c4231400b89e6 0x5140af81c90696) (w 0x4ac13386968037 0x65408a824d05f2 0x1b34017802b02de 0x6c21486f906b6)) (q (w 0x2e427383bd0016 0x13cc08083eb0782 0xc400e81a10a32 0xb400a80b705aa) (w 0x146c1a180950002 0xc08b8377000a 0x74290800906de 0xe0f385008003))) (q (q (w 0x662002c3630a35 0x5a004c23f0586 0x11c302400b8796 0xedc0588020802b) (w 0xedc24a855d015a 0x154c35782ba802f 0x5e18180168037 0xc1c15e855b0c55)) (q (w 0x860d38500803b 0x81c0d1860d001d 0x29a007c3c1064a 0x27428040278362) (w 0xb60dd85008057 0x1402018c1e50a01 0x694280403983ba 0x11609a8500807f)))) (q (q (q (w 0x4f2023c13b0a01 0x6c404340598362 0x1be2e5850080d3 0x1402038c57d0a01) (w 0x161c28040758be6 0x1fe04b850080f3 0x1402040c6d70a01 0x4fc28040838b56)) (q (w 0x2560d88102810f 0x140204bc24b0a01 0x6c41344085810a 0x2960528500813b) (w 0x1402053c1d70a01 0x6c413c40ab82d6 0x2ce0df8500815b 0x37a05cc1830a01))) (q (q (w 0xde429240bf8bd2 0x32e1b484f68187 0x19d206ac3630a69 0xa40418085075a) (w 0xa604b826d04ee 0x96416f83ad0cdd 0x21615e855a8107 0xb0404e8011000d)) (q (w 0x2632f80090cfa 0x31a008c66d0ad9 0x19e400340978802 0x25c15e8635013b) (w 0x31e137847a812f 0x344083864505c5 0x174c14040d1838e 0x34206bc25b0af2))))) (q (q (q (q (w 0x25e2008097057a 0x1ec2bc81070501 0x1c4003407b8802 0x199c01340d18d0e) (w 0xaf403d809701a2 0x1c06080d6804f 0x1ee200809f0132 0x19b404d81c7000d)) (q (w 0x100415e807b004e 0xb2a013c2bd059a 0xef4016832d075a 0xd22016c23f0cfa) (w 0x9dc03dc27302ba 0x24c1658165075a 0x8fc1de8197015a 0x32c29b402d805a))) (q (q (w 0x14e40f585390002 0x2cc33a80c2812f 0x21a04cc0970142 0x5a40e94087848a) (w 0xcb42928087000e 0x11403f806f009e 0x13da027c0970142 0x25a037c04f0132)) (q (w 0x13e02784f706f2 0xbe072802f04e5 0x1440178047000d 0x13c292823f0d3a) (w 0xf62017c0a100de 0x14423c4047874a 0xbdc22c404f8d3a 0x8fc03d406f841a)))) (q (q (q (w 0x1a7402882bf075a 0x95a027c65f009e 0xda428e4051855e 0x1fe12e827080f7) (w 0x1b1433082c90095 0x12bc2ae8301016e 0x134028404b8122 0x15742578598809b)) (q (w 0x21e15c800680a3 0x1c404bc02b000d 0xdc0a840718d7e 0x4c201bc1e9007a) (w 0xabc140403d88aa 0xc041c780508133 0x26e184821c80a3 0x96c32283210015))) (q (q (w 0x1332005c59f003a 0x62c2fb409f86d2 0x286110855f095e 0x6600c82b50c45) (w 0x429b802d01a9 0x429b83670a4a 0x11602284f2805b 0x2b610682f707b9)) (q (w 0x13ca059c5b70501 0x1a0c04e40c183c2 0xc9c140409d857a 0xc9c04140c38642) (w 0x19609280648107 0x13ca02bc12500ad 0x18c279405f80be 0x14e02984f280c7)))))))) (q (q (q (q (q (q (q (w 0x13ca01cc03909e5 0x4cc27940cb82a6 0x35609b84f281a3 0x13ca02ec05d09e5) (w 0xc427940d7829e 0xe00184f28063 0xbf202cc15b00b1 0x60402c40d985e2)) (q (w 0xef202cc34d0692 0x13c28a40db8b02 0x1f411340e38a36 0x37c00681b681cb) (w 0x428e400d8122 0x3b600984d081d7 0xa54094823d000d 0x9643618343056a))) (q (q (w 0x19b4062830681eb 0x20c18380b2818b 0x18c29f82590107 0x1a059c37506ca) (w 0x113a07cc05d00a6 0x20206ac34301aa 0x7615e801d04b6 0x1d202cc3ad00b1)) (q (w 0x81c0444075808a 0x8fc02c82ca8103 0x2261b2853e80b3 0x3f630f831d0501) (w 0xe406b80cf014d 0xbe018802e814f 0xa82018c2a300a9 0x20a01dc5e50076)))) (q (q (q (w 0xa9202ac25900c6 0x81c1e1406385ea 0x2fe05f845e8107 0xa02005c2bd0015) (w 0x2c20982cf0802 0x2e1da80fb010a 0xd32042c6930c71 0x33e0c7841d05ca)) (q (w 0xf3c17780690cc9 0x19c1a182bd019e 0xf6c294834303c6 0xbaa034c5b100d6) (w 0x7bc17381db04c2 0x6ac1a940cf81de 0x4e41ad800707f6 0x3541a181ef019e))) (q (q (w 0xaf403480ef0a52 0x7f2034c06b07b6 0x199401080070196 0x78c1a6818f079e) (w 0x14a406a80450686 0xaf403583db00d2 0x16b42df864480d3 0x1892035c66d018a)) (q (w 0xdd403440c58bd2 0xb2c121852880d3 0x14a40c7841c8197 0x2bc33880dd0116) (w 0x2be03483270642 0x63c1a680d105a5 0x33e294822f0686 0x32a068c4010989))))) (q (q (q (q (w 0xc9c1908281057a 0xa04068805500d2 0xdcc03483270642 0xdd403483190016) (w 0x135c08d84e68017 0x33c057850c80ab 0xc8419382bd01f6 0xdcc03483eb0c76)) (q (w 0x4404a40af8016 0x9cc012805d059a 0x8e415e82590c5a 0xa040578085004b) (w 0x34c03483270642 0x31a02ec3750016 0x1ac2d280110566 0x18ec26984b70472))) (q (q (w 0xfac08f8123023a 0xc9c19082810656 0x14a402282888023 0x174193832101f6) (w 0x1a41b9800b0022 0xa0415e859f06ea 0x2e03483270642 0xa0404480b30049)) (q (w 0x2c29383270642 0xdd4034831906e6 0xdcc0058527003a 0x103a005c0690632) (w 0x461dc82390186 0x191a00ec32903f1 0xda429f405d86d2 0x1a2c06a800680d3)))) (q (q (q (w 0xc5c0194007857a 0x82c22f40338626 0xd9c0754089840e 0x409340958a3e) (w 0x25604a8514815f 0xaf42cf863f05a1 0x14641c7801509ce 0x426185230a3a)) (q (w 0x13ba059c02701e2 0x2cc04a40c38c7e 0x164405640b38a3e 0x4416540c7830a) (w 0x31c26b806b0d02 0x1484349851b06fa 0xaf41de82e90a32 0x254059858f0cfe))) (q (q (w 0x147c07881a10a3e 0x1ae000824e8023 0x17204fc001013d 0x25400880010d26) (w 0x25402780118a3e 0x15041b880da80bb 0x17406d83690002 0x89a008c51f0022)) (q (w 0x12bc1868553031a 0x19202ec30b0aba 0xac416e40658c7a 0x1242eb80e88167) (w 0x31e1cb82548093 0x12602f85810091 0x17e28f80110059 0xf2065c3010a45)))))) (q (q (q (q (q (w 0x158421e8189091e 0x534102820901ce 0x142c04780c9016e 0x326075851e807b) (w 0x994261836301c5 0x17c065803d0192 0x12425c403d812a 0xda408b84c300aa)) (q (w 0xf408f812101d6 0x16241dc403d8a3e 0x30201ec03d0a3e 0x12628f800100f6) (w 0xda4266804f0a81 0x326060800106e2 0x15426180610971 0xf202ac11f0242))) (q (q (w 0x764285403d8092 0x192402784c280c3 0x25428f80610bbe 0xda030c05f007a) (w 0x3040378437090e 0x25428f80c9011e 0x154030803d00be 0x135c04a851f00c2)) (q (w 0xc3c1bf40378a32 0x109c0a581f507b2 0x115c21684af095a 0xe3c0d08147036a) (w 0x2bc28f403d8782 0xdc124851e80ab 0x834047803c80bf 0x130c03b80e2807b)))) (q (q (q (w 0x147433f8523007a 0x4428b850b0002 0x1ea01ec2650a3e 0xf2030c51f0002) (w 0x17c01b80950092 0x134140403789ae 0x8fc002403d8126 0x1a4425c8057007a)) (q (w 0x5402884e7090a 0xc041c7852d016e 0x163c08285230bbe 0x3ac28c85210a16) (w 0xb401b80950182 0x4603080110a3e 0x5616583ad0449 0x191a01ec23f04ee))) (q (q (w 0x42024c66d00b2 0xf2008c51f0492 0x25400282b901f2 0xdc00880eb07aa) (w 0x4602a80058a3e 0x441b480010091 0x1600280370a3e 0xedc24a804b00e5)) (q (w 0x1b940624011800a 0xc141f6403788be 0xdcc002403d8722 0x12e0bc85488093) (w 0x1ad422f816d0085 0x10e0d085630106 0x10b421e8081017d 0x17405a800e809b))))) (q (q (q (q (w 0xf04192855d0082 0x1474329851a801f 0x4ac25583d906f6 0xd540da81b9074a) (w 0x11e02381b48083 0x146291800b0a2d 0x173a02ac0d5010d 0x18fa02bc3290646)) (q (w 0x9c27683db0802 0x124349852a80b3 0x30a02ec0050c72 0x181c31281450d7a) (w 0x8b408e80cc80bf 0xf6c20080a900be 0x127c21e84690c5a 0x1454002836d076e))) (q (q (w 0xc8c012828080bf 0x17a012c3db0652 0x16202fc05d0092 0xedc24f84690c0e) (w 0x118407a4059800a 0x2c013850f0c1e 0x1454002805904b2 0x144024805d00be)) (q (w 0x15202cc517000a 0x148202ec34305b6 0x16600280590026 0x145202fc1110165) (w 0x47427240618092 0x37c01a82410a1e 0xedc24f843d0bca 0x18b40548027000a)))) (q (q (q (w 0x1be1598098806b 0x16403bc3650009 0x1ee1a7823080b3 0x20e19f834101f9) (w 0x21e26e802509b5 0x1342f4801f0c49 0x2240408469006e 0x21200fc42d07fa)) (q (w 0x4bc05486e30c5a 0x12421e801f001a 0x68424b856300fa 0xf04050849f085a) (w 0x4ac02c83b7092a 0x145a00fc0050b66 0xd42754025804a 0x145400f851d004a))) (q (q (w 0x21c269401f8092 0x1b402b80a2804b 0x9400285170d7e 0x22c28a8005041e) (w 0x7e0248059003e 0xc9403180d908a5 0x47404d803103aa 0x125c2b183c1003e)) (q (w 0x12742458495095e 0x7e0028059076e 0x6ca012c08101c9 0x89c23a860d088a) (w 0xc9401e800f0036 0x127424583c1050a 0xc042a980250122 0x158c24a84af0426))))))) (q (q (q (q (q (w 0xedc24f842d092e 0x7c00b8011000a 0x3e00280590092 0x46292800b0a61) (w 0x6e002800f00a1 0x38418183310085 0x62422583a70176 0x2dc048808d0c4a)) (q (w 0x11a40d08073072a 0x157424b849f087a 0x7e00283b7092a 0x12e4091803b03d1) (w 0xdf4023820300ca 0x10b4285805d0a36 0x12742458563093e 0x9600283b7092e))) (q (q (w 0x148c08880c70b9d 0x94045850b01de 0x7c28a84d709ce 0x6c28e8005041e) (w 0x5c0248059001e 0x1400d80590092 0x9c28b400f80ee 0x3cc14040178a2a)) (q (w 0x169415685710ba2 0x158c07b80408037 0xedc24f842d092e 0xdb4002401f800a) (w 0x139c2068082804b 0x146428a801f0232 0x141ea83b507d6 0x148c02f8040803f)))) (q (q (q (w 0x7c28c851509ce 0x125c2b1849f085a 0x135a00fc005076e 0x145427381190036) (w 0x7c047808b0a32 0x1dc0248059001e 0x3c00b85188037 0x17416b400f8092)) (q (w 0x145428e850b09ae 0x10f40878077000a 0x5e00283b7093e 0xe9c011810901c1) (w 0x8cc039401f8162 0x87c00f8365000a 0x6841ca8631001a 0x10b423480b1002e))) (q (q (w 0x127c21e84950aba 0x6c0078005076e 0x3600283750092 0x132c26683430031) (w 0x124262802500ee 0x131c002800b057a 0x154004400f801a 0x8fc16182b102fa)) (q (w 0x1704024800d098a 0x132405e800d000a 0x1fa004c00d000a 0x2b425e805500a6) (w 0x8fc1a4822506f6 0xedc24b85630686 0x13141ea80050012 0x342e08049001a))))) (q (q (q (q (w 0x1400680bd000a 0x14006800f01da 0x12004c00506ea 0x13c030400585ae) (w 0x1e4002c0050012 0x8441bc802e8013 0x2402780ab0026 0x260278095000a)) (q (w 0x1afc01580f50461 0x1b64002853b0016 0x12c33b86d88017 0x2c16a804500f6) (w 0x9ca005c375000a 0x8fc038825b00a6 0x131c089800d800a 0x3e004800b0026))) (q (q (w 0x8405c83e10cc9 0x194c1a6801d000e 0x16c27480fb0686 0x4415e80450a4e) (w 0x1e002800d0026 0x16d401580330139 0x3c0058005000e 0x29404b400786e6)) (q (w 0xfc01c80a700ea 0x340038067000a 0xd141b286e2800f 0x2c0098007008a) (w 0x1e1ba8373000a 0xe00280030779 0x147a005c0070a3e 0x1a4c0934007800e)))) (q (q (q (w 0x3600580070002 0x3e005806b000d 0x1c004809f0005 0x2dc14384ba8013) (w 0x77c049851100de 0xda4295823f0052 0x1a400280010602 0x2c1bb86a30002)) (q (w 0x1c006802d0012 0xda40014009801e 0x2c2c7854a8017 0x1c00780090002) (w 0x145433b817a800f 0x147c1b98005008a 0xc004c51f06ea 0x8fc00a80288017))) (w 0x49c002800707aa 0x600580090002 0x1924001851f05ae 0x2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2735175 : (runProg 5 (evenMask 217) (s2735175,get4 s2735175 0) p2735175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h56 h58 h59 h64 h96 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1496,(R Z3260 u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z441 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3724,(R u65 Z441 65)⟩,⟨(R Z719 u110 110),Z2388,(R (R Z4035 u32 32) u96 96),(R Z719 u110 110)⟩,⟨(R u85 Z1109 85),(R u56 Z2768 56),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1571,Z3325,(R u1 Z92 1)⟩,⟨(R u106 Z501 106),Z2016,Z3868,(R u106 Z501 106)⟩,⟨Z792,Z2420,(R (R Z4077 u32 32) u96 96),Z792⟩,⟨(R u57 Z1239 57),(R (R Z2856 u117 117) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z158,(R u106 Z1753 106),Z3456,Z158⟩,⟨Z547,(R u121 (R u106 Z2100 106) 121),Z3924,Z547⟩,⟨(R Z933 u81 81),(R (R Z2487 u108 108) u110 110),Z4141,(R Z933 u81 81)⟩,⟨(R Z1339 u122 122),(R u57 Z3106 57),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z185,Z1811,Z3572,Z185⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2219 u108 108) u123 123),Z3959,(R (R Z590 u28 28) u44 44)⟩,⟨Z1023,(R Z2646 u123 123),Z1023,Z1023⟩,⟨Z1429,Z3193,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1517,Z3296,(R u1 Z36 1)⟩,⟨Z455,(R u101 Z1934 101),Z3760,Z455⟩,⟨Z734,Z2392,Z4049,Z734⟩,⟨(R u21 Z1140 21),(R (R Z2802 u117 117) u120 120),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1577 u32 32),Z3333,(R u65 Z118 65)⟩,⟨Z512,Z2029,Z3876,Z512⟩,⟨Z808,Z2426,Z4106,Z808⟩,⟨(R u121 Z1274 121),(R u121 Z2939 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z172,Z1770,Z3500,Z172⟩,⟨Z555,(R u106 Z2152 106),Z3931,Z555⟩,⟨(R Z959 u17 17),(R (R Z2588 u116 116) u122 122),Z4152,(R Z959 u17 17)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z3132 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z288,Z1845,Z3579,Z288⟩,⟨(R Z617 u108 108),(R u37 Z2296 37),Z3969,(R Z617 u108 108)⟩,⟨(R Z1039 u116 116),(R u56 (R u52 Z2654 52) 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1436,(R (R Z3210 u110 110) u122 122),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1546,(R (R Z3315 u96 96) u120 120),(R u65 Z63 65)⟩,⟨Z473,(R u101 Z1985 101),Z3823,Z473⟩,⟨Z771,Z2401,Z4058,Z771⟩,⟨(R u85 Z1166 85),(R u56 Z2814 56),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1597,Z3351,(R u65 Z130 65)⟩,⟨Z519,Z2048,Z3881,Z519⟩,⟨(R Z906 u17 17),Z2439,Z4113,(R Z906 u17 17)⟩,⟨Z1288,(R u121 Z2944 121),Z1288,Z1288⟩⟩,⟨⟨Z176,(R Z1788 u33 33),Z3522,Z176⟩,⟨Z559,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3938,Z559⟩,⟨Z971,Z2613,Z971,Z971⟩,⟨Z1375,(R u121 Z3144 121),Z1375,Z1375⟩⟩,⟨⟨Z343,(R Z1867 u116 116),Z3651,Z343⟩,⟨Z647,Z2332,Z3979,Z647⟩,⟨(R u85 Z1062 85),(R u56 (R u52 Z2660 52) 56),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1446 u96 96),(R (R Z3234 u59 59) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1553,Z3319,(R u65 Z71 65)⟩,⟨(R u106 Z489 106),(R u101 Z1995 101),Z3860,(R u106 Z489 106)⟩,⟨Z778,Z2414,(R (R Z4070 u32 32) u96 96),Z778⟩,⟨Z1180,Z2850,Z1180,Z1180⟩⟩,⟨⟨Z150,(R u106 Z1749 106),Z3434,Z150⟩,⟨Z531,(R u57 Z2076 57),(R (R Z3903 u32 32) u96 96),Z531⟩,⟨Z927,(R (R Z2460 u44 44) u64 64),Z4130,Z927⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z181,Z1799,Z3564,Z181⟩,⟨Z576,(R (R Z2193 u44 44) u59 59),Z3949,Z576⟩,⟨(R Z983 u81 81),(R (R Z2641 u116 116) u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1392 u123 123),(R (R Z3180 u58 58) u64 64),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z405,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3670,Z405⟩,⟨Z681,Z2382,Z4025,Z681⟩,⟨(R u21 Z1083 21),(R u52 Z2667 52),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),Z3246,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1500,(R Z3263 u123 123),(R u65 Z19 65)⟩,⟨(R u65 Z446 65),(R u37 Z1907 37),Z3756,(R u65 Z446 65)⟩,⟨(R Z720 u110 110),Z2389,Z4038,(R Z720 u110 110)⟩,⟨(R u85 Z1111 85),Z2796,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1572,Z3327,(R u1 Z104 1)⟩,⟨(R u106 Z503 106),(R u56 Z2019 56),Z3873,(R u106 Z503 106)⟩,⟨Z795,Z2421,(R (R Z4078 u32 32) u96 96),Z795⟩,⟨(R u57 Z1242 57),(R u57 Z2924 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z159,(R u106 Z1755 106),Z3465,Z159⟩,⟨Z550,(R u121 Z2102 121),(R (R Z3925 u32 32) u96 96),Z550⟩,⟨(R Z934 u81 81),(R u121 Z2516 121),Z4145,(R Z934 u81 81)⟩,⟨Z1341,(R u57 Z3112 57),Z1341,Z1341⟩⟩,⟨⟨Z187,(R Z1813 u97 97),Z3574,Z187⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2220 u108 108) u123 123),Z3963,(R (R Z591 u28 28) u44 44)⟩,⟨Z1026,(R u56 (R u52 Z2648 52) 56),Z1026,Z1026⟩,⟨Z1430,(R (R Z3205 u110 110) u122 122),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1518,Z3302,(R u1 Z37 1)⟩,⟨Z459,(R u101 Z1937 101),Z3762,Z459⟩,⟨Z747,Z2394,(R (R Z4050 u32 32) u96 96),Z747⟩,⟨(R u21 Z1142 21),(R (R Z2803 u117 117) u120 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1591,Z3337,(R u65 Z127 65)⟩,⟨Z515,(R u56 Z2031 56),Z3878,Z515⟩,⟨Z883,Z2427,Z4107,Z883⟩,⟨(R u121 Z1277 121),(R u121 Z2940 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z173,Z1774,Z3505,Z173⟩,⟨Z556,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3932,Z556⟩,⟨Z968,(R (R Z2589 u116 116) u122 122),Z4153,Z968⟩,⟨Z1369,(R u121 Z3137 121),Z1369,Z1369⟩⟩,⟨⟨Z331,Z1848,Z3608,Z331⟩,⟨Z619,(R u101 Z2316 101),Z3971,Z619⟩,⟨(R Z1040 u116 116),(R u52 Z2655 52),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1440,Z3211,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1547 u96 96),(R (R Z3316 u96 96) u120 120),(R u65 Z65 65)⟩,⟨Z476,(R u101 Z1986 101),Z3854,Z476⟩,⟨Z773,Z2409,Z4062,Z773⟩,⟨(R u85 Z1168 85),(R u56 Z2815 56),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z139,Z1598,Z3412,Z139⟩,⟨Z520,Z2050,Z3883,Z520⟩,⟨Z922,(R (R Z2456 u44 44) u64 64),Z4124,Z922⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z177,Z1796,Z3524,Z177⟩,⟨Z565,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3940,Z565⟩,⟨Z972,Z2632,Z972,Z972⟩,⟨(R Z1389 u123 123),(R Z3155 u117 117),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z400,(R (R Z1868 u108 108) u116 116),Z3652,Z400⟩,⟨Z648,Z2333,(R (R Z4019 u32 32) u96 96),Z648⟩,⟨(R u85 Z1066 85),(R u56 (R u52 Z2664 52) 56),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1447,(R (R Z3236 u59 59) u64 64),Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z88,Z1566,Z3321,Z88⟩,⟨(R u106 Z492 106),(R u101 Z1996 101),Z3861,(R u106 Z492 106)⟩,⟨Z781,Z2415,(R (R Z4071 u32 32) u96 96),Z781⟩,⟨Z1214,Z2851,Z1214,Z1214⟩⟩,⟨⟨Z152,Z1750,Z3437,Z152⟩,⟨Z532,(R u57 Z2080 57),Z3911,Z532⟩,⟨Z929,(R (R Z2461 u44 44) u64 64),Z4131,Z929⟩,⟨Z1328,(R (R (R Z3100 u116 116) u122 122) u123 123),Z1328,Z1328⟩⟩,⟨⟨Z182,Z1800,Z3566,Z182⟩,⟨(R Z586 u28 28),(R (R Z2194 u44 44) u59 59),Z3951,(R Z586 u28 28)⟩,⟨Z989,(R (R Z2642 u116 116) u123 123),Z989,Z989⟩,⟨(R Z1393 u123 123),(R (R Z3181 u58 58) u64 64),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1889 101),Z3716,(R u65 Z434 65)⟩,⟨Z687,Z2383,Z4026,Z687⟩,⟨(R u85 Z1103 85),Z2753,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1482 85),Z3252,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1506,Z3291,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u37 Z1908 37),Z3758,(R u65 Z447 65)⟩,⟨(R Z721 u110 110),Z2390,Z4042,(R Z721 u110 110)⟩,⟨(R u85 Z1112 85),Z2797,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1573,Z3328,(R u65 Z116 65)⟩,⟨(R u106 Z505 106),(R u56 Z2025 56),Z3874,(R u106 Z505 106)⟩,⟨Z805,Z2424,Z4104,Z805⟩,⟨(R u121 Z1265 121),(R u57 Z2925 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z161,(R u106 Z1758 106),Z3491,Z161⟩,⟨Z551,(R u121 Z2106 121),Z3928,Z551⟩,⟨Z936,Z2541,Z4146,Z936⟩,⟨(R (R Z1363 u28 28) u59 59),(R u57 Z3117 57),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z284,Z1818,Z3575,Z284⟩,⟨(R Z615 u108 108),(R (R Z2221 u108 108) u123 123),Z3965,(R Z615 u108 108)⟩,⟨Z1029,(R u56 (R u52 Z2652 52) 56),Z1029,Z1029⟩,⟨Z1434,(R (R Z3207 u110 110) u122 122),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1519,(R (R Z3312 u96 96) u120 120),(R u1 Z38 1)⟩,⟨Z462,(R u101 Z1941 101),Z3763,Z462⟩,⟨Z749,Z2395,Z4053,Z749⟩,⟨(R u21 Z1144 21),Z2806,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1592,Z3339,(R u65 Z128 65)⟩,⟨Z516,Z2042,Z3879,Z516⟩,⟨Z898,Z2429,Z4111,Z898⟩,⟨(R u121 Z1280 121),(R u121 Z2942 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z174,Z1782,Z3519,Z174⟩,⟨Z557,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3933,Z557⟩,⟨Z969,(R (R Z2591 u116 116) u122 122),Z4165,Z969⟩,⟨Z1370,(R u121 Z3138 121),Z1370,Z1370⟩⟩,⟨⟨Z334,(R (R Z1865 u108 108) u116 116),Z3610,Z334⟩,⟨(R Z644 u5 5),(R u101 Z2317 101),Z3972,(R Z644 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 (R u52 Z2658 52) 56),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1441 u96 96),(R (R Z3232 u59 59) u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1548 u96 96),Z3317,(R u65 Z69 65)⟩,⟨(R Z481 u42 42),(R u101 Z1987 101),Z3858,(R Z481 u42 42)⟩,⟨Z775,Z2412,(R (R Z4067 u32 32) u96 96),Z775⟩,⟨(R u85 Z1170 85),Z2824,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z141,(R Z1603 u96 96),Z3432,Z141⟩,⟨Z521,(R Z2058 u120 120),Z3886,Z521⟩,⟨Z924,(R (R Z2458 u44 44) u64 64),Z4125,Z924⟩,⟨(R (R Z1311 u28 28) u58 58),Z3052,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z179,Z1797,Z3525,Z179⟩,⟨Z566,Z2170,Z3945,Z566⟩,⟨Z980,Z2636,Z980,Z980⟩,⟨(R Z1390 u123 123),Z3158,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z401,(R (R Z1869 u108 108) u116 116),Z3665,Z401⟩,⟨Z651,Z2343,Z4022,Z651⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u56 (R u52 Z2665 52) 56),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z3239,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1569,Z3322,(R u1 Z89 1)⟩,⟨(R u106 Z495 106),(R u101 Z1998 101),Z3863,(R u106 Z495 106)⟩,⟨Z784,Z2417,(R (R Z4072 u32 32) u96 96),Z784⟩,⟨Z1220,(R (R Z2853 u117 117) u120 120),Z1220,Z1220⟩⟩,⟨⟨Z155,Z1751,Z3439,Z155⟩,⟨Z543,(R u121 (R u106 Z2093 106) 121),Z3918,Z543⟩,⟨(R Z930 u81 81),(R (R Z2483 u108 108) u110 110),Z4133,(R Z930 u81 81)⟩,⟨(R Z1337 u122 122),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z183,Z1801,Z3569,Z183⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2195 u44 44) u59 59),Z3954,(R (R Z588 u28 28) u44 44)⟩,⟨Z992,(R (R Z2644 u116 116) u123 123),Z992,Z992⟩,⟨Z1422,(R (R Z3184 u58 58) u64 64),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1891 101),Z3719,(R u65 Z437 65)⟩,⟨Z694,Z2386,Z4031,Z694⟩,⟨(R u85 Z1106 85),(R u56 Z2764 56),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u85 Z1490 85),(R Z3258 u123 123),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1507,Z3293,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u101 Z1932 101),Z3759,(R u65 Z449 65)⟩,⟨(R Z723 u110 110),Z2391,Z4047,(R Z723 u110 110)⟩,⟨Z1129,Z2798,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R Z1574 u32 32),Z3331,(R u65 Z117 65)⟩,⟨Z506,(R u56 Z2028 56),Z3875,Z506⟩,⟨Z807,Z2425,Z4105,Z807⟩,⟨(R u121 Z1271 121),(R u57 Z2928 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z164,Z1765,Z3495,Z164⟩,⟨Z554,(R u121 Z2109 121),Z3930,Z554⟩,⟨Z954,Z2586,Z4147,Z954⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z3118 57),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z287,(R Z1840 u44 44),Z3578,Z287⟩,⟨(R Z616 u108 108),(R Z2222 u123 123),(R (R Z3966 u32 32) u96 96),(R Z616 u108 108)⟩,⟨(R Z1038 u116 116),(R u56 (R u52 Z2653 52) 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1435,(R (R Z3209 u110 110) u122 122),Z1435,Z1435⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,(R (R Z3314 u96 96) u120 120),(R u1 Z43 1)⟩,⟨Z471,(R u37 Z1959 37),Z3764,Z471⟩,⟨Z761,Z2399,Z4056,Z761⟩,⟨(R u85 Z1159 85),(R u56 Z2811 56),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1596,Z3341,(R u65 Z129 65)⟩,⟨Z518,Z2044,Z3880,Z518⟩,⟨Z903,Z2435,Z4112,Z903⟩,⟨(R Z1282 u81 81),(R u121 Z2943 121),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z175,Z1785,Z3521,Z175⟩,⟨Z558,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3937,Z558⟩,⟨Z970,Z2594,Z4166,Z970⟩,⟨Z1372,(R u121 Z3143 121),Z1372,Z1372⟩⟩,⟨⟨Z335,(R Z1866 u108 108),Z3611,Z335⟩,⟨Z645,(R Z2325 u110 110),Z3973,Z645⟩,⟨(R u85 Z1060 85),(R u56 (R u52 Z2659 52) 56),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1443 u96 96),(R (R Z3233 u59 59) u64 64),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1550 u96 96),Z3318,(R u65 Z70 65)⟩,⟨Z488,(R u101 Z1988 101),Z3859,Z488⟩,⟨Z777,Z2413,(R (R Z4069 u32 32) u96 96),Z777⟩,⟨(R u85 Z1171 85),Z2849,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z149,Z1712,Z3433,Z149⟩,⟨Z522,Z2064,Z3897,Z522⟩,⟨Z925,(R Z2459 u64 64),Z4126,Z925⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z180,Z1798,Z3563,Z180⟩,⟨Z567,(R (R Z2191 u44 44) u59 59),(R (R Z3946 u32 32) u96 96),Z567⟩,⟨Z982,Z2639,Z982,Z982⟩,⟨(R Z1391 u123 123),(R (R Z3179 u58 58) u64 64),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z403,(R (R Z1870 u108 108) u116 116),Z3668,Z403⟩,⟨Z671,Z2345,Z4024,Z671⟩,⟨(R u21 Z1081 21),(R u56 (R u52 Z2666 52) 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1467 21),Z3245,(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1570,Z3323,(R u1 Z91 1)⟩,⟨(R u106 Z500 106),Z2011,Z3864,(R u106 Z500 106)⟩,⟨Z790,Z2418,(R (R Z4076 u32 32) u96 96),Z790⟩,⟨Z1235,(R (R Z2855 u117 117) u120 120),Z1235,Z1235⟩⟩,⟨⟨Z156,(R u106 Z1752 106),Z3446,Z156⟩,⟨Z544,(R u121 (R u106 Z2096 106) 121),Z3922,Z544⟩,⟨(R Z932 u81 81),(R (R Z2484 u108 108) u110 110),Z4134,(R Z932 u81 81)⟩,⟨(R Z1338 u122 122),Z3105,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z184,Z1808,Z3570,Z184⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2217 u108 108) u123 123),Z3958,(R (R Z589 u28 28) u44 44)⟩,⟨Z1017,(R (R Z2645 u116 116) u123 123),Z1017,Z1017⟩,⟨Z1424,Z3186,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1895 101),Z3722,(R u65 Z440 65)⟩,⟨Z697,Z2387,Z4032,Z697⟩,⟨(R u85 Z1107 85),(R u56 Z2767 56),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1493 85),(R Z3259 u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2735175 ok2735175)
