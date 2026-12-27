import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 127007486173319) (lf 140753462198480)) (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 7449600047) (lf 53331750395977) (lf 141304358969537)) (node (node (lf 99516339626131) (lf 16913465468) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530086) (lf 68725987057693) (lf 3408183)) (node (lf 981886983818403986) (lf 11732696719620923932718) (lf 129757741859012) (lf 3359103))) (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 936859236700815496) (lf 1728691)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 15101206673) (lf 3195139)) (node (lf 47830433718279) (lf 106115288703129) (lf 16980353181) (lf 3227975)) (node (lf 14966841505) (lf 17114325167) (lf 6913040457) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 5436448837) (lf 17114816699)) (node (node (lf 927837190414786694) (lf 138551887888456) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460881) (lf 14765670548) (lf 3277079)) (node (lf 118209782145171) (lf 483379) (lf 140202833862863) (lf 3539287)) (node (lf 15101075617) (lf 811075) (lf 15906676909) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 105565330604086) (lf 13745036271623) (lf 13745036271623)) (lf 401453) (lf 7449747535) (lf 1720444884831944766)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 101716973740197) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 101715094446217) (lf 8389140525) (lf 141302345490593) (lf 3309933)) (node (lf 1466531) (lf 8412634141899923931268) (lf 17114718415) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 13423108168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 8486430125394151096454) (lf 140753461969072)) (node (node (lf 92919001325701) (lf 12885778496) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 123709085573321) (lf 141304224751841)) (node (lf 10537345173) (lf 855784546461073558) (lf 123709890977949) (lf 3277117)) (node (lf 121506840682651) (lf 140200686117051) (lf 1892455) (lf 3506559))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 114362699776136) (lf 17181909176)) (node (node (lf 112710479093893) (lf 2031811) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 5839151123) (lf 3293443)) (node (lf 10256777044238822162438) (lf 136901614280857) (lf 53332690034775) (lf 3539273)) (node (lf 999903581619568790) (lf 175926223028272) (lf 893035) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 5167947789) (lf 8389501021)) (node (node (lf 10035389090457605734408) (lf 126458199326806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3557187603) (lf 1761367) (lf 3473689)) (node (lf 118209782145159) (lf 12550824091) (lf 14967070935) (lf 3342685)) (node (lf 106113677893777) (lf 1859779) (lf 139104127590605) (lf 16644243480))) (node (node (node (lf 22541666164741) (lf 117659958689846) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 16040730831) (lf 141304358985919)) (node (node (lf 14161240211) (lf 139653278580836) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 14832853147) (lf 3326251)) (node (lf 828750302635278484) (lf 8389042205) (lf 9445746397716005126304) (lf 3342703)) (node (lf 29139809902597) (lf 47833655336967) (lf 140203773452463) (lf 16644276252)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 4899528713) (lf 811091)) (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 14027448465) (lf 141304224555201)) (node (lf 10537312389) (lf 136901614297269) (lf 15101305037) (lf 3350935)) (node (lf 990879889489084564) (lf 140200686117039) (lf 13208364209366475784230) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1794253) (lf 8523849851)) (node (node (lf 1216014783430647814) (lf 17047249022) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97318390276241) (lf 1728659) (lf 3514795)) (node (lf 10268893319) (lf 136901614182553) (lf 69825498701903) (lf 3260747)) (node (lf 10805813401) (lf 1153027620231119024) (lf 1958123) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 14832738501) (lf 1153060609606910172)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 1540282755446259734) (lf 3178789)) (node (lf 153933305790484) (lf 4362559517) (lf 17114587351) (lf 3440993)) (node (lf 123708011454609) (lf 125907840344261) (lf 1957999) (lf 10940022812))) (node (node (node (lf 40133852274697) (lf 12214689846) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 13893165199) (lf 1153061709118423230)) (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036711974) (lf 14698569883) (lf 3244337)) (node (lf 1270046982634954770) (lf 35738356244535) (lf 6913040483) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 16040960209) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 110514274869385) (lf 2056403)) (node (node (lf 7379382255801213173892) (lf 14362894422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622121) (lf 15101206733) (lf 17248821441)) (node (lf 1237015) (lf 101717107875993) (lf 123709890863261) (lf 3506497)) (node (lf 12819112091) (lf 17114325179) (lf 130857387704486) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 1925327) (lf 17114833147)) (node (node (lf 13892722831) (lf 126457259802696) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 14832787653) (lf 3293455)) (node (lf 118207768879239) (lf 9150418326558640242840) (lf 140202833862875) (lf 3359063)) (node (lf 10805780625) (lf 1597507) (lf 68726792429645) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 15906480269) (lf 140754468831452)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 118211594469526) (lf 3424553)) (node (lf 84122774184073) (lf 4362510381) (lf 1585320401457348688) (lf 3539297)) (node (lf 319523) (lf 125907571875973) (lf 13503516619794991923246) (lf 105563585773596))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 8781650092566125265038) (lf 17249067261)) (node (node (lf 10182836931262867980292) (lf 16912449643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101717107957927) (lf 68725987057755) (lf 3391797)) (node (lf 120407060603027) (lf 69823350956079) (lf 7315693605) (lf 3375485)) (node (lf 99517145063557) (lf 118210990497927) (lf 17248919761) (lf 12215148598))))) (node (node (node (node (node (lf 548869) (lf 1335363) (lf 548869) (lf 548869)) (lf 6641602578041397330052) (lf 127008023044231) (lf 140753462198448)) (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 91277957943850287122137102) (lf 53331750395921) (lf 17249067233)) (node (node (lf 10537312403) (lf 17047683198) (lf 10537312403) (lf 10537312403)) (lf 855785096552530070) (lf 12839492372788972978204) (lf 3424567)) (node (lf 1286173) (lf 11732696719070832541742) (lf 129757741858980) (lf 3383707))) (node (node (node (lf 2483101701) (lf 17046683683) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 936859236700815496) (lf 137454121795762)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 8265082710607389065360) (lf 3227907)) (node (lf 47832447000599) (lf 136902151184565) (lf 139103053652125) (lf 3260743)) (node (lf 12819062935) (lf 9371810785588751548590) (lf 6913040425) (lf 126453501706256))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 6241787981) (lf 16846119099)) (node (node (lf 44533509398537) (lf 139651399532616) (lf 44533509398537) (lf 44533509398537)) (lf 7084346957107568115856) (lf 14094467220) (lf 3375385)) (node (lf 12282159239) (lf 4228341811) (lf 15101321423) (lf 3359067)) (node (lf 88521223381137) (lf 1614019) (lf 16980484301) (lf 125354526933016))) (node (node (node (lf 22541666164743) (lf 12214362166) (lf 22541666164743) (lf 22541666164743)) (lf 892973) (lf 7449731143) (lf 1720444884026638398)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 101716973625493) (lf 14967087323) (lf 3244331)) (node (lf 101715631349897) (lf 8389140509) (lf 1153045214564942032) (lf 3211631)) (node (lf 1859747) (lf 1630279) (lf 17114718383) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 8486466157489704943750) (lf 140753327751344)) (node (node (lf 110511187370117) (lf 15772155968) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 14027448521) (lf 141304224751809)) (node (lf 10268876933) (lf 106115288719541) (lf 16980353243) (lf 3211583)) (node (lf 121506572230797) (lf 12953575607) (lf 7449927751) (lf 3539327))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 2039992)) (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 12953460911) (lf 6107586579) (lf 3326211)) (node (lf 10268893331) (lf 106115288604825) (lf 69825498701915) (lf 3162443)) (node (lf 999903581619568782) (lf 106115691389105) (lf 909419) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 828759099802173576) (lf 14027432133) (lf 1711436586065690716)) (node (node (lf 114909770817679) (lf 14362173526) (lf 114909770817679) (lf 114909770817679)) (lf 3691405331) (lf 1540282755446358086) (lf 3490073)) (node (lf 7896026202252887867526) (lf 16845856923) (lf 17114587355) (lf 3318163)) (node (lf 123705863938193) (lf 1613893) (lf 139104127590573) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 15906218149) (lf 14027448463) (lf 140204578824415)) (node (node (lf 7748434236364146507923) (lf 15435915366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517749035156) (lf 14967070931) (lf 3457327)) (node (lf 828746454143238280) (lf 8388976669) (lf 1153045214564843680) (lf 3482023)) (node (lf 55528894308389) (lf 56630687948871) (lf 131407143362735) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 5436416009) (lf 679987)) (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 123709085556937) (lf 17249018081)) (node (lf 12147990677) (lf 106115288719529) (lf 16980386013) (lf 3375425)) (node (lf 990879889489084556) (lf 17114341567) (lf 127008828350631) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 3288670247) (lf 1925325) (lf 8389615707)) (node (node (lf 9731956871) (lf 117661166649416) (lf 9731956871) (lf 9731956871)) (lf 11879686313) (lf 14698602707) (lf 3547567)) (node (lf 12282175639) (lf 7084382990303170461848) (lf 69825364451415) (lf 3293515)) (node (lf 10805813393) (lf 1153027620231119008) (lf 1925347) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 15906480325) (lf 140754468946156)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 12617996332616565440534) (lf 3211559)) (node (lf 1261021641035644936) (lf 8389140539) (lf 17114587343) (lf 3473761)) (node (lf 8265006124671490523280) (lf 112713432342661) (lf 69826438291535) (lf 92369446043676))) (node (node (node (lf 40134926016521) (lf 15772074038) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 16040845519) (lf 1153061708313116862)) (node (node (lf 15944596496389) (lf 139653412798566) (lf 15944596496389) (lf 15944596496389)) (lf 1396149973036711958) (lf 16846119067) (lf 3326257)) (node (lf 10537361555) (lf 69823350956091) (lf 15504023779) (lf 3449251)) (node (lf 99517413531813) (lf 127007486189767) (lf 16040960177) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 2031651) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 114912455614601) (lf 2056371)) (node (node (lf 7379454317793297612932) (lf 15033172035) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416622097) (lf 14027432081) (lf 9482770506747171569856)) (node (lf 30238247673875) (lf 136901614297257) (lf 139103322218653) (lf 3522881)) (node (lf 12819112087) (lf 12819292335) (lf 127008761233574) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 1794243) (lf 16980599003)) (node (node (lf 11745222791) (lf 13422649416) (lf 11745222791) (lf 11745222791)) (lf 106114751733905) (lf 14161584277) (lf 3522833)) (node (lf 118209782161559) (lf 9150449853405433495704) (lf 15101321435) (lf 3408215)) (node (lf 12953329817) (lf 565315) (lf 13429720636300764741676) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 16644472884) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 8707854109071898083468) (lf 2089087)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 122060220711062) (lf 3457321)) (node (lf 101715094462613) (lf 4362510365) (lf 193520556818524) (lf 3391845)) (node (lf 417827) (lf 15369609413) (lf 17114718439) (lf 13087506460))) (node (node (node (lf 110510650499207) (lf 12885450816) (lf 110510650499207) (lf 110510650499207)) (lf 3154436111) (lf 1712209) (lf 141304359002337)) (node (node (lf 86321931657363) (lf 16913358972) (lf 86321931657363) (lf 86321931657363)) (lf 105015777091751) (lf 53332555816989) (lf 3506485)) (node (lf 120409073885339) (lf 69823216705591) (lf 13134568224772871192612) (lf 3391869)) (node (lf 125906229469349) (lf 127007083520135) (lf 17248919729) (lf 12885426211))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 8486466157489772093634) (lf 130857723101360)) (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 53331750363153) (lf 17249067201)) (node (node (lf 12147925139) (lf 139654889193596) (lf 12147925139) (lf 12147925139)) (lf 828762948696850582) (lf 15101305051) (lf 3506487)) (node (lf 6241361941) (lf 106115691405495) (lf 125909249589412) (lf 3408255))) (node (node (node (lf 1409392645) (lf 17046986878) (lf 1409392645) (lf 1409392645)) (lf 100617059360903) (lf 110514207752328) (lf 2097401)) (node (node (lf 112711552868493) (lf 876611) (lf 112711552868493) (lf 112711552868493)) (lf 97318524493969) (lf 1728595) (lf 3252619)) (node (lf 47832446984211) (lf 101716973658265) (lf 9298167940976811278492) (lf 3424585)) (node (lf 855771900466610318) (lf 1581121) (lf 6912811049) (lf 16644177936))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 7315529805) (lf 9372081034554964132026)) (node (node (lf 10035389073414974177288) (lf 123159664394326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1466419) (lf 120960373522580) (lf 3408153)) (node (lf 14429642887) (lf 12819325083) (lf 17114603743) (lf 3277149)) (node (lf 106113677893785) (lf 1630403) (lf 16980484269) (lf 126454038577176))) (node (node (node (lf 40133852209159) (lf 13087719478) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 14027448519) (lf 141304358985967)) (node (node (lf 14161207443) (lf 16644866148) (lf 14161207443) (lf 14161207443)) (lf 101167217918116) (lf 14832853203) (lf 3260715)) (node (lf 6789122479188201341064) (lf 3557138461) (lf 1013431976714698912) (lf 3244399)) (node (lf 1351717) (lf 47834058006599) (lf 16040714415) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 1646665) (lf 1007699)) (node (node (lf 110512261111941) (lf 16644571200) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 114912858284177) (lf 17249050849)) (node (lf 12147957909) (lf 101717107974313) (lf 14832853149) (lf 3277119)) (node (lf 720662262378037388) (lf 140200686117047) (lf 61029808365607) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 1695949) (lf 17181909176)) (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 1761491) (lf 3350935)) (node (lf 100615582834835) (lf 136902151184553) (lf 53332690001999) (lf 3195211)) (node (lf 999903581619536014) (lf 141300197744825) (lf 1007723) (lf 10200834072))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (lf 828759099802157192) (lf 14832771277) (lf 141304224768221)) (node (node (lf 97317584773257) (lf 15772336214) (lf 97317584773257) (lf 97317584773257)) (lf 92484965266054652776169490) (lf 1540282755446358038) (lf 3522841)) (node (lf 1253401) (lf 1126004372998078618) (lf 140202699579599) (lf 3375457)) (node (lf 123708011454621) (lf 11953832472922519257092) (lf 130307497500845) (lf 139648178307096))) (node (node (node (lf 40134925950981) (lf 125356540198966) (lf 40134925950981) (lf 40134925950981)) (lf 15906218125) (lf 14966972615) (lf 1153061709118554334)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 16846151899) (lf 3178801)) (node (lf 828750302635278472) (lf 11658900732827557789724) (lf 1153045214430625952) (lf 3391859)) (node (lf 55528894275589) (lf 56630687883271) (lf 9372022478413690945710) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 12101424440460528091144) (lf 1666398938913718322)) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 14027432137) (lf 17249018049)) (node (lf 12147925125) (lf 106115288719513) (lf 15101304989) (lf 3408193)) (node (lf 990878240020267148) (lf 12819325111) (lf 131407143297191) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 2751766537) (lf 1695939) (lf 8523833435)) (node (node (lf 96216999387271) (lf 123158724870216) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 14430134419) (lf 3383707)) (node (lf 14429659287) (lf 9150449853405433594024) (lf 69825364418639) (lf 3342667)) (node (lf 12953329821) (lf 1153027620231053472) (lf 2056427) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 13758931085) (lf 140754468946140)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 122060220809414) (lf 3227943)) (node (lf 153933305790472) (lf 3959857181) (lf 9371954918371161194702) (lf 3490145)) (node (lf 1335331) (lf 15369576645) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 40134926082057) (lf 16644489270) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 14966972559) (lf 1148555359906676926)) (node (node (lf 29139004497941) (lf 2031723) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3227955)) (node (lf 12550643867) (lf 35738356211759) (lf 8634112179769926238370) (lf 3187075)) (node (lf 95119098552453) (lf 113812943986823) (lf 17248936145) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 2031779) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 114912455598217) (lf 1859795)) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 15101206729) (lf 3162371)) (node (lf 47830433718291) (lf 136901614297241) (lf 16980353229) (lf 3547567)) (node (lf 14966595735) (lf 140200551833775) (lf 130857387475110) (lf 109960827043856))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 1053962173398220994) (lf 16980598971)) (node (node (lf 13892706439) (lf 15772221512) (lf 13892706439) (lf 13892706439)) (lf 12953460905) (lf 14832672917) (lf 3277077)) (node (lf 12282159251) (lf 9150449853405299277976) (lf 123710025162959) (lf 3424599)) (node (lf 15100813465) (lf 581699) (lf 16980484325) (lf 109961363914776))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 1695823) (lf 1720444884832075870)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 999917328870719638) (lf 3522857)) (node (lf 101715094462601) (lf 8389140533) (lf 193520556818512) (lf 3424613)) (node (lf 1351843) (lf 13758931077) (lf 16040911055) (lf 109961632350236))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 53331750412361) (lf 141304359002305)) (node (node (lf 99516071190675) (lf 17046683755) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 68725987057741) (lf 3522869)) (node (lf 12550627475) (lf 69823216672815) (lf 125909316706469) (lf 3416479)) (node (lf 125905424130181) (lf 127008023109831) (lf 15906513073) (lf 12886237248))))) (node (node (node (node (node (lf 548883) (lf 13422362659) (lf 548883) (lf 548883)) (lf 8412526037914533249156) (lf 7896134315035445444742) (lf 1153052362329948336)) (node (node (lf 110510650499205) (lf 126456722931776) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 12396576851988690042896) (lf 17249050873)) (node (lf 86321931657349) (lf 855785096552431766) (lf 139103322218715) (lf 3522871)) (node (lf 88521223397525) (lf 12953575611) (lf 129757741613220) (lf 3441023))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 114362699792520) (lf 17181909176)) (node (node (lf 95118293049477) (lf 2031683) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 6107619411) (lf 3260675)) (node (lf 47832446984199) (lf 136901614280873) (lf 1826911) (lf 3457353)) (node (lf 999887088542466190) (lf 4362592305) (lf 6778593321) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (lf 828759099802173604) (lf 6241755205) (lf 2072701)) (node (node (lf 10035389090457605750796) (lf 125358687682646) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3691421747) (lf 14765555860) (lf 3424537)) (node (lf 14429905047) (lf 16845889723) (lf 140202699612375) (lf 3293533)) (node (lf 123705863938201) (lf 1728707) (lf 15906480301) (lf 15771828248))) (node (node (node (lf 13745036271621) (lf 109963377180726) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 14966989007) (lf 141304358985951)) (node (node (lf 12013756563) (lf 138553766936676) (lf 12013756563) (lf 12013756563)) (lf 101167217918100) (lf 16846135515) (lf 3309867)) (node (lf 720660063086346376) (lf 8389042221) (lf 1153045214564941984) (lf 3285391)) (node (lf 29140078370853) (lf 56630687899719) (lf 140203773452495) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 5436416071) (lf 1007667)) (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 15101206735) (lf 17249050817)) (node (lf 99516339626117) (lf 101717107974297) (lf 139103053766813) (lf 3326271)) (node (lf 8117288054694580748428) (lf 12953575599) (lf 61029808136231) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 1679555) (lf 2056315)) (node (node (lf 918828892453732493) (lf 17046683715) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 1794259) (lf 3449251)) (node (lf 118207768879251) (lf 136902151184537) (lf 69825498701911) (lf 3244363)) (node (lf 999903581216882830) (lf 869299194036617376) (lf 1941739) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 15906513101) (lf 141304224653533)) (node (node (lf 6493974569610265067656) (lf 16644751446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 1540278906820018198) (lf 3293467)) (node (lf 1261021641035644936) (lf 4362559541) (lf 14967038159) (lf 3408225)) (node (lf 123708011454617) (lf 13758963909) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693858444) (lf 16040714439) (lf 1153061709118554302)) (node (node (lf 15944596496403) (lf 16644882534) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 14967070875) (lf 3211569)) (node (lf 828750302635262088) (lf 1564735) (lf 1859683) (lf 3506547)) (node (lf 88253503491431971867082756) (lf 98531217785703672605851654) (lf 17248936173) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 114912455614661) (lf 2056419)) (node (node (lf 6198790635083801870468) (lf 14362001475) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 114912724066449) (lf 141303956119745)) (node (lf 6641530511650192507012) (lf 136902151184567) (lf 139103322218701) (lf 3440961)) (node (lf 990879889489035404) (lf 140200551866551) (lf 130857387704518) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 3288670217) (lf 1794255) (lf 8523833403)) (node (node (lf 11745239183) (lf 125357748158536) (lf 11745239183) (lf 11745239183)) (lf 12953460909) (lf 14698569875) (lf 3211535)) (node (lf 100615582834823) (lf 9150449853405433594008) (lf 123710025195735) (lf 3178833)) (node (lf 15100813469) (lf 1153027619828400288) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 15906611405) (lf 139105000063196)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 122060220809366) (lf 3309863)) (node (lf 153933305774088) (lf 8389091381) (lf 1843297) (lf 3514795)) (node (lf 303139) (lf 13490495621) (lf 69826438094895) (lf 100066027552796))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 16040714383) (lf 141304359002361)) (node (node (lf 29138736029701) (lf 2031851) (lf 29138736029701) (lf 29138736029701)) (lf 1396149973036613654) (lf 1810525) (lf 3375413)) (node (lf 14698127515) (lf 69823350956087) (lf 1876069) (lf 3219847)) (node (lf 125905692598437) (lf 127008023060679) (lf 17248936113) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 16912449571) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 114362699792580) (lf 1859763)) (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 14027399313) (lf 3187075)) (node (lf 30238247673863) (lf 106115288703145) (lf 14832738461) (lf 3342661)) (node (lf 12819112079) (lf 17114325175) (lf 1071983720075411622) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 16644374568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222823) (lf 1679437) (lf 17114816731)) (node (node (lf 13892968591) (lf 16644636744) (lf 13892968591) (lf 13892968591)) (lf 11879653521) (lf 14765670596) (lf 3293461)) (node (lf 14429642899) (lf 516155) (lf 15101321431) (lf 3490135)) (node (lf 12953329809) (lf 680003) (lf 15906676941) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 5436465223) (lf 1720444884832075838)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 1794139) (lf 3162411)) (node (lf 101715631349909) (lf 4362444829) (lf 193520556802128) (lf 3359079)) (node (lf 1368227) (lf 15369543813) (lf 16040911023) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 109964048269376) (lf 110511187370119) (lf 110511187370119)) (lf 4228243471) (lf 53331750412305) (lf 17249067257)) (node (node (lf 10268876947) (lf 17047576702) (lf 10268876947) (lf 10268876947)) (lf 105015642742935) (lf 53332555702301) (lf 3359031)) (node (lf 14698111123) (lf 11732417495893935570990) (lf 130307497435301) (lf 3441021)) (node (lf 125906229502117) (lf 118211393151111) (lf 17248690353) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa2483c3e70995 0x24261ad86570a42 0x242e03b80830039 0x243636387730ea1) (w 0xb3c181490f8ab6 0x244e31886609223 0xe261c4839104b9 0x721c8c60d0cc1)) (q (w 0x1d6a48ac07f0116 0x1ce4268475b8efa 0x55448bc6c30d6a 0x246e2a684d49233) (w 0x1bfa48ec7830e71 0x2486361891f8f06 0x248e163815105e6 0x1d3c3bdc77d0ef5))) (q (q (w 0x249e2ad89258c96 0xbc2494c5b909fa 0x7c4127837d041a 0x1a7c35286d10dc6) (w 0x7c6004869d0d46 0x166234ec2930181 0x1864336469f8c3e 0x16f401d83e09257)) (q (w 0x18ec32884bf0982 0x2474361492d895e 0x183c179492f899a 0x1e1c38289318cc2) (w 0x1cf439f86af0d62 0x150c29d843c9267 0x24de30984cc926b 0x130401d81030039)))) (q (q (q (w 0x18642604939897e 0xbca49ec6511277 0x18e4328493f858e 0x250e3c187809283) (w 0x25160b981010319 0x251e09581310039 0x252629e83f109b5 0x4544a5c3d70985)) (q (w 0x2234198882a929b 0xe1c1c7825c929f 0x254e0dd816c92a3 0x19f432a49558656) (w 0x43426049578c72 0x236c0e0888c92b3 0x2576197894e92b7 0x257e3408677111d))) (q (q (w 0x257c482868b1121 0x2586196862c92bf 0x20fa396c7770e59 0x253e4a7895d0656) (w 0x19524aec49d0ac5 0x1e0c3a649638c72 0x15744b3c78112cb 0xc94194883e92d3)) (q (w 0x25ae1d0825c864b 0x220a4b6c6770c49 0x5b40de883512aa 0x240c33e888c92ab) (w 0xc0a33ec95f1202 0x16f42c0495f873e 0x259439c496f87aa 0x1d524b8c4cb12cb))))) (q (q (q (q (w 0xfdc26c49738eae 0x1edc19687c892eb 0x19724bbc94f0f62 0x1ac43c449798c1a) (w 0x25f61e784be92f7 0xc94413833110b5 0x25fe31c8652864b 0x19824c0c3f909b5)) (q (w 0x1e0c389498386ee 0x261e48f8712930b 0x1f524c4c1b10349 0xabc12e498b821a) (w 0x9fc13d82f0931b 0x263e1e784c684f7 0x15b24c8c1b1034d 0x43442d4993893a))) (q (q (w 0x265e2de8658932b 0xea24ccc61b0ca5 0x1d2c3994987930e 0x266e127842b0dce) (w 0x4144cec2d305cd 0x2686082801c933f 0x1ba24d1c3f90039 0x1302374c24f0d5a)) (q (w 0xe4426549a5895a 0x26a631e825c934f 0x262a4d5c1b102cd 0x1484260498b8212) (w 0x143428f843c935b 0x10942258426935f 0x26ce132825c9363 0x724dac77d0df1)))) (q (q (q (w 0x1962454c81d1152 0x26e629189b78b86 0x131a4ddc3f909b1 0x26f61e7851f0206) (w 0x1e021cbc39704b9 0xf144d14781930a 0x268e0e38166930b 0x19823afc7830ebd)) (q (w 0x188418249bf8c6a 0x270e28b85629383 0x15aa373c6e7049d 0x10f24e2c1bd0a8a) (w 0x13d24e3c4e308a2 0x13320bcc4b702f2 0x4bc00e49c98722 0xaf412549cb8272))) (q (q (w 0xff41f988b2939b 0x8ac12b82da939f 0x27460ef832d0646 0x38c4e8836310fd) (w 0x139c3ee88c10c46 0x114421e850d0a16 0xbf445e84c10986 0x1ad437f82f493a7)) (q (w 0x95c273864493ab 0x1a2c4e8822b0c46 0xd6c43f832d0d02 0x4543ee84bf109a) (w 0x36c00e81110076 0x77c26b82fd13a6 0x189431584ad117a 0x26be4d7893893a7)))))) (q (q (q (q (q (w 0x26824ebc5511185 0xda442689a1822a 0x147422888c10986 0x26bc3ee84e3087a) (w 0x27660ef88bd095a 0x21341b486871181 0x12fc01d801d020a 0x26bc3ee89d90982)) (q (w 0x101c256862513a6 0x16c0ef83c5117a 0xbc17549d38b26 0xf3c263844d0852) (w 0x12bc258843d003a 0x139c31149d98c42 0x7421e82d313b7 0x130c26083d7079e))) (q (q (w 0x131a4ecc9a113b2 0x7428f83cf0222 0x26bc25784b1087a 0x277e28f898e93bb) (w 0xf3c214844d098d 0x12bc258843d122a 0x27862e78604922b 0xf5420b843d0a16)) (q (w 0x245426184c1079e 0x3fc00e4417878a 0xf1420b89158216 0x278e0488166882f) (w 0x26bc1ee84e70a49 0xb6c31184c30982 0x12b426b49cb9396 0x56c09789ca93cb)))) (q (q (q (w 0x130c4e384c09397 0x191248ac915138f 0x96412b84ed0cce 0x242e0b9890a8ccf) (w 0x130c1ef83dd13c1 0xf1409f801d022a 0xd8c3d549e7895a 0x1f2c25689af13d3)) (q (w 0x245426b49eb84b2 0x19fc3e649ed895a 0x1ecc18887b493df 0xc74194884493e3) (w 0x193431149f193e2 0x56c09784c105b6 0x9644f9c4ad13da 0xbc24fac22b04ae))) (q (q (w 0x3ec00e49f786ee 0x271c26b49f9820e 0x27f6083816e93f7 0x11b44ffc4ef0aa9) (w 0x1302500c1ad034a 0x105a501c6230c9a 0x165402d81df07e6 0x28161ea8584882f)) (q (w 0x10a2503c6430c45 0x282e1e78a09892a 0x1eda506c3690f65 0x28343e5868b06b6) (w 0x77c4ec4a0d8f66 0x2836506862493b3 0xfcc4ee87ab13b2 0x164c02d81df078a))))) (q (q (q (q (w 0x1a1c3124a0f8f8e 0xec06d801c9423 0x13b425f84c109ae 0x27ea509c4ad09ce) (w 0xccc4e880e301be 0x19124e8c4ad05f2 0xccc115868104ae 0x1cb43b1468183be)) (q (w 0xde4396c5d90856 0x28561ae87ca93f7 0x12b44d74a178f66 0x16c0ef83c5080e) (w 0x286e34a83329433 0x287611886250c56 0xc5c3db8687142d 0x285e312862b143a))) (q (q (w 0x1ac43c3873f134d 0xbc438187050d5e 0x27bc358c3770a5e 0x1ec411087b5058e) (w 0xff43df8a1712ee 0x1ecc50687ab1432 0x283c3e3820b07c6 0x18924d3c6250c56)) (q (w 0x1dcc39e49ef8cfe 0x260c26587870e7b 0x14bc358860f0c26 0xff434389ea8d63) (w 0x27bc3e686b10f7e 0xc444f887b70456 0x269c16e8323064e 0xf8c1e2862b0c4a)))) (q (q (q (w 0x269e02d820b03be 0x19b2392c7730e49 0x1dcc38149eb8c72 0x198417887038f0e) (w 0x1b663b986d8941b 0x1562507c34b0c89 0x14bc2654925924a 0x5dc28784f4942f)) (q (w 0x17262e48580943b 0xbc250fc3770751 0x259c3304a21858e 0x69c1a283a29447) (w 0x1ab435543a3835a 0x1ab616980ea8d57 0x1cfa512c2cf05cd 0x289e382873f8eae))) (q (q (w 0x188a4cec1011339 0xb5412e4a2989e2 0x28b61bb8a209457 0x188a517c3771419) (w 0x79416f4a318c76 0x28d61c283b29467 0x10f24b8c9710ab5 0x182430184650b8e)) (q (w 0x99c3004a37878a 0x25942ad4a398c12 0x180451c85ce9477 0xa1411f822a947b) (w 0x2906320825c947f 0x1344521ca2705e9 0x14bc522c123058e 0x283e5078622948f))))))) (q (q (q (q (q (q (w 0x55c366c6b30d99 0x1a9435180089493 0x243e48781568d4b 0x173a525c47b0c01) (w 0x29363018609089e 0x281a527c06f02a9 0x1ba43b44a078966 0x294e23d860494a3)) (q (w 0x77c1138a2b0605 0x295616782e49457 0x1c1a36ec6b30db9 0x87412e47078d66) (w 0x29660ba819294af 0x1bf252dc17504b9 0x1b8c12746b38d66 0x1bf6397842a8dc7))) (q (q (w 0x297633f86871209 0x18fc2a5817709e9 0x298602f815694bf 0x1be637c877d0d89) (w 0x27da531c1b301ad 0x1c9a4c3c377130e 0x39c16d47278ed6 0x2996307898281cf)) (q (w 0xea2533c31114a9 0x24342af4a698e2e 0x2442536c15714d7 0x172c2c14a6f8622) (w 0x29ce307866094e3 0x1b6a53ac92102a9 0x46426846db8ed6 0x29062da8a4094ef)))) (q (q (q (w 0x1b1a53cc11f02a9 0x29f638b8a7b8ee6 0x285a53fc2d50699 0x19ba540c52f1476) (w 0x77c51f4a838c72 0x220418b8868947f 0x17641b98a50950b 0x294632e86610502)) (q (w 0x2a1e0ab86f905bd 0x65a544c06b02ad 0x291c4404a8b8366 0x2762546c861108e) (w 0x164c02d83c507e6 0x2a3e188862a93b3 0xc9c3154a918456 0x2a563a6855a9527))) (q (q (w 0x2a5e267861305e9 0x20cc358867f1085 0xd8c3e94a9987c6 0xff425689af1537) (w 0x20f402d81df078a 0xc8c414882b1532 0x2104312862b0622 0x2a665088a930416)) (q (w 0x278454ec3df0b09 0x278254fc2d3003a 0x2a8600e89e18402 0x2a5a551c613099d) (w 0x279a54bc6ff0e72 0x1abc3a8855f08f6 0x13dc08c81550d8e 0x274c26084d700ea))))) (q (q (q (q (w 0x16541fe84ad138e 0x16c4d08a11134e 0x94454c83c503be 0x1abe12c89d9050a) (w 0xb9c17682d31541 0x279e1708a9e8d8f 0x130c54cc57f0c09 0x278400e82050962)) (q (w 0x165436389e705d6 0x2a4c0ef89a10b26 0x10b414282511422 0xf14357840708ca) (w 0x1abe02d825913b2 0x2a42363c07502a9 0x16c0ef8a930d5e 0x276607b81568d5f))) (q (q (w 0x278644589af0fb1 0x16c0ef83c50d2a 0x2a4634a888e93cf 0x1a024f3c9e706d2) (w 0xcb44e886231426 0x274625689e68d03 0x1faa4f3c35d10ed 0xd7447d835b135e)) (q (w 0x16c0ef83c513a2 0xd6c44749af895a 0x28441fe89ae93a3 0x23445238876935f) (w 0xf144ee84069427 0x6424eec05b03be 0xd745464a4782e6 0xf8c4d78a130d2a)))) (q (q (q (w 0x1abc50889a70416 0x284e05080d2935f 0x27764ee83f71431 0x26bc50cc35d14b9) (w 0x2a3433f8890951b 0x15724d7c695135e 0x18aa546c4d112ca 0x2a864d78a9f862e)) (q (w 0x285a552c2b901a5 0x1294553c55d12ca 0x6243cc8939090a 0x21fc50081af0366) (w 0xfcc23682fd05f6 0x1f644ee862b08e2 0x155c1f183c506d2 0x26bc445805b03be))) (q (q (w 0x2a8444088910a5e 0xda44f049398cfe 0x2a8449c83fd095a 0x24e602d81df078a) (w 0x284449c8a9f111d 0xf7c2634939935e 0x169c07688e713c3 0x13dc35a86c302ae)) (q (w 0x285c540801d0e72 0xf8c1e284a50962 0xbe40d78a0f00ea 0x246408c862b05f6) (w 0x1d433f8a5d0a5e 0x11c41f9846d1182 0x16c0ef83e3086e 0x210447d89a70b26)))))) (q (q (q (q (q (w 0x284446889af0442 0x1ad61ad87ea85f7 0x24e417d8a0f93ba 0x283a17dca1111f6) (w 0x284447d82fb07fa 0x283e1ae82fb9272 0x1d43e94aa19272 0x6bc0c481ac9553)) (q (w 0x22cc2d388c68313 0x20cc29788429557 0x2abe2d388e8955b 0x188a558c8431186) (w 0x2a02559c4b105ae 0x2942540c4f9094e 0x1d543ab83610f12 0x1d5629786310ab6))) (q (q (w 0x40c55ac17301d5 0x7425882d7156f 0x1dc43518009003e 0x13f43ea842b0e5e) (w 0x48454087550a02 0x211448c8119023a 0x19fc42f86b10a5e 0x215c426882700ea)) (q (w 0x213c42e87f31092 0x16240ef820b141e 0x269c02d83c507c6 0xff422e86af1422) (w 0x1a5442346a387e6 0x1a8e35786a31272 0x217a397c3990ce9 0x211c35887558cfe)))) (q (q (q (w 0x213c4228695141f 0x82c3518221135e 0x18941fe86af07c6 0x292652487588d47) (w 0x271c540c55b01da 0x209c26b80750a4e 0x101c256831b05fa 0x271e42c805b078a)) (q (w 0x211a55cc36310b9 0x14044e38ab90d02 0x217442c89dd0faa 0x12b431589d31542) (w 0x164c1e281df080e 0x18943578a11134e 0x1d52340c05b0d46 0x14043a6855b0a5e))) (q (q (w 0x277454b87d50f06 0x213c42e88590246 0xf8c10589af108a 0x18943578a11134e) (w 0x1a0634083f70d46 0x27743aac3630fa9 0x1a8c3578859108e 0x1a063158681062e)) (q (w 0x1a04312835d1271 0x1a0417d885c8d03 0xbee50886af0c4a 0x1ac442783fd13e5) (w 0x211c33b825710be 0xcbc42e88590456 0xc744f883290662 0x77c105862b0c4a))))) (q (q (q (q (w 0x164c02d83c507c6 0x18aa340c2fb029a 0x1abe17d86a3863a 0x18ac312833113e9) (w 0x16c1e281df07fa 0x1a0416e82fb0b26 0xcc431549398d5e 0x18224d7c2fb134f)) (q (w 0x26bc11582850d0e 0x1194357859503be 0x16c1e28939080e 0x26be0bb81909273) (w 0x8ac1288259082d 0x24e43158331147e 0x1abc17d805b03be 0x271e197862a9273))) (q (q (w 0x4d40d2890b02cd 0x27e41d4829f0f4e 0xddc02d83c503be 0x1c4c1f186b111a2) (w 0x82c51686ff0f06 0xea414f87a69217 0xd6c3f5890b0386 0x8ac420828b0512)) (q (w 0x1e0c31587130662 0x223c1bb8a2d0dfe 0x16c0ef820b138e 0x3a431146ff90ee) (w 0x1bfc52e40e98302 0x1abc49c868105f6 0x191407446818c4a 0x3a42798a2881d3)))) (q (q (q (w 0x6bc0d680e70362 0x95c12c828b0512 0x77c31583310456 0x27b2073c2dd00b6) (w 0x13ac48a40e983be 0xf140ef80e90aaa 0x3a6236855700b6 0x964275c9a70455)) (q (w 0x77c35780e701d2 0x191c17d859300b6 0xff44f640e78d02 0x13dc32540e9878a) (w 0x1e0c1ef8779098e 0x14bc2688739128e 0x18c41e283e303be 0xd7444044f38232))) (q (q (w 0x18142db85cf09e6 0xf14203842d08ca 0x56c02d8a3f0c8e 0xff425689ca89e7) (w 0x94412b841709e6 0xcc41978a3f0456 0xf140ef862b063a 0x155c2ca859300b6)) (q (w 0xb74340864705f6 0xd24311441781ce 0x4cc27543498696 0x77c073841704b2) (w 0x2242073c2fb00b6 0x1a0417d832f06ba 0x1cba073c62b01ce 0xa2c060434b8c82)))))))) (q (q (q (q (q (q (q (w 0x39e33f80e6882f 0x3a2275c3290c55 0x77c2758859026a 0x3a607382fb00b6) (w 0xca41978a0f109d 0x5341f1820b13e2 0x18ac07480e705f6 0xc4431340e78c4a)) (q (w 0xbee29f856481d3 0x1894073869311bd 0x164e045842889e7 0x13ca340c4ad0985) (w 0x180a279c6250cfe 0x352357c609089e 0x25ec48946ff816e 0x15cc2cd472f8d96))) (q (q (w 0x242e05081968e73 0x50448ac4b509b1 0x251e25684d89273 0x1e724bdc1411151) (w 0xb924e5c07500de 0x274e12982d1040a 0x277602c805b0609 0x27b62e985d51335)) (q (w 0x16624d0c3c51341 0x184c26949f38ae6 0xaac51a825c89a7 0xba24fac3b7056e) (w 0x124c2b649f9821a 0x1d763b9875c8927 0x1dce42588591269 0xecc1db82b712a1)))) (q (q (q (w 0x283e247856a926b 0x15aa514c53f0ad5 0x15b251ac48f0a7a 0x22c4fe4a978a32) (w 0x17441f1859e93fb 0x5b401681689543 0x2aee01884c29573 0x18b255ec031098d)) (q (w 0x2dc14a4abf8d26 0x2b0e0ba834c9583 0x642562c5130cb1 0x15c1154ac782ea) (w 0x194a17fc28905fe 0xa1c4d94ac98b7a 0x2b2e028859a9367 0x19ba566c10d0985))) (q (q (w 0x187c1744acf8c2e 0x2b4e2568acc95a3 0x2256ac49d0c11 0x14dc26d46ab8d56) (w 0x2b6605980d495af 0x198a1cbc39d072d 0x1c7438d439d8f02 0x2b6e25080d68e37)) (q (w 0x244256ec035032d 0x29043374911871a 0x2b8628984c095bf 0x2b8e2df83d10b01) (w 0x197a572c5730b2d 0x178c5204ae78c62 0x1f92574c6730ce2 0x2bb64788aeb86c6))))) (q (q (q (q (w 0x2304577c3630fb9 0xb3c099895e95e3 0xd2c4b58ae892bf 0xadc1db496b8bb6) (w 0x9741cc867095e7 0x9a41024af59482 0x11dc34e4af7806a 0x14e02984168d3b)) (q (w 0x2bda17fc1df05fd 0x78416d441783ba 0x19162da864485b7 0x102a2f6c5b10bd9) (w 0xf14202440b878a 0x10261e28408880b 0x101a2bac3c90ae9 0xf0c1f04407878a))) (q (q (w 0x8ae0ef822a87c3 0x8b2117c1df045d 0x16bc2e7422d83be 0x8160ee82048b9f) (w 0x81a101c1dd0405 0x774104420783ba 0x244618589108413 0x26ca4afc30f12bd)) (q (w 0x16a42dd49b383ba 0x85e0ec82168b77 0xfba166c1db0599 0x75c0f743ef877a) (w 0xf361dd83cc83df 0x18aa2ecc5ab0bb1 0x95451b4af78636 0x96e12d89d2946f)))) (q (q (q (w 0x27b2496c43b1259 0x75c0f849d38b56 0x7c6354800883af 0x22350c6a10011) (w 0x1b7c12740098d4e 0x1aa6370824e8d4f 0xa0a127c6e5049d 0x1bd416642838dd6)) (q (w 0x1b7e395842a859b 0x10aa370c7310855 0x1cd421546e58e66 0x13863a184e08857) (w 0x1852375c76d0c29 0x1e0c27046158ede 0x1bae3be86ea89c3 0x1b2a141c76b0505))) (q (q (w 0x1c7435d46cb8eae 0x1a9e3ba86a68d77 0x1a8236fc7750dbd 0x1ddc35446a18eee) (w 0x1b563b886d48d53 0xb3237ac7710e41 0x1d9c39142cd8ee2 0x263b380088e3b)) (q (w 0x1b82127c767049d 0x1d2c35c46e18ece 0x1afe3a586be8d73 0x1d1a367c74b0d9d) (w 0x1d2c0f847218e96 0x1b963a586e483e3 0x1bca387c7110e1d 0x10d400e46f38e22)))))) (q (q (q (q (q (w 0xf1e1e3801c886b 0x721e1c3c30039 0xee400e47119002 0xf161e2801c8773) (w 0x721e4c3c90039 0x10ec00e442f885e 0x1c8e417801c8877 0x72395c89f0039)) (q (w 0x21f400e4731912a 0x1cd6456801c8e67 0x723a1c8b10039 0x219400e47479132) (w 0x1d5e451801c8e97 0x723b3c7bb0039 0x212c00e476b913a 0x1dbe3cd801c8edb))) (q (q (w 0x10f200ec7db0039 0x201421e401b8036 0x46008843c8ee3 0x1dc200bc0170879) (w 0x78c2ba443d9032 0x7560ea87108aeb 0xf221dcc8030771 0x1fc439143c983c6)) (q (w 0x1c8e409872a8e23 0x1cca395c8090e61 0x208439a47318ffa 0x1cd641287428e67) (w 0x1d2a3a1c80d0e8d 0x205c3ab47478ff2 0x1d5e3d787668e97 0x1db23b3c8110ed5)))) (q (q (q (w 0x1e4c3b7476b8fea 0x763e8801c8edb 0x24b23b7ca2b060d 0xf5c1e347718862) (w 0x144c26084c70962 0xd6c1ae87ea8eeb 0x1df61ea84288eef 0x6c4544783893a)) (q (w 0x1e4e47b8011002e 0xbca3cdc2210b35 0x5a3ddc78b0e0e 0xb9a3e8c5390a82) (w 0xf9c42a47db8c36 0xfa43524801909a 0x200e26684d10952 0x158a3aac35d0ea9))) (q (q (w 0x12c41e14805891e 0x1daa40bc4c712b2 0x166209bc137025a 0x196240cc5db0442) (w 0xe4172482f8a42 0x96e12d82d11097 0x26a2432c52709b9 0x21f632c865504ce)) (q (w 0xb9a338c6390ce1 0x97212dc2d104b6 0x1a92154c2b50552 0x14ac4df42b58236) (w 0x22660798156912b 0x287244ec2d11585 0x227e31d85490966 0x228e25a813f01d5))))) (q (q (q (q (w 0x22b6080817305a6 0x4a609480090d81 0xbca360c9670ab5 0xc0a165c11b0596) (w 0xb3c18581470716 0x14ac2ad48b190ea 0x26a62a38792925b 0x26fe541867108e6)) (q (w 0x1c224f6c61305e5 0x1af21b6c36d049e 0x13ec49640098012 0x1e640d987d88e13) (w 0x287608984c0925b 0x3bc0a84a2b8a42 0x4541dc4af98236 0x46449843b9820a))) (q (q (w 0x2bee26a84d90a4e 0x195257ec4510f25 0x25fc4df8aff88ae 0xfc448d49bf8c72) (w 0x115c28587929237 0x2c0631c897f0caa 0x1302581c51d12f9 0x15243c94b05822a)) (q (w 0x3bc0f84b078a9e 0x5c00d87309613 0x183c1784b0b8022 0x4400b8734961b) (w 0x21c06b4b0f91fe 0x1ec56c4b11813e 0x2c4e1c983b495b3 0x260215ac11f0569)))) (q (q (q (w 0x2c564548981828a 0x12fc26083d7020a 0x250c4984b17895a 0x24c63ac874d0e0e) (w 0xcfc1c0824f0e19 0x115401b83e08703 0x11560898197098a 0x136a58cc1451375)) (q (w 0x2b644544b1b8a9e 0x147c3c94b1d9622 0x12b4260891b0a1a 0x5144544b1f8226) (w 0x5244bd4b21827e 0x9d413b865e92f7 0x9d413b86629647 0xbac167833a964b))) (q (q (w 0x6d45894b2785da 0x9cc5868b229653 0x1a145894b0d84ea 0x2c8e35386ec9627) (w 0x121e24386df0e6d 0x1c7a36fc3f709a9 0xeec01483cd0d56 0xb3c18582e68777)) (q (w 0x1c7e1cd8ac0879b 0x19c239bc67913d5 0xb343714ac1873e 0xe341d842cd8686) (w 0x10aa1a1c6850616 0x9cc17b46f38de6 0x15c4375427584ea 0x2600480f89657))))))) (q (q (q (q (q (q (w 0x1bc2589c1b51625 0xfdc2cd46f18d4a 0x2cbe2ed8608965b 0x2542598c47d0df9) (w 0x16ac32e4b338b8a 0x18dc33045ad8b5a 0x176c3394b3586e6 0x2ce625684c4966f)) (q (w 0x14c42ae84610cb9 0x2cf62568a1c9677 0xf0a004c0d90011 0x18c53c4b3f807a) (w 0x2d062ed867494f3 0x25d25a1c3cb1671 0x176c2ce4b45895a 0x12b408984c4968f))) (q (q (w 0x2d2e1b786609693 0xc2259fc1dd167d 0x222c5854b4d828e 0x1d963b285d89617) (w 0x197a5a7c5310cc1 0x11442924b518c6e 0x17144bf4b538986 0x2d5e12d825c96ab)) (q (w 0x2d6605c849101a5 0x12442ee83fd08f1 0x258a5adc54f0172 0x6c1e249638cf2) (w 0x2ba415b83b496bb 0x2d7e3428393036a 0x16ee37287610b75 0x5523b0c7690bb1)))) (q (q (q (w 0x149c08c855b121a 0x2d8625684d509b2 0x2ccc3054237846e 0x176c2cc4b33876a) (w 0xa6414e86e696c7 0x177c113859896cb 0x2da633c8b5496cf 0xe341a182b715d1)) (q (w 0x5c3a143438d0a 0x2dae466801b0022 0xc2c5b6c38b0761 0x2dc60d98b1c96df) (w 0x1c341c14b73915a 0x6a415c8a5a8707 0x23dc40e81b3163a 0x137430e85968e1b))) (q (q (w 0x1fa252dc3f70bb6 0x10aa58ec363163e 0x2cf43f44b1f8b72 0x19d25bac4f70a02) (w 0x165c17f8b778c2e 0xfdc2ed8b4714b6 0xbc0168b2685ff 0x22a424a83d30846)) (q (w 0x166c2ee82290f26 0x187425a84b30b2e 0x8c4293814709ba 0xd8c3f44a5b87ee) (w 0x2c7658e8902964f 0xa7c305849f0f49 0x11440cb4b79852e 0x1c340d98423160e))))) (q (q (q (q (w 0x43c3d2849f013e 0x8e4454805f00de 0xc2410582270452 0xea41b78147115a) (w 0x16dc2bc87e916f2 0x18c434d864b06c6 0x1b743bd8b1d0cb6 0x156c3ac874f0e36)) (q (w 0x53443a82cf14b6 0xfdc44686470aae 0x22fc5ba85a311de 0xbfa36ec8e50b4e) (w 0xfdc11b470d8aa2 0x168c47785a7117e 0x17442db8a4a846f 0x25cc32f864b0abe))) (q (q (w 0x1c5438c89430ef6 0xea2525c6310e26 0x1a6c1bb8a4b046e 0x2dd436e870d1206) (w 0x168c2d388ef117e 0x191c46782310aae 0x135a11bc88d11ca 0x267c58a46dd92f6)) (q (w 0x253429386dd0676 0x52426c470d895a 0xfc457e497b87f2 0x24e426084c309de) (w 0x22a40a0810501d6 0x253416786dd12f6 0x26c43c946dd895a 0x135426c8547009a)))) (q (q (q (w 0x292e1fc84ad1236 0x19e45aa8397137d 0x26fe48088f7103a 0x194252dcb351335) (w 0x1e4c2e18607089a 0x19bc2a3854d050e 0x2d545ab85e313d6 0x23dc40e86390cf2)) (q (w 0x169c45f49eb9202 0x27aa58ac8e515fb 0x55a4dfc9bf0676 0x250c33149eb94fa) (w 0xe761ce83a894fb 0x148e291850f0f25 0x21d258ec63d0cad 0x1b7658a88cf0dba))) (q (q (w 0x1c3259ac1f116c9 0x2c5a386c231029a 0x2bea58bc4f7160e 0x1d643a687071286) (w 0x22a41fc8b170ab6 0x12b44cf894d1606 0xbbc19d870d06ee 0x240c4808b150dba)) (q (w 0x8c44678237137e 0x136a11bc88d029a 0xbca36ecb21160e 0x1c3648f894314ca) (w 0x26fe342838915d1 0xadc155838915bd 0x44c1e64a658d0a 0x2b7e28e8792879b)))))) (q (q (q (q (q (w 0x23ba53aca7505ed 0x240c17f8afb8b46 0xbfe29388cf0462 0x2be432586ab163d) (w 0x1d643a786cd0ef6 0x194c31d879295f3 0xed44a885c5014a 0x23dc40e89010d1e)) (q (w 0x15ea052c1bf0582 0x166c3bf856f0eba 0x23bc220864b07ee 0x168c11a8487088a) (w 0x18c45ba8af90abe 0x2dc05c822b014a 0x35c06a87e90166 0xb0424f81bf16e6))) (q (q (w 0x1a4031806f0f4a 0x23d440d823100be 0xbbc20688e5114e 0xfc42458478814b) (w 0x9743c985e5017e 0x170c2e2863d0c76 0x23dc40e86590caa 0xb040df83b4817f)) (q (w 0x240434780be846b 0x2d8205fc4f716ea 0x2fc2d188ef07ee 0x127c0df8b32817f) (w 0x2fa220c68f0582 0xbfc298852b014a 0x233c47285271162 0x1aba052cb15046e)))) (q (q (q (w 0x1a142ed8a650bb6 0x8de25686de817f 0x23ba17fc5d10cb9 0x239436fc5a3046e) (w 0x156a3aec8cf162a 0x17743c9477f96ea 0x2be61fb84269163 0x1e9424f85a311de)) (q (w 0x2c54472805f00de 0x12543c94b17919e 0x29243bf4b1f8916 0x2c0c261890101da) (w 0x2c5c58384ad079e 0x233c58a80a50eba 0x130c22883e0814b 0x34082875d8982))) (q (q (w 0x14940d980d08eff 0x292621b80b90922 0x2924008850d15e1 0x292645e85570c8e) (w 0x230258bc63d0ca5 0xdc5248b339422 0x45426084c308a2 0x135402c877f0e56)) (q (w 0x244a524c4ad09ae 0x292405246c18d82 0x272e03a89cb00be 0xd4c1d482cb1669) (w 0x244c3c5871b0e0e 0x22ec4498b3306ee 0x1d40348063100e 0x272c29385511186))))) (q (q (q (q (w 0x21fc0528a8f10ce 0x2a3c43348bb80ea 0x27ae4f583a89397 0x974524c5c50ca5) (w 0x2cd62d3886c9667 0x272e05289cb151e 0x2cfa540c4f71501 0x441f04b57802e)) (q (w 0x1304261845116c3 0x2dd62d388c296e7 0xddc17b82330751 0x1b0c48f8b750467) (w 0x4640aa8a7b0e2e 0x23a25bcc4ad09ae 0x1b0c48f8b790466 0x4640aa8a7b0e2e))) (q (q (w 0x8ce4f784ad09ae 0x176c33686170b31 0x185c2cb4b798cfe 0x176c0738b7b8cda) (w 0x2ba25bcc67f16f2 0x14ac3724ae98742 0x14ac37e4b7d8a62 0x8cc0524b7f8a62)) (q (w 0x22142d3887e8467 0x272c45d82331703 0x17744e7859c8467 0x23fc00d8b0e9707) (w 0x29f653e874c961f 0x275e1bb85a713ad 0x23a25c2c9ef16e9 0x275e4eb83770aa2)))) (q (q (q (w 0x2e165c289ef11d1 0x2dcc343811315e1 0x22f42a4854f0c4a 0x1e2c33148bd895a) (w 0x2942d388bc970f 0x55c39788e6917b 0x2dcc31280ed0d0e 0x238c2a4854f095a)) (q (w 0x275c2938b85117a 0x272c45d8b81014a 0x153c58542338466 0x1b2c0a7472f8a92) (w 0x22ee33b897e829f 0x157a45ec46f0ce9 0x14042ad49cb8906 0xadc155825c93af))) (q (q (w 0x7840ee82e48557 0x2d565aa8388856f 0x15725b9c3230c55 0x8ca5c0c157121a) (w 0x72119c0a516e6 0x5145c2c113022a 0x249631889249713 0x2d761f883f916b9)) (q (w 0x13525c5c4ad1299 0x2d725c6c3f10a9e 0x279426c84ef079e 0x41409f80eb0986) (w 0x2e3e5c584ad05a6 0xf0a5c8c07b084d 0x2e2426183cf087a 0x135426c8549027e))))))))) (q (q (q (q (q (q (q (q (w 0x2e262568b8d1716 0x10f25c2c1051709 0x7600e83c50a1a 0x6445687e7171d) (w 0x26941e7801c9727 0x2e2c5c48b850986 0x765c984ad171a 0x1cc41b186870e65)) (q (w 0x1cca5c2c4d9027e 0x14925c4c73106c6 0x26944f284ef0866 0x41409f80eb171e) (w 0x155c5c4801905a6 0x2c6400e81831716 0x28c421e4b89895a 0x28c61e483c503c2))) (q (q (w 0x4145c785b31405 0x2c0c518801905a6 0x2c6400e8b851712 0x762568b8b171a) (w 0x8aa386c3770e19 0x28c62cd8597051a 0x109a534ca7b14d1 0x221a5c2c07b093e)) (q (w 0x15d25c4c8850b46 0xc420f45758b66 0x1c4c1d44b8f884e 0x8ca5c9c3770e1a) (w 0x130a00ec0a5003a 0x212c1734233820a 0x22ee57f88ba9097 0x76052801d0c49)))) (q (q (q (w 0xf1a57fc4e70c89 0x259c32e4b95896a 0x2dcc00e4b978ab6 0x18c432e401d814a) (w 0x28f62f08a3c9733 0x25025cdc0a3032d 0x19ba4a0c5c30a3a 0xb9a5cec5e30742)) (q (w 0x745554b9f8226 0x29454788689557 0x2cc0674ba1803a 0x2e964f780a49747) (w 0x130420b862105d5 0x2daa5d3c113032e 0x12c425783c707ea 0x273c4644ba9901a))) (q (q (w 0x13042868b6b0b46 0x109c1e783d71752 0x1bc3cf849f0852 0xd8c3ef840d00be) (w 0x2eb62d188c89757 0x122c213804f1706 0xf5c3a18b6b1752 0x131c25884af079e)) (q (w 0x2e0e20684f70982 0x176423c8527172d 0x11744e785dd0172 0x2e9c28f850d16d6) (w 0x1aa424f81b30ec6 0xa7c14c829d0f3e 0x1034465880b0462 0xd4c31883630fbe))))) (q (q (q (q (w 0xa7646385a31192 0x15e44cd820d0471 0x2d3c32583610b72 0x250c3bd86d9112a) (w 0xea438987150e2e 0x2eac5c18353053a 0x232c44b880b0226 0x18c41b187df1556)) (q (w 0x22045d08377118e 0x23445d288d3003a 0x2844052401d803a 0xc8c313429d803a) (w 0x1a54052829d0af3 0xf82052c0a5053a 0x2c8c150429d88a6 0xdd410982f08db3))) (q (q (w 0xad410a82f48e2b 0x1e7e37386e303e2 0xae06a802b01a5 0x1352465c5db0c09) (w 0x13cc2cc49cf8a8e 0x2aae32d859709e7 0x19a633483470c89 0x18b2591c3d50409)) (q (w 0x12142ae4b838d2a 0x22c085816e9743 0x69c14780c0974b 0x1bac3c240c18352) (w 0x2e9e07f8168851f 0x19425d4c46d0815 0x144c2634bab8d1a 0x2ec62de8650975f)))) (q (q (q (w 0x29925d9c6211599 0x1442044a658bb6 0x2b2e0278aca976b 0x13325dbc5011081) (w 0x25942664bb98c1a 0x1a3c4fa49658ab6 0x2ef634586289777 0x13625dfc6870c51)) (q (w 0x18b24e0c13b1382 0x1fc1e34bc18cfe 0x135c23684089787 0x4c40b64bc589b2) (w 0x2bcc1c483b2978f 0x2f2609c816c95e7 0x2f2e0b4804d02dd 0x35a591c3d71645))) (q (q (w 0x7fc2c14bcd8142 0x39c2cc4bcf8b82 0x15cc2c14bd18b2e 0x41c041816497a7) (w 0x2f5e2b9858097ab 0x1c425eccb23098d 0x13425edc115020a 0x14844ab4bdd87ce)) (q (w 0x288e511855a97bf 0x1aaa5f0c57317a1 0x10ac401811d0242 0xfdc20f4be38dfa) (w 0x2f9e25684be97cb 0x251a5f4c3d5097d 0x129c4b24beb8292 0x2fbe27c852917db)))))) (q (q (q (q (q (w 0x133a5f8c49d0ad5 0x15cc3114bf38246 0x12fc01d84c097eb 0xb9c1698b3e97ef) (w 0xddc4994bf985da 0x17445f04bfb8a5e 0x2ffe2f1867297fb 0x300608883d7098d)) (q (w 0x165a601c08302cd 0x301e2f38c0587e6 0x300a604c5db0cd9 0x15043394c03820e) (w 0x2712606c5e11817 0x6ec0b449c58d06 0x30461358202981f 0x1092609c3d50985))) (q (q (w 0x154c3394c1587ee 0x148432b46738bc2 0x30662b98a04982f 0x24ca60dc3d50b0d) (w 0xef40918a170a5e 0xcbc3164c1d877e 0x135c23684d8983f 0x278e0dc89e29843)) (q (w 0x130a611c6770ce1 0x1302612c4c108a2 0x27bc4574b5396a6 0x30a614f83a8984f) (w 0x260a615c3f71361 0x18c41478c2d8c62 0x30be3498624851f 0xf041df82c70c29)))) (q (q (q (w 0x144426346158c62 0x30ce25684d49863 0x30d626a805909ad 0x30de0a283ff09b5) (w 0x30d261cc3231091 0x1a543124c3b895a 0x30fe50888aa987b 0x136c23384b3002d)) (q (w 0x15c21389b109b2 0x51426e4c41809e 0x31162de85829887 0x80a623c05709b1) (w 0x185442445cd8b9a 0x312634583231156 0x21ec61686871155 0x18ac39f87891892))) (q (q (w 0xefc1de8a170a5e 0x3124349889a9893 0x218c4f78625115e 0x16f42e183e09893) (w 0x313603881549897 0xddc30a8c3910f5 0xef45f98c1d0e7e 0xef45f94615877e)) (q (w 0x14bc6164c1d877e 0x313e2568b029873 0x12b4628c1091359 0x31564a883ae98a7) (w 0x130262bc48b0851 0x1092278c4f109d2 0x14fc4c04c5987f6 0x100c111873898b7))))) (q (q (q (q (w 0x317e0e6819098bb 0x1302630c3d5098d 0x16f458b4c638962 0x31962588c12962f) (w 0x1592633c5730b09 0x18643284c698a86 0x1946225844f097e 0x229a635c1cf0ad5)) (q (w 0xddc1794c6d985e 0x12cc61a4c6f858e 0x31ce344862498e3 0x18a2328c44d0ca1) (w 0x1c1c5c346298652 0x31d625a8974970f 0xfdc5188c410b35 0x31de4b486629883))) (q (q (w 0x12b46098b190771 0x1ee4193882d014a 0x31b444d84eb0c56 0xd7443d43b98992) (w 0xd744554c798d2a 0x189434a868710f6 0xa3a1dcc3b91092 0x226c1e083bf0a5e)) (q (w 0x309c43182c718da 0x1ee2147c3b9112e 0x1e1c39e8c1d09d6 0x27bc457852f185a) (w 0x31b444d828f1092 0x30fc43183b9112e 0x218c30a862c851f 0xee444b8c6d1136)))) (q (q (q (w 0x22bc147887b0d2a 0x1ee21dccc3f13de 0x21ec34a83b9183e 0x4244d2428f851e) (w 0x13ac63c88488773 0xf0631286871156 0x35a30ac2110d61 0x225e24d86b18146)) (q (w 0xf0460ec3330c55 0x1afc07c4c1f8d2a 0xea40ab836316ca 0x1ffc38d86cd06a6) (w 0xe0038003114a 0x169432f8bfd1141 0xddc14788930f16 0x22ac318869510f6))) (q (q (w 0x29433f88af0d0e 0x226c1188625183e 0xf043dc8c4918da 0x307c16e800310c6) (w 0x21ec45588af06ee 0x189434a86870cfe 0xa3c44980750462 0xe43183c10f72)) (q (w 0x21ec455835d1091 0x18ac34a8687064e 0xe001882d0c4a 0x180a003c48b0c11) (w 0x1b62147c60b08d2 0x229a35fc8a50ffe 0xf5420f40038006 0x1ffe1f8848b0db3))))))) (q (q (q (q (q (q (w 0x109a416c5e50c05 0x102426a486387e6 0x226e08689a49127 0x135a450c3d517cd) (w 0x18742c048a58966 0x16146088580915f 0x31925fec61d16cb 0x1a344cb4c1181fe)) (q (w 0xf061e088a6983f 0xc12613c513097d 0x1444e04c3f8442 0x9a41014c49809e) (w 0x31b61cf830898cb 0xd324b7c57312dd 0x123c51e417d82fa 0xbd251ec683085a))) (q (q (w 0xe6444e4c79926e 0xab412e889d9482 0x100c5ca4c7b8572 0x26325cac4db09ae) (w 0x144205498d8546 0x31f620f842908de 0x31fe1bd837d1335 0x18b2640c03d0405)) (q (w 0x2c7412e4c838636 0x5c00d8756963b 0x1ab2642c7c70022 0x602643c4b1020a) (w 0x24dc1794181868a 0xd1648e891f0246 0x26aa4e7c4b3139d 0x6040d34c898262)))) (q (q (q (w 0x322e288897c8303 0x2722646c45f07dd 0x1fca647c3770a5e 0xa7c4f547f386ba) (w 0x89c4f949eb80de 0x3246547881a93e7 0x55a4bcc9790999 0x16f45e94c9380de)) (q (w 0x325e344862c992b 0x304a64cc62105d1 0x18745024c9b895a 0x327e2ed8a82993b) (w 0x206a650c6251035 0x752650cca10d0e 0x6cc24f88ad1622 0x149c3c887cf1302))) (q (q (w 0x283414b829f06c6 0x208c3188377130e 0x7642d2880713de 0x1fbc64887f703b6) (w 0x1fec650881f064e 0x1c0c32f41d58646 0x18c44fb83770f23 0x32443fb81db03b2)) (q (w 0x208a3e7cca1103e 0x2f842e887cf0bb6 0x203c00e81d5102a 0x1fbc3fd87ad185e) (w 0x328419383230652 0x219200ec62b0992 0x14bc32e41d587c6 0x1c1c17a47ad8c62))))) (q (q (q (q (w 0x18c42978a2e8f9f 0x76c0ec89ef1046 0x744058c910fee 0x328440f8c2f101e) (w 0x745b987fa803b 0x766242855e803b 0x29320edc11909b9 0x31523f7c6850bb6)) (q (w 0x7440d47f78376 0x201e2378406803b 0x4640b4480b8b32 0x7600e87f2901f) (w 0x2e0a3f9cc3d1035 0x1fcc3fd4815865a 0x1784003401d803a 0x1fce2ed8aaa800f))) (q (q (w 0x1fee1f1847b083d 0x285a411c6190989 0x284440f486587c6 0x2540b3401d803a) (w 0x261e233856c903f 0x285a00ec01d1035 0x206e59d845f0c1a 0x25e2517c2d51585)) (q (w 0x31d2526c4d11542 0x171432c4aa1825e 0x170c24c860a9557 0x294e2e88a529587) (w 0x327a1e0c3c10f71 0x142c3b847b98cf2 0x22ee31c88ba8ee3 0x205a21cc4391479)))) (q (q (q (w 0x1a145794817821a 0x2bce3428b54947b 0x22ea3bfc4b10efd 0x10cc05f48bb8cee) (w 0x20fc04987a4817f 0x20fc04088a88127 0x245606d89148867 0x2c2600e80f31611)) (q (w 0xb7a5aac01b16ad 0x247463c4b5783da 0x1afc3784b83923e 0xbc235fc01d0542) (w 0x54a178c33f0682 0x3641dd46f18246 0x36600e815702aa 0x133a1ddc11d0999))) (q (q (w 0x26842604c5587ce 0x31e60e7816e98eb 0xa4c2f2840500b9 0x101633286228527) (w 0x159a332c5e90ce9 0x14642b44987930e 0xc4c18345198932 0x14426d4c918716)) (q (w 0x14cc32e4c9f809a 0x110c2ad4ca18c6a 0x7452844438aba 0x274e00e89d294a3) (w 0x1aaa350c01d0d41 0x7435246ab803a 0x7c600e81f08d4b 0x1ba2373c01d0dcd)))))) (q (q (q (q (q (w 0x7437146e9803a 0x1a9e00e86a68dc7 0x93a354c01d0d51 0x74401424f803a) (w 0x4a600e81289007 0x266a52dc01d14b5 0x74166499b803a 0xdb600e836c859b)) (q (w 0xe02004c01d0011 0x7415a4381803a 0x1e7e00e879e856b 0x31fa5f1c01d17c5) (w 0x11f44cd401d803a 0x328e3438c8298ff 0x329607d81071151 0x10aa653c3d70849))) (q (q (w 0x1b5c10b4ca98886 0x1b843a246d783e2 0x9ac13286049957 0x32be2978662995b) (w 0x6c00880170ecd 0x1aac2154cb191b2 0x32d62d187c49967 0x17541be87911441)) (q (w 0x50426b47918426 0x7ac16f4cb7896a 0x92c01782469973 0x32f613681969977) (w 0x136a52bc1df14ad 0x295265fcb950812 0x100c2cd4cc1861a 0x42c2634cc38446)))) (q (q (q (w 0x187c1a64cc587ae 0x48c1794cc78c2e 0x1442034cc9858e 0xb9c5fc8bb29997) (w 0x165a5d9c10d1796 0x2cfc666c59900b6 0x16cc2d88ccc999f 0x1bf437a83ee99a3)) (q (w 0x1bd62018c4287df 0x310e0b680db02dd 0x16042c185791901 0x16cc2d782550d2a) (w 0x224a2bcc8e311ee 0x334e61d8893895a 0x15e62bc85a31079 0x15e263cc10b18f1))) (q (q (w 0xc5c51f4579857a 0x2f4446c86970c5a 0x16cc2d8859919a2 0x2e0a2bcc57911da) (w 0x48c2684cd18246 0xc241f18a7699ab 0x1f9a2cfc59f14ef 0x23da3f3c8fb182e)) (q (w 0x184c5f945798af2 0x2f446584cd785ea 0x160c640858099b3 0x16cc2d782551903) (w 0x337625486ea99b7 0x337e04f83df007d 0x1802670c0570455 0x2f4446c86930942))))) (q (q (q (q (w 0x338e2d985af0b62 0x23da672c5150ac9 0x96412a82c319c6 0x3741e242558af2) (w 0x48c5c9403b8076 0x2fec26842598a5e 0x3ec1e242c38a5e 0x2e4e0e18167020e)) (q (w 0x16c446c8bd111ed 0x27b45f94ce38b66 0xd741ad87e693db 0x2afa3f3c5af0b6a) (w 0x16c447b8599047e 0x8fe67182550b66 0x2fda12ac4ad184d 0x266a5f9c513095a))) (q (q (w 0x9c0f74ce386ea 0x7be140899a804f 0x1ba2673c9ef11ed 0x241a674c34f06b2) (w 0x241e48e89430722 0xce0c980330321 0x15e444587e710b1 0x33ae34988d88fcf)) (q (w 0x1f9e47b8a930fcd 0x964466c4ad1199 0x1894311869311b2 0x33b6048842691b3) (w 0x23b4677c5a311c5 0x1f1a678c83d047e 0x18ac170832911b2 0x16d4678858319b6)))) (q (q (q (w 0x222c14b85b30b5e 0x336c67742978af2 0xc4441e823f11da 0x1f9c315829710e6) (w 0xa5e1b0899a847f 0x8fc47b457986a6 0x8fc67388fe847f 0x13645da8166847f)) (q (w 0x236602d8c468fcf 0x160a5dac31d0c4d 0x180a623c5b30b5e 0x8fe2d885af047e) (w 0x1a1c11f45af8d2a 0x24dc3dd866299b7 0x14bc091837717f6 0x21661ae885899cf))) (q (q (w 0x16bc445862b0652 0x2832677ccdb11f6 0x2fec16189370b1e 0x48c1bb8ce70a5e) (w 0x33ce33f823e99e3 0x21cc41e8cf10149 0x16bc4458311064e 0x18c43158cef0f8e)) (q (w 0x2f444768cdb11f6 0x33cc47f85b30b62 0x33d627c89d2907b 0x23ec2bb883d10b1) (w 0x20f62d78cdb1116 0x21cc3118cf11199 0x222c2da831105c2 0x18ac67787c70b5e)))))))) (q (q (q (q (q (q (q (w 0x23b466d88fb0c62 0x33cc47f85b117a2 0x20f44718c470b66 0x23ec2d7888b10b2) (w 0x8fe11f8ceb19b6 0x14922d7c52f0ab1 0x16c625f84c30212 0x16ce49989370f75)) (q (w 0x16d61bb8123185a 0x33523ddc0550811 0x174c32e47c78a5e 0x145417d483d8a62) (w 0xb5c09e8ab685f7 0x1a8437748598962 0x1bbe150806b00ca 0x1a92439c37316a1))) (q (q (w 0x101a445c6e3041e 0x11466b48cd80b2 0x1b4a023c123008e 0x1b9a471c2170d52) (w 0x2782476c37906e6 0x13dc0c848fb8222 0x24de27e89ca91ff 0x23da4e5c055034d)) (q (w 0x4840a9423f847e 0x118c5cc48f780c6 0x107a29ac5350996 0x187c1844ab7893a) (w 0x311e114859a96a3 0x33563178b4b0605 0x75a66dc6350855 0x75e0f582c703ce)))) (q (q (q (w 0x2b920f3c0b300b9 0x71c4c94ceb8bb6 0x33ce18a816899df 0x2c267bc5bd0b0d) (w 0x183c325427f84fe 0x146e28d8cee8c1f 0x2d8a01ac03518c9 0x185c2c04c658ae6)) (q (w 0x33e62e5820299df 0x9721c4c23f0711 0x8fc4a8425d847e 0x1dbe11f876e92a3) (w 0x25aa49ac23f1269 0x8fc4d9496b847e 0xe5e11f83969367 0x4257ac23f15e9))) (q (q (w 0x8fc43e4011847e 0xaa611f82a890fb 0x6a00bc23f002d 0x8fc3e8401b847e) (w 0x110611f84408fa3 0x26fa599c23f1665 0x8fc5b049bf847e 0xaae11f82aa96c3)) (q (w 0x2bca51ec23f1479 0x8fc5324af3847e 0x2eee11f8bba94cb 0x2d724fac23f13e9) (w 0x8fc6204b5d847e 0x263611f898c9883 0x2c7263dc23f18f5 0x8fc3fb4b1d847e))))) (q (q (q (q (w 0x2d5611f8b548fef 0x295a3f7c23f0fdd 0x98c00e423f847e 0x295e008876a84c7) (w 0x1b9a67dc143060d 0x6c3a34cfd86ea 0x177c38f4cff8022 0x1cca38fc227055a)) (q (w 0x5c3a54d018036 0x1e3a681c0110036 0x24b649681bf036a 0x295e00d801714ad) (w 0x1c42682c5c10b05 0x2ffa683c0110036 0xe8412e4bff8742 0x2f40c081ac9a13))) (q (q (w 0x27c01f41818262 0x4400b8d009a17 0xd3c1ac86e69a03 0x19961d086649a1b) (w 0x1e3e0d881b90f1d 0x972687c06102a9 0x972688c2a70566 0x65c0c880a102ea)) (q (w 0x33060fd8cc09a27 0x34561cd839504b9 0x345e2ed82b30c05 0x33fa683c0171a0d) (w 0x9e410b4cff802e 0x346e30f83009a33 0x2b5615e8c7d15a9 0x27d268ec48f0ad1)))) (q (q (q (w 0x16f467749f58d32 0x122c2f64cef9762 0x348615583b49a3f 0x4f60a1813d1151) (w 0x29c2405c80b0b35 0x4c44544a7183ee 0x177c2cc4d238256 0x227644e825c9a4b)) (q (w 0x1e4a693c12302a1 0x152c3c94d298a86 0x34b602788a89a57 0x6b2697c68d1761) (w 0xfac5464d31850e 0x272e02c89ca9a67 0x23ba13ec27d0cbd 0x29a40aa4d358b3a))) (q (q (w 0x2ba65748af494d3 0x2bd62df83d10b0d 0x3492695c5531a55 0x185c31e825d047e) (w 0x34de0328152847f 0x109421484650815 0x34ee2e8859c9a73 0x34f60fe83d90b0d)) (q (w 0x6424eec9dd0789 0x9e41c041a38346 0x1e4a1c0ccc905ea 0xe6c1844d3f891e) (w 0x350e24c856c9a83 0xeda0c7c177031d 0xfac6594d45838a 0xf8c69d43eb87da)))))) (q (q (q (q (q (w 0x351e0f888ec9a77 0xa6c1ce4d4980ce 0x352e2348792873b 0x2a0a67ec37119f9) (w 0x31121d0c5e90742 0x21f2541cd2f0c2e 0x2b044814d4d8546 0xed26a7c5270a5e)) (q (w 0x7746224d5186de 0x75e0f481d69aa7 0x21f2521ca430999 0x11dc1d1487d850e) (w 0x19c223bc5eb08e6 0x17ae31c866f08e6 0x1672403c8071461 0x75c16f4d558bba))) (q (q (w 0x355e2e2838883af 0x18226accabf10a1 0x2c7c1558d5b8bba 0x207431d863d0f26) (w 0x357e05d825c9abb 0x16041e88d5d0ca5 0x1e4a6aec5730b7a 0x25fc4ab845709c6)) (q (w 0x1e4a338c6710bd6 0x33e42c2497f88ba 0x355c3014cf98b02 0x355e53285db0f72) (w 0x22a26b0c5a711c9 0x8042c24d6380fe 0x15c2cd4d6587b2 0x2d54245860a9acf)))) (q (q (q (w 0x160431d82ab07a2 0x2b2458b86170b06 0xfcc2ce4d698b7a 0x35b64a88d209ad7) (w 0xaaa6a6cd4d0769 0xfcc6aa4b17962e 0x345e2e28d169aab 0x356a2e4c3d10b91)) (q (w 0x17445cb4d5b8916 0x176c2ee8b0e9adf 0x35ce2e2825c9ae3 0x185c31e8b670cb2) (w 0xe6412e4d758caa 0x35e615686fe9aef 0x65c0bb80ab0f25 0x22c6b14d7b8322))) (q (q (w 0x30162ee8c049ac7 0x160a560cd2b1581 0x195a132cc8104ca 0x34ea287c63b0a1e) (w 0xe646844d7d8416 0x18561f386149a13 0x24626bfc5a311e5 0x34540d64d8187c6)) (q (w 0x36162a185629b07 0x15723b7cd150edd 0x4cc0b64d8788fe 0x362e138899a9b13) (w 0x1b944764d8d88ba 0x18e03181549b1f 0x35026c8c0751701 0x17a44f94d41844e))))) (q (q (q (q (w 0x364e03b88a88bd3 0x146a561c68d1585 0x6dc17d451b8d1a 0x354e0f18d5285f7) (w 0x355a4fac1cd13e9 0xef41f74d578d0a 0x606009818087df 0xfaa23bc5e708ed)) (q (w 0x177c14943eb877a 0x335630d8cd48527 0x602528c5ad14a1 0xa341494181886e) (w 0xa4e03a86f0851b 0x35ca1ccc3991665 0x1bc632a86590c7a 0x240a599c07102ad))) (q (q (w 0x219640c879b10ca 0x34a26b9c61b0611 0x2ffc3784d298a76 0x233623788cc9b2b) (w 0x1ee26cbc07f084d 0x19e431c83a10732 0xe864ea86c28733 0x2eea4eac1770351)) (q (w 0x1bc5344bbb862a 0x293c0d987a494d3 0x1d0427b86cd032e 0xe8a6ccc4cd12ca) (w 0x34a42b44d319a62 0x2e1c38a4d9b836e 0xe5a38ac3770baa 0x18e433c87b91492)))) (q (q (q (w 0x12262448c689493 0xe5a5c3c61f0605 0x31a633c87b91a2e 0x206663481e31031) (w 0x1744184836f0cc5 0x4642cd859d0c3e 0x250c50b84cd07c6 0x132a634c52f123a)) (q (w 0x2d8c4124d178b16 0xf225b1c1df03c6 0x367600b801b0022 0x18926cfc6170ca9) (w 0x368e4818da194ba 0x108c2f885f50ca5 0x18bc366815700be 0x17442ad8b970eb2))) (q (q (w 0x17bc41186568ca7 0x194e32984f70de2 0x1e4a411c5211ae9 0x194c2f7850f079e) (w 0x194e3438c050b2e 0x4740348d4714e5 0x55c47b82df06b2 0x1b34359878902a2)) (q (w 0xf8c50b87410e7e 0x23940f58653114e 0x1a1c47a885b107e 0x194e2978b671046) (w 0xcf460b85c50edd 0x23de08c88230d0e 0x542539c52f099a 0x29cc3a086cd11ee))))))) (q (q (q (q (q (q (w 0x194e1d286530c2e 0x236a47bca110fd1 0xd6c42d4a739422 0x369647b8a111a8f) (w 0x121c2ae46538ca6 0x25cc59d8c930886 0x1bdc37d89430d96 0x20fc47281eb05be)) (q (w 0x129c50888f510b6 0x194c309860d077e 0x13dc6ba44878a5e 0x36964118da48ca7) (w 0x166c2f786170cad 0x22a411483fb0b3a 0x1a1c29081030222 0x369c6a388f69b4f))) (q (q (w 0x10342438da50d0e 0x121e3238a491b46 0x1a3447bc5131ae9 0x2072243c48714e6) (w 0x28443e44a739422 0x121e53984871a8f 0x2134411835b0fb9 0x209c2d388529b4b)) (q (w 0x10442098aa69b4f 0x103c2ae44118a5e 0x1b3448e8759142e 0x14bc20881570d86) (w 0x55c1ad8aa8881f 0x2cec4fd44118d9a 0x110c2d683910cba 0x1044209c7590f16)))) (q (q (q (w 0x18341df84a71046 0x14bc2c48da7081e 0xefc3068412881f 0x2ac42078da48823) (w 0x2c5441f440f9492 0x103e20786870827 0x23522d6c625117d 0x208e47b88350b4e)) (q (w 0x2a1a4fdc62510b5 0x208c2d641eb83d6 0x208e34688da8b5b 0x121c20785ad0d0e) (w 0x204c2d38808881f 0x103e243840f0fe2 0x1f0c2d6c5a70f79 0x103e243840f0f62))) (q (q (w 0x21d4243c333177d 0x542207c3a5081e 0x2026254811d125e 0x542409c4b11569) (w 0xe45ec4917922e 0x160467c826b0c9e 0x24be1ea8a050c4a 0x198c221847d1b1d)) (q (w 0x250c2978ca11b22 0x55c36687590d86 0x294c6c8466380ea 0x994481852f0cc6) (w 0x23d42b985bd1492 0x22fc1ac881d114e 0x307a331c87512de 0x198c4b7c8db0a26))))) (q (q (q (q (w 0x20fa207c40f1422 0x216a207c40f1422 0x103e6a3840f1422 0x198e08184b11359) (w 0xfec0a1807b03cd 0x169c4424a498452 0x2a1e486815094a7 0x1b343ac86530ab5)) (q (w 0x324c22087a48ca7 0x353c40e88bf0ca6 0xf6c45846538b4e 0x160413286030ee2) (w 0x22c62b98d5d0b7a 0x1f24458865311c9 0xe42634653907e 0x194a458c3df153a))) (q (q (w 0x21d4207888d0d1e 0x1a4447b46539422 0x194c44688db103a 0x103e2078a1110ea) (w 0x217a329c5e70ce9 0x23de1cf889106b6 0x1dbe3b785c50cad 0x7ba40dc81b0ab9)) (q (w 0x4440cb41ef88c6 0x119c06a4aa7813e 0x2ac605c81ad1553 0xece1d9887d076d) (w 0x22341dbc35b0fd1 0x223255acc8310fb 0x19343278af71212 0x353a55ac521156a)))) (q (q (q (w 0x23dc3294b159906 0x171468a46539206 0x35cc61f831b103a 0x23de30d82210232) (w 0x1b0c48e89431499 0x23dc641890302a2 0x196432a8b150c72 0x82247bc2211b3e)) (q (w 0x8261238cbb04d6 0x7c40f685bd11c9 0x171412e82711a1a 0xb1416a865705be) (w 0x229c47a83091ae6 0x28ca0f6c88d103a 0x2ac432826f0c26 0x11bc3c387930e7a))) (q (q (w 0x18ec3cd85990cc2 0x195c3f486170c5e 0x14bc2e28d1106b6 0xe7c68a83951206) (w 0x47409081ed06de 0x223440e82210232 0xb16253841083db 0x2234481852f099a)) (q (w 0x93e12783828823 0x1b3448e88190821 0x328c0f681510d86 0x7b62078589156a) (w 0x23da1c1c50b15bd 0x104658a855b09ee 0x1fa4293852f0ca5 0x148432683830ab6)))))) (q (q (q (q (q (w 0xb14634464d89ee 0x223411085891206 0x99c12442c59032 0x97432b822104d6) (w 0x18e4636866505aa 0xb14293852f1206 0x54402f81190c9a 0x104457b881d02ae)) (q (w 0x1bec35986cb12e6 0x103c11081ed0dee 0x7b457b88da83db 0x2bdc42d41ed881e) (w 0x21d20f6c40f03da 0x320a0f6c1ed1422 0x2c0c3c942678d12 0x35d2162c6190c76))) (q (q (w 0x99e2898267103a 0x99a208c4070b39 0x31cc43a42678d1a 0x7b620781ed04ce) (w 0x32ea133c68b1905 0xc0409e82d5131a 0x884189838b1922 0x2ef2133c267103a)) (q (w 0x99c43a864d865a 0x2a720f6c40f03da 0x29da133c57303fa 0xdbc2e8859d0d3e) (w 0x31a430683910cba 0x194e4a1891d0a5e 0x1a261a8835f0dcd 0xd561aa83650dcd)))) (q (q (q (w 0x33fa37dc44b07c1 0x18645d5479b879e 0x195240cc5c31606 0xea233dc6390cf6) (w 0x2bdc3e448658536 0x7b620781ed0f6a 0x25e2207c4a90dad 0x1f1c5c188f79afa)) (q (w 0x2936081876a931b 0x22a2523c103148d 0x349c0f64a778206 0x2b7e639888c956b) (w 0x2ad4361891f18de 0x103a581c1ed0246 0xd145c184cd06fa 0x48c1778003123a))) (q (q (w 0x1f1c69d8978881f 0x31bc10588830a5e 0x247c48e894305ea 0x48c5818d270d86) (w 0x240a581c1ed058e 0x19ee2898c730cf6 0x33241b787b91205 0x349c361891f162b)) (q (w 0x32c25d5c1ed1606 0x308c2f5854b1176 0x105245dc8df0cee 0x85c2af83e9088e) (w 0x1b8c4cd86d50902 0x11c40185290a5a 0x1b8c36a82170002 0x11e09182ef0006))))) (q (q (q (q (w 0xd6402387b911f9 0xb1c09182f50b12 0x33241ba837106de 0x2eac664836f1176) (w 0x247c48e87270eb2 0x349c36186c90d9a 0x7b4581867b0462 0x85e2908654808f)) (q (w 0x247c664836f0f71 0x11c44881510d86 0x11e0f681231606 0x1b0c48f8c6f1629) (w 0x7b40918ab5088f 0x31bc3238da28dab 0x1c743a247278246 0xd6c0258503191a))) (q (q (w 0x156c221855d094e 0x308c29384cd09a2 0x19ec36a88bb0e4e 0x332417a8c6f06de) (w 0x1b3448f891d0eb2 0x16243238ab50d86 0x11c0f682c70246 0x24744a1898c808f)) (q (w 0x54233dc52f0246 0x189433e867b0d86 0x11c4468adf1106 0x11e0f681230c8e) (w 0x1b56383878b0cc1 0x33241b7895b1a99 0xe9469386c3123e 0x2584289881d0aae)))) (q (q (q (w 0x19ec361471d8d22 0x1c7638e88db1a4e 0xdbc0a889211991 0x240c4ab83830bd6) (w 0xe94326871d0cfa 0x7b40918647008e 0x19ec4b6885e808f 0x31cc42881510d86)) (q (w 0x7b4091804710b6 0x22342238150808f 0xbbc199862b0246 0xeca223c04703da) (w 0x1a442ab83a512b6 0x75a1d9c81d0a26 0x14bc1bd84cd0952 0xbd410782ef0006))) (q (q (w 0x19c448141d7858e 0x33241b781d70cfa 0x1b0c4da891f123a 0xe9409186470d8a) (w 0xecc46d815111ea 0x48c177883f0672 0x83e22381ed008e 0x83c1d9c68b0c49)) (q (w 0xbbc243420f888e 0x7b4023820f10b6 0x1f24107885b0766 0x12e02584d0808f) (w 0x11c3438625008d 0x77c10e86f0808f 0x2d9c30e84c083db 0x1f84107c5210de2)))))))))) (q (q (q (q (q (w 0x167a1d9c86b1022 0x185c30d862f05fe 0x18bc48e89431696 0x195430c8ae085ff) (w 0xecc02380ed0a26 0xece02380f501da 0x10f400b801b0785 0x1312223c3df07b6)) (q (w 0x445b0801b078e 0x1bc2243c43d002e 0xa9c104459f844e 0x196437881ed0b7a) (w 0x1fe43eb83370a42 0x207410787e883db 0x11c07a80ed03da 0x82617f865483db))) (q (q (w 0x1822107c1df0b3d 0x11ec34f8301050e 0x177c104874d0aba 0x1fa4290820f0de2) (w 0x7b419e8875103a 0xecc297804701ea 0xef41df84ca83db 0x200c23187648413)) (q (w 0x2462107c4d112f2 0x7b2143c06507d2 0x17bc32b42ff9046 0x26b430c861d0b32) (w 0x21d411087e90a42 0x366219bc0f501da 0x1dbc08c813d006e 0x130430c84a5103a)))) (q (q (q (w 0x1fa441f8521098e 0x21d429780f501da 0xbfc19b833d066e 0x26b20f6c04703da) (w 0x1fa429086550c32 0xbfe02380f501da 0xcde06486bb0eb1 0x7b417fc68f05fd)) (q (w 0x18e090806283db 0xe42143c121050d 0x83c4bc84cd0502 0x7b60f6885a841f) (w 0x366a19ec123191d 0x19544dc863b1a7e 0xcf446d868d0723 0x1c14383873f0f16))) (q (q (w 0x1fa4446852118de 0x11c42d812301ea 0x103a0f6c2ff03da 0x24740918b830096) (w 0x7b60f6885a8097 0xf1217fc52f1529 0xf3c25884af087a 0x13041f983fb07ae)) (q (w 0xf1a19ec4270852 0x12c42cd8acb03be 0x131c01884190c3a 0x272219ec33d0982) (w 0xddc6378bfb0e06 0x250c10743b38a5e 0x28440f6420f923a 0xef6257844683db))))) (q (q (q (q (w 0x85e33c8639042d 0x3d40f689030fd2 0x295a023ca11008e 0x19542a585530a3a) (w 0x217c31c86791812 0x3420f6c04703da 0xefe1f080370062 0x14cc207c4a70999)) (q (w 0x167e0d98d128a97 0x110c2ae87091661 0x7b60f687c88bd7 0x186e1be820d1441) (w 0x3420f6ca1103d9 0x11a42cb40d18166 0x112c23480168c9b 0xf1c1e18c268ce3))) (q (q (w 0x5c008801b087a 0x15b44c387710932 0x15b634685131326 0x1a2e0f6867d837a) (w 0x2eea34fc6e90ec1 0x17146b6471d8376 0x1c9e32a86590c7a 0x1a2e508868b11b5)) (q (w 0x16f41ea88af1825 0xcbc19488468e8b 0x1d9625784be8ec3 0x169445f476f8a16) (w 0x208e2d188e48f73 0x1c9e29081b50e4d 0x2ac40d289ff0359 0x48c52748af816e)))) (q (q (q (w 0x1e9403888be9177 0x248637b8cb891fb 0x247c48e81d70689 0x75e36286c3136a) (w 0x2ec4677863b088d 0x14bc0eb829292af 0x168441b41d78246 0x263629c8c08906f)) (q (w 0x19ca4dcc55317fd 0x122c21349ff8726 0x3444416825c952b 0x16f430b863d14e2) (w 0x36c08b482d92ae 0x29c600e82f292af 0xf1a558c48f1b09 0xf8c4f64ab5887a))) (q (q (w 0x1b0c2ce891f123a 0x48c53a81550416 0x2c0e02a81ac93db 0x19ce33989b91aed) (w 0x26e624084ff0abd 0x2f0a14cc2990751 0x331426081670962 0x4c409583c2962b)) (q (w 0x14846628b15098e 0xde414c4b158212 0x6c1e485808533 0x16f422380170022) (w 0x1663 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,1153061706232570032),(4,19949194611138482535448580),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,2576128490155799620174094440783916),(19,10773132750418941878293),(21,7674638256168252850309),(25,990879889489084549),(26,98967322140813),(29,7342691439533838475398),(35,76473081297118850762317849),(37,8376949633909195151582347344945156),(41,113260906021007),(49,1261055727171215367),(73,1117003217700716560),(82,8412530502476195242009),(95,1148544912331382946),(96,67102983767830900373586054),(104,7674566190327542120583),(108,84627611602420354080899078),(115,1121523314164293729),(116,140754199961781),(148,25994340335139282386731012),(155,6752319063033396625460),(158,136351724003460),(167,1932057985513848840),(188,9224371956933029240979),(190,1126004372998078611),(192,8191286701821307068551),(196,8191349768708831756430),(199,8117553768722064375948),(209,8117427667932498026644),(234,968389378672681031),(235,21103644608690191010825628886476464148),(236,1585320401322975249),(237,999917328870719511),(243,7305658333200229924999),(245,30527332525343722908581896),(246,1139537711398584407),(247,2251609936497299083896645445173292),(248,1823994134176776196),(257,810742502202318980),(258,1026915284316102788),(259,1026919682362613892),(260,188022797295683),(263,8376949633909195151592244694401028),(267,17114833053),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(281,115461875736723),(282,140750441922705),(283,127008492937417),(287,9335183031808640229538),(295,38085074311363111413989420),(298,139103322169540),(300,38386973832963681350451225),(301,1026923531727184040),(302,102266259734690),(305,2576135922632181341784726577864759),(306,8707894651362471190696),(307,127008962322565),(314,1396146124343336982),(317,1396146124410445839),(318,14093884496541143916583),(319,1216014784571498502),(321,128452426897000134244352014),(323,423386198627786759),(326,72241213829253783685759111),(327,140753327743152),(329,84628017435285879810891796),(331,2535563670948496279326200072454190),(332,1441221704109383721),(334,1067478469435760772),(340,869296994543485073),(341,106115355779234),(346,14647012062339038109700),(347,12349513891),(353,38386973832966430800666646),(354,1139548711078707401),(357,1396149973036507155),(358,262462330902642123870004674578),(365,837769598330101906),(376,170428262178854),(381,123709488234653),(383,1855552871975321687),(402,101715093651496),(411,13023761630398553096200),(414,1040452474161930388),(417,9408839382824302059682),(418,15237433991081979469849),(420,124258908332187),(421,140203706269883),(426,1819512527131099165),(438,37480611379034499618013212),(448,421971072473048146018337963683278921867286),(449,139104865722574),(452,1148524020670759074),(456,9445872512799558303901),(459,1148522920622260386),(460,140204712976546),(462,38387453479834795660140561),(464,1265541735216627734),(465,628940642424331266672850813070),(473,38386973832963681350492182),(475,136349911359541),(476,120960708747417),(477,12617996332616565071891),(478,125908243038405),(479,564563529583925776382690467982),(480,548888),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,106115154485405),(496,1026932878649892996),(501,262474421489161483201370275844),(503,262474119257666047147497807878),(514,9482775003198496850098),(515,963883583378350214),(516,1035941177416278150),(517,1035945575865442438),(519,1540282755714834454),(520,71939609626716073085943942),(521,136354744303784),(523,125355601207437),(533,15053020595190753755202),(535,923326993851793540),(537,9150490364358582894632),(538,932334193106534532),(540,1148556458747240655),(541,986377388634980484),(542,119860593524899),(544,1139521219596664977),(545,193520556818509),(547,125908712800453),(554,68916889231292180219560093),(571,72241841050086835198623894),(579,68916889267324277317238932),(580,1013430876330598560),(585,9445746396615486808224),(617,12617996332615759978518),(624,124826092304153396034289690),(629,16711590041),(632,14698111124),(633,9187550532427432124542),(647,139104060399773),(652,9445746397714998100125),(653,1139534414273028249),(657,1139547059999326365),(666,115465033918169381509677135),(677,1540300897656692758),(694,16980385952),(698,15436906723),(700,309517049676330112222436532270),(713,936859236566245509),(719,8117351107838344331409),(726,900803495136141336),(727,12987079838376689066064),(728,76170591758966841065111705),(729,115759333124481663594061846),(730,38388006882169101775986713),(733,269902968788186869195566759980),(740,1139536614974398665),(742,71637304344289428509073540),(743,1135037413527748780),(748,1648378493358686254),(756,1148544913941913775),(757,8032705751221024315005589015511069),(758,1144045712428351662),(775,1711436585126035507),(778,314467903397401870129397424169),(781,11437553313092724973609),(788,140754199945369),(802,1144052860663316666),(806,1040455772763971782),(808,140754468610253),(809,124830114095222515898785879),(817,16979828883),(818,1148555359436914863),(819,1157563659545469103),(820,1157563659545428159),(824,1076480171736342663),(825,1153061706232332450),(829,124830113842983000930181145),(830,16980385945),(832,14430011540),(836,1819512527936405533),(837,1139537711398125655),(846,131401304367238),(847,33551602663459632861003820),(848,1769950938648330244),(849,16711606425),(850,1787965337157812228),(851,1751958533056086060),(852,1769972931565568044),(853,1842008532686258180),(854,7748447747163028619411),(855,140753461944496),(856,62871706577752443885592712),(857,3547445),(858,1134992876326363189),(860,3318031),(861,3547409),(863,1176501089039917271056484411686916),(864,4686035998008270356542),(867,1261048030589820950),(869,3514649),(870,3547417),(871,3318043),(874,1400689311288639550),(875,252559716987521837668862312452),(876,125908041670854),(877,3481897),(878,1117010918779699332),(879,9150584977888203546665),(880,14794766178158820032578),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,1878068121400131634),(887,12130544221903226470881691335905116169),(888,1153060607593136290),(889,11252991316006586122306),(890,1040453574143393927),(892,2531609),(893,1026935627428962436),(894,14610298737421724516418),(895,7674638264415596716168),(897,3137847),(899,3547447),(900,1585336894333083677),(902,15237582613718174720022),(903,3350847),(904,756685010740740136),(906,38387195225417763256680495),(909,3547457),(910,1139516820879065241),(911,127005875363985),(912,3318109),(913,1026900988382969956),(914,3449161),(915,1153060605781098653),(917,900800198816596040),(918,274854729019115366590001463342),(919,1004420928095387712),(920,864771401797632064),(921,1134987379439861884),(922,1143994578694602878),(923,140204713033950),(924,127008962560166),(926,3449175),(927,3514711),(929,963850593599782998),(930,139103590490260),(931,819735405523927094),(933,1035908187637710950),(938,98966516506689),(939,684627416702812184),(941,3416421),(942,1026936177184374916),(943,3383655),(944,1121498022309003316),(946,14765744324),(947,1008886589873487968),(949,810728206269186100),(950,657604719426961424),(951,16980336836),(952,140754468692168),(953,1013432525396541492),(954,9335065921724982919302),(955,138548934615093),(957,3416445),(958,125908041670792),(959,125357748822163),(960,3137857),(961,125909182521480),(967,88520953921552),(968,4686022490505305563183),(969,136354073264332),(973,8043708268174743355446),(975,3456759802610970293228846808983953707041439748),(982,14093884498193632993367),(988,136352864460841),(989,1035941177416278159),(995,103367843486942513972305945),(999,1950088878576943126),(1000,1148541615004549255),(1005,138001058799764),(1011,4665486586532983400160371099746452),(1015,77078319199902630703136940),(1017,140204444541154),(1019,7121271971551890391193),(1021,110514072592455),(1023,125908511482057),(1024,8486403092793753395252),(1025,983027757818548728225922727940),(1026,1153045214564942031),(1027,591805162583386717836973244550),(1028,423386195406520339),(1029,8523413693230765883526),(1031,828750302635261975),(1033,801727055402270867),(1034,16711688361),(1035,8117382633035467374724),(1036,1139534415548489929),(1037,945892588104301574292937302095),(1039,7416352313939464470676),(1041,136354743509033),(1046,77380587638366979531022498),(1047,140754468831389),(1051,1026913080930017320),(1054,14093884496543895789647),(1061,101167217918085),(1068,12282208403),(1073,1040445877025054856),(1074,1441187619047596049),(1081,1720444884026400827),(1086,136352328024117),(1093,17613609726801645310645872814238875652),(1097,8486502191234996043910),(1098,1720444883154198590),(1099,7563957791726800871560),(1100,1261023840260128773),(1101,120960708944025),(1102,9408654724793481052317),(1103,139102919516317),(1104,125908847091913),(1105,968371786755506323),(1106,122060489285782),(1108,136349240836228),(1110,118209647976595),(1111,42207532655818064223487422742362464392),(1112,125909249785989),(1117,10330568524684251570193),(1118,9408965499558397796542),(1125,1148547662855405744),(1126,1076477972109123735),(1132,118211594215559),(1137,262474118076930293647676858374),(1142,14905541226988472623148),(1147,7748727289401961281181636551303190),(1149,125908846616709),(1150,1117002668414541833),(1151,720662262378037341),(1155,124826276812127629019258942),(1156,9335178537559155810357),(1157,8117346603139205333137),(1158,2892057),(1159,3579091739243838603272),(1160,1148524020133961878),(1161,1720444885033271358),(1162,118210788761747),(1163,3468379737509561810964),(1164,3468379737509561810952),(1165,1148536116574019785),(1166,3383639),(1167,3383607),(1168,15200572009439448866836),(1169,2287643992258225815572),(1170,38388006945224996063772752),(1171,4612235516962065334364),(1172,4612235513113774637133),(1173,1153061708313116883),(1174,88514981232656),(1175,76473745600622575629009064),(1176,13023973324872827199510),(1177,12655038443398636167190),(1178,1153027619828285600),(1179,1585335794821341201),(1180,118210789040275),(1181,16846127252),(1182,1153060608667254932),(1183,1396149973036736534),(1184,140754603188429),(1185,3383679),(1186,815239504021577868),(1187,14430027926),(1188,1013428127551529110),(1189,115462211010693),(1190,115462211281029),(1191,101715093749800),(1192,106115691282594),(1193,869295893421146248),(1194,55616233081574214498517032),(1195,6641530511650326749316),(1196,120960373399705),(1197,136350247157824),(1198,1153045214564942025),(1199,140200014946457),(1200,140754200043689),(1201,17114833116),(1202,3579091739247999860758),(1203,3137889),(1204,210562987049040),(1205,9445881510652762488994),(1206,17114833145),(1207,139104865788000),(1208,3579091739247999860806),(1209,3514721),(1210,1040449725517078678),(1211,101709120864280),(1212,115465033918161135642271766),(1213,968389382095954055),(1214,120960373596361),(1215,136354073247823),(1216,122060220735623),(1217,14093884496543291547703),(1218,7933005284632488460420),(1219,1153045214430617760),(1220,7010469897823791005838),(1221,84122639171612),(1222,9445881521098727366875),(1223,120960038019220),(1224,8191061518541202309262),(1225,1153045214430568608),(1226,136349710721076),(1227,140754468774108),(1228,140754468831411),(1229,262470492037476332793191841836),(1230,101167217746067),(1231,12349513875),(1232,896315842521899142),(1233,8301741982433502462088),(1234,14765711508),(1235,16711491737),(1236,9408956492909435797708),(1237,707149264204234888),(1238,139102315061396),(1239,990912325283455124),(1240,112713432350856),(1241,105015844151461),(1242,3416373),(1243,140754468700365),(1244,1585320400316342301),(1245,968389382095683719),(1246,112713432014995),(1247,1148539963723579554),(1248,7932991765588678590617),(1249,9445872500154973159629),(1250,140202833739929),(1251,16711688345),(1252,115465033918152339079282710),(1253,999908529421893767),(1254,869295894495019144),(1255,140202431144134),(1256,1135012667535564829),(1257,314470321470415540720478142508),(1258,8191340761509778399382),(1259,1585335794821480477),(1260,1261037034399662085),(1261,1017935026519163058),(1262,60150848751903525773131908),(1263,112713432014996),(1264,125908846542981),(1265,905307647808536721),(1266,14899929238),(1267,1135007166018011189),(1268,702645113142648856),(1269,2398355975300804935697),(1270,71939609054679745840750600),(1271,2089209),(1272,1121498015665127448),(1273,1071983720276615343),(1274,8301904129064732737693),(1275,11437553318590417354790),(1276,828761849185206425),(1277,17181343796),(1278,7416419867934143488133),(1279,140754602811585),(1280,628941247698974383220416757902),(1281,9482765988851342524564),(1282,125909249630372),(1283,1017933926738911410),(1284,112713432334472),(1285,13758963848),(1286,38387896201690914952200230),(1287,1153045214564835488),(1288,2072825),(1289,62870636653085369849487502),(1290,1134990673343586328),(1291,12618144956902162448454),(1292,1157562001888124981),(1293,77682671222054630534217880),(1294,120960373399709),(1295,1441221704109449264),(1296,1396149973036736550),(1297,4686022487209388245054),(1298,101167352160404),(1299,2810167),(1300,1153045214095081632),(1301,139102315258013),(1302,11437553318590417379366),(1303,1126004372998119581),(1304,8523413684433464918150),(1305,1387199398496583700),(1306,1153045214095073440),(1307,9445804942310728138925),(1308,140753461969069),(1309,188572754493532),(1310,1148524020200915104),(1311,833265998501306502),(1312,1148555905367113890),(1313,28412966863738020437475350),(1314,28412966809694825110355993),(1315,120957017759891),(1316,1040442027123286151),(1317,1148554258851373191),(1318,6641535013599545688116),(1319,1261030437330010129),(1320,945824577910268267328631742508),(1321,1026926273056210985),(1322,101167352160420),(1323,981897982156111924),(1324,990894733097410700),(1325,519972560299795235629690440237428496515116),(1326,141303955308668),(1327,1148538865957093533),(1328,153940822007828),(1329,7674638254518985392264),(1330,1148544911525945506),(1331,136901480063140),(1332,19647332181198187853430801),(1333,154487894016080),(1334,3579082725447514095624),(1335,1121500773102297238),(1336,421971238626555051005072979392653101989910),(1337,2072739),(1338,2287643984011888607240),(1339,1116979029250982020),(1340,1261038134985170951),(1341,3449113),(1342,1589840494832894014),(1343,1126004372998119578),(1344,8154131970256722403336),(1345,1139536614907412644),(1346,9187442420738211446838),(1347,194065480204308),(1348,1261048029516038149),(1349,990878239617589388),(1350,3579091736498750930966),(1351,16711606453),(1352,1157563659410440256),(1353,16711590057),(1354,113812943978632),(1355,9445746390018416705693),(1356,8781681617762845589669),(1357,756690507694350376),(1358,125909249327237),(1359,16711688375),(1360,1040449724912705683),(1361,1540278906014556182),(1362,7674624745369370738828),(1363,990879889489010821),(1364,67405252188283597323616392),(1365,140754468700333),(1366,9371909852130196578344),(1367,1144039658133987369),(1368,140752589652175),(1369,137454121574547),(1370,65894242622850078675615876),(1371,123708548628676),(1372,828750302635278469),(1373,115458654150789),(1374,120956212289669),(1375,16711950520),(1376,9445881522749135487159),(1377,139103322087600),(1378,140754468831457),(1379,990894733097410708),(1380,140754468946149),(1381,127008760733831),(1382,115461875736729),(1383,1153061708313157822),(1384,1022418282630906004),(1385,118210654806169),(1386,5192866378962872400102625258250409),(1387,1013430327111630998),(1388,7674750854956036792455),(1389,8301827554674377588872),(1390,8117310574342186369157),(1391,139103321980992),(1392,139103322128532),(1393,125909249663177),(1394,130857387729094),(1395,1720444885033402430),(1396,1153061707238965410),(1397,1035913684591624257),(1398,1135033560404377665),(1399,900805695770263617),(1400,1135017067729715265),(1401,1148557006153965730),(1402,125907840344228),(1403,16711606441),(1404,1040449725382860936),(1405,136354877710377),(1406,136352864444457),(1407,1144052860663341242),(1408,1153061709319962830),(1409,8191250689517230932103),(1410,120960373399685),(1411,136354408882380),(1412,14942159953224739758086),(1413,981897982156210240),(1414,14094708658021262041135),(1415,1144034165945630846),(1416,62871559003799854209179781),(1417,140200685994141),(1418,9334957813893315141785),(1419,9445872502352050004130),(1420,118211594494087),(1421,118211393142934),(1422,9335115471767049961634),(1423,136354073288905),(1424,136353871487108),(1425,905331838540906661),(1426,1720444882952527919),(1427,136349911851073),(1428,1153061705292841117),(1429,15385134053259932745778),(1430,1040455773166575782),(1431,1153061707843240112),(1432,1139536614437535948),(1433,1261048029516038161),(1434,1026920775497990185),(1435,1153061707843354814),(1436,120960709066900),(1437,14094897809210108289103),(1438,120960708944029),(1439,108312969494662),(1440,1148555359436914878),(1441,120960708673605),(1442,127008023060630),(1443,140203236311206),(1444,990910128676315293),(1446,968378385771675814),(1447,14093884496543492988990),(1448,1022421581300023446),(1449,9298167939327006572692),(1450,981897982156251301),(1451,11363649242107861958661),(1452,932341890627543180),(1453,127008023109777),(1454,65894390187793823386845316),(1455,1148539963723497629),(1457,15503483006),(1458,8449626707038980866180),(1459,127008761110703),(1460,17114833069),(1461,981902380337037398),(1462,1153027619828457648),(1463,1153027619761332400),(1464,74961075566961964667256977),(1465,16711688373),(1466,1144024264971427881),(1467,1148548762098712766),(1468,1148554809681100897),(1469,9445881514501657575622),(1470,122408425186410819356295234),(1471,119688342092277903713206338),(1472,3579091732646768836616),(1473,15237433991081509568534),(1474,110514207334535),(1475,1022421581367271574),(1476,1035953271506206761),(1477,118210990350469),(1478,118211594543305),(1479,114362699792517),(1480,936859236700397703),(1481,492749102924242514252317917318),(1482,8523395679379461947524),(1483,4686022494356415168604),(1484,1720444885033402462),(1485,8117490718327281189009),(1486,140754603163823),(1487,101167217918109),(1488,1585320401457192977),(1489,6493974569610130817159),(1490,905324690909896837),(1491,828750302635278483),(1492,1035950524204638342),(1494,1035945568818085929),(1495,139103322013844),(1496,1153060609606852828),(1497,101167217770649),(1498,140754199961753),(1499,9297915671219567656989),(1500,1540298698834763798),(1504,17114800312),(1505,63778253305456582278062212),(1506,8486470663288422318214),(1507,828750302635163783),(1508,7932928701997742358663),(1509,828750302635262087),(1510,62870636653085369849487496),(1511,125909249466541),(1512,1121527164602957921),(1513,129757876101284),(1514,55616491367525793297211525),(1515,129757876101316),(1516,8117472710526579810452),(1517,815243901531111464),(1518,12618036868861838041110),(1519,140204712665245),(1520,1121527164602982497),(1521,465523892125557326400555437718122614956036),(1522,1040449725382860996),(1523,14765711556),(1524,125908847050953),(1525,118210789040263),(1526,3579091739248268337174),(1527,563003285842878486),(1528,1153045214564786336),(1529,139103322169477),(1530,1126026915805282482),(1531,14765670533),(1532,887310293809660038),(1533,103670074941846170930438166),(1534,8449559153044570308740),(1535,140754602934447),(1536,120959769223301),(1537,5903665252851260727429),(1538,127008761307337),(1539,1148544913740783817),(1540,1153061709118496990),(1541,9445881514501254799550),(1542,1153061707440578750),(1543,869295893421146260),(1544,125907571515539),(1545,125908175888532),(1546,1040449724913057928),(1547,139105000063133),(1548,127008962584740),(1549,129757741654180),(1550,9187343339903450939544),(1552,118211594543254),(1554,14094540948),(1556,1441187619047546897),(1557,1040449725181534344),(1558,14093884498192558989367),(1559,2040033),(1560,123708817047700),(1561,14899929286),(1562,122060220809351),(1563,122060220784775),(1564,115457101809195093984813111),(1565,14899929223),(1566,2040001),(1568,8523413693780588937384),(1569,828750302635253896),(1570,139103590695076),(1571,1040455772025577607),(1572,7932928714642126086279),(1573,1139541011276013700),(1574,1261048029516054545),(1575,139102650998985),(1576,139102315061401),(1577,139102650605721),(1578,12618036865013211799574),(1579,113812943962248),(1580,1040442027995627655),(1581,123709488177287),(1582,1040457422433755271),(1583,8302025731200729170068),(1584,125908846977172),(1585,14765162643),(1586,140203236565158),(1587,127008962543780),(1589,9445746397715199697049),(1591,11437553318590417379350),(1592,122060489285767),(1593,16980582625),(1594,8117513257767505510534),(1595,4685968444013859700798),(1596,8301904129062719258757),(1597,9408654726442077364369),(1598,8818579612809165349060),(1599,17614238560735380151456110419145769004),(1600,8707894651362471149736),(1602,981897982155882520),(1603,99516138307731),(1604,707149264069918855),(1605,123709152665801),(1609,1261030437329993745),(1610,139103724937380),(1611,139104932864184),(1612,950360688592978068),(1613,125908511432852),(1614,125908242997412),(1615,122060220211335),(1616,1720444884026613847),(1618,1116979029519540358),(1619,110514207260805),(1620,1010265461440143036158426333250),(1621,12876304794493026664514),(1622,130855843766437),(1623,14093884489946423287870),(1624,1008926177124515936),(1625,262470492037476332790507159556),(1626,1035911483957256216),(1627,122060220588179),(1628,11363649242107862130708),(1630,8744747577974843482260),(1631,549710364806472495737670254724),(1632,125906363785385),(1633,1040455773166313607),(1634,120959769190533),(1635,124807321968794),(1637,963883583378350217),(1638,130857387704455),(1639,8781690634857704890514),(1640,15237433991081509568537),(1641,1035949974515990728),(1642,115461676867485035196833886),(1643,846844681832268992830538719254),(1644,616566079173800146065191190732),(1645,123315119627687931564097602),(1646,15385134050510213890067),(1647,69217054412140212074381445),(1648,819750800968704151),(1649,17614096554156082120668585983862038572),(1650,1013431975908999325),(1651,38387453493357689371549721),(1652,1842030526073315374),(1653,140203236565190),(1654,936859236700463249),(1656,314473646016451012195346997273),(1657,7121267459154894831764),(1658,21104030009139818081447655068085469228),(1659,139103590449316),(1661,855785096552431751),(1662,14905446628856175190060),(1663,981897982156128310),(1664,1135026966690889852),(1665,1035947774888738918),(1666,125909249400996),(1667,981897982156013608),(1668,140200551743650),(1669,59243416400319521383055493),(1670,1819512527936462894),(1671,1261021641035620359),(1674,105015642783906),(1675,12618072902607129206866),(1676,10847144917140509089798),(1677,1022421581367271590),(1678,9445746397716005118112),(1679,9372022476213258363054),(1680,9445602264933461147808),(1681,136349710737540),(1682,127008761045158),(1683,1261055728110739476),(1684,136354543165644),(1685,140204377366732),(1686,1116984526607818884),(1687,1139548160047980764),(1688,628940642424331268322118254734),(1689,31133418946813199999688726),(1690,1117023562760503398),(1691,10330505457795518857223),(1692,8486466154740724072582),(1694,1062975419631083653),(1695,1117016417277452492),(1696,1040432131183337622),(1697,1153045214430601376),(1698,9445602261634255134873),(1700,172881056005580874663032708443925809012742),(1701,1117024113858846924),(1704,1153027619291398207),(1705,16980418723),(1706,127007486189734),(1707,1148557008704118946),(1708,1121497474365390900),(1709,1153048512093036720),(1711,837764099563708551),(1712,136354743263273),(1713,1117003218775326857),(1714,1031448572972146821),(1715,1040455772025315463),(1716,9445872502352587006114),(1717,1071983718800367782),(1719,8818115691462561349724),(1720,1076487319165960318),(1724,936844940499099784),(1725,74961518311336082767323284),(1726,127001042673703),(1727,1144040757645844521),(1728,7342227527531808079880),(1729,67102135271651103980306574),(1731,1585320401457242129),(1732,828762947488784520),(1733,433311053604868139712348897324),(1734,512560070679870683213390626860),(1736,29319919473868719998050324),(1737,9150274191577006022788),(1738,9445881522747390787746),(1739,936859236700463239),(1741,77380403053827703516528797),(1742,124809201172684),(1744,16711139452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa5a5c2ad04b9 0xadc3fa4b618172 0x2eae6558502856f 0x2eca5ddcacb01ad) (w 0x1dc0b243218642 0x226603488989767 0x206a5dec06913b1 0x285a40dc943123a)) (q (w 0x2cec22f87870e7a 0x176259dc52f0aba 0xfba2ecc65d0502 0xfbe26584cd0092) (w 0x1caa156c2ad115d 0xc3c512465d8106 0x307e02286a4977f 0x1aaa58ac1b11629))) (q (q (w 0x3652355c0f701e2 0xf542114c238cf2 0x113c22585808847 0x32842c58a168897) (w 0x345c6504c27894e 0x4142604c3f894e 0x78c5024c698962 0x144c40c4c6d83ba)) (q (w 0x320e58486889033 0x107a52fc4af14bd 0xc22646c42900a2 0x7044c94c8f8286) (w 0x324608a87569327 0x328624584950021 0x328e09083ed09a1 0x34ba1ddc4a90775)))) (q (q (q (w 0x1a346a98513105a 0x32ae1228428905b 0x101a1c2c38514fd 0x29fe2cb859900b6) (w 0x2a265848a8903e1 0x323a584c4530cad 0x15fc1754c8f8452 0x1a1c347888c8aff)) (q (w 0x33262d188849977 0xeca677c5a510cd 0x1a9c3764cf98246 0x169c47046ed8542) (w 0x168447248e18b4a 0x344e2d087c29a23 0x2ee268bc1230585 0x14bc0918cf117f6))) (q (q (w 0x1c7e38f859e9773 0x20d2209ca110825 0x2fee46a88b50b4e 0x33c642183771051) (w 0x34be31b837b0cc1 0x2d9c2cb8a3704b9 0x19bc30b863f0c82 0xe3434285db14ca)) (q (w 0x15a60e58568871b 0x2b92337c38b0469 0x32dc2054d3b8bba 0xb421b84e30876) (w 0x107c214852500a2 0x18742fc8c13097e 0x281457a858703c6 0x149265bc3d51832))))) (q (q (q (q (w 0x187425785810b7e 0x351e1ea8c13098e 0x10b424a85ed1959 0x74c0604d4d84a2) (w 0x138c2f68cad093e 0x2f5c6a68525086e 0x37425f82510b82 0x2ff4101801301b6)) (q (w 0xccc65b8039022e 0x351c1ea867f0c56 0xe42e0820281bb 0x2fd42054cb78b02) (w 0x10dc27184e713ca 0x36c06f84bf0a4a 0x23402883c50962 0x17e42df841f0852))) (q (q (w 0x31b43498d4707aa 0x102c27184d69a9f 0x10a423284950036 0x91400980db084a) (w 0x18ac4d384bf022e 0x16042c3861d03f6 0xf546a78d3d17ae 0xe8a69ec6931a8e)) (q (w 0x1094292805509c6 0x56c1288d4d0792 0xc7407f815f02c2 0x12fc17180dd0406) (w 0x161c30e80390c56 0x1a5433f8bd70b02 0x34f43498d4707aa 0xcbc1b1884680ab)))) (q (q (q (w 0x1f5442e80dd8652 0x834445415b8652 0x34f634988dc9117 0x3dc44582b505e9) (w 0x8aa6a3c2c701e2 0x353e2cc859700b6 0x141c2b1849d0ee1 0x168445f45638a6e)) (q (w 0x181e23786069abb 0x35b62c182691901 0x441e18b5d156d 0x102255bc0170036) (w 0x297a6b9c465002e 0xff42cb4a5f8a1a 0x5041e14d758bce 0x840a84d778292))) (q (q (w 0x30c2ae402182aa 0xd14361874d02aa 0x307c0aa4d858246 0x1b3416582f70042) (w 0x10ac49b87590e0e 0x1b8c3748d850a5a 0xea41b083530536 0x32ca60fc12317de)) (q (w 0x840aa8937008a 0x25cc16582f70a5a 0x1c6448f834514f6 0x2fbc60f87130e2e) (w 0x24442640458246 0x4ac3b64c1f8f2e 0x19723b6c0910116 0x2f2c3b6879d0256)))))) (q (q (q (q (q (w 0x5f232ec16f02d2 0x16c632417d8c7a 0x1884612476d99d6 0x8045688a9c8f3b) (w 0x32ce27c842a9797 0x36161e283c709a9 0xb741b1898b05cd 0x365605288329b1f)) (q (w 0x36660ef81e30b35 0x1c8a406c80d07ee 0xca44fc4d9f8b46 0x368e1ae882093f3) (w 0x7860ee81e113f1 0x1dac3988a731b45 0x3c00a881d03c2 0xf820f0c7af0032))) (q (q (w 0x5440549f9888e 0x160a405c1e303be 0x2b220eec1e303ba 0xcd231cc6390cf2) (w 0x69a40fc169103e 0x69e26d80c108e2 0x7843d789c71039 0x368e23284088f5f)) (q (w 0x1342249c5110925 0x14542634da587ca 0x1a5e34b86249b4f 0x159a6d4c1c11451) (w 0x14142b34dab889a 0x224e29b88929b5b 0x6026d7c5151679 0x30d20c0c543037a)))) (q (q (q (w 0x18745e84db18a6e 0x36ce19e84c10bea 0x2c2630b84511611 0xb9a6dac10b0985) (w 0x3c43504db7821a 0x36e62d288c28d43 0x217a6ddc4eb10bd 0x157a6dec9031526)) (q (w 0x34ea6dfc48109fa 0x30ec39a4dc187fa 0x2d4c22388ad0a9e 0x18943118a0309ce) (w 0x12b410084c30afa 0x210c46980a5134a 0x6cc5b04a038aae 0x156c24285270f52))) (q (q (w 0x1b340ba87590abe 0x19145a98669088e 0x188c03a84e702aa 0x2c8c2be84b91186) (w 0x15f627b85571086 0x2f423c83f51b71 0x16fc5e8801711e6 0x1cd429385f90bde)) (q (w 0x12c425789650b02 0x15f426184a50c3a 0x15f6091884309ee 0x31544798d7117c1) (w 0x1d40aa86c3123a 0x129425783db1186 0x15f426084c717b2 0x48c42181ff0402))))) (q (q (q (q (w 0x36cc6bf457d9406 0x23a44218aaf1186 0x35c42458cac955f 0xd8c3f64b5596aa) (w 0x15d45aa8b618a1a 0xf841298aff0c46 0xf422884b9040a 0x127c3d443e1920a)) (q (w 0x114602f806f0852 0x1d6426787fb0abd 0x55436186cd123a 0x130c2528b7508a2) (w 0x23a455784f707c2 0x224409188430afa 0x280c18888790646 0xf8631282e105c6))) (q (q (w 0xf84228c6471b41 0x18ac42f8dbb0f9a 0x237a1f0c9031b7a 0xf8648183e1185e) (w 0x131c630803d040d 0xf545fe8be8899f 0x81e2678039040e 0x2412267cc3d1121)) (q (w 0xf545fe457d86ba 0x1fee2d288f28f53 0x72406b846b019d 0x280e2df858091bf) (w 0x22923d4c7a91825 0x111c6658aaf8a92 0x58c56584771462 0x10a20b1c3d50ae6)))) (q (q (q (w 0x11f45464b559942 0xe840aa4bd98a5a 0x240a10ac065042a 0x51439a43a1899e) (w 0xe426144cf827e 0x189262ac4ad007a 0x240c1f083a11432 0x138c23684468743)) (q (w 0xf862568b9509b2 0x31862cb847309a9 0x426b3cd671461 0x350a6b8c51f0a1a) (w 0x12c41194d438a22 0x222e1ab888a8467 0x111a6d9c5371149 0xf5c6da4dbb8a92))) (q (q (w 0x36f628684c09b6b 0xd6c3f68c511209 0x18742c24dc386ba 0x369a6e2c3d51826) (w 0xa140f34da78212 0x22be0598a01115e 0x13ce2b984f315c9 0x1492500c12f09b1)) (q (w 0x426e3c42d086e 0x295a5aecb5d07e2 0x37262718467089a 0x295a618c3db1861) (w 0x15ac2b3848f0a0a 0x1a4c0de8d430ee6 0x372e3aa87608ee7 0x1daa083c10702cd))))))) (q (q (q (q (q (q (w 0x1daa6e6c139025e 0x18742588d6700b2 0x142c286815a9b9f 0x295c1f98a9482b7) (w 0x30943ae84c102b6 0x269c315815d1b9e 0x304c466415b826e 0x2f842b98dcf1ace)) (q (w 0x214409b8dcd02b6 0x213209bc9a70ee6 0xf7c1eb88530b4e 0x4dc4d388270986) (w 0x3314226842882b7 0x11bc52b840707ba 0x12b42578d6717a2 0x1a8c0ae815b0c3a))) (q (q (w 0x269c3b988510c56 0x215209bc1370016 0x284442e415b8b42 0x17b65ac85ec8ee7) (w 0x2e540a2813f1b09 0x2336005811690bb 0x2a56247849914ad 0x2f425cac40317d5)) (q (w 0x15445af4acf959e 0x2fae4f7885a96bf 0x361642d869513f5 0x6aa2d9c5b31225) (w 0x6d449a41ab82ee 0x14bc09185b29b9f 0x374e0ba818c9ba3 0x188a6eac1831315)))) (q (q (q (w 0x36c06f84d709da 0xf8407186229baf 0x375c26084c309ce 0x2f5a1f0c573095a) (w 0x376e2238dd98b7e 0x8dc1fb8dc9083d 0x2a1e543855e9bbb 0x1372006c00d07c1)) (q (w 0x1943524ddf828e 0x1db42034de180d6 0x141454a4de399d6 0x30263428c08952b) (w 0x21426f2c50d14ad 0xddc32f4a95952a 0x37a628687549bcf 0x19c062802502ad))) (q (q (w 0x31609a88a4804b 0x295a6f5c5c117ad 0x11342458ded9bd2 0x3614423885b0ee6) (w 0x11ac0c48dc69bdf 0x6bc06581a88313 0x62452b84a309d2 0x217c297891306de)) (q (w 0x372436381190cfe 0x27ec2ab8647089a 0x1d344a187590d9a 0x2a5423d84f70abe) (w 0x32e426885b0ee6 0x32c0c4caf7104d 0x32e422885b1bde 0x32c3d986a31089))))) (q (q (q (q (w 0x259c2d740cb90b6 0x11ec33f885f1872 0x216c3b98a9509ee 0x32c4fd8d85108e) (w 0x6be2328c328197 0x6bc52b8de90ee5 0x211c065884f089a 0x32e42d8dc91b0a)) (q (w 0x6be2a4854f14ad 0x2f0a235c68f162d 0x153439b49fb8116 0x176433047378bc2) (w 0x34603b80d08bb3 0x1562330c6791281 0x136254ac53108fa 0x1a3c3784b178806))) (q (q (w 0x2041fa84229787 0x51425689ba8847 0x2aea6e4c84d1377 0x42c55e4abb8216) (w 0x5640188680957b 0x10644fc40319b9a 0x26943408c2509c6 0x3084028876b01fe)) (q (w 0x12b44f28abb09b2 0x4dc0ad40318062 0xf5c42683df10a6 0x3734085885b0d02) (w 0x56e08489a282b3 0x268e3ea898b1355 0x216c4d5c9ef10bd 0x60c6e5862a93f3)))) (q (q (q (w 0x56442d87731346 0x44452640318062 0x14345c68a5682b3 0x1f540ac8c250982) (w 0x16844268dc906c6 0x211c3b984ad10a6 0x22924d1c8551b0a 0xb4292895709c6)) (q (w 0x32c02a842908ae 0x22841ea8dc902b2 0x191c018840d1936 0xf1202ac6930ee6) (w 0x30cc61d89e501b6 0x1d40c48844914b 0x1b344a181571306 0x18c42ad87590e9a))) (q (q (w 0x6266c288470ee6 0x30ec66981591b8d 0x1ecc07681890a4e 0x21443b986470062) (w 0x268c02a884d0d26 0xf1202ac4f70c4a 0x30cc61d89e5027e 0x130c1ef81af0fea)) (q (w 0x268c2568055184a 0x22941ed81ae80ab 0x1545fb89a5097e 0x15625687f51346) (w 0x12b43fac145162d 0x2d140c4884c9307 0x5643ea89570a02 0x1ecc2568bf71306)))))) (q (q (q (q (q (w 0x1a4c42887730062 0x149c07680550c4a 0x6246ee884c9347 0x149c4d184f7097a) (w 0x1a4c42880310f66 0xc607680550c4a 0xc461d81590ea9 0xc66c288470ee6)) (q (w 0x1dcc61983fd1bd9 0x13040d78d85108e 0x12b402a8031184a 0x15634c8d428063) (w 0x13d20acc0131199 0x216a01dc4bf0076 0x14340c740318062 0x63e5bf85ea8313))) (q (q (w 0x34a0d7c17f1145 0x296415440d38166 0x23361ef8b388553 0x26924d1c685166d) (w 0x29362568bf7114a 0x30a2018c0311355 0x35dc5a24a5986ee 0xcc43e54abb87ae)) (q (w 0x3dc3504b379082 0x35de09a89528d43 0x69240dc52f1035 0xb540ba830900a6) (w 0x101c23688bc9b93 0x22f61fd8c4688db 0x1ab24edc4b713b5 0x372e16782e705fa)))) (q (q (q (w 0x89c4f982910611 0x6c571840693e7 0x1664184846f0282 0xd1c32180130b36) (w 0x15cc16784b10c46 0x37340828dca9b9b 0x372e2b984b10692 0x7fc6e6c10505d5)) (q (w 0x64167822704ba 0xb8c68242279b96 0x36c4f9830504ba 0x89c6e58019059e) (w 0x7fc1754d058ae6 0x172431d801a9bbb 0x172457f8c748b93 0x50407284070c46))) (q (q (w 0x377412e85e913e6 0x166c2cc846f1a0a 0x4c00c8dcb044e 0x202a072c2cf0ae6) (w 0x280c00b414198da 0xd1c31184af088e 0x165420380590612 0x2d9c5e7825d059e)) (q (w 0x89e2ee81410ae6 0xd1e11482011151 0x16562c28a9d0785 0x16542f780e9068d) (w 0x394113859b0452 0x2cfc2c081410ae6 0x89c2cd82290b2a 0x89e0a080e50ae6))))) (q (q (q (q (w 0x8a41e282010b29 0x3942b985990b2e 0x17c420f43478282 0x35941ea83c50b02) (w 0x5041a38227117a 0x22a20a0c0e50ae6 0x16042cb85ef01d2 0x16541008b3f078a)) (q (w 0x2072072c57301ca 0x7742cc85ef01d2 0x3962b980e503be 0x394113c403188d) (w 0xfa072c5730282 0x111c2c04141821e 0x12fc2868158868f 0x319a2cac4af0986))) (q (q (w 0x15cc22383470b9a 0x173616a89b28b93 0xb45e8861d0985 0x109424f85f5012e) (w 0x41464845e9883e 0x26ce1ea8dea917b 0xf544d985930405 0xf0c21245939832)) (q (w 0x10c42aa49f3878a 0x18c3524c47885a 0x4c45d948999132 0x15a625085689767) (w 0x156c2ae84f918fd 0x346417a4c7f8886 0xa045cc4c9185e6 0x14443c94d059226)))) (q (q (q (w 0xa2c1154d198a0a 0x27fe34289fe9b97 0x22f2062c5490189 0x4545e548bd821a) (w 0x5f61c3817c9797 0x28021c3c4b31b61 0x1a3c6b44a01896a 0x1c9e34787269ad3)) (q (w 0x318266fc11119bd 0x16ac34f4c6187fa 0x1a7e34789968b57 0x2ada4cbc6991269) (w 0xf945ec443d887a 0xaa60e482a8956f 0x29a2104c2091005 0x30843f34803853e))) (q (q (w 0x85608f82148fcf 0xe16321817b0709 0x29a634c81cf17e1 0x353a5ecc3d11bb1) (w 0x36c63028599050a 0x2636341863f1319 0x185c52082850b31 0x29062478478850b)) (q (w 0x1da421585330bb1 0x168c46b4cdb99b6 0x171c22d4dd991aa 0xcfc179445b8156) (w 0x169445a43418682 0x319c6e288d71bbb 0x37a610083df022a 0x280c00b84011a75)))))))) (q (q (q (q (q (q (q (w 0x2840c94a038ae6 0x2b163468ac48327 0x28a2631c10318c5 0x2012514c53f1b56) (w 0x6c44ea48058a7a 0x34ee29d8dac93ab 0x18926d5c241084d 0x37ae2ab8dad9a7a)) (q (w 0x2302083c08b020d 0x168c4734ded8b4a 0x37c61888a249bdf 0x13d26f9c5151801) (w 0x2fa2284c1770a12 0x25e26fac4af0a0a 0x1d6440d4df78b1e 0x28c26fcc6c30d9a))) (q (q (w 0x176c5674dfb880e 0x7c46864acf8cfe 0x2cbe3428b2e9bfb 0xb5432184af17e9) (w 0x2d9c602825d1a02 0x2f644d985731042 0x4e409787329367 0x37fe315890096cf)) (q (w 0x2562700c3291201 0x2402701c4af0a0a 0x37fa46ec8dd1bd6 0x1c6c6144deb9c02) (w 0x2ece0dc8bb29bff 0x2d22700c2cf0609 0x1d44874b498a42 0x3816084816e921f)))) (q (q (q (w 0x9b613684590b9d 0x257222cc52f1a09 0xfec5c84e078d06 0x16d629785b49723) (w 0xccc42388451ab2 0x1dcc6c2814d0462 0x35645e0885e9ab3 0x36140a682310666)) (q (w 0x247455182f29ab3 0xf742634aa3923e 0xbce26982f29c13 0x2a5a269c2b91695) (w 0x2445c94a97836e 0x1c6c52c4b4b87f2 0x37fc3ac4b938f16 0x125c3b28a569bff))) (q (q (w 0x10943cb80cb08ca 0x295e02f806f0852 0x81e25f82071939 0x18745fe802f1409) (w 0x21142da89aa993b 0x30bc4288d85108e 0x2bdc3b98031109e 0x16ac1668b2a9c17)) (q (w 0xde408e874f08c6 0x25942ad897106a6 0x18c45cb83611446 0x14d452d42cd8a5e) (w 0x24744a1829906c2 0x2cae3ac874d0e36 0xa62706c3531335 0x38344898e0f8f02))))) (q (q (q (q (w 0x2cac59d86e511da 0x212442b82cd09f2 0x14bc4948d5905de 0x30bc428863106c2) (w 0xb363b98d85108e 0x1e0614c878108b1 0x1c4c38c89731035 0x13046128de49037)) (q (w 0x1a94034815701da 0x37e403183530dc6 0x12a43c08e0d08ba 0xd8416684a5094e) (w 0x14bc49483630faa 0x213c42488570c62 0x36144238e0b104e 0x1dcc61788510062))) (q (q (w 0x2a0410342cd93f2 0x169442683d51826 0x215448e8a17094a 0x14bc5cc85d117c2) (w 0x27bc42f8943109e 0x382c41382cd10a6 0x30bc42887730062 0xf5406582068953)) (q (w 0x12a41f188010db2 0x250c5cc85d117c2 0x214c4f7885f0a5e 0x21443b98e0b059a) (w 0x32e018884f185e 0x169442a85dd17c1 0x1dac257884d002e 0x318c26083d507b6)))) (q (q (q (w 0x13dc3ea84c7003e 0x156c4eb80ed0012 0x1d34031815502ae 0x14bc42480cb0d86) (w 0xb3442989ef10be 0x21443b98e0b104e 0x32e018884f185e 0x1d442683d514ad)) (q (w 0x209c16688530196 0x46417940cb9c16 0x70c213816707c6 0x262c52c8797093e) (w 0x1c6c383873d0faa 0xddc3c5878706c6 0x211442f852f1872 0x30bc42886a317d6))) (q (q (w 0xc44278d85108e 0xb363b980cb0f66 0xbce6658acb1461 0x27e4254cb931871) (w 0x211c6178851183e 0xc442789f11b0a 0x1dcc06587b3064a 0x1ecc192884d059a)) (q (w 0x4dc0b342cd8196 0x12a44c588550f1e 0x21444f7885f0c2a 0x36144238773185e) (w 0x1ecc1928031109e 0x4de16680cb13e2 0x1d74261816317c1 0x20c03b876b0962)))))) (q (q (q (q (q (w 0x185425488550f2e 0x211c3b98c2f10a2 0xcc4018884f1b0a 0x10344f8831d064a) (w 0x32c3d9816102ba 0x18ac16681371356 0xc406e862a8063 0xc63b980cb0f66)) (q (w 0x2a92065c6991325 0xf5c01f40dd8142 0x4de23e855c807f 0x86268802107d5) (w 0x13f42ac84450c95 0xb363478d2082c7 0xfae160849f15b1 0x1a9a018c03110b5))) (q (q (w 0x13c117444586ea 0x156608f8d36845f 0xaaa353c4710f75 0x96e15e846b04b6) (w 0x113c3b5c46516d5 0x1e062a08d1c8ee7 0x2f3a3cbc49d15a9 0x1a344e147b38ae6)) (q (w 0x5a404783348f77 0x14344d747d582ce 0x209e2a689a89003 0x3822422cddb1615) (w 0x4e458b48478a22 0x1f6e3ed80309093 0xfbe297853507dd 0x2f1a29ac6290061)))) (q (q (q (w 0x163c3e3462980fe 0x21365b980308b1f 0x2812427c1111295 0x21461ea8c13196e) (w 0x180c30582911a3d 0x17cc13242918756 0x17ce15a8b7e84cb 0x288a429c5a3116d)) (q (w 0x183629789650c1a 0xa0a284c53b0a11 0x9ec2ea8213161a 0x5e44c2421386fa) (w 0x263a0bcc63f0a8e 0xfd420f427b8a22 0x21565fc86808507 0x6920c3c1870699))) (q (q (w 0xc21a6c1a908ea 0xb2466e430b8616 0x215e22b85ce8593 0x216e24e86991b51) (w 0x322a2e7c2510b9d 0xd0c018485f895a 0x4b407f8cf28687 0xf361e68030825b)) (q (w 0x2d611280b50529 0xaaa112c70b06fd 0x1f2a385c1b5158e 0xb421a48b79bd6) (w 0x262e2218baa92cb 0x8924c7c4fd19e9 0x1a1c4f342258d52 0xc9c196803110c2))))) (q (q (q (q (w 0x286a4c9c62b0c4a 0x264c312862b029a 0xcbc1ae88609353 0xc431589a90f6a) (w 0x12bc1a3432f90ee 0x160c27b82e30982 0x17442f785dd172e 0x21ac318852f17a2)) (q (w 0xcbc33f869310f2 0x1894315857310d2 0x359c58b432f90ee 0x8cc2e449a98806) (w 0x1d1c1f08cff088e 0x12b44d48c610ff2 0x2a724c9c5731326 0xcbc2b9899318aa))) (q (q (w 0x2e5a197c6250d0e 0xa6437449938a5e 0x1c6466d835910e6 0x1b2c6fc84811286) (w 0x1d40ab8d910d86 0xa6468648738a5e 0x21cc11388d09357 0x130463180ed167e)) (q (w 0x1fac1a384af0a1a 0x17742e8858906b6 0x1fcc48288f91156 0x16042c189b31182) (w 0x15cc5e886250bde 0x2bdc42080e50062 0xc41ae86a30f96 0x21ce1978a1101ca)))) (q (q (q (w 0x1e644968bbb0785 0x1f645d0850d18c6 0x14bc3c4836912e6 0x2cfa4d7c7fd0f5a) (w 0x2a1411389b387c2 0x160c6b683df135e 0x18ac2f785f50b02 0x2844422888f0c4a)) (q (w 0x17742e8803110fe 0x9943fe87f31122 0x15cc5e88af701ca 0x9961978a9f10e6) (w 0x2142422c2fd09b1 0x2f645858851895e 0x2a7c2ee8af704ca 0x15cc5e8832f01ca))) (q (q (w 0x13945fa426590e6 0xd7444144e58c86 0x28446d68c2f10e7 0xcbc0728031153e) (w 0x28ec268426584ca 0x26be1dd8898865f 0xc5e18e83170f6d 0xcf218ec3610dd1)) (q (w 0x156c2ae84f708f6 0xff42a784dc9387 0x27e6052803093e3 0x230250bc38b19f5) (w 0x18744ba4a1b8b4e 0x28441ae8d3c9477 0x2a7c4414a578c4a 0xc2540c86b14ae))))))) (q (q (q (q (q (q (w 0x21ac5408a85951e 0x2943da486b985e 0x99459a47b589d6 0x2a0440a88289503) (w 0x1f5e1b187d6953f 0xd740184aa58206 0x18ac56ac327158f 0x20a454f886115b3)) (q (w 0x125467f4a819502 0x1ed41994a9f8916 0x33fc6aa82411052 0x2f9457c83cf02ba) (w 0x30f44358265153e 0x21a44338b450c56 0x219c43482370a92 0xfcc3cd415d9502))) (q (q (w 0x372a3cdc429084e 0x355423c8241009e 0x18ac1e78cff0bba 0x219c54f879b083e) (w 0x58419944799502 0x25c20b0c0511342 0x130c26384a509ee 0x2a941e244a58a5e)) (q (w 0x14420c84a5005a 0x1fe43cd847907c6 0x2de443c8c3d10c2 0x219c54f886b02ba) (w 0x17d42ce44199502 0xccc0408223084e 0x44c084847987f6 0x213c63184c10876)))) (q (q (q (w 0x18ac61e87f90a1a 0x1f5c25788670c4a 0x30f44308419094b 0x129443044199502) (w 0x1812252ca81187a 0x28fc11585cf8b9e 0x1e6c02782410f6b 0x155454f85dd1aaa)) (q (w 0x189433f8c47094a 0x21ac2ab82650c56 0x132454088670c8e 0x2e020aec41902ba) (w 0x284443b441980e2 0x21120aec15d094b 0x1e6e0ae886b01ce 0x994312869514a5))) (q (q (w 0x21166b88bf68ff3 0x21a62ee83fd0b39 0x211439881030eb9 0x25c614085aa90f3) (w 0x1a543fc8af71055 0x2f923fcc15d0c4a 0x2c2c2fa873107a6 0x12cc5e88227180a)) (q (w 0x189434a886b0c3a 0x89e0ae83f71272 0x17d4315879b0b39 0x89c4bd8731171e) (w 0x1a540ae83f71272 0x30146b842278c4a 0xf4e4278c010c3a 0x1d3464980ed1385))))) (q (q (q (q (w 0x292432987990d86 0x20ac42c87310452 0xda43ec83d315ee 0x57431583110062) (w 0x21ac11388810a5e 0x1fe443f8687111e 0x18aa113c6250d2a 0x89e0ae8227062e)) (q (w 0x5743158311158d 0x1e6e57b815c862f 0x23043cd85a71081 0x1894343826511ce) (w 0x9941ae822684cb 0x1e6e547815c84cb 0x17a2132c2650062 0xfdc5ca880d1576))) (q (q (w 0x1a8c312886b0992 0x1fe60ae862b0636 0x1894343835d11a1 0x1e6c0188227101b) (w 0x29823fcc2650ff2 0x17d44e1842701da 0x194c2ce86c30e9a 0x18940ae822907f6)) (q (w 0x21ac3fc852f04ca 0x22ac47c8dfc8453 0xc4563829900d2 0x1c4249cc52f1012) (w 0xd6c49c87d310b2 0x5440ab80430062 0x55c02f842907ae 0x270c2ae80ed08f6)))) (q (q (q (w 0x194c38986c30e9a 0xc6c3cd86250d0e 0x14bc0ae82650c56 0x8a443587f9044e) (w 0x13c442c8b528087 0xf0c258855701d6 0x8a418d85e907ae 0x18ac17e82f90d46)) (q (w 0x189434381df02ba 0x994435804301ce 0xbe4081877685f3 0x39c2f483d70786) (w 0x1a1c114804303be 0x1e6c01882270c4a 0x994315831b0d46 0x1a8c50a886b02ba))) (q (q (w 0x1a1c0ae879b0062 0x2972021c2270c4a 0x19fc0218891062e 0x109a021c6250d2a) (w 0x28c4027815d8bea 0x15cc02182ef0e72 0x30541eb84ce83bf 0x138c5874227968a)) (q (w 0x245423984c1184a 0x23412087350b3a 0x12b41fb82270102 0x107a113c62b046e) (w 0x15f2114c3cf089a 0x224411388d303da 0x2a4c4d3832d0062 0x30f419942278c56)))))) (q (q (q (q (q (w 0xc46e1833284cb 0xbe644884b105de 0xbe417ec2d31b99 0x18ac1d08227187a) (w 0x45419942f98086 0x241218bccc5098e 0x1fb4587876f06c6 0x27cc18b8d71089a)) (q (w 0x10a421283fb07e6 0x2c3a267c891104a 0x2244482848b16c2 0x15f43238a5c8afb) (w 0xfec21383cf0afb 0x30f426783d713e6 0xbbc312862b044e 0x17a641282f90086))) (q (q (w 0x130408481130665 0x2c3c1b184af0fda 0x224422889050916 0x27cc1fd8427079e) (w 0x89c61e84cf07ae 0xbe402182ef0c56 0xf1a228c5e9104a 0x12fc18b861d1596)) (q (w 0x133e315804305de 0x1074267844d0af9 0xbe42288625104a 0xcca20ecc3d044e) (w 0x130c045862105d6 0x107c1fd81610e6a 0xe84412804305de 0x114461e82270c56)))) (q (q (q (w 0xbaa0b0c41d05f2 0xbbc19983a1097a 0x2b2c30f862b044e 0xf5c39a807f187a) (w 0x10c22882f902c2 0x1fb41b18a5c899f 0xccc267833d0226 0x5841eb873500fe)) (q (w 0x30f44488451083a 0x1894315822705f2 0x5865ba804305de 0x1894113c5ef0b05) (w 0x23a42b984f305f3 0x29720b0c3a102c2 0x584421862515b2 0x14a420741619122))) (q (q (w 0x58661e81608743 0x1f62207cda517c5 0x27bc0b0441d86d2 0x446b88e0888a3) (w 0x65c0cc8194899f 0x109a0cac51f0156 0x10942ce84f38ce2 0x8c456a89768afb)) (q (w 0x17a45088b368bd3 0x30bc3e045e98462 0x17a62f4862a8ca7 0x6b239cc9431bcd) (w 0x271c3e0479b837e 0x13ac01846978d2e 0x1fe661788828fdb 0x1fb2412c5e71815))))) (q (q (q (q (w 0x220c329886b86ba 0x28446d646538d2e 0xc2329cc2f0ca6 0x2b2c644469790aa) (w 0xc1b3888a90ab 0x187442a488b85de 0x318c26084cf085e 0xda43ec851f0212)) (q (w 0x18ac5088761111e 0x10c60f08431085a 0x15cc5f085dd05e5 0x6c40b385a7110a) (w 0x16cc3ec81190212 0x17a441582ef06d2 0x14bc508888f0ec2 0x18ac02189ef02c2))) (q (q (w 0xbce329888110fe 0x12bc12982db17e9 0x2c2c0098c8109da 0x2f842ee88070bde) (w 0x17a402182ef0ae6 0x17a44158a530ca6 0x10c443f84eb0c4a 0x21fc2b98a5285b7)) (q (w 0x4c44ea841c89db 0x2f442ee88071616 0xbcc1b782db09da 0x18ac5088761111e) (w 0x20ac329804305de 0xcf216dc4310bd2 0xda407687d90a1a 0x1e2c44286b31972)))) (q (q (q (w 0x17d458587ad0b26 0x194c5e88c050ba2 0x223c44084311056 0xb1c4f781611422) (w 0x17a416d84eb0062 0x1ed2179c6250086 0x122c1f98d551b2e 0x1434585833d8bba)) (q (w 0xda43ec81090982 0x18ac179861d0ae6 0x2844447843105de 0x17a416d84eb0062) (w 0x1cbc26a42db8086 0x31041fb861d05e7 0x17a416d843105de 0x100c43c44ed8086))) (q (q (w 0xda43ec82f307fa 0xc4218861d0ae6 0xb6c508888f09d6 0x31458542f389da) (w 0xb6c1798bd10bba 0x2c6a16dc6530862 0x14bc49242f3826a 0xb6e4e382da8863)) (q (w 0xb6e16d8c3d0f6d 0x13b61fe854f1865 0x31842238dd70785 0x2f9c4d288b11352) (w 0x17a402182ef095a 0x12bc6de45938ae6 0xbf420b89448ec3 0xccc1e98b910eae))))))))) (q (q (q (q (q (q (q (q (w 0x17a402182ef0c56 0x127c2bb82db074a 0x12a41b1878d0f56 0x194c3de89ef02c2) (w 0x17a402182db0f62 0xf4e2f487b10b4e 0x105e25481b30f19 0x194c5bc81a1159d)) (q (w 0x105e20b89e88343 0x194c1e981a102c2 0x17a402182db0f62 0x376c64241a18f7e) (w 0x44c20b880107a7 0xd8c3d585dd0f62 0x10c2b987f302c2 0x194c5f082db0bd2))) (q (q (w 0x6843e1835d0062 0x3420d0c2db0f7e 0x21ac16d40d18372 0xc20d0c1a1082f) (w 0x15cc17c47b5990e 0x58217cc65317c2 0x10c1b78377159e 0xc23f9c2db0ca6)) (q (w 0x28ec620410d821a 0x16b4403c04305de 0x16ac10682f70232 0x18c432f8b4f06c2) (w 0x1ec43f980430b12 0x1c4c4a1891f0bd2 0x68427582db06a6 0x173c67045ad8ca6)))) (q (q (q (w 0x124461088d9147e 0x1d8464285dd10d2 0x1eac3c68113184a 0x5842d683631852) (w 0x1ec44f7862b095a 0x10c2f482ef09d6 0x1fcc0d082db0c8e 0x16b616d8ac70aee)) (q (w 0x9741688a0707a5 0x37040188bcf0bbe 0x1f0c1ae857317c2 0x194c1d281e1082e) (w 0x6862d681a105b6 0xf4e31d850b0cad 0x68420bca110f95 0x197e50888e68b5b))) (q (q (w 0x194c0d085dd17c2 0x17a420988e68f1b 0x115c2d847f38342 0x111c1a384ad0c9e) (w 0x78432985570b26 0x18942b982db074a 0x164e3f9878d0b5a 0x2c00b84eb0b91)) (q (w 0x10c17785931bf6 0x15cc3c685ad0bd2 0x24bc68045938fe6 0x18940ef846f17b2) (w 0x194c2f4857317c2 0x164c275865f0342 0x197a2c9c5ad0342 0x13ac42845c98342))))) (q (q (q (q (w 0x15cc2c985ad0bd2 0x3443d3465f8b92 0xd43c5871b14b2 0x210417c8caf0bea) (w 0x18942758a1111a2 0x27bc0b083770342 0x2f842e885ad05b6 0x15cc32f8dfb0ca6)) (q (w 0x17a42c984370b92 0x26ca01ac04305de 0x17bc2c18bd7007a 0xd425986251352) (w 0x164c2e4857317c2 0x194c2f4804305de 0xd616d83a503c2 0x6842f488411436))) (q (q (w 0x78629087de81a3 0x3402068ca1101a1 0x4243b089df067a 0xb6c177835b0fd6) (w 0x10c068862b0aee 0xd43e58deb0062 0xd60d085e91422 0x1092068c1df15c9)) (q (w 0x33620d0c3fb1596 0x2ad20efc4950bea 0x1a741d142db8022 0x534177808703a6) (w 0x1d0a17cc0350086 0xbe439987310b6a 0xbbc0a58bd10bbe 0x58401a814d0086)))) (q (q (q (w 0xbe61b187e08297 0x52c19ecdad1106 0x77c21482db0a3e 0xfcc508867f0aaa) (w 0x12c425c81a11462 0xbbc30e84af095a 0xc8c3128a930086 0x345c5b1414b8c56)) (q (w 0x77e39887670e86 0xf8c26182331342 0xf8c0ef83c48967 0x10c161845083bf) (w 0xd45498d950232 0xcbc29784508587 0x18ac19182c31102 0x13a4643833d0232))) (q (q (w 0x77c00d850b0a1a 0xfec25983cf07aa 0x10c1f183f307ee 0x13dc3158323006a) (w 0x36b2161c14b129a 0xbe6285850d05f2 0x177417e8cad1645 0x6c1198a930916)) (q (w 0x18ac191888305f2 0x201a259c233079e 0xd40528833027e 0x12e611983d51526) (w 0x21022c9c3770c19 0x164c22845ad9536 0x10c01a812309ee 0x58431889928b27)))))) (q (q (q (q (q (w 0x1744508867f111e 0x2c8c1288ce10b3a 0x18ac191862505fa 0x10c54982ef0466) (w 0xbfa2c9c4f70b26 0x94459142ff8cf6 0x179c2ce822b05fa 0x13c400d82ff02c2)) (q (w 0x12cc25c85930d5a 0x4c1198105079e 0x2a4c01a804305de 0x4e161814b09ee) (w 0xd402182ff08a1 0x13cc60a44b389ee 0x236402684e30b3a 0x20cc3888807046e))) (q (q (w 0x2a4c01a80d1014a 0x52c259894d0c4a 0xc461780130586 0x12ce245801681a3) (w 0x355400b44b9889a 0x109c1e7804f09e3 0x1d9c17c84b9083e 0xb0c00980d11106)) (q (w 0x18ac191814b129a 0x27aa009cc2f0062 0x1e8433f816106ee 0x20d45c280350086) (w 0x13041e180ed07f6 0x18942578765129a 0xc8c441881118d2 0x15f2068ca930c56)))) (q (q (q (w 0x13c20a5c04d00ae 0x166c30e84bf079e 0x26c425942c381a2 0x344161804f084e) (w 0x1d9c30e894c81a3 0x10c17780d11462 0xc5a068cc691526 0xfec06842c387ae)) (q (w 0xc8c1618c690ece 0x10c1778a930c56 0x1b0c33d845081a3 0x48c076815105f3) (w 0x165a18bc0350086 0x131c30e84af0ce2 0xc5c05244b38982 0x19dc5db4317806a))) (q (q (w 0x19ec3ac81610abe 0x10c69386c30d9a 0x26ec41944b9806a 0x306418b87d30972) (w 0x12cc07682e30226 0x18ac3128a9308f6 0x12ce6738450862f 0x12e601a80431066)) (q (w 0x10c25c84b30149 0x12e62e88a93006a 0x1e6444082f91175 0x201c2ce84b91056) (w 0x2e44213804d009e 0xd402183170db2 0x34431583231526 0xbe61e48a3081a3))))) (q (q (q (q (w 0xc8c1618c6901a2 0x10c1778a930c56 0xfdc1fd81de81a3 0x4c63482c301a2) (w 0xbbc3158323185e 0xc454980350086 0x17bc0ee80a48027 0x189440585990992)) (q (w 0x1c441e483c501ce 0x34654980350ece 0xf7c2378bd117f5 0x187425684c7080e) (w 0x2a4c0688b05022a 0x187451840d198d2 0x2a4c02182ef160a 0xbbc06882f901a2))) (q (q (w 0x3466348a930086 0x2302073ca9317f5 0x1b0c363887f0b6a 0x104c22881230cf6) (w 0xc8c54980431b2a 0x582161c0350c56 0x20ac42085b50cfe 0x18ac19186250586)) (q (w 0x10c01a8d950826 0x338c02242c39526 0x1e541a98ab717de 0x20ec41588311082) (w 0xbe609182ef0006 0x3444c182c301cd 0x1304171822681cf 0x89e2b9862b0c4a)))) (q (q (q (w 0xc5e2ee84471405 0xc8e31084bb0afd 0x101e26382e318cd 0x2b9411384af062d) (w 0x101a18bc0d101ce 0x2fea203c62b088e 0x100425784070586 0x2a4c18b80d10806)) (q (w 0x15cc11385988587 0xc5c02d82c301ce 0x1932068cc2f01a2 0x4c06840e788ca) (w 0x16b441540d18062 0x22041b187de844f 0xc5e6ca88c48587 0xd1c12e82e109c9))) (q (q (w 0x177c2f781dd17a6 0xcf20eec7b30ae6 0xb866e381dd17c2 0xcf417f80a5044d) (w 0x189433f816105c2 0x30bc27b862b1422 0x2a4c01a80d116e6 0x30ca170c0430062)) (q (w 0x18c41fe8a230a4e 0xc5c05288411a0e 0x10c01a837705fe 0x20ac17f80a4862f) (w 0x10c5498035062e 0x296312867f02c2 0x119412888571b61 0xc5e2ee85971a9e))))))) (q (q (q (q (q (q (w 0xbac3ae803d0985 0x32c418b861f0c3a 0x2dcc61784f7014a 0x29602182ef1526) (w 0xb4c2588aff17e9 0x33346a7876704ae 0x20d46f48cb10bba 0xc5e2b9804305de)) (q (w 0xc5c5f085dd03b9 0x189433f862b014a 0x143428f8c2f1526 0x34417085210226) (w 0x2c2009c0130062 0x76c53a40a58d6e 0x34608980308163 0x2fb20edc01705b5))) (q (q (w 0x23420eec52909f6 0x29f42ad42c38586 0x276437c8b5685b7 0x175c63b42e180d6) (w 0x53e0a78704862f 0xb0a170c0f705c1 0x13dc203c33d05fe 0xd402187610982)) (q (w 0x27bc0b08c3d1422 0x48c29789168973 0x40c19e84bb8586 0xf8c1fb84b901da) (w 0x12dc50880350086 0x12de4f78161187a 0x165c2cd824102b9 0xbbc61e8333096e)))) (q (q (q (w 0xb7401a814d0086 0x57631586250026 0x6a25bc1030ec1 0x2f4419e415d82ba) (w 0x10a4257884f0bea 0x77c046801107ae 0x189450883f707f6 0xbbc61e833302ba)) (q (w 0x18ac00982dd0086 0x27ca19ec035029a 0x166c1118241194e 0x30f4199833d1b32) (w 0x53402182ef02ba 0x18ac00982dd006a 0x904132415d980a 0x11cc233859d084e))) (q (q (w 0x4c16e814d05de 0x135431580350086 0x15246ce426587ee 0x18741fb84d504ca) (w 0xbbc61e847884cb 0x534312862b0086 0xcf600982dd006a 0x10c27b850d080d)) (q (w 0x1072203ca11006a 0x12dc00982dd0eaa 0x101c25f8bf70786 0x367419e8c3d08a2) (w 0x574132861d03c6 0x35542458daa83c7 0xbbc61e833307e6 0xb7401a814d0086))))) (q (q (q (q (w 0x78e0f1862b0026 0x30f444783b308a1 0x78c6d688d10246 0xd4021815d04ca) (w 0x11420aeca110026 0x147c1f183f70976 0x309425f80ed0452 0x36b401a804303c7)) (q (w 0x8a60ae83cf1422 0x2f4446885d10965 0x10c114861d095a 0x28444478dad006a) (w 0x9046154229987a 0x10140b04265965a 0x3b408180df0976 0x77c1f184b1184a))) (q (q (w 0x10c120808d0b36 0x2f443128a11006a 0x18ac13283cf0342 0xf3c504815d187a) (w 0xf3c0f140df82ba 0x57450880350086 0x37e06f861d187a 0x8a40aec8730025)) (q (w 0x307206fc81501be 0xd40a6804305de 0x30f406f801305ba 0x30f443f40df985e) (w 0x78e1b480128343 0x4c0f18c3d13a1 0xf841a341e39422 0x370462e87330bde)))) (q (q (q (w 0x20842b9826717c2 0x30f419986251422 0x4c16e804305de 0x8a601a814d0c56) (w 0x90625684ed1089 0x1d7408187f50e65 0x9042568a1101be 0x1a5449a42298452)) (q (w 0x8a43f54265836a 0x1fd439842299422 0x904256875d0206 0x147c585426781be) (w 0x317439883e118c6 0x15cc3158c610666 0x1ff4256824104ce 0x53402182ef0fb2))) (q (q (w 0xd7400982dd006a 0x30f400981e30452 0x28440ae8dac83c7 0x78c0aecc3d185e) (w 0x78c406801283c7 0x8a461e88808453 0x9e447141e383c6 0x544361891f05ea)) (q (w 0xb1c00280f11246 0x20042ee8d00800b 0x103c1f1843f0b3a 0x33441d087c70416) (w 0x48c1778003123a 0x8a60da852f11f2 0x6540508b591a01 0xb0411a880112a2)))))) (q (q (q (q (q (w 0x8a43618a4f0f4e 0x3dc07a87eb036a 0x258442081d701da 0x5841d9888f0d2a) (w 0x208446088f913de 0x37c50880131b5a 0x10c01a81e30246 0x351c5138208832b)) (q (w 0x48c17780030dc6 0x21fc444829301ee 0x4c3618367187a 0xd40f1804301be) (w 0x14bc2da867b032a 0x78c6e8837d06f6 0x8a60218035032a 0x1941048a271921))) (q (q (w 0x1042032c12300d6 0x90610585d108ba 0x1e2452287ad19b6 0x1a9439f804107d2) (w 0x162437486e30412 0x48c26482ef0006 0x58c6e8837d06f6 0x1d3429786310ef2)) (q (w 0x99e07b80f10cf6 0x1624133806502a5 0x1b8c361852f0246 0x19ec1b386a90da6) (w 0x37441bd837d058e 0x30f42da888910fe 0xd402180130452 0x5740ca81e301be)))) (q (q (q (w 0x30bc45a401382c2 0x4e4f78012806b 0x318a021c3270061 0x4fc26b40658a2a) (w 0x51439840df896a 0x32ac57a415d827e 0x11120b0c49507a2 0x1484600419586e2)) (q (w 0x142c01d84c083c7 0x134c015403b8c76 0x99e22384be8453 0x2f9a149c9cb0815) (w 0x4d460743278a3e 0xdc608489de867b 0xf860e482c10d61 0xbca202c84b0061))) (q (q (w 0x6d440042f387e2 0x104609f84da880f 0x284c06780511b45 0x121a067c6a70142) (w 0x2ce446683dd0312 0x11160d98d71013e 0x342228cdaf0061 0x20ac323822706ba)) (q (w 0x11ce24c87ba88cf 0x210223cc55115d1 0x121e61e882b06ba 0x288c1b78a6f19e1) (w 0x2f6c3e981450a02 0x334c61285270226 0x18c4009842d095a 0x20ac01889ef1086))))) (q (q (q (q (w 0x8cc3884113987a 0x12b41e78b8b1632 0x210424380310226 0x121e61e84668227) (w 0x246402f8c7b14c5 0x1fc40918bb91086 0x20ac01880131072 0x20a2259c7d3187a)) (q (w 0x28c25984b59be2 0x20c41f38ba10f2a 0x15743e9847b13be 0xc4009883913ae) (w 0x12d2259c833090e 0xeec01044b58246 0x1d643a686cd123a 0x12d45f7883b0966))) (q (q (w 0x20e4018843f090e 0x2ab2010c8330026 0x44c42080211782 0x2ac54582f88967) (w 0x19fc5ff889d04be 0x44c419843f0fe2 0x149c28f89df187a 0xc444148021155a)) (q (w 0xc442084870966 0x8661e82270226 0xc401084eb0f61 0x30f41ae882a8043) (w 0x2102010c8410042 0x210a055cc3d08ce 0xf7c41b411393de 0x138c2a78d06844f)))) (q (q (q (w 0x4fc113871084bf 0x20c412f89e51876 0x1a0401080131072 0x276a113c0ab134a) (w 0x30cc3888b5d01c6 0x97c3f889e51876 0x89c64d83d70aea 0x840098681134a)) (q (w 0xb4c01840218156 0x38e192862a8157 0xc444148bb90225 0xc400988390c56) (w 0x20ac1ae80e30f62 0x21040108833187a 0x38e08588468043 0x92a089c3210061))) (q (q (w 0xc2113c24905c6 0xca401841f383e6 0xb4e172803084bf 0xc2172c2e90061) (w 0xc4401842e785ce 0xbae175803085d3 0x45a176c2ed0061 0x43c018411785ba)) (q (w 0x4060808030821f 0xc207ec0fd0061 0x4540184105820a 0xb8e1718030822b) (w 0xc217cc31f0061 0xc3401841f983f2 0xc3e1878030861b 0xc2167c2cf0061)))))))) (q (q (q (q (q (q (q (w 0x7ec01842d185a2 0x7fe0ff803083f7 0xce2100c2010061 0xb74199431185ba) (w 0xc8616e8334863f 0xc2101c2dd0405 0x2954018432992b2 0xcd653380308667)) (q (w 0xc219cca250061 0x244401840e981d2 0x121e4af803088cf 0xc2259cacd0061) (w 0x2b4401844b595a6 0x12e65158030896f 0xc225dc8ad0061 0x2dbc01844d5902e))) (q (q (w 0x115622a803089cb 0xc2275c77f0061 0x2e7c01844ed929a 0x13ce59e803089e3) (w 0xc22bec2dd17f9 0x226c018457f9716 0x16b663d80308b27 0xc22e4cc750061)) (q (w 0x227401845d79342 0x17d64ce80308bd3 0xc2306ccc10061 0xb74023464d9aca) (w 0x197e16e868a808f 0xc2338cd8f0061 0xb745b246779796 0x7b616e81ec8d17)))) (q (q (q (w 0x207a34ec2dd12ad 0x36dc01846a785ba 0x1ac663480308d5b 0xc2119c2330061) (w 0x39401846b7933e 0x5060a0803081cb 0x1652369cbcf0061 0x22f4018459585ba)) (q (w 0x56616e81588df3 0xc2388ce030061 0x37ac01847559c02 0x1e365a480308eff) (w 0x3272103c2dd040d 0x3264018479585ba 0x1ec645b80308f43 0x1f523ddcbbf0061))) (q (q (w 0xbf401847d385ba 0x96e12d803085fb 0xc216ec2dd0f51 0xc8c01847a98f66) (w 0x1ece50e80308647 0x35a018c2270061 0x53c17a42278936 0x19041688622829f)) (q (w 0x1f5616882ea8c83 0xc72133c4ad04cd 0x300453b431d86a6 0x1f86256891a8fbf) (w 0x26ba3f8c10b13c1 0x1c4c38b891d14f6 0x1c242218a5a8fe7 0x1b346fc89430eb2))))) (q (q (q (q (w 0x1fd614c835f0d86 0x258a403c0ef1011 0x275c480855b09ee 0x1b343fa87591206) (w 0x229c47a87f31132 0x40c21747f3900e 0x30bc45447f59802 0x20465fb869c9017)) (q (w 0x5a40ac4ad13ca 0x205e1fc894915ae 0x36c4a48db30035 0x15fc40540db90be) (w 0x36c29f881518b6 0xf0c09c881681b7 0x331407f87af097e 0x202e42f84ad029a))) (q (q (w 0x202c06d849d05f5 0x252206dc4ad0982 0x1444282801b027e 0x327c4b2413f81b6) (w 0x10d2210c4bd0842 0xfc425684211296 0x4fc06d8c5b103a 0x10f429e8c2f093a)) (q (w 0x36e06d85050a22 0x134209fc1b70a31 0x250c48e8b8311ee 0x18fc2a3866c87e3) (w 0x2fcc62582548843 0x1bf212ac0db158a 0x10f607b86a50886 0x18fe03f813902cd)))) (q (q (q (w 0x1c1c637834106d9 0xd6c0f088d08683 0xf5410381e186ba 0x122c1fa86d89017) (w 0x16043a18457002e 0x131c30e84af0402 0xf541198c131b8a 0x12fc32782c288af)) (q (w 0x28142c3861d0c4a 0x115c068862b05c6 0x2202161c3d5074a 0x187425f8c3d03c2) (w 0x1daa0f0c3d5140a 0x10a42128595089a 0x4c4d382451a72 0x30f4440880b0c56))) (q (q (w 0x160222bc1e107aa 0x187421484250ee6 0x81c3b284bf048a 0xf5431581e108ae) (w 0x78661e88810586 0x81e41980131759 0x22ca161cb7d18fd 0x81c46385a51016)) (q (w 0x30f444080131192 0x4c46742079066 0x7ec2c344579192 0x1b6634789348c9f) (w 0x14d23b2c9a7119d 0x81c467476b8d0e 0x1fb446742078eca 0x2ac4094207840e)))))) (q (q (q (q (q (w 0x1dce0e089968ecb 0x1df2405c1091825 0x1df66088c6d13f6 0x76a409c44d0a49) (w 0x1604212844f08ca 0x27ec257861d07aa 0x113e3be8c1118da 0x10a420f807f0789)) (q (w 0x109404a868a8efb 0x304463683c50792 0x113c6da83d50966 0x57e0af82928d17) (w 0x138c62c8c130c56 0x122c226801709d2 0x31b46088db50efa 0x10941fc844f17d2))) (q (q (w 0x223240ac3d500fe 0x1fa40af895306b6 0x13a41fc8059102a 0x5c62c842509c6) (w 0x202c259868b00fe 0x122c5f4844d1826 0x30442278db50efa 0x149202ccc6d07aa)) (q (w 0xda43f4407f9662 0x1894227c90102bf 0x18ac22744b38bf2 0x1a2e2598c1b048a) (w 0x25a0f0c1e1119d 0x142c609802d0d16 0x127c245807f095e 0x109420f844d093a)))) (q (q (q (w 0x1fa345c05907aa 0x1ffc1ea8c4f0ede 0x1e5e34c87968efb 0x744609802d012d) (w 0x2ea43cb856b0f2a 0x1e0c24e805907aa 0x33430447978d32 0x1e5460940cd8ad6)) (q (w 0x1e561ea808d005a 0x161a121c2430405 0xb401c84290966 0x135a259cc9b07aa) (w 0x326c02c84b30d3a 0x58410144b3895a 0x2bd44f7862b1a9a 0x2bd4214802f089e))) (q (q (w 0x12cc27185251026 0xf5406d83f70efa 0x90c302402f8d16 0xe42378d39195a) (w 0x16f41c18047163e 0xf54227876f0e8a 0x233c02c87c90d16 0xd744464039805e)) (q (w 0x24046e38797008f 0xe460c8cf70816 0xe6017868b07aa 0x371c2de86870c01) (w 0x102c20d846f185e 0xbc01c80131a72 0x1492017c3d50d16 0x18740408ae30f06))))) (q (q (q (q (w 0x1654609874505ba 0xf54017800b02b2 0x22c408b400b80b2 0x12fc263861d0962) (w 0x2e02c83d50016 0x2b8c0408c57002d 0x1874257857d078e 0x31b425f88fb18c6)) (q (w 0x108a017c00b07aa 0x76c2be83c70916 0xe61ea8c6d0962 0x58600b848b0505) (w 0x25c122862d1151 0x28142c0849f0bf2 0xf141e48425083e 0x31b401c8c130206))) (q (q (w 0x147c286816100b2 0xe61ea800b005e 0x143401c879516a9 0x2e1ea800b005e) (w 0x76c0b0864d0869 0x277c60987610c3a 0x2c1198c6d01a2 0x127403f402f87aa)) (q (w 0x10d41e3841f097e 0x8cc63683c5085e 0xe601783d50016 0x1fe0b084951919) (w 0x586326861d09d9 0x5841ea807f0071 0x74c14940398016 0xaac4a88cc680ff)))) (q (q (q (w 0xbc02c860300fe 0x127c2748df5086e 0x161c0ff8573191a 0x31b40b0843b186a) (w 0x2c25f84e30466 0xbe01c84af07aa 0x844361875f0b21 0x23bc41f88751a4e)) (q (w 0x174402c81e10f92 0x161c17189dd005e 0x15bc30f8c1301da 0x58421d8c350ae6) (w 0x12fc271823318da 0xe425783d50016 0x10c4481402f87c6 0x19b40f0890111b6))) (q (q (w 0x37d401785b70be2 0x11ec27384f70ede 0x58421d8c35191a 0x12fc271823318da) (w 0xe425783d50016 0x157c4868d26805f 0x7843e488db10ea 0x161c17189dd00b2)) (q (w 0x3b46fa802f0bf2 0x323423d84f71826 0x58421d8c350c3e 0x12fc271823318da) (w 0xe425783d50016 0x17e41718586805f 0xc203fc6250c56 0x16c017864f0bfa))))))) (q (q (q (w 0x10ec646807f00a2 0x304c1198c6d02c2 0xf540058039095e 0xc65358c92805f) (w 0x10cc3e488db0f4a 0x16403f802f084a 0x13dc60980ed1bea 0x127c23d84af097e)) (q (w 0x58401c843b191a 0xf54005823318da 0x20fc01887c8805f 0x17e431688db0f4a) (w 0x28142c081fb05c6 0x323423d849f005e 0x304c25f80ed09ee 0xe46fa84af0876))) (w 0x31b4005823302c2 0x5c05907aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,17614339893547377029035551396523589651),(3,1153061706232570032),(4,19949194611138482535448580),(5,1876169),(6,8523427206779433664659),(8,119860593524869),(9,2040039),(11,119860593524871),(13,119860593524883),(14,2576128490155799620174094440783916),(16,1135044006570106920),(18,84634842762101855451463685),(19,10773132750418941878293),(21,7674638256168252850309),(25,990879889489084549),(26,136902620217416),(29,76472749431397802812129414),(31,7416329789343385321605),(33,136901614182452),(34,20771337609743961784390301034488209425),(35,136352327770165),(37,8376949633909195151582347344945156),(41,113260906021007),(42,123708817023136),(44,15369576601),(49,1261055727171215367),(50,15100780691),(73,1117003217700716560),(82,1765453937969848326),(85,12013690932),(88,4503227309703474267309133080502280),(90,71938096854073946101915783),(95,1148544912331382946),(96,67102983767830900373586054),(98,14698602649),(101,123709823721665),(102,77380034118947328836640905),(103,569512871704852527901645709457),(104,10537312308),(105,7674638256168252833927),(108,84627611602420354080899078),(109,15101255881),(110,7674624745370176069774),(111,14899929235),(113,123708816695429),(114,127008962437172),(115,127008761323727),(116,140754199961652),(126,84122639949876),(128,86321663205428),(130,10000425012),(131,7416311779893550694533),(134,10268876852),(135,86321663090740),(137,106113610752052),(138,10000310324),(139,5756068780064155664437),(148,25994340335139282386731012),(150,869295344135118995),(155,1585320401457242185),(158,136351724003460),(159,1153045214564819101),(160,59243416400315122732539956),(165,8523377657286786998407),(167,16624574865259053319356424),(172,702645114753835061),(173,1013396238090027144),(174,968379483135443008),(175,136349911851061),(177,114860939934234693262360653),(188,5172559208745083154613084496306308),(190,1139516821147631763),(192,1013423726082072711),(195,75564874330933330707718293),(196,986376289861664908),(199,8032705751221024314995693410861085),(201,8117346603139205382289),(202,14352044306644888641580),(208,136902620020800),(209,8117427667932498026644),(211,67103315809224227145515142),(213,8191340761509778399374),(215,986406527840714899),(234,968389378672681031),(235,21103644608690191010825628886476464148),(236,1585320401322975249),(237,981900731069595794),(238,436899197472710678),(239,38386002167939151762148302034351611929),(241,139101711081605),(243,7305658333200229924999),(245,30527332525343722908581896),(246,1139537709519003701),(247,2251609936497299083896645445173292),(248,1823994134176776196),(249,95119098552372),(252,92919806599220),(253,125905424130100),(255,125905692565556),(256,125905155432500),(257,774711505958502453),(258,1026915284316102788),(259,14362550358),(260,119998505593084561550655492),(263,8376949633909195151592244694401028),(265,1052364497245899770231578312751),(266,3800358072196891090951),(267,17114833053),(274,32038895686787773938122796),(275,7563957791725995524232),(276,62871005538427247334113413),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652233),(281,13154541620),(282,140750441922705),(283,127008492937417),(287,9335183031808640229538),(288,69823362190001982730264615),(295,38085074311363111413989420),(298,16980386007),(300,38386973832963681350451225),(301,9334921797192064974900),(302,102266259734690),(303,136901614051380),(305,2576135922632181341784726577864759),(306,1121502422436692125),(307,1031445275578392782),(310,138554371768461),(314,1396146124343336982),(317,123708817088660),(318,14093884496541143916583),(319,1216014784571498502),(322,77078282337941328869294242),(323,423386198627786759),(326,72241213829253783685759111),(327,140753327743152),(328,633902075611559370920021188793),(331,2535563670948496279326200072454190),(332,1441221704109383721),(334,1067478469435760772),(340,66498041319243261519470732),(341,106115355779234),(342,5152286701149666038394332898271368),(346,14647012062339038109700),(347,12349366324),(353,4516380041379105864276142906669658923491246124),(354,1139548711078707401),(356,15385134050510213914643),(357,1396149973036507155),(358,9334921800491203838112),(359,12282388532),(360,12550823988),(361,101167016476724),(365,4685968444013859799102),(368,3726571094802541256709),(369,101715899752500),(370,828760198978109492),(371,101167016345652),(372,136901614297140),(373,97867541938228),(374,101166076821556),(376,170428262178854),(377,118211393167513),(380,106115288604724),(381,123709488234653),(382,11007057972),(383,69820151992639304294129689),(389,106115288719412),(390,101717107875892),(391,101717107744820),(392,9150418326557834805301),(395,38386973864497126689980463),(398,1842040974185340974),(399,7084382990302365024309),(400,9150449853405433495605),(401,1067479019929772084),(402,101715093651496),(403,118211258908829),(404,120960373170228),(407,3579091739247999762454),(409,101167352021044),(410,136901479923764),(411,13023761630398553096200),(412,101167351889972),(414,968380035106021524),(416,71947041444919404058380947140167041046),(417,9408839382824301903924),(418,15237433991081979469849),(419,1062975421309206734),(420,124258908332187),(421,140203706269883),(422,932349587209011350),(426,1819512527131099165),(438,37480611379034499618013212),(440,112713432015001),(448,421971072473048146018337963683278921867286),(449,139104865722574),(450,986394433817075869),(451,123709756727431),(452,1148524020670759074),(454,1148544911525994658),(456,9445872512799558303901),(459,1148522920622260386),(460,140204712976546),(462,38387453479834795660140561),(464,1540284404982276118),(465,628940642424331266672850813070),(473,38386973832963681350492182),(475,136349911359541),(476,120960708747417),(477,1540282755445891091),(478,125908243038405),(479,564563529583925776382690467982),(480,548888),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,106115154288692),(489,16980476123),(496,7674768878700193783944),(501,905329638712156295),(503,4259907860301326860611455543664247617861812296),(504,124830113842981351662739478),(514,101167016222772),(515,120409476538516),(516,1035941177416278150),(519,465523892125557326400481637227177852452868),(520,122060220711059),(521,139103523373224),(523,136899399221272),(524,29319919473868718924267537),(526,864776898751234101),(528,1153061708313092311),(533,15053020595190753755202),(535,923326993851793540),(537,9150490364358582894632),(538,932334193106534532),(540,1148556458747240655),(541,986377388634980484),(542,3925075450783760369066426662858031348259635206),(544,1139521219596664977),(545,193520556818509),(546,64987363763650933545902213),(547,125908712800453),(549,125909249695949),(551,138555109376053),(552,123709487816756),(554,68916889231292178810249268),(555,14362132566),(556,14093884498192760496175),(557,8117504253867792375965),(563,1148524020133707828),(565,1139536612759576738),(566,77078245336349749439611014),(569,139103322226893),(571,72241841050086835198623894),(572,1153061706769203362),(579,140200014716980),(580,1013430876330598560),(585,1153045213423935648),(594,136901412487222),(596,314474552489409746191140593681),(602,118210654576692),(603,1022418281489924148),(604,139102315061300),(605,118208037281844),(615,981897979001733253),(617,102266460979345),(618,8117297059693469925428),(624,124826092304153396034289690),(626,1153027619761291316),(629,125357748543540),(630,115462210887732),(632,101167016419380),(633,120960708747316),(644,1126023616599310493),(647,139104060399773),(652,9445746397714998100125),(653,1139534414273028249),(657,1139547059999326365),(666,140754199715892),(677,1540300897656692758),(684,10330505474288394600455),(689,1153060607929049303),(692,9445746397716004708497),(694,16980385952),(698,15436906723),(700,309517049676330112222436532270),(703,118210989957172),(711,6936898554770341732061924385153049),(713,120960708714548),(719,8117351107838344331409),(725,4095636594410358423596),(726,9408636703796895031348),(727,12987079838376689066064),(728,76170591758966841065111705),(729,38388006882169101574660118),(730,38388006895679900658098201),(733,269902968788186869195566759980),(740,8117513257766230212660),(742,860288146155643045),(743,76171108312835801694470319),(747,896305396288897076),(748,115465919361883271307444302),(756,9408623198495906701364),(757,8032705751221024315005589015511069),(758,628945781760990156851004973196),(761,21103644608692608973194863281422131204),(762,101165607051316),(771,9445795929614452318384),(774,125906363686964),(775,1711436585126035507),(778,314467903397401870129397424169),(781,11437553313092724973609),(788,905324690909896839),(796,17114833125),(799,7933005263191407755399),(800,1148542163887808564),(802,1144052860663316666),(808,140754468610253),(809,16710893592),(814,6789122479188066500624),(815,1139537705760907317),(816,17114833101),(817,16979828883),(818,1148555359436914863),(819,1157563659545469103),(820,1157563659545428159),(823,140750441865361),(824,6789203543979815608372),(825,1153061706232332450),(827,125906430500916),(829,124830113842983000930181145),(830,16980385945),(832,14430011540),(836,1819512527936405533),(843,968375084887621684),(846,5756068781163868618805),(847,139103590645953),(848,14499438108649850052614),(849,16711606425),(850,1787965337157812228),(851,5030535291636561665014521515900981),(852,1769972931565568044),(853,15089733919008555704326),(854,101167016386612),(855,140753461944496),(856,14765154356),(857,3547445),(858,1134992876326363189),(859,12349235252),(860,3318031),(861,3547409),(863,1176501089039917271056484411686916),(864,4686035998008270356542),(867,1261048030589820950),(869,3514649),(870,3547417),(871,3318043),(873,125909249400884),(874,1400689311288639550),(875,252559716987521837668862312452),(876,1139516820946174112),(877,3481897),(878,1117010918779699332),(879,9150584977888203546665),(880,14794766178158820032578),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,1878068121400131634),(886,32038674262801896899411984),(887,12130544221903226470881691335905116169),(888,1153060607593136290),(889,11252991316006586122306),(890,1040453574143393927),(892,81922609283096),(893,1026935627428962436),(894,14610298737421724516418),(895,7674638264415596716168),(897,3137847),(899,3547447),(900,1585336894333083677),(901,8117436684477937197204),(902,15237582613718174720022),(903,3350847),(904,123709756219444),(906,38387195225417763256680495),(909,3547457),(910,1139516820879065241),(911,69823583474385069829947537),(912,3318109),(913,1026900988382969956),(914,3449161),(915,139101174251677),(917,900800198816596040),(918,274854729019115366590001463342),(919,1004420928095387712),(920,864771401797632064),(921,1134987379439861884),(922,1143994578694602878),(923,140204712845519),(924,15237582629114357489719),(926,3449175),(927,3514711),(929,963850593599782998),(931,819735405523927094),(933,1035908187637710950),(938,828762947891413044),(939,684627416702812184),(941,3416421),(942,1026936177184374916),(944,14698127508),(946,707147614802567220),(947,1008886589873487968),(949,139104932274228),(950,140203236565127),(952,140754468692168),(953,123708011643042),(954,9335065921724982919302),(955,138548934615093),(957,3416445),(959,138548733771828),(960,9445881507354093674656),(966,1139528916379344948),(967,88520953921552),(968,4686022490505305563183),(969,136354073264332),(973,8191223667918795579534),(974,13758783636),(975,3456759802610970293228846808983953707041439748),(976,950360687451996212),(980,127008962355252),(982,14093884498193632993367),(983,1335320),(984,138546787024920),(985,120960373202996),(986,84672462872628),(988,136352864460841),(989,100615582810164),(995,103367843486942513972305945),(999,1950088878576943126),(1000,1148541615004549255),(1001,5030513005692728290866910381350965),(1002,102815344263220),(1003,819740902477537334),(1005,138001058529332),(1007,9150575962989415014534),(1008,140202162643145),(1011,569517405582612531626422485140),(1014,16711360564),(1015,77078319199902630703136940),(1016,125908846583941),(1017,8052730660229118212312928069328921),(1018,66498484149187421605634182),(1019,7121271971551890391193),(1020,136902083346496),(1021,1144040757645615145),(1024,120407261946004),(1025,2398355975300804952081),(1026,1153045214430683343),(1027,423386195674996755),(1028,423386195406520339),(1030,1121513960731320373),(1031,828750302635261975),(1032,66498668413960677508685877),(1036,139103322087625),(1037,1445725305884565583),(1041,136354743509033),(1042,9445881510652964102334),(1043,1148554259388358860),(1046,139103590686889),(1047,140754468831389),(1054,14093884496543895789647),(1060,1040449725516685447),(1062,16711688244),(1065,1026930673116053545),(1068,12282208403),(1069,123709488177345),(1070,1040453574143000708),(1073,1040445877025054856),(1074,1441187619047596049),(1076,127008023109798),(1086,136352328024117),(1093,309517048384945417828817846276),(1097,69521536649080876564021382),(1098,1720444883154198590),(1099,7563957791726800871560),(1100,983009019209995691254937231378),(1103,139102919516317),(1104,125908847091913),(1105,968371786755506323),(1106,999917325649092740),(1108,136349240836228),(1111,42207532655818064186526375102639046791),(1117,10330568524684251570193),(1125,1148547662855405744),(1126,1031445275376517253),(1132,118211594215559),(1134,16912449632),(1135,62569032400989367489888392),(1136,126459138613289),(1137,262474118076930293647676858374),(1142,14905541226988472623148),(1149,125908846616709),(1150,1117002668414541833),(1151,720662262378037341),(1155,124826276812127629019258942),(1156,9335178537559155810357),(1157,8117346603139205333137),(1158,2892057),(1159,29319919527911915526496276),(1161,1720444885033271358),(1163,3468379737509561810964),(1164,3468379737509561810952),(1165,1148536116574019785),(1166,3383639),(1167,3383607),(1168,15200572009439448866836),(1169,2287643992258225815572),(1171,4612235516962065334364),(1172,4612235513113774637133),(1173,1153061708313116883),(1174,88514981232656),(1176,13023973324872827199510),(1177,12655038443398636167190),(1178,1153027619828285600),(1179,1585335794821341201),(1181,16846127252),(1182,1153060608667254932),(1183,1396149973036736534),(1184,140754603188429),(1185,3383679),(1187,14430027926),(1191,101715093749800),(1192,106115691282594),(1193,869295893421146248),(1194,55616233081574214498517032),(1197,136350247157824),(1198,1153045214564942025),(1201,17114833116),(1203,3137889),(1204,210562987049040),(1205,9445881510652762488994),(1206,17114833145),(1207,139104865788000),(1208,4095636594410694066220),(1209,3514721),(1210,1040449725517078678),(1211,101709120864280),(1212,115465033918161135642271766),(1213,968389382095954055),(1214,120960373596361),(1215,136354073247823),(1216,122060220735623),(1218,7933005284632488460420),(1219,1153045214430617760),(1220,7010469897823791005838),(1221,58488547095799759462933123253595029532),(1222,140203236532443),(1223,2576175538225075449395465035399212),(1224,8191061518541202309262),(1226,136349710721076),(1228,140754468831411),(1229,262470492037476332793191841836),(1233,1148544913472233662),(1234,14765711508),(1237,122113314269300151913193513),(1238,139102315061396),(1240,112713432350856),(1242,3416373),(1243,140754468700365),(1244,1585320400316342301),(1246,112713432014995),(1247,1148539963723579554),(1248,7932991765588678590617),(1250,140202833739929),(1251,16711688345),(1252,115465033918152339079282710),(1254,869295894495019144),(1255,140202431144134),(1257,314470321470415540720478142508),(1259,1585335794821480477),(1261,1017935026518900883),(1263,112713432014996),(1265,905307647808536721),(1266,14899929238),(1267,1135007166018011189),(1270,71939609054679745840750600),(1271,2089209),(1272,1040449725517127830),(1274,8301904129064732737693),(1275,11437553318590417354790),(1276,8412152194057900466201),(1277,7785431311701242953865),(1278,7416419867934143488133),(1279,17114456257),(1280,118210788794515),(1283,1017933926738911410),(1284,112713432334472),(1285,13758963848),(1286,38387896201690914952200230),(1287,1153045214564835488),(1288,2072825),(1290,1134990673343586328),(1291,869295895434543239),(1292,1157562001888124981),(1295,1441221704109449264),(1296,1396149973036736550),(1297,4686022487209388245054),(1300,1153045214095057056),(1302,11437553318590417379366),(1303,1126004372998119581),(1305,1387199398496583700),(1306,1153045214095073440),(1307,9445804942310728138925),(1308,140753461969069),(1310,1148524020200915104),(1311,833265998501306502),(1312,8781663611061588770958),(1313,28412966863738020437475350),(1314,28412966809694825110355993),(1315,120957017759891),(1316,1040442027123286151),(1317,1148554258851373191),(1318,122060556394658),(1319,1261030437330010129),(1320,945824577910268267328631742508),(1323,136895640641589),(1324,11806488200064608313361),(1326,141303955308668),(1327,17114554525),(1330,1148544911525945506),(1332,1013431975439507609),(1334,3579082725447514095624),(1336,421971238626555051005072979392653101989910),(1337,2072739),(1340,1261038134985170951),(1341,3449113),(1343,8781690634858846077128),(1345,1139536614907412644),(1346,16711606324),(1347,3579082725447514112020),(1348,1002816059322052934992117514246),(1350,3579091736498750930966),(1352,1157563659410440256),(1354,12987079838376689000521),(1355,1153045213625295005),(1356,8781681617762845589669),(1358,125909249327237),(1360,1040449724912705683),(1361,15237402456538739040278),(1363,990879889489010821),(1364,67405252188283597323616392),(1365,140754468700333),(1367,14698602646),(1368,140752589652175),(1369,137454121574547),(1371,436896997912944662),(1372,828750302635278469),(1374,120956547833989),(1375,16711950520),(1376,9445881522749135487159),(1377,139103322087600),(1380,140754468946149),(1389,8301827554674377588872),(1390,8117310574342186369157),(1391,139103321980992),(1392,139103322128532),(1393,125909249663177),(1395,1720444885033402430),(1397,1035913684591624257),(1398,1135033560404377665),(1399,900805695770263617),(1400,1135017067729715265),(1401,1148557006153965730),(1402,125907840344228),(1403,16711606441),(1404,1040449725382860936),(1405,136354877710377),(1406,136352864444457),(1408,1153061709319962830),(1409,8191250689517230932103),(1411,136354408882380),(1412,139103456305349),(1414,14094708658021262041135),(1416,62871559003799854209179781),(1417,140200685994141),(1418,1139521217516249241),(1420,118211594494087),(1422,9335115471767049961634),(1423,136354073288905),(1424,136353871487108),(1426,1720444882952527919),(1427,136349911851073),(1428,1153061705292841117),(1431,1148544912532709552),(1433,1261048029516038161),(1435,9298280511169976664088),(1436,120960709066900),(1439,108312969494662),(1440,1148555359436914878),(1441,120960708673605),(1442,127008023060630),(1443,140203236311206),(1445,532374972757682964120619630737),(1446,968378385771675814),(1447,14093884496543492988990),(1448,1022421581300023446),(1449,9298167939327006572692),(1451,11363649242107861958661),(1452,932341890627543180),(1453,127008023109777),(1454,8043748802220925706402),(1455,1148536115432800413),(1457,15503483006),(1459,9298127371192272715900),(1460,17114833069),(1462,1153027619828457648),(1464,74961075566961964667256977),(1467,1148548762098712766),(1469,9445881514501657575622),(1470,122408425186410819356295234),(1471,119688342092277903713206338),(1472,3579091732646768836616),(1473,15237433991081509568534),(1475,1022421581367271574),(1476,1035953271506206761),(1478,118211594543305),(1479,114362699792517),(1483,4686022494356415168604),(1484,1720444885033402462),(1485,8117490718327281189009),(1486,140754603163823),(1488,1585320401457192977),(1489,6493974569610130817159),(1490,905324690909896837),(1491,828750302635278483),(1492,1035950524204638342),(1493,307041169708493860410606764060),(1495,139103322013844),(1496,1153060609606852828),(1497,828746454008995975),(1498,140754199961753),(1500,38387195238940657437827097),(1502,1261037035473543173),(1505,1139531664957227170),(1506,8486470663288422318214),(1508,7932928701997742358663),(1510,62870636653085369849487496),(1513,129757876101284),(1514,55616491367525793297211525),(1515,129757876101316),(1518,12618036868861838041110),(1519,140204712665245),(1523,14765711556),(1527,563003285842878486),(1528,1153045214564786336),(1531,14765670533),(1536,120959769223301),(1537,5903665252851260727429),(1538,127008761307337),(1539,1148544913740783817),(1540,1148555359436914881),(1542,1153061707440578750),(1547,139105000063133),(1552,118211594543254),(1553,1148557008100360354),(1554,14094540948),(1555,115465033918157287552933975),(1556,1441187619047546897),(1558,14093884498192558989367),(1559,2040033),(1560,125909182554260),(1563,122060220784775),(1564,115457101809195093984813111),(1566,2040001),(1567,115465033918157287351607383),(1569,828750302635253896),(1570,139103590695076),(1572,7932928714642126086279),(1574,1261048029516054545),(1575,139102650998985),(1576,139102315061401),(1577,139102650605721),(1583,8302025731200729170068),(1585,14765236371),(1586,140203236565158),(1589,9445746397715199697049),(1590,15369576611),(1591,11437553318590417379350),(1592,122060489285767),(1593,16980582625),(1595,4685968444013859700798),(1596,8301904129062719258757),(1598,8818579612809165349060),(1601,262463238002808170769694236678),(1607,1040435979809603719),(1609,1261030437329993745),(1610,139103724937380),(1611,139104932864184),(1616,119860794826885),(1617,12618036868861837647879),(1618,1116979029519540358),(1620,1010265461440143036158426333250),(1625,1010196854899879905402200621122),(1626,1035911483957256216),(1629,17249050688),(1630,8744747577974843482260),(1631,549710364806472495737670254724),(1633,1040455773166313607),(1635,124807321968794),(1636,1026926275069476905),(1638,130857387704455),(1639,8781690634857704890514),(1640,15237433991081509568537),(1642,115461676867485035196833886),(1643,846844681832268992830538719254),(1645,8276168942867201505423600160178242),(1647,8449347462419258081413),(1650,1013431975908999325),(1651,38387453493357689371549721),(1652,1842030526073315374),(1653,140203236565190),(1654,936859236700463249),(1655,900819987944882217),(1660,38386973832963681350492185),(1661,855785096552431751),(1662,14905446628856175190060),(1665,1035947774888738918),(1666,1720444885033271343),(1668,140200551743650),(1669,59243416400319521383055493),(1670,1819512527936462894),(1671,1261021641035620359),(1672,136354743509065),(1673,1026904284836995096),(1674,105015642783906),(1676,136354543149262),(1677,1022421581367271590),(1681,136349710737540),(1682,127008761045158),(1683,1261055728110739476),(1684,136354543165644),(1685,140204377366732),(1686,1116984526607818884),(1687,1720444882952609847),(1688,628940642424331268322118254734),(1689,31133418946813199999688726),(1690,1117023562760503398),(1693,140752589643936),(1695,1117016417277452492),(1696,1040432131183337622),(1697,140752589529248),(1698,9445602261634255134873),(1700,172881056005580874663032708443925809012742),(1701,1117024113858846924),(1702,9371981930072179581093),(1704,1153027619291398207),(1705,16980418723),(1706,127007486189734),(1707,1148557008704118946),(1709,1153048512093036720),(1710,136352864460901),(1711,837764099563708551),(1712,136354743263273),(1713,1117003218775326857),(1716,1139536613296578722),(1717,1071983718800367782),(1719,8818115691462561349724),(1720,121509860581509),(1721,8486484173537817460935),(1722,1148544913740849359),(1723,968380035106021512),(1724,936844940499099784),(1725,74961518311336082767323284),(1726,127001042673703),(1727,1144040757645844521),(1728,7342227527531808079880),(1729,67102135271651103980306574),(1731,1585320401457242129),(1732,828762947488784520),(1733,433311053604868139712348897324),(1734,512560070679870683213390626860),(1737,9150274191577006022788),(1739,936859236700463239),(1741,77380403053827703516528797),(1743,8412372896833289904169),(1744,16711139452),(1747,123708212748441),(1750,138555176222816),(1756,1144024264971444265),(1757,1031446924644434117),(1759,1585335794821341257),(1760,127008962699471),(1764,510088727061914898414886371472),(1767,1153027619828285597),(1768,38388006895679900456771609),(1769,842261101785809036),(1770,86321931657268),(1771,8338914727846705537171),(1772,1035953273653952553),(1773,1040457422635385037),(1774,1008916274606768169),(1775,999917328870719671),(1776,14647043593583743614985),(1777,9408879935014238273736),(1779,14093884496544365289527),(1782,1135017065582485545),(1783,1135032458745274409),(1785,123708548292741),(1787,7748727257969004527485739950465046),(1788,1265581320789745743),(1791,1589806406750773265),(1794,828750302903738504),(1795,1148541614937571529),(1799,1724948480633724969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe25884af03b5 0xc62e081ff0b0d 0x33443e38df70095 0x250c48e852f0246) (w 0x12e2a98b768073 0x16e10582111a69 0x25e203fc3ad0521 0x5864a1891d0a5e)) (q (w 0x33920e9c4470df5 0x1a0c60641db893a 0x1334091837e83c3 0x1cb466d84a70e1e) (w 0x7fe0ff82ea8487 0x2e6a141c79f11c5 0x14543d942918a3e 0xb76617883e8527))) (q (q (w 0x20d441f8a110041 0x2f402e402185ba 0x2f628980ca80bb 0x1a4428981c1130d) (w 0x22fc5ee88ce8197 0xcae195802085bb 0xdfe05e8c3d117d 0xeb63c980131a05)) (q (w 0xeb21eac32d192d 0x1a7c2d285170a0e 0x1e4a1d6c82d0042 0xaf456183d50ee2) (w 0x104c05e80cb0d22 0x32c05e837f075a 0x32e29b8792817b 0x8fa1bfc043192d)))) (q (q (q (w 0x23942d088ef1556 0xdfc2898655103a 0x2a5c1db423f8d1a 0x1dc455887930932) (w 0x31cc289840d0d1a 0x8fe05e8adf047e 0x8fe11f840d0825 0xdfe04780910825)) (q (w 0xeb62d38cc30041 0x247c4a1827d1441 0x7c44d5427d86fa 0x1e445443d5977a) (w 0x1112205c021010a 0x183401044138222 0xd3402989888837 0x12409440538362))) (q (q (w 0x1ac15a818e8093 0x25cc0ab81511372 0x93401044238d96 0x7ee0fd8020849b) (w 0xb92218c62105cd 0x22a207ec0fd0156 0x1362222c12f0272 0x4e40b580510862)) (q (w 0x11be24887928863 0x35e42d68bcd0bd1 0x44e0dd81128967 0x18a2266c05911a9) (w 0x1f401044d98376 0x139e65d877080fb 0x13a628e850b002d 0x1822283c9cd0041))))) (q (q (q (q (w 0x176c6f18a6508ca 0x302228bc68519d6 0x14962a68d750c2e 0x16641f1820b19ad) (w 0x2d722a9c1230b2e 0xfe42568c4f0076 0x15be14c8ce88077 0x15f634283890769)) (q (w 0xb161c182c50ca9 0x6422c8c6d5127d 0x82080c1730202 0xd743fe459595ee) (w 0x189431586950086 0x8439983c30be3 0x4c3a585a31422 0x17f639183c3103a))) (q (q (w 0x1d2c2d285f10041 0x31b4395881d0026 0x17f462287330786 0x1cca1e1c3c9167e) (w 0x30bc3b345f194e6 0x1ccc50887928bfb 0x17c421a843b085e 0x183638a8d0c8be3)) (q (w 0x30da0bec2d902f9 0x354c6b442d98a9e 0x193e0e18c028c9b 0xfaa336c1c317a9) (w 0x1a0c3c043eb837e 0x133e08884ce8d17 0x376a12dc2b704b5 0x126c1f04691885a)))) (q (q (q (w 0x8a6007822887c3 0x375a338c35d0ce1 0x16a42dd40e181c2 0x16ee1ca8dc88b53) (w 0x82066c4a10199 0x1a7e31683318662 0x82157c2af0041 0xacc01042b18562)) (q (w 0x7d60fa80208567 0x820f9c1f30041 0xaec01042a38546 0xaf615e80208577) (w 0x8218dc31b0041 0xc4c010432d865a 0xbe617c80208627 0x8215fc2bf0041))) (q (q (w 0xa9401042a7854e 0x23e0478020854b 0x8204ac0950041 0x21401040898112) (w 0x1e603c8020810b 0x82040c0810041 0xc6401041f983f2 0xc3618680208633)) (q (w 0x8210cc2190041 0x874010421b8436 0x88e1118020843b 0x82110c2210041) (w 0x7f401041f783ee 0x236046802083fb 0x8211dc23b0041 0x914010423d847a)))))) (q (q (q (q (q (w 0x87e10f8020848b 0x82021c0430041 0x92c0104247848e 0x8612480208497) (w 0x8b2115c2310455 0x8c4102422d8462 0x80e1188202840b 0x25a124c2310675)) (q (w 0x8c404d40978462 0xc4611883108137 0xc8218fc231063d 0x46c00242318462) (w 0xc860fd8584800b 0x17c434a835d0e61 0x22a4190833b8c4a 0x18aa36ac3c30792))) (q (q (w 0x1b54101868105c6 0x22a42c0858504d6 0x80a171c3c30792 0x9ae2c0858504d6) (w 0x21fa2c2c2210b35 0x16c236ac88500b2 0x8ec31546fb957e 0xcac6a2470f9152)) (q (w 0xa26144822a8e47 0xf0c2d88331157d 0x10bc1e385f10c8e 0x53445487af0876) (w 0x97c1358d9e8b63 0x4c3a583c90786 0xf0c37d85b11152 0x10bc1e385f10c8e)))) (q (q (q (w 0x53445487af0876 0x2d8c1e2859684d7 0xf1639a83c90bb6 0xc1a217c33b1151) (w 0xeba2d8c2210626 0x189a37dc3130716 0x1cd2396c695065a 0x332399c5b513de)) (q (w 0x31f420f80971752 0x2afc24e80430852 0x4c217826b0786 0x1ccc39840978d26) (w 0x9ac3ab85f1187a 0x1694021862c819b 0x1d9c34980970e56 0x4c3a5842f019a))) (q (q (w 0x10bc07440978992 0x1c3a066c0970e8e 0xc0412b8335045a 0x10ec31186690c8a) (w 0x33433f82b7078e 0x25c3a382cf05d2 0x4c2f886470792 0x18aa04bc42f1152)) (q (w 0x22a421780cd8086 0x25c171874281d3 0x3a44fc85fc856f 0x25c1358757056e) (w 0x2b6a04bc42f1152 0x37ba074c2bf0396 0x8c16f42b78016 0x2f4a011c0f702a6))))) (q (q (q (q (w 0xc4c28342e38b82 0xf1e32184f4866b 0x2acc1e4c21f012d 0x10ee18d8b87060e) (w 0x23aa113c2bf044d 0x223a27ac8f50026 0xec22f8cc3d1422 0x271c44345fd85f2)) (q (w 0x972311c0130f8a 0x2702321c2b3054e 0x5ac65283f9043e 0x191618c80950276) (w 0x32a387c2210495 0x25ec3ef40cb8a7a 0x1cae2568521135a 0x12b41ee81110989))) (q (q (w 0x161a1eec42d0a46 0x182a291c5bf07b6 0x12642df82bd0d32 0x34e15480d28e63) (w 0xbb2154c1110279 0x22463c473381a2 0x1d0e07d80968e6b 0x1d160888103012d)) (q (w 0x1d0a3a3c07d1aed 0x4ec0b681691892 0x1d2e07f80968e87 0x5e23abcd711801) (w 0x1f843ab89cf0a1a 0x4c4095809682f3 0x1d7e08888a48263 0x131a3b3c3310c55)))) (q (q (q (w 0x16723b7c51f07b6 0x2a721fdc3fb0446 0x1df62b981fd83fa 0x10b461281590811) (w 0x1e061ef86808813 0x1e0e03e832b12a9 0x80a3a3c32b0e8d 0xf4450447959a9a)) (q (w 0x1e5e1ef84b487a3 0x251a3d7c4ad1789 0xb92028c04d00a2 0xc9427580ab03f6) (w 0x1f425880968ffb 0x173412547ff8eba 0x932182c307060a 0x357c04b45cd8566))) (q (q (w 0x6a40d6817302ea 0x235c2d184cc8353 0x1d9c6ee87670026 0x133646d801311ae) (w 0x2b9a405c0791745 0x328a409c3790baa 0xf4c1a348158a5e 0xf4e2de85731b82)) (q (w 0xcd2303c4650c0d 0xfea19ac081043e 0x7cc12643fb8bb6 0x205e10d804f04ba) (w 0x349240ec0951aed 0xacc305481f843a 0x7ec2c342b38b82 0x14660e685188b0f))))))) (q (q (q (q (q (q (w 0x262410c1cd0769 0x205c12348298436 0x5c00880969057 0x1abc24780118036) (w 0x176c4c682bd165e 0xb5c08b879c8037 0xe1e1c3889285af 0x159c24785050021)) (q (w 0x159e0e78c6b1a86 0x28a469d8a350021 0x34ec2a180108f3b 0xb8e0fb82e2905b) (w 0x42410c38b1041 0x124c5f885410a72 0x154416856a8a73 0x172c0fb85828a83))) (q (q (w 0x1f4044842e8ad7 0xc140fa83c8885f 0xc160f9833283eb 0xc3410f81490ea9) (w 0xc1618683048293 0x19d21e4cce90855 0x185c23c8d090bde 0x154419085870062)) (q (w 0x11e605c80108063 0x1f022c1c1f30b99 0x4ac21745cb899a 0x1494008412b82de) (w 0x14962ed86850842 0x19e44a084210021 0x2341e244218e6e 0xac406b43c58102)))) (q (q (q (w 0x199206bc1b30142 0x92a158c81f0c2e 0x14922e6c2a7043a 0xaf434285db0d5e) (w 0x1e40a281e68bdf 0x28da0a2c4030446 0xd2c4b58b7b0c86 0x1a0c4c685db0a8a)) (q (w 0x1906320825c83cf 0x43e0878add05d5 0xa22332c2d1140d 0x361a144cc650eda) (w 0x10c434b46758a5a 0x1c43774431821a 0x1a5e285801080e3 0x4404b80a31015))) (q (q (w 0xf7c01846ef8826 0x1d560fd80208063 0xffc26e8057009a 0xffe0d986ee80af) (w 0x640078015012d 0x24b40518226801f 0x190200ac7d90f32 0x31942b987a9043a)) (q (w 0x4444664019801e 0x9ae085826a844f 0x225a320c4471671 0x16fc1a346ef8386) (w 0x12b40868c248f83 0x20c604a8a0a9017 0x113426087f50d39 0x109420f814b011a))))) (q (q (q (q (w 0xf3c25683f7168a 0x11e406a414b801e 0xafc06ac1b3112e 0x1b62047c08f07ef) (w 0xcae007832b0376 0x225c06a84910021 0x5d4029441f857e 0x3742a78d8280a7)) (q (w 0x6cc0a384910172 0x15bc2154425801e 0x892215c52b0902 0xc643e442818502) (w 0x6cc20f444d8636 0x55c3d2805f083f 0x174c63b44799666 0x1e922b7c53108fa))) (q (q (w 0x23e23d8485011e 0x195c58e86170ad5 0x15ae00788e50b7a 0x2c7c04983f70f49) (w 0x1794225801087ef 0x112e30586030c2e 0xd3c13980f70d7d 0xea423c8ba106b2)) (q (w 0x47c38d86cd12e6 0x28343c587890236 0x14ac31a88950b22 0xddc16388bf09be) (w 0x33a447683168b23 0xd3c376431786b2 0x25cc1d48ba106b2 0x22543c587890e36)))) (q (q (q (w 0x10941ff45d38a56 0x16aa1ffc859057e 0x17e4162463584ee 0x109c58f848b0a1e) (w 0x78c6318433130a 0x1c8418b450f801e 0x140c298847d0e92 0xc5e45388f51756)) (q (w 0x31142c0803d1641 0x35cc484861709ba 0x16f415385e50c0a 0x23bc2d088e50ad6) (w 0x2c1c28788bf095a 0x2c2281c89f0f26 0xff443488fd0416 0x2c1c3c9850316b6))) (q (q (w 0x240c2568377113e 0x314c3e489630a1e 0x179423286048163 0x51c583879309ba) (w 0x15ac2de82a7113e 0x119625685a111ca 0x884434889f0f25 0x2c443a846511de)) (q (w 0x13dc28788bf087e 0xd1c21684648163 0x174c1b78b4d0c3e 0x15ac2de82710432) (w 0x240c47a85a111ca 0x137c4b1850f117e 0xeb430b8c1688cb 0x1a444728859012e)))))) (q (q (q (q (q (w 0x21a43c985c307ba 0x21d423288ef0442 0x2c418b84df0b22 0x258c481850f117e) (w 0x1f240c1864709ee 0x1b72058ca1118a6 0x313c5fb8b070076 0x3fc4248096862f)) (q (w 0x2c41db43dd895a 0x442ba80e088cb 0x308462788a101c3 0x1a740ac81170f5e) (w 0x26945fb8767095a 0x2c42328013095a 0x42426040b189ee 0xd7448044658f92))) (q (q (w 0x1e4a287c0b10a07 0x246c0bc87df13be 0x160600784ad1496 0x42232c4ad08c9) (w 0x2eac2a78549087e 0xddc38a856f0ba6 0xc6c43b82c706b6 0x13dc526862b0a4e)) (q (w 0x4c47888f91156 0xb54181443f801e 0xb560078d1504ba 0xc0e6d0843f1181) (w 0x17fc37b8a330041 0x236408c84270e1a 0x261419d894700a2 0xb1c1ad87eb0206)))) (q (q (q (w 0x149c0768a5d10ee 0x26945fb86250b2a 0x8600784ad149a 0x143c1ae830309ee) (w 0x1a443c940b18162 0x169447741039b82 0x169c46688e48607 0x3c40948041012e)) (q (w 0x2ef4363815701da 0x1d445384c914f6 0x10fe2a480108253 0x143e3f281090f89) (w 0x23922b7c54f1b75 0x227c2c8c5a70206 0x23bc3f485d3917e 0x1796058835d1202))) (q (q (w 0x464163870d1241 0x2d1447280ed10ea 0x179400589a50e56 0x13dc29389631206) (w 0x1fa41ae89010162 0x8dc2e945e591de 0x240405888ef0bca 0x2c22e9c7e906ba)) (q (w 0x208a2f2c5d30f72 0x174c2f285f98016 0x17e43dc45d38162 0xd6c2e945e591de) (w 0xd7450888f08ba7 0x1afe2e980130bff 0x1bb635f85a30161 0x239c38ac00b1bd9))))) (q (q (q (q (w 0xd742e986bf1422 0x36b2058c6ed0162 0x2c452b45d386ba 0x22841e780e08d7f) (w 0x1a7408b87af1842 0x2f9c4d28bf702b2 0x2f22070c013095a 0x3fc04b8561085e)) (q (w 0x29344d28bf70c4e 0x15860078331095a 0x126424783870f25 0x236c06d858905f6) (w 0x217217dc6bf0162 0xbec477853f17ee 0x2c446d84ad09ee 0x25a17dc00f0d7e))) (q (q (w 0x4fc008438780f2 0x4fe0db868b0d06 0x2ae40a6844d0e85 0x4ee0a6844d0276) (w 0xbee35f82fb164d 0x11cc2b188050021 0xbec480444d8d1a 0x2c446d853f089a)) (q (w 0x1302058c4f70d7e 0x60c07042fb9022 0x542428418889b 0x1cbc442887f0b46) (w 0x1edc443856f1632 0x12b429380131106 0x3b419d8c3d00a2 0x26945fb80e118c6)))) (q (q (q (w 0x2c427b84ad17ce 0x112a00ac4f7089a 0x2932028cbb10b7a 0x5600784f7002a) (w 0x3861ab83671335 0x1c9a20cc60709b9 0x2c4446844b801e 0x2ec431d8050889b)) (q (w 0x32ec5e182bd00a3 0x12b418b4473801e 0x1b941aa4317801e 0x18ec2e1879308ba) (w 0x229c47a86550cb2 0x13dc0078bc304e2 0x32ec27d84ff111a 0x11343f488db0162))) (q (q (w 0x6d4523444d802a 0x1bd43be80968a7f 0x1e440704563895a 0x229c318856311de) (w 0xd9c00e456391ea 0xd9c53845c39246 0x37840aa86c3123e 0xb8415a85c301e2)) (q (w 0x260404b45c3858e 0x170c45f8c010c0f 0x14fc43a856311ca 0x14c45bf81b50df6) (w 0x2c444684f70a4e 0x13e427e88a711ea 0x20f22b1c5010fd2 0x384313c47d12d2)))))))) (q (q (q (q (q (q (q (w 0x6a2070c6310f22 0x1df44a885491642 0x3c0da82e30206 0xb8c07088ee85c7) (w 0x229c47a800b117e 0x14fc4c284da85c7 0x282a32cc00f1802 0x196458389bd0866)) (q (w 0x1bf232ccc011642 0xad40aa45c38b86 0x14371868b9bc2 0x250c13e83671a5e) (w 0x15743ac874d0d9a 0xb8407085c308fa 0x2a9a002c2c70c62 0x1445f40e1836a))) (q (q (w 0x23d417188e50cb2 0x6d437d4005914e 0x64e0e4819285c7 0x236c00282e310e9) (w 0xaf42b182bd1202 0x13f4058888d09ee 0x240428087e909f2 0x152437a400591b6)) (q (w 0x377a0e4c4ad0206 0x28c06945639606 0x28e00781b50936 0x2c45f81c90605) (w 0x126e29f809681a7 0x3584069c22701a6 0x89c60088be844f 0x25c37a8afa844f)))) (q (q (q (w 0x34c47284ad044e 0x2c444685010fd2 0x25f445f422789ee 0x12b41138b070b4e) (w 0x1fa400280d311ca 0x1f2422689010a02 0x13dc46d80b1111a 0x223427b853f002a)) (q (w 0x240428087e90162 0x1600a88db089a 0x128a069c4751551 0x9bc29184690142) (w 0x17040fb82b30c06 0x61c2be41f7857a 0x178c335861f04ba 0x16fc3578641068e))) (q (q (w 0xe2441385470a9a 0x1a142c081f7137e 0x23f20c3c00f057a 0x34420fbc05f07c2) (w 0x1fa42c088bf030e 0x236c22689010a02 0x240c2f788ef09ee 0x54058888d000a)) (q (w 0x149453286ae830f 0x22fc2d288ef0bb6 0x240c0c385810d0a 0x240428087e9000a) (w 0x5446d888d089a 0x1600780b109ee 0x5629b853d04cd 0x130417d8159197d))))) (q (q (q (q (w 0x56600784ad17ee 0x1434c84f7100a 0x27d20c3c0b1111a 0x1e72113c00f0626) (w 0x1a640c38267839a 0x1034058888d000a 0x182c2298be6830f 0x223415e869909ee)) (q (w 0x61c06584990162 0x5441140cb800a 0x1a6440288ef02b2 0x56429b8590830f) (w 0x1a6427b8805030e 0x223406d88bf0196 0x1a6413380050162 0x32e00280b1111a))) (q (q (w 0x221c52680151991 0x32a00ac00f0026 0x1d2a002c005185e 0x12b42608bf70e8e) (w 0x111461040cb89ee 0x18ec5fb84bf088e 0x32ec27b8bb10c32 0x2fdc1ee8afa82b3)) (q (w 0x1427b84ad0982 0x2404065815911ca 0x32e058888d000a 0x5bc0b4812f085d) (w 0x4be00280b1129e 0x32c28083b90fd1 0x32e00284f711b6 0x4bc3a387350e95)))) (q (q (q (w 0x1406581cf129e 0xc0a097c0b1111a 0x22fc097810b07ba 0x1304065800501b6) (w 0x1d9c065c4f7095a 0x139c223412f800a 0x30841fc85a3110a 0x3fc19d8139128e)) (q (w 0x12b45f389a517ee 0x13dc3ec8501111e 0x2c4441814d0c46 0x4bc00280cb138e) (w 0x4be00284f70772 0x520acc4f70ac1 0x4bc0ac89c709ee 0x1605880050196))) (q (q (w 0x2c8404f808511bd 0xaec0da80b9035a 0xabc15182d4802b 0x2c618982e3028e) (w 0x8dc58385490295 0x386070849a8197 0x1214097c2350f49 0xe9465d8a870297)) (q (w 0x56645f87e901ea 0x1b341098a8906a9 0x229c47a87590ea6 0x157a0c3c2c7042a) (w 0xe9465d81870296 0x23d421187890e0a 0x26da0a5c0f5114e 0x32ec2a78b070706)))))) (q (q (q (q (q (w 0x46c0a54187874a 0x52e45f87e902b2 0x171408c84190705 0xe3c4a889231786) (w 0x140c3814b06de 0x3d41d28cbb057a 0x52e00784ad0fd2 0x11cc2de828f0705)) (q (w 0x5661d28cbb057a 0x14741c18b070831 0x248c5e185c50232 0x32ec1b7838f12a2) (w 0x61e00784ad074a 0x84e58f8b8f0db9 0xc5c583850b0076 0x3c0a5803b989e))) (q (q (w 0x240c39b8b008297 0x52e1d28cbb0296 0x52c11bc3691201 0x3c01d414b8fd2) (w 0x99e1898b6c8077 0x99a147c3130761 0x8dc15e83a51976 0x236c477814b10ea)) (q (w 0x128a0a5c7c90fd2 0x1abc3048295016e 0x87610e85df10d2 0x13741058119029d) (w 0x23f458383fd10d2 0x2f0c11a851d0706 0xb1c2568187043a 0xe9465d826710ea)))) (q (q (q (w 0x32c07a800f057a 0x8dc0a587c90fd2 0x3c393814b8fd2 0x147c2868010830f) (w 0x23f42428a6c843b 0x382133c8bf0f4a 0x440d5850d0166 0x560da8b07002a)) (q (w 0x6ae28f80a301c1 0x248c067811909b5 0x2c1c00a836f12a2 0xaf400282670356) (w 0x38200ac00f036a 0x52a067c0110a1a 0x563e488db002a 0x147c2868b5d0425))) (q (q (w 0x54070c00f0cb2 0x6ac06740158296 0x99c067cb5b028a 0x236c0a587c9000a) (w 0x33c3d24145802a 0x540658144819f 0xd5c1b386e2802b 0x1e4410a86a50197)) (q (w 0x32a0a2c631058e 0x1b3413e8c4d056a 0x12142af87590e9a 0x23bc06781ab8c62) (w 0x229c47a8005028a 0x38445f8b5f1206 0x5407b80f1001e 0x61c48088db0f92))))) (q (q (q (q (w 0x147c00840158296 0x3c2c087e102f2 0x540588874819f 0x2c643e80158296) (w 0x2a5413984810791 0x28b444a8a1f0abe 0x247c4a187190eb2 0xddc36186cb0d9a)) (q (w 0x12046c5859e81c3 0x157c54a87a50a56 0x229c47a81d90ab6 0x47c141414b801e) (w 0x287c6378a2d161a 0x1d3438d87071286 0xd641a7814b0eb2 0x11e407680f701e2))) (q (q (w 0xd744808521113e 0x229c47a800501c2 0x85c2814179858e 0x236c44681791206) (w 0x227c1ff4179917e 0x141338503030f 0x313402484148427 0x1d643a886cd0e4a)) (q (w 0x1e9447e81d9090a 0x22fc45384c9030e 0x140c2908b4310ea 0x84c07680f701e2) (w 0x21d446d888d000a 0x1f2400a80b102f2 0xd7401d89008093 0x5600a8049111a)))) (q (q (q (w 0x6fc36c866f0621 0x24041ad8cbb111a 0x54002826706d2 0x3c3e480f511b6) (w 0x239458386de8077 0xec00a8c4f0016 0xee3f482370fd2 0x192c6df85a70b51)) (q (w 0x1b343bd875906ce 0x55c29585310d8a 0x1263188075121e 0x158c583851f0145) (w 0x51c1c58413012e 0x6d42568859084a 0x2d7c02489028163 0x22fc2258901114e))) (q (q (w 0x1f2446d80150076 0x25a024c00f000a 0x21644bd8b8d0eae 0x1d5c5904179895a) (w 0x168c4778b45171a 0x61e00588e5095a 0xec00a888d0092 0x11f421589028093)) (q (w 0x1d64480855f042e 0x1b2c366835d0e32 0x22fc03a890f02ae 0x76645388f5000a) (w 0xd744808521062d 0x1f2402481d90427 0x12601d801511b6 0x724209850d0935))))))) (q (q (q (q (q (q (w 0x23bc6b08b5b0206 0x140d581450f4a 0x3c407b88a711ea 0x240c3938901117e) (w 0x6ae007888d16be 0x440d6847109b9 0x4a4400851f160e 0x12b4002855f0ea2)) (q (w 0x21d40a38859117e 0x121405887a4835b 0x6ac43a838b035a 0x22340da88bf01da) (w 0x52a058c8db030e 0xd641a7871912e6 0x23d40708a7907aa 0x10aa0a5c8bf114e))) (q (q (w 0x1d442ad855f152a 0x21d442c81290e2e 0x85c29089030296 0x22fc45388f5000a) (w 0x3c405882130a06 0x1f2401d804901da 0xe2200ac01511b6 0x3c12e403b801e)) (q (w 0x2c600789508093 0xe5a094c00f1269 0x3c3ba414b801e 0x6ae0078434830f) (w 0x2fa0d6c00f0881 0x3c1a140bf801e 0x76600789be8393 0x28f2109c00f0555)))) (q (q (q (w 0x3c5794217801e 0x99e0078a6484bb 0x16b2139c00f16b9 0x3c58e4283801e) (w 0xaae00785c88547 0x175a157c00f0fed 0x3c68a42b3801e 0xb8e00785e88577)) (q (w 0x1bc217dc00f1aad 0x3c2cf4317801e 0xd0e007871c8677 0xe321a3c00f1629) (w 0x3c38f4355801e 0x36007800c8707 0x11aa1c4c00f13f5 0x3c142438d801e))) (q (q (w 0xb3600782cc850b 0x2d2a1cbc00f09a5 0x3c6e743b1801e 0xf26007870a8773) (w 0x9921eac00f09a9 0x3c1cc4265801e 0xf7600787728733 0x26121f0c00f0db1)) (q (w 0x3c28b43f9801e 0x104e0078c2287ff 0x19ca20cc00f0965 0x3c0d44425801e) (w 0x10ae007875e8353 0x20aa21ac00f0c85 0x3c40b4441801e 0x79e00781e6889b))))) (q (q (q (q (w 0x1e72007c00f0061 0x223434c855712b6 0x95400a4031802a 0x24041ae8030802b) (w 0x3404b4015802a 0xcf407f842e8063 0x1e0219ec13512a6 0x56468844538216)) (q (w 0x27920acc88d117e 0x2392234c015026a 0x14742d184bf07b6 0x11ac583846888d7) (w 0x56625688ef02b2 0x8da19ec94f0679 0x520acc7e902b2 0xc219ec88d067a))) (q (q (w 0x12b4424810308a6 0xcf400a80319ac2 0x5661db88bf02b2 0x1fa4229c3631201) (w 0x5440e815888d3 0x223400a814d12ee 0x23bc2fc815888d7 0x22c3ca446b88d6)) (q (w 0x11aa1e8c3d115ea 0xe2457c446b876e 0x4d45578975163e 0x56423583899542) (w 0x3ec2174159802a 0x2a520b6c16d02d2 0x1c8a235c83d12ce 0x5cc0d344718d0a)))) (q (q (q (w 0x1f4c217807d160e 0x119409d81670a3e 0x53408481b1026a 0x4ee1d28159002a) (w 0x12b40d881350fcd 0x69e0ac80150212 0x11965d9866d1151 0x11ce00a810902b1)) (q (w 0x187c5838ae31045 0x22a40b988a30182 0x41c23989e30c7e 0x22340e2813505e6) (w 0x540d3833d02b2 0x26c436e40c191de 0x41c07d847387f2 0x5640d881350d4e))) (q (q (w 0x5404a8645002a 0xfe207dc3a502b2 0x70c621842713fa 0x29643d28091093e) (w 0x8c44fb891f0e26 0x56417782c70422 0x562083c3a5002a 0x240c083887502f2)) (q (w 0x23bc0d380c101f6 0x3060ac81a7019e 0xcf2067c303117d 0xc406040fb8276) (w 0xc645f80fb002a 0x5401883890181 0xc616c81aa802b 0x1022060c56f01be)))))) (q (q (q (q (q (w 0x37e0088be70a3e 0x308207dc5110021 0x2182083c1ab0272 0x15bc4f241398b2a) (w 0x4ee3c0868102ba 0x10ac2b783270e5d 0x223c1b487d90276 0x221a09dc72d1422)) (q (w 0x223a0acc0130e5a 0x1f8a0d3ca110e5a 0x2214196836904ca 0x3c407b81448357) (w 0x21fc44482ef0006 0x170c25586ea84cb 0x2a1c0a884810d8a 0xb1c1708145056a))) (q (q (w 0x11ac2b882ef0006 0x99431887910196 0x25dc43f88891122 0x540ac8005065a) (w 0x4ec0d381ab0c56 0x1cb409c40cb802a 0x1fe2065c0150196 0x32e00a80cb0e5a)) (q (w 0x4e6123822f0499 0x32e00a89ef0195 0x221a09dcc3d0029 0x32c00981458b4a) (w 0x32e00a813b10fe 0x23c209dc14510fd 0x149c306414586ba 0x46c03589e503e2)))) (q (q (q (w 0x38449181570232 0x85448288f906ee 0x111a035c35d058e 0x1e043f587610182) (w 0x3b407a868106ba 0x51400189e700d6 0xd74460406b8026 0x30403585d28183)) (q (w 0x1ae3158a110636 0x18ac508835d166d 0x15bc06f406b80d6 0x27944a38aaf1842) (w 0x12b4315831f028e 0x1ae03583a50026 0x4c0a285a111cd 0x1ac50880c106ba))) (q (q (w 0x160658005002a 0x12035cdb911e5 0x1cba002c01513de 0x57404b89e5137a) (w 0x2c645c687d90eae 0x30f42f884ad06d2 0x1dda065c005002a 0xd745088021043a)) (q (w 0xc22010c4ad171a 0x2acc3348667045a 0x282c016811705ae 0x2794557801116a6) (w 0x28440a38b8d02f2 0x4c00585750c4a 0x30f4315831f12f6 0x32c01080db095a))))) (q (q (q (q (w 0x1d9a002c015000a 0x4c443887f0b4a 0x13a44db4021938e 0x309408487770d0e) (w 0x12b43d78c21002e 0x31409a80210026 0x441e88cc8802f 0x221c3b382f3018a)) (q (w 0x8600b89c70026 0x10a41d883d916cd 0x1fac048849f19da 0x29641ad88e70f4e) (w 0x28b448f87130b46 0xd7447889050422 0x8400b8a110026 0x1a8c01089e70ece))) (q (q (w 0x5400289ef1422 0x560ba8048800b 0x14bc46d81b703b5 0x341411240178a4e) (w 0x8629989431226 0xb609182c70701 0x1b2c39f8023081d 0x2463808705136a)) (q (w 0x1b0c1b2891f0059 0x2f7c3f480f51a4e 0x223432d88f51202 0x233a016c005119e) (w 0x1e4a062c005122e 0x14bc48189ff0cc2 0x1fa427380f5018a 0x233c05e844b11b6)))) (q (q (q (w 0x31644687c9000a 0x8c2c682c90f3d 0xb1c17a8d2f06ce 0x52065cb990c62) (w 0x4f4454834d016a 0x124405c80dd0056 0x169418983ae802b 0xdbc16080cb10ea)) (q (w 0x2e8422c89130f4a 0x1acc3a68789036a 0x1cfc3f487070d9a 0xda43a0873b123a) (w 0x23d4453852f05ba 0x31448087c9111a 0x1446788ef07ce 0x3544551402b917e))) (q (q (w 0x366a05ac1530d86 0x344206ec42d091e 0x169434c8d9b0e62 0x101c3c940df917e) (w 0x3b406f849901c3 0xaf41f388fd016a 0x233c45f87c90b4a 0x1a6428a80dd000a)) (q (w 0x45c25080de822f 0x37e477844f0a2a 0xda43f480cf044d 0x236c4ad80df10ea) (w 0x314480888d0056 0x1446788ef07ce 0x15a2015c903117e 0x37e47e81f71a52))))))))) (q (q (q (q (q (q (q (q (w 0xaf41b48b130fd1 0x240401588bf0b4a 0x233c47783e7018a 0xae00288bf111a) (w 0x316626890d1741 0xbd452184a70121 0x58c2ac836711c6 0xfc43bc86c30e9a)) (q (w 0x18c4163858903ae 0x37441bd837d0a5e 0x17641208b988123 0x1041f48789148a) (w 0x82435287690e7e 0x3c41b386e30dd2 0xdf41bd809101ee 0x1624318852f1ba2))) (q (q (w 0x1a141338b288083 0xda43f480411206 0x22fc47a88a710ea 0x233c0f689010f92) (w 0x346c2c24041800a 0x90a048c3130442 0xd5c0b189c908b2 0x24744a181610eb2)) (q (w 0x1b1436186cd0ef6 0xf94048807502a6 0x14bc318858907c6 0x1d4189870e8123) (w 0x1d04366815300be 0x1e94160809109a2 0x223447a88a7018a 0x7b448087c9117e)))) (q (q (q (w 0x1446789030a5e 0x285c04280968123 0xb0418982210e1e 0x3dc10786c30d8e) (w 0x216406280910f4a 0x240c29783690fd2 0x16243e488bf114e 0x1446781ed1202)) (q (w 0x223401580410716 0xac446804106aa 0xd5c1b388e28083 0x54c1f486c304fa) (w 0x145406f80b5029e 0x233c47a83690fd2 0xb1c0028699117e 0xaf431887c910ea))) (q (q (w 0x233c0f689010b12 0xee43f44091800a 0x38205ac31106d2 0x1a6428a80dd0a32) (w 0x182c136819681bf 0x34a429d86910932 0x3d43f4851501be 0x233c0f687c901da)) (q (w 0x37e15e8699000a 0x37c00d80911205 0x233c0f68901016a 0x8da00dc699000a) (w 0x24600288cf03da 0xf2406e82a90b75 0x208428a82c10426 0x2443f440b58d32))))) (q (q (q (q (w 0x236c4ad801b016a 0x6e446802b0082 0xae15e8cbb051d 0x57c020c1b5075d) (w 0xaf4189802b1202 0x6c09188750716 0x14467888d0f92 0x1e4c05188a88057)) (q (w 0x122051c21d099e 0x64c0d280b7070a 0x28e10e80a302ee 0x22fc47785a50055) (w 0x6d41c583b48057 0x5d41a685ba816f 0x6d41c582c10426 0x37e2428b8081bb))) (q (q (w 0xe2c05185dd0029 0x5606e8859036a 0x1d8c3b0897f0bb1 0x3b435089430ede) (w 0x2e8406f88e50e9a 0x240c318852f0b4e 0x1d400288cf114e 0x543d286850f92)) (q (w 0x2443f480dd016e 0x16240f689010b62 0x48408c88bf0056 0x6c09188750716) (w 0x223400288cf0f92 0x240405a815e802b 0x5446d895b017a 0x1f2400d812310ea)))) (q (q (q (w 0x564468005119e 0x240c4da8b570071 0x349c01686c50d86 0x21d416380f506d2) (w 0x266a00dc005119e 0x2fbc49483671bf2 0x14bc318812302a2 0xae6e8837b06fa)) (q (w 0x7c4382873f1945 0x3c41b386e70f3e 0xdf429782c701ee 0xb60158dd106f6) (w 0x23d445386851206 0x1f2443a8005119e 0x240400588e511de 0x374448140398896))) (q (q (w 0x2461da836f0726 0x112c0da89010072 0x2c472801b0fd2 0x1f2443a8005119e) (w 0x208c44682bd002a 0x6e47780150016 0x256c34c849d0a81 0x223400d803991b6)) (q (w 0x244480401b802a 0x127c5b84091836a 0x23d4453802a8147 0x14467800b11ca) (w 0xfda015c8750f92 0x3c40f88d0f1002 0xd9c373802b01da 0x19ec36186f70046)))))) (q (q (q (q (q (w 0x240c6e8837d06f6 0x229c15e80910d0a 0x6d409182c711ea 0x240443a83690fd2) (w 0x1446787c903da 0x1e9416083ae8047 0x19ec1b786c3149e 0xee434289031ba2)) (q (w 0x1fa40da80230622 0x1f2443a812306d2 0x1446781ed1202 0x54446801b0072) (w 0xc4c15e8b6c8037 0x1a3c11b4023911a 0x6c44687e90046 0xc4c15e838b0082))) (q (q (w 0x1e92011c01b111a 0x17e400a402b8146 0x4f2011c02311de 0xc4c2d8870f011a) (w 0xca020c38b057a 0x331c09e8c051ae2 0xed410980dd02ea 0xfba019c1b50716)) (q (w 0x184c48e89430042 0x7ac361835706ce 0x18c4494806f1926 0x35ec02440218a5e) (w 0x9b430285dd0bbe 0x6440cb8b1f02ea 0x25c2048c00b1002 0x2e5c22e835706ce)))) (q (q (q (w 0x24427b821d0d82 0xbbc47a802101da 0x239402081b50b12 0x14bc1b487e90016) (w 0x24041aa89030c62 0x1446787c903da 0x6c0118015081a 0x1fa442c802b111a)) (q (w 0x240400d801506d2 0x14467802303da 0x4640378d808043 0x1e940ba8cc70b2e) (w 0xb0410985f701ba 0x1fa41c580330042 0xd54481852f06d2 0x233c3e481ed1202))) (q (q (w 0x6c0118041000a 0x5401c888d002a 0xffc6b04015911a 0x182c3288d4a8037) (w 0x2b02010c7710c06 0x52011c6790cc2 0x2d44622402b86b6 0xa54183828d048a)) (q (w 0x25c1cd82190176 0x15dc47d856b027a 0x22fc68885210cc6 0xe54517403390ea) (w 0x21d401984350c7a 0x104a019c8cf1772 0x240c01cc6611a56 0x240429080330083))))) (q (q (q (q (w 0x28e1ae80148067 0x2d602f841f11f9 0xac3f480a30065 0x23bc3e4801511b6) (w 0x7b4281402b800a 0xac00a8005119e 0x24040f683028057 0xac00288bf119e)) (q (w 0xedc00a402b8146 0x1a3428983908067 0xd7401589010066 0x297c09f402b802a) (w 0x1a344ae40a38a2a 0x104c48140b78a26 0x233c4808521002e 0xac019835d0a4e))) (q (q (w 0x34a200bc015000a 0x2eaa05bc0b71032 0x250c3ac855b187e 0x120c36186cd123a) (w 0x2ee5c0815708fe 0x1e9405ec2bf16e1 0x5c5c080bb08f6 0x23d40c188590056)) (q (w 0x2ee443a8033114e 0x233c48081ed11de 0x2ee3e48015000a 0x137c44a8d4907ed) (w 0x2054221855b1756 0x37e448e89430eb2 0x23d445386c30d9a 0x17541ce40dd8306)))) (q (q (q (w 0x1a940f886e311da 0x127c05e406780ce 0x54409080670f4a 0x202401580bb01ba) (w 0x21641a78359002e 0x21d401988a711ea 0x24040f688ef1772 0x1f2400a8005119e)) (q (w 0x2c47288ef0b46 0x233c48081ed0056 0x24042908041000a 0x20646cd40418066) (w 0x10446d849d0d1a 0xcc01589010a42 0x32a2020c01506ba 0x24743ac86ab0742))) (q (q (w 0x1b0c3668df907da 0x17205dc1551232 0x1d843c9405d87ea 0xf0c09e821f00ba) (w 0x17642c83cf07ae 0x250c4b98c270879 0x1c4c38c881b123a 0x19a05ec12101e2)) (q (w 0x131425783f700c2 0x23d4453805f00ba 0xa6c3d2405d8a42 0x23b413883a90676) (w 0x2f435281f10dc6 0xd3c02e80bb0242 0x5c47a88a706b2 0xac07880f701da))))))) (q (q (q (q (q (q (w 0x21d401980410a42 0x233c0f688ef1772 0x1f2400a8903000a 0x23940f688ef0b46) (w 0x14467802b0016 0x339200bc0150a06 0x127413d81b71a52 0xcc015801711b6)) (q (w 0xe200bc04101da 0x5c019802b8a42 0x348a00ac0150a06 0x6ec4a9816f0216) (w 0x22341958014802f 0xe342de80208067 0x11c201cc8bf1ac2 0x34ac4d14041857a))) (q (q (w 0x22a202ec393017e 0x13640458d23174e 0x59200bc1bb002e 0xcac4804067885e) (w 0x10ba045c015111a 0x1fa40848165148e 0x540dd84f70a02 0x2f648580b08177)) (q (w 0x2fe44683431201 0x22344a78cbb0071 0x348c0d44039802a 0x15546bd87930152) (w 0x229c1b7801d08ba 0x760cb890311ea 0xf9423e80290829 0x266c03681e905be)))) (q (q (q (w 0x83444586b30e4a 0x2834092878b0f0e 0x13f400e85b31226 0x23d445384f709f2) (w 0xd5c31882c70a5e 0x1fa4084880106ce 0x155c45f801506d2 0x7600288cf1206)) (q (w 0xdf455b85ab172d 0x14bc45f85a50b66 0x1762036c9030c62 0x12142d285af12ce) (w 0x22bc02440a98a5e 0x1e9405e80a100ee 0x7c400f80970152 0x229c37486e70ed2))) (q (q (w 0x4240dd855711ea 0x2f648188cf117e 0x37622c87030c35 0x15546bd80b10351) (w 0x6440ba80bd08ba 0x20042ab8a47032e 0x7c400f81bb0212 0x2f645388f50dce)) (q (w 0x2e40c580b10349 0x1e941608b590142 0x2f410e845d0152 0x49c06e86e90ed2) (w 0x740368119024a 0xda41ab83670fd2 0x6ec01c89010c62 0x23d44a7831510ea))))) (q (q (q (q (w 0x240c45f888d002a 0x2ea01cc005119e 0x23c2d784f70346 0xda43f481091002) (w 0xdbc489878912e6 0xaf400a81bb075e 0x24042978039111a 0x233c48188bf0066)) (q (w 0x1174054408f800a 0x119415787a51af6 0x24043188a470792 0x22fc08481bb07c2) (w 0x2d6405082ae8177 0x117405487a50582 0x4643b480bb043a 0x3743f4806d0dd2))) (q (q (w 0xda41ab8367003a 0x6ec1f089010c62 0x22fc446801511ea 0xe400288cf1206) (w 0x14c109401d811e 0x4cc18383af0582 0xda43f481c50716 0xe400e8875017e)) (q (w 0xca00ec88d002a 0x223448082fb019e 0x6c4774033803a 0xda43f480410f72) (w 0x1445f801d0066 0x381200dc88d002a 0x71400d894f012a 0x223200ec3690fd2)))) (q (q (q (w 0x23ba019c0150376 0x5f46b185a310c6 0x19344728015059a 0x2bea01cc2c50916) (w 0x4a401c83ab1ab6 0x32ec32688e5058a 0x22c446801b1202 0x7444640338066)) (q (w 0x1f3a00ec033002a 0x17646aa878b0416 0x117416385a311de 0x9b4602807e8073) (w 0x3ac0c6834d0c3e 0x59c6b181730962 0x20043c980390232 0x4241b8801711ca))) (q (q (w 0x240c00a81c50016 0x1fa4323801b111a 0x1da4318852f06d2 0x240c00e80dd0dd2) (w 0x23d41b38005119e 0x362200bc03306ae 0x21d418a812d1ac6 0x1fa40e2801b002e)) (q (w 0x54446803306d2 0x1c10e8cbc802f 0x176c13387ef0c06 0x42447285a311de) (w 0x71434280410016 0xda43f48017002a 0x223400d80330c8e 0x28b414d88e2800f)))))) (q (q (q (q (q (w 0x1c6c38389070752 0x1e945d087590e9a 0x291c400842f083e 0xddc2978359069e) (w 0x42429083b3024e 0xd6c3f481b11202 0x1446788f5117e 0x5e00a8903000e)) (q (w 0xdfc12882031929 0x594290833b0cda 0x2e8200dc1b10212 0x23bc00d87a51bfe) (w 0x1fa400b86150462 0x22fc1d9811906b6 0x233c29783a5002a 0x240c003837705de))) (q (q (w 0x365a00bc0051202 0x6e418802f07ea 0xbc2d18c0511dd 0x187458f801b06e2) (w 0x314433187611152 0xd6c3f4810903c6 0x240400b800b11ca 0x1c1ae8007002a)) (q (w 0x6e07f826a802f 0x19a00ec35b000d 0xc6409981b110b2 0x5400b88750212) (w 0x364a019c01d0fd2 0xe6c15640398106 0x2e8414f83368083 0x1e9404e8073090a)))) (q (q (q (w 0x14bc0d88383032e 0x22fc00b88751206 0x42429088cf0066 0x14003835d1202) (w 0xc0c00a801d0fd2 0x59a019c8bf0066 0x4cc42c81091ac6 0x5400e87e90362)) (q (w 0x5e019801710ea 0xac480835d000d 0x1e00b801d0fd2 0x348c3c1801b02d1) (w 0x253c46d8735039e 0x5e0038015111a 0x34fa00dc5e71ad5 0x1a0c4e28d431a76))) (q (q (w 0x19f4229401d837a 0x5400388db002e 0x62469f8564802f 0x71c07180371a52) (w 0xae0848da70a2a 0x348c0ad8065085d 0x5400388db0056 0x159a00bc0170fd2)) (q (w 0x73c34c80551a52 0xce00a800711b6 0x1c46d81bd0029 0xdc2b68452806f) (w 0x236c3f48033111a 0xc0c00b4033800e 0x1a446b04037917e 0xdc32f823680a7))))) (q (q (q (q (w 0x1fa40038005119e 0x200424781d280cf 0x369c084802b0aca 0x1c46d8067038e) (w 0x14c45f402b802a 0x5c694853b006e 0xaa00bc00711b6 0x236c03380170a2a)) (q (w 0x29a40234017800e 0x1c46d851b1202 0x34a2015c015002e 0x236c019802b06e2) (w 0x1e00a8017000e 0x56003835b0c45 0x5e3e5805911cd 0xae43385a510dd))) (q (q (w 0x42019c2070f7d 0x4ac0b64037891a 0x262c2ad40478362 0x234040809680a7) (w 0x1b60a1809680cf 0x1f142878331008d 0x2202039c1830026 0x1fe00380050e5a)) (q (w 0x107a041c5310c4d 0x22e042809f0312 0x1403f880d000d 0x169400588b280ff) (w 0x4c46488c7011b 0x168c002800700fe 0x1c03f80131192 0x94409c407f800a)))) (q (q (q (w 0x2763438a90811f 0x24740b0858f1705 0x17c400340a98a5e 0x1c1c3c480ca8177) (w 0x1cec39f86c30dee 0x48c3e380a90e82 0x189400340bd8f22 0x18c429780bc817f)) (q (w 0x1040fa82d4817b 0xe1a020c2bf049a 0x10602080cb810a 0x1040a1808b012d) (w 0x1f6442c8799125a 0x44403680408117 0x21643cc808b125a 0x2e1c0fe40418fb2))) (q (q (w 0x3354442836f0876 0x4642d08943120e 0x12145d08a8d0e9a 0x4c44383e70a5e) (w 0x218418d80410636 0x21ec00283e7017a 0x1c00988871112 0x220c03f889106d2)) (q (w 0x221401688608083 0x10443f800b0b2a 0x21ec44388891122 0x2fc33f86951106) (w 0x2ec03f80070026 0x36b2016c007185e 0x1a1c1ae887719f2 0x1c03f802d017e)))))))) (q (q (q (q (q (q (w 0x1c05f802d1432 0x1694016c0070b2a 0x20b450780108083 0x42036cd431a76) (w 0x2c474407f8f82 0x6dc036408b9186 0x30f42ff888680db 0x20ba05dc0070026)) (q (w 0x2f62de80070d0e 0x180a020c0410175 0xae42e080a10bda 0x168c01640bf84a2) (w 0x21fc05d800b110a 0x3760038041187a 0x30206fca11000d 0xb41ae80df056e))) (q (q (w 0xb606e80410176 0x23ca01ac00b0069 0x1b2020c01313de 0x28e40a5406d8d26) (w 0x22a05dc1e10bc2 0xd6c3f240c18b46 0xb4009862300e6 0x18b40034073800e)) (q (w 0x11a06ec02d12ee 0x1edc20e80478212 0x25dc0038695013a 0x344a04ec0dd005a) (w 0x148418b82a700a2 0xb4003869f0f56 0x1c34f835b142a 0x146016809d00e6)))) (q (q (q (w 0x1f2c59b80470d69 0x1c343802d008f 0x14604e805106ba 0xb400385a50c45) (w 0x16943e2407380a2 0xb402880070026 0x131c55e829c81bb 0x14840d88167127a)) (q (w 0x4643f2850f017a 0x2ed443783b306b6 0xcc039840d0d0e 0x4c06e8005005a) (w 0x1cc0098145000e 0x1fec02885a5000e 0x27bc003801300a2 0x37c0234051800e))) (q (q (w 0x11e003802d013a 0x11e023835d0139 0x4c29780c111e5 0x1c002802d0066) (w 0x1c0168416800b 0x188c2d186d480e7 0xb40038c3d013b 0x541a387e4817b)) (q (w 0x1c00988b911e2 0x14843f14015805a 0x18bc1ad8ac90caa 0x1440458377141a) (w 0x1a1c0238211058e 0x2f400a85a3000e 0x144023800500e6 0x23042d18016800b))))) (q (q (q (q (w 0x11c0398015000a 0x21da002c051005a 0x1cc00280df0d46 0xd743db4005800e) (w 0xb404e4015805a 0xd740038c3d002a 0x27bc0238051000a 0xb43294005800e)) (q (w 0x108a002c005000e 0x42003c2ef0006 0x4dc37240158d22 0x5e4dc870916fa) (w 0x1a5a016c349078d 0x2ec14440478a3a 0x1a0c6f1848f104a 0x301c2f3804a80a3))) (q (q (w 0xde24b80368097 0x25a039c2a50dfd 0x124c416408b9622 0xfac045409d97e2) (w 0x10fa045c1bf0582 0x297c00840bb8a9e 0x127c04540bd8096 0x30627e8cb28117)) (q (w 0x18cc27083bb02e1 0x37648e8529094e 0x24ec01785090021 0x37e28a827b0912) (w 0x37a070c11d0d49 0x151405140df836e 0x10e428280fa8147 0x25a071c00b1c0e)))) (q (q (q (w 0x9cc2a782d90822 0x130c285804707ae 0x3ae62784ad134a 0x3b65d783bd15c1) (w 0x3c640082910021 0x197203bc077012d 0x12dc62240f58f1e 0x3de00281fb064a)) (q (w 0x16408687fd020d 0x3ee0028797095a 0x21241fe8a01012d 0x1412f843081ff) (w 0x3ec02c87b8820f 0x11c3cb80ff11de 0x1408384ad0b26 0x305a083c0050efe))) (q (q (w 0x1fb2084c0050646 0x43407b410b800a 0x1dac45f40f7800a 0x177c6674111800a) (w 0x148415181b10202 0x1c6c14c4101800a 0xd7c1a887590b56 0x11c16d855b08ba)) (q (w 0xd446c6411789ee 0x12427f84fb06be 0x18ec31e8a230f26 0x1fa408b86570c5e) (w 0x32545eb83db0202 0xf0447785730f52 0xddc2de852f029a 0x164088861509ea)))))) (q (q (q (q (q (w 0x1daa080c00501ee 0x3941814117800a 0x45c0808875000a 0x3de07b80590222) (w 0x45c080c6391205 0x60207bc20701ee 0x24ec3f883d50212 0x144c0768baf15c2)) (q (w 0x1408680f7099a 0x3b4508888c81db 0x14089877f020e 0x124002866481db) (w 0x370440f8321088e 0x3de00285730f52 0x1df400c84b103bd 0x66002876d19d6))) (q (q (w 0x1432b84bd05d5 0x86c03c8754820f 0xbaa03cc005054e 0x1406884b90c42) (w 0x148449d8c168213 0x33600280cc8237 0x334009871511e1 0x187c083411d9202)) (q (w 0x16f42c38c450c2e 0x1e02083c00503f6 0x41c08e4121822a 0x4741e98302820f) (w 0x2844083800b117e 0x106c43a4107823a 0x49e0028bb9024b 0x7ec0938c9511dd)))) (q (q (q (w 0x7ec5414127800a 0x49c46d8513000a 0x41c46780ed0f92 0x18e448041279202) (w 0x49e44681271206 0x46e00280d10235 0x1b3414c8c8302ad 0x1fcc2f587590e36)) (q (w 0x229c47a852f050e 0x46c3f4810100ea 0x1f2400588bf0b7a 0x240408388cf01da) (w 0x24044b78127111a 0x32ec1c6802081db 0x3b41d2800b0b7a 0x8608e8a111202))) (q (q (w 0x4404b84e318e1 0x3ec2c9879701fa 0x202c00281fb064a 0x74441440ed800a) (w 0x19dc1238139049a 0x3dc15e86990f3a 0xbe4076800b03f6 0xc9417640ed800a)) (q (w 0x3ee00281fb021a 0x44c3e440fd8f92 0x3407f84468203 0x12d42568849012e) (w 0x16406780050f2e 0x1d92006c0fd040e 0x1bbc23740cf800a 0xe8c69881771af2))))) (q (q (q (w 0x337a07fc1b91322 0x183a083c0050402 0x16dc0ba89f711fe 0x1004300839700b6) (w 0x3c4248847701a6 0x196c2ab869b05de 0x196c17780ff0c8e 0x25c05981b90042)) (q (w 0x4340678039020e 0x275c47787e9000a 0x1c1c3bd89730c2a 0x1e2445f87a50232) (w 0x12a42d9878b0f0a 0x16429783771872 0xf5201cc88d0042 0x15cc28a88fb199a))) (w 0x5b800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,53),(3,8701468188776658315394179276152852),(4,19949194611138482535448580),(5,1876169),(6,1117018611937624088),(7,9408870920112965058600),(8,14631420108),(9,2040039),(10,127008962724046),(11,1002837821979234539649605582877),(12,5172586446448594081951971669245977),(13,1148544912465666214),(14,140204377383065),(16,1876092),(17,140204713115831),(18,84634842762101855451463685),(19,10773132750418941878293),(21,1035937877672247337),(22,8338928241394971197627),(23,14161658060),(24,118211392716932),(25,14362001432),(26,136904566374472),(27,119860794826897),(28,5030604616277691586504062455439401),(29,140200686117036),(31,7416329789343385321605),(32,16711139430),(33,136901613223976),(34,20771337609743961784390301034488209425),(35,16980353230),(36,12483674284),(37,1148544912465666238),(40,77077544427642687789269033),(41,7139715221655244075063428449320988),(42,123708817023136),(43,4645221509601186605065140856848424),(44,15369576601),(45,8781690636508851314841),(46,140204377432257),(49,1261055727171215367),(50,15100780691),(51,110510717607976),(53,1144040762612105257),(54,16711950493),(56,1480779323962796200058800211902473),(57,7674633752568625430568),(59,689131017068421252),(60,1031420531667165224),(62,84121834545192),(63,125909249769678),(64,110510113611816),(65,4686022490508124348489),(66,79723788017704),(68,84121834528808),(69,905329638510837905),(70,1031441969324933161),(71,69520023849412203476451368),(72,5111781308203290050908617195102356),(73,1117003217700716560),(74,110511187370024),(75,9798992004),(77,7379382251952721133609),(78,140752589496480),(81,17114603677),(82,1765453937969848326),(84,1022576859644963047723443101718),(85,12013690932),(88,12953575596),(90,74961444497329386017726473),(91,139104865755337),(93,14967038156),(94,9408879921269470380189),(95,633902075390193923040501538961),(96,123315045764145496264917058),(98,3579091728798478155793),(101,80274080735272),(102,2039848),(103,86321730322579),(104,10537312308),(106,8043717261627418091656),(107,7674624743720103247912),(108,84627611602420354080899078),(109,15101255881),(110,68627115231418841376800101055399690265),(111,123708548292756),(112,119989097627472091896922116),(113,1148556458545889481),(114,127008962437172),(115,127008761323727),(116,8301741978034784763944),(117,139102650966164),(118,8449622213885586489384),(120,927829494705848465),(122,6789090951236795203600),(123,127008962699304),(125,15369183272),(126,136354810101784),(128,136352394280984),(129,1117019716550607063),(130,10000425012),(132,16979886237),(133,2039961),(134,10268876852),(135,8117369121137342062644),(136,139101643939912),(137,12953264180),(138,10000310324),(139,16980582553),(141,16980476061),(144,125908510875700),(146,1117018605293568040),(151,1153057857002258448),(152,10268893316),(156,69520023849412203543560232),(157,1035937878343417897),(158,136351724003460),(160,59243416400315122732539956),(164,968374534258720808),(165,140200551833772),(195,1139534414272954502),(199,8032705751221024314995693410861085),(202,14352044306644888641580),(208,136902620020800),(214,139101711376529),(215,986406527840714899),(228,1148539963723669556),(234,968389378672681031),(236,140202632290476),(238,436899197472710678),(239,38386002167939151762148302034351611929),(240,140202833731774),(243,140203236532264),(247,2251609936497299083896645445173292),(248,1823994134176776196),(249,95118829191208),(252,90718635196456),(253,125905154768936),(255,1031422182813761588),(256,125905155432500),(258,1026915284114505769),(267,140200686059680),(269,96218475716648),(270,14832746653),(271,100616522227752),(272,127005875298344),(273,127004801294376),(276,7674683292164526555269),(277,819750800901324841),(281,13154541620),(282,140750441922705),(285,101716034101288),(286,91820295004200),(287,139103523577929),(291,828759099600830504),(292,9150449853405433364521),(293,828759099600601128),(294,828759099466383400),(295,38085074311363111413989420),(298,16980386007),(300,38386973832963681350451225),(301,1139516820946296884),(302,140204712665279),(303,136901614051380),(305,2576135922632181341784726577864759),(310,138554371768461),(314,1396146124343336982),(317,123708817088660),(319,1216014784571498502),(320,33551602492314600683782188),(321,1148515222295814196),(322,9408970011955728621740),(324,9408879935012694573097),(328,923325895078477969),(329,123709152272436),(331,2535563670948496279326200072454190),(332,1441221704109383721),(339,11879702568),(341,990907380098187316),(344,1148544913472086056),(345,109411407282228),(346,14647012062339038109700),(349,12819292332),(350,12953460776),(351,11879456808),(353,4516380041379105864276142906669658923491246124),(357,1396149973036507155),(359,12282388532),(360,12550823988),(361,101167016476724),(369,1148513574035103796),(370,828760198978109492),(371,101167016345652),(372,136901614297140),(373,97867541938228),(374,101166076821556),(376,170428262178854),(380,106115287646248),(382,11007057972),(383,69820151992639304294129689),(386,100616924201000),(389,106115288719412),(390,101717106917416),(391,101717107744820),(395,140754468700334),(398,1842040974185340974),(402,101715093651496),(404,120960373170228),(407,3579091739247999762454),(409,101167352021044),(410,905329640255578152),(412,101167351889972),(416,71947041444919404058380947140167041046),(418,15237433991081979469849),(421,140203706269883),(422,932349587209011350),(438,37480611379034499618013212),(440,112713432015001),(460,17114833127),(470,8523413693776159088713),(477,1540282755445891091),(479,564563529583925776382690467982),(482,8523301065852458090536),(484,990898032773144724),(486,106115154288692),(494,15101075640),(504,124830113842981351662739478),(509,1148544912062472232),(511,9408879935014238224577),(514,101167016222772),(517,1116972981668618280),(524,77076695566629534834950196),(527,981871040161447976),(528,140204713033943),(530,140754602811564),(537,9150490364358582894632),(538,12483698728),(544,56221839806623085169639464),(545,193520556818509),(546,1117010915356762244),(550,56221839806624734437081128),(552,123709487816756),(553,138555108630557),(554,68916889231292178810249268),(555,14362132566),(557,8117504253867792375965),(563,1148524020133707828),(564,138555109376065),(566,77078245336349749439611014),(569,9150553444990539858052),(579,140200014716980),(594,136901412487222),(596,314474552489409746191140593681),(605,118208037281844),(614,15033639008),(626,1153027619761291316),(629,125357748543540),(630,115462210887732),(632,101167016419380),(633,120960708747316),(643,869295894293446696),(657,15369609380),(666,140754199715892),(668,1153061707440529568),(677,1540300897656692758),(681,846844687403910876642362712089),(692,9445746397716004708497),(698,15436906723),(700,309517049676330112222436532270),(703,118210989957172),(705,828757448319205416),(729,38388006882169101574660118),(730,38388006895679900658098201),(741,15033171992),(742,1040432680737505320),(743,76171108312835801694470319),(754,16644882473),(761,21103644608692608973194863281422131204),(762,101165607051316),(766,9445602264932789157928),(771,999917328266313860),(778,314467903397401870129397424169),(788,905324690909896839),(794,4095636594410358448172),(807,707149264204210309),(824,828760198239723585),(826,1585320400987480081),(827,125906430500916),(830,16980385945),(836,1819512527936405533),(837,983009018693486864887382687748),(850,1787965337157812228),(852,1769972931565568044),(854,101167016386612),(856,14765154356),(859,12349235252),(860,3318031),(861,3547409),(864,4686035998008270356542),(867,1261048030589820950),(869,3514649),(870,3547417),(871,3318043),(873,125909249400884),(875,252559716987521837668862312452),(877,3481897),(880,14794766178158820032578),(881,1783483730447679532),(883,1819512527466643500),(884,1842030525603495980),(889,11252991316006586122306),(890,1040453574143393927),(892,81922609283096),(894,14610298737421724516418),(899,3547447),(902,15237582613718174720022),(904,123709756219444),(909,3547457),(914,3449161),(921,101166076895284),(924,15237582629114357489719),(926,3449175),(930,10537312390),(941,3416421),(942,1026936177184374916),(944,14698127508),(950,140203236565127),(951,125907839983764),(958,127008962027560),(966,1139528916379344948),(969,136354073264332),(971,1031442522436575284),(973,8191223667918795579534),(976,950360687451996212),(980,127008962355252),(982,14093884498193632993367),(984,138546787024920),(985,120960373202996),(986,84672462872628),(988,136352864460841),(989,100615582810164),(1000,1148541615004549255),(1002,102815344263220),(1003,819740902477537334),(1005,138001058529332),(1008,140202162643145),(1015,77078319199902630703136940),(1017,8052730660229118212312928069328921),(1023,68916151104795462822035496),(1024,120407261946004),(1025,2398355975300804952081),(1027,423386195674996755),(1029,118211258556468),(1031,828750302635261975),(1033,14093884498193162969135),(1037,1445725305884565583),(1043,1148554259388358860),(1048,112713431982120),(1062,16711688244),(1065,1026930673116053545),(1068,12282208403),(1069,123709488177345),(1074,1441187619047596049),(1098,1720444883154198590),(1099,7563957791726800871560),(1100,983009019209995691254937231378),(1103,139102919516317),(1108,136349240836228),(1117,10330568524684251570193),(1125,1148547662855405744),(1134,16912449632),(1136,126459138613289),(1142,14905541226988472623148),(1150,1117002668414541833),(1155,124826276812127629019258942),(1161,1720444885033271358),(1166,3383639),(1167,3383607),(1171,4612235516962065334364),(1172,4612235513113774637133),(1173,1153061708313116883),(1176,13023973324872827199510),(1177,12655038443398636167190),(1179,1585335794821341201),(1185,3383679),(1197,136350247157824),(1201,17114833116),(1206,17114833145),(1209,3514721),(1223,2576175538225075449395465035399212),(1226,136349710721076),(1228,140754468831411),(1229,262470492037476332793191841836),(1244,1585320400316342301),(1257,314470321470415540720478142508),(1261,1017935026518900883),(1263,112713432014996),(1266,14899929238),(1270,71939609054679745840750600),(1271,2089209),(1272,1040449725517127830),(1276,8412152194057900466201),(1288,2072825),(1295,1441221704109449264),(1311,833265998501306502),(1312,8781663611061588770958),(1315,120957017759891),(1316,1040442027123286151),(1317,1148554258851373191),(1319,1261030437330010129),(1320,945824577910268267328631742508),(1327,17114554525),(1341,3449113),(1343,8781690634858846077128),(1346,16711606324),(1347,3579082725447514112020),(1348,1002816059322052934992117514246),(1350,3579091736498750930966),(1356,8781681617762845589669),(1358,125909249327237),(1361,15237402456538739040278),(1365,140754468700333),(1369,137454121574547),(1371,436896997912944662),(1375,16711950520),(1395,1720444885033402430),(1397,1035913684591624257),(1398,1135033560404377665),(1399,900805695770263617),(1400,1135017067729715265),(1405,136354877710377),(1406,136352864444457),(1411,136354408882380),(1412,139103456305349),(1414,14094708658021262041135),(1423,136354073288905),(1424,136353871487108),(1426,1720444882952527919),(1427,136349911851073),(1433,1261048029516038161),(1439,108312969494662),(1440,1148555359436914878),(1443,140203236311206),(1447,14093884496543492988990),(1449,9298167939327006572692),(1452,932341890627543180),(1460,17114833069),(1464,74961075566961964667256977),(1471,119688342092277903713206338),(1476,1035953271506206761),(1479,114362699792517),(1483,4686022494356415168604),(1486,140754603163823),(1488,1585320401457192977),(1490,905324690909896837),(1491,828750302635278483),(1497,828746454008995975),(1500,38387195238940657437827097),(1527,563003285842878486),(1538,127008761307337),(1556,1441187619047546897),(1558,14093884498192558989367),(1559,2040033),(1560,125909182554260),(1566,2040001),(1574,1261048029516054545),(1575,139102650998985),(1583,8302025731200729170068),(1607,1040435979809603719),(1616,119860794826885),(1626,1035911483957256216),(1638,130857387704455),(1651,38387453493357689371549721),(1653,140203236565190),(1655,900819987944882217),(1661,855785096552431751),(1662,14905446628856175190060),(1666,1720444885033271343),(1669,59243416400319521383055493),(1672,136354743509065),(1676,136354543149262),(1681,136349710737540),(1686,1116984526607818884),(1689,31133418946813199999688726),(1696,1040432131183337622),(1706,127007486189734),(1710,136352864460901),(1712,136354743263273),(1719,8818115691462561349724),(1722,1148544913740849359),(1724,936844940499099784),(1726,127001042673703),(1727,1144040757645844521),(1739,936859236700463239),(1759,1585335794821341257),(1768,38388006895679900456771609),(1769,842261101785809036),(1770,86321931657268),(1772,1035953273653952553),(1776,14647043593583743614985),(1777,9408879935014238273736),(1779,14093884496544365289527),(1785,123708548292741),(1788,1265581320789745743),(1795,1148541614937571529),(1799,1724948480633724969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16c3f483630041 0x442d288ef0bba 0x13340868c310e22 0x1402c88bf0072) (w 0x1f2407e800d111a 0xe605581ae801b 0x562a1853b0029 0x3600281010019)) (q (w 0x135a02dc31d0181 0x202c3cb8827088a 0x2ce0028033095a 0x34e00282011539) (w 0x348c45480cf16a5 0x11b421b861901a6 0x33ac3b682891bc6 0x191c2d288ef0ae6))) (q (q (w 0x22fc08682ef0042 0x1402c84c91206 0x3ec48180b3003a 0x342a006c7c9001a) (w 0x1e404b83df010a 0x1f540d980bf0092 0x140fd80d10976 0x2ac08282e4803b)) (q (w 0x1417c873280b3 0x21630f86d280f3 0x15e2059c0050241 0x29205fc8951b7e) (w 0xd84012829b0d52 0x1c6c35d8a1f06a6 0x10542c58de6804b 0xa401287290f16)))) (q (q (q (w 0x23f42428b330012 0xc08f801d0f4a 0x20c32d88f505de 0x22fc07b88ef0c62) (w 0x1fa4005800d0042 0x7447e4009800a 0x196c07b800b001a 0x340048154803b)) (q (w 0x2fa004c7e9003a 0x1b344a187591026 0x7631880830d86 0x1a6c00e83630011) (w 0xc32383a506ee 0x2c45f88f505de 0x8432d80f711de 0x1e6c04c400991b6))) (q (q (w 0x11341458b21160e 0x19dc1268257071e 0xbe415e8139048e 0x5341778009111a) (w 0x7ec291800b001a 0x1e4a004c00501ee 0x3c52f88a900ae 0x3443ea84350976)) (q (w 0x148c41384ad0fd2 0x841b1800503f6 0xaf404781d8801f 0x209c007888d05f2) (w 0x148c07b80091206 0x2600281fb05de 0x3b4007c3631119 0x11443f4802105de))))) (q (q (q (q (w 0x2600288cf0012 0x1d641ba8dbf052d 0x55436186cd1546 0x1fa40688761016a) (w 0xd4c47a82ef0006 0x22fc0918ab717de 0xd8c00ec00511b6 0x132400c88ef07ce)) (q (w 0x842da8903074a 0x2c45f800d0012 0x1402c401991b6 0x9346968246804b) (w 0xbe401282bd0cee 0xa6446800503f6 0x200405a40198032 0x2a8c0db86c302aa))) (q (q (w 0x14068812306ee 0x15c051890280af 0x22fc1f38057964e 0x3400580090042) (w 0x88c2cd40598032 0x15c1f182fd1152 0x23bc2b9877d000a 0x240fd802100b2)) (q (w 0x1400c800d0016 0x2c3dc80098052 0xacc01c80968033 0x152459086f509ba) (w 0x15cc256810301a6 0x233c00c88ef000a 0x13c200859c8033 0x124406a40298136)))) (q (q (q (w 0x223406287a50582 0xe609185b50a5e 0x9411982851531 0x92407381df08da) (w 0xffc3b68ceb0512 0x34c01480391206 0xbbc01087a90bba 0x242d288ef0ae6)) (q (w 0x1dbc3b08011117e 0x53400c84c90aae 0x14068800b001a 0x1b0c2e88738809f) (w 0xddc091815513da 0x16646bc822a80af 0xa653f8ccd0052 0x128401485dd01e1))) (q (q (w 0xddc40181b70f4a 0x344091814d05de 0x144481857301a6 0x23bc02788db0992) (w 0x2400680190b4a 0xa6002800b117e 0x182427785dd0021 0x2b416084a10ad2)) (q (w 0x1a640e68c5f032e 0x1ea40698029111a 0x242d288ef0ae6 0x30c428a800b117e) (w 0x14068804f11b6 0x13e31880568053 0x1e4a028c50105fd 0x12468c802f005a)))))) (q (q (q (q (q (w 0x24742a985df0bba 0x1ea42b986c3123e 0x1fa402888db002a 0x242d288ef0052) (w 0x3400c800b117e 0x4ba00ac0050042 0x1a640918015189a 0x1ea4058805111b6)) (q (w 0xa43f4804f111a 0x1d400c85a511de 0x34004800b117e 0x256c02a80050042) (w 0x236c03a804f111a 0x23bc01487e900a2 0x2c45f80090b4a 0x56010800d0032))) (q (q (w 0x92415987db08d9 0xffc3b68ceb0512 0x53417780151206 0x642d288ef0992) (w 0x2c45f8009001a 0x4343dd4009800a 0x24092400d800a 0x3440ff4015800a)) (q (w 0xc2c1ee4019800a 0x169400a4029800a 0x394477800b117e 0x26002800910ea) (w 0x1ecc25d80310439 0x2bc400ac005095a 0x54575402d8c8e 0x2c009802d0b4a)))) (q (q (q (w 0x8400480b3019a 0xbe0668008805b 0x24009808d1191 0x62016c02d005e) (w 0x1fa00cc005010a 0xb8c2128b9d0c2e 0x2433f8a5f0032 0x30f409d4019800a)) (q (w 0xbc004800b0026 0x97c07a402d805a 0xc600286150f7a 0x97c0e1880f0b65) (w 0x34401887c50f46 0x12a41bb80130306 0x2bba018c0050a5e 0x191c0188aed0c2a))) (q (q (w 0x1414940318026 0x1f142d287bc809f 0xc42e586930a6a 0x22018c0050026) (w 0x1b446b4035806a 0x374400980350b4a 0x24017800b0062 0xb61bb802d0042)) (q (w 0x2bb4018c5a515e1 0xbc0098647005a 0xb6004800b0042 0x8432380190061) (w 0xbc016800b00d6 0x2402080090026 0x2c6774019805a 0x4c00c886f005e))))) (q (q (q (q (w 0x213444340198012 0x2c01781a10b4a 0x1400c80090026 0x2c54280088017) (w 0x6cc20c4009800a 0x21c04b400b800a 0x14169401980f6 0xb600282e48043)) (q (w 0xc2a017c00505cd 0x141754031800a 0x14600282ec806b 0x41202ac00501a1) (w 0x1408a4057800a 0x1ae00280aa80b3 0xb3a036c00501f1 0x141684075800a))) (q (q (w 0x1fe002832880f7 0xcca041c0051329 0x1419c4085800a 0x2360028466810f) (w 0x12ea047c005090d 0x143ed4099800a 0x28e00284e48137 0x13aa052c00508a9)) (q (w 0x141b640ab800a 0x2ce00281c8815b 0x27e205fc00509d9 0x1427840d1800a) (w 0x356002840481a7 0x1ed2072c00509e5 0x142bf40e7800a 0x3d6002828281db)))) (q (q (q (w 0xb8a07bc0050555 0x142fa40f9800a 0x3f6002845081f7 0x1ac207fc0050d59) (w 0x1435b4101800a 0x41600281408207 0x1e32083c0050df1 0x143d04115800a)) (q (w 0x4860028a84823b 0x96a092c0050f61 0x141e64127800a 0x436002810c8253) (w 0xba2095c005061d 0x1412f412d800a 0x4ce0028dd4825f 0x10a09bc0050fa9))) (q (q (w 0x140894043800a 0x4e600283248227 0x7e209dc00505f1 0x14186413f800a) (w 0x50e00281f28283 0xc120a2c0050bf9 0x142c14147800a 0x5460028440829f)) (q (w 0x522013c005004d 0x140874149800a 0x16002880a821f 0x4cc0b3864f00ed) (w 0x4c45d3809680ef 0x2afa099c629174a 0x4ec1ee41538086 0x56e03d804882b3))))))) (q (q (q (q (q (q (w 0x181a0aecc050021 0x3b400a415f81da 0x4d458389e4802b 0xfa002c7c9000a) (w 0x6e409880af027e 0x4cc0b5814f0362 0xfe08680951062 0x57a002c0050065)) (q (w 0x3ac62780570176 0x187c59f80348067 0x149c2e885970dea 0x10545d08de707c6) (w 0x12b439487590f16 0x18d2057c4850796 0xcc23440bb969e 0x2ec5734015802a))) (q (q (w 0xb0c37340338c62 0x6cc07840bb9b7e 0xa6c08c87a513e2 0x1c1c4b980bb04ea) (w 0x984019878b0f12 0x23d42568a1f06a6 0x1fa402a8015117e 0xce477837706c6)) (q (w 0x55c04b801f00d9 0x149c35e8de10dea 0x2d3c6df86e10dfa 0x25cc1658895185a) (w 0x1c6448f894314f6 0x23bc01987130e2e 0xd8c3f480990b42 0x239447a84ad0c62)))) (q (q (q (w 0x241bb8015117e 0x55400082b48067 0x1a2403886e31512 0x1c1c36682cb161a) (w 0xddc1a88a1f04c2 0x156c2f982748003 0x26e407981850d12 0x1b64b98007002e)) (q (w 0x4404b8b090759 0x47c36b89f1003e 0xd0416582f10232 0x2b431b80af0e0e) (w 0x2d40d987a50536 0x148444f8115014a 0x12b40c180550132 0x23bc130890111ea))) (q (q (w 0x5445f88e50b42 0x1e22038c00906ee 0x287c383800100da 0x3cc077868a8003) (w 0x1c145bf86cb000e 0x26e43448b0d164a 0x43ac878b002e 0x23d450f80710fd2)) (q (w 0x60198015117e 0x26e4079868b031d 0x1052003c973000e 0x4642428ba103aa) (w 0xf2c0d981550f4a 0x227c08a80a5016a 0xb2c00387e90a42 0x247c3928a7b12e6))))) (q (q (q (q (w 0x438987170e32 0x5445f80331202 0x12b443a88f506ee 0x2400280d10006) (w 0x646d888d119e 0x1608180d5012d 0x1e02b8059012d 0x5602c813f0059)) (q (w 0x5404b8057010d 0x1f2406881410292 0x240008075001a 0xc1c10f80048003) (w 0x50403a81470576 0x236c00088ce800b 0x36065841e8003 0x324063806104fd))) (q (q (w 0xea40618154802f 0x24c438986c30aba 0xeba016c3770e1a 0x141a019c1b50162) (w 0x1a3c0a240618276 0x4fc028406d857a 0x40c083809700a3 0x20410d806080e3)) (q (w 0x21e0bf8b5280c3 0x1e40a182bd0065 0x25c02c80508067 0x50c030804880a3) (w 0x25c02a802f00f6 0x4ec07d8079027e 0xce09d803280b3 0x812028c10300a1)))) (q (q (q (w 0x2664010403d807a 0x1b405881430b8a 0x11ca010c13b0d1e 0x39a030c0ed0866) (w 0x2c840308057010e 0x167202bc4ad01da 0x1bd411185271ade 0x1442d088ef0806)) (q (w 0x140409d88e50c62 0x15c00488bf095a 0x240446d80330fd2 0x1f2446788db01a2) (w 0x8400480010226 0x236c3e480d10002 0x600480010226 0x32d43e14033819a))) (q (q (w 0x4c09780d100af 0x18ac00480330002 0x374c11440618002 0x6cc3a28097013e) (w 0x4c0308dd8810f 0x600480330002 0x25a019c1390f91 0x2ecc038406187ea)) (q (w 0x241c3a68ba10f4a 0x22341bb803f117e 0x4019852f021a 0x2ee4446403f8f92) (w 0x3fa01fc001007e 0x17340a7804900f6 0x1ec03e807080f7 0x1f24019803f11de)))))) (q (q (q (q (q (w 0x53c0ad80d2807f 0x118437940718b9a 0x157415084430a96 0x98413b89311266) (w 0x9646738377005a 0xc29788f5111a 0x401f812305de 0x50410f8cfa805b)) (q (w 0x2042fd824a807f 0x18f418b80510cae 0x404033407b8092 0x1ee03d82a70496) (w 0x1d400a813d0009 0x1601688750282 0xb64478bb911e1 0x812002c0cd0009))) (q (q (w 0x365c115803504a2 0x12bc1e7815c80fb 0x1fe03f84c70c3a 0x122c30f8b8f00f9) (w 0x11c6aa83f3180a 0x23bc03ec00900fe 0x2417788e50b46 0x131c2e2803c80ff)) (q (w 0x24290811b0212 0x239403f8afc807b 0xba03fc0090106 0x1fc43a80750256) (w 0x1409287c90106 0x14c44c86fc80ff 0xdcc37140538886 0x2254029409f86f2)))) (q (q (q (w 0x206c4a18a7b12e6 0xa6438987170e32 0x14bc40383510dc6 0x1fcc1af809f06be) (w 0x14e47a88a70a5e 0x14c3f480550079 0x1fc44680011202 0x33c03b403d800a)) (q (w 0x1e942d981c30232 0x1f2404184a906ee 0x14e29783630fd2 0x21d403a812b0ce1) (w 0x223400087c900a6 0x15ea029c03d000a 0x132c034861101b2 0x157422f81e50d4a))) (q (q (w 0xd437180630776 0x1d6c39e89731336 0x13e41a986490d9a 0x1e2c3c287870f12) (w 0x14bc49489130d82 0x1d32034c63106c2 0x274c4c7855b01ba 0x7c07040778a5e)) (q (w 0x118404b8063151a 0x29446478df908c6 0x229c3d6807711de 0x21d403a83611252) (w 0x14bc47283630b6a 0x23ba03fc0090c62 0x168c3d280971492 0x7c4060847f003e))))) (q (q (q (q (w 0x18c1dd855b0aba 0x1e24366873d12e6 0x216403f878b0f0e 0x23b437186e90d9e) (w 0x229c034836f06e6 0x21d403a836111ea 0xd8c3f480550b6a 0x24206852f11ca)) (q (w 0x18e7078d04803f 0x2394031801f15f9 0x223400480010a5e 0x7e01e800500a6) (w 0xf600481170f85 0x4c01e81171969 0x14e00f8005024a 0x12940098a110059))) (q (q (w 0x7c00080530242 0x4c0858056805b 0x14e00f80050012 0x2e5a02bc05b0d81) (w 0x1ba436780c100ee 0x117402b837311da 0x1d8449483610022 0x21bc0c1805513be)) (q (w 0xc3eb886d10e2 0x14bc03185b50c62 0x400981210012 0xae2da802a80af) (w 0xd8c3ee85a50fc9 0xac03a812d01a6 0x14000805300ae 0x2e24016801f0026)))) (q (q (q (w 0x2400f8013000a 0x7e0108900800b 0x22ec48081ad0f49 0x48c2f283f10d86) (w 0x8608987c90a5e 0x240434781270145 0x84015c8750062 0x860008005003e)) (q (w 0x1b0c11a836f0689 0x22fc06286c70f4a 0x48c29789010d1e 0x7c01581130f92) (w 0x7e00080050042 0x7ba010c1130f91 0x2e5c197833f06d6 0x14040ee89290d82))) (q (q (w 0x1d72015c6310a5e 0xb6069813f0c42 0x1fa403c805500b2 0x48c47a88e50056) (w 0x417780030042 0x24002813b003e 0x21d419a805080a7 0x15401640578276)) (q (w 0xb6004813b00f2 0x1b0404b836f007d 0x1fa403a8501002a 0x15c055802d10ea) (w 0x14297813b00a6 0xb6004801f0002 0x249a01fc0210009 0x14bc4948bef04c6)))))))) (q (q (q (q (q (q (w 0x14e17780030c62 0x23bc45d80a90d85 0xf2404580910f4a 0x1540da8123148e) (w 0x87422e805280af 0x16cc323805709ee 0x239401587e90a5e 0xbbc001812311ea)) (q (w 0x62c1a640538012 0x21c1df804d098e 0x2e45ac80390922 0x1e9416080f10522) (w 0x14c45f80ab018a 0x1fa40da80551002 0x23d4472836f0056 0xc01f81230b66))) (q (q (w 0x4002852f05de 0xae004802d003e 0x1b0419f836b0501 0x4a43f48501172e) (w 0x18c401588f510ea 0x141d2852f003e 0x60028c3d0002 0x332002c00911c9)) (q (w 0x4c46b88d50b46 0x446d80090002 0x461788e48003 0x224098401f8012) (w 0x4e40de816902de 0x37a015c10d0002 0x564000402d80aa 0xfe00381868073)))) (q (q (q (w 0x42ab825511b9 0x13450888ce809b 0x136000855711ba 0x124008817b0321) (w 0x28430285df0bba 0x1284074889704da 0x12600481cb057e 0x562029c0fd0001)) (q (w 0x223202bc85b15fa 0x40298057164e 0x4617801f009a 0x115c2d18152809b) (w 0x7c000804d119e 0xae01587c8809b 0x2411f80b7117d 0x291c205804880a7))) (q (q (w 0x6dc3618c4d0f4a 0xb445f80550a2a 0x35f457340498002 0x247c4a18aa305ee) (w 0x15c0248b2680af 0xb4593404991de 0x7c00085a1117e 0x1261bb81230092)) (q (w 0x402680531202 0x50443a813b111a 0x86c03d40578056 0x1a345558317007e) (w 0xfc11f88be807f 0x42ab88dd0a26 0x191c024403f8012 0x1340158057007e))))) (q (q (q (q (w 0xbc02a87e88057 0xac43a807506c6 0x2232015c057007e 0x292015c02b0072) (w 0x9a410240398c42 0x1540cb810f006a 0x19f4000403f8012 0x13c310803e8093)) (q (w 0xfe00081bd0a2a 0xfc3f48113001d 0x1f240158049024a 0x2401c80d2801f) (w 0x2c9c0db802d0a2a 0xe9412480531202 0x3c0a6802b0002 0xac04e8afc801f))) (q (q (w 0x22340e0801f0d32 0x11a2007c001001e 0xa4446802d016e 0x7c57e800f0002) (w 0x60008c2f0056 0xca007c0211119 0x47405f401f8086 0x2540b58d23027e)) (q (w 0x258a010c0830272 0x19e45b48425008e 0x240400089030053 0xb610e80e48057) (w 0x13045a9806b13b5 0xb45258007012e 0x36c07684ad0fc2 0x448188cf0c8e)))) (q (q (q (w 0xce1ba8864805b 0xac2c485750059 0xb60028d5d0012 0x3574010c0210f91) (w 0x1f440714039800a 0x19402a809704f6 0x11fc699403f9be6 0x11242bd40438a5a)) (q (w 0x1aec3ad8027002e 0x120c3ac874f150e 0x1ae436885b9126e 0x33f40ca899b0182) (w 0xdd41b083a7063a 0x48c2b880450086 0x35c03980f8802f 0x1e9404981b3006e))) (q (q (w 0x2fbc1a98a5f002e 0x14001803f11b6 0x240c47a802b0c8e 0xb443a80390246) (w 0x35740158b270002 0x26c5594017800a 0x212003c007012e 0x87c180814b0286)) (q (w 0x50403a8015000e 0x16242ba80171206 0x3da003c0090002 0x565a38d55043a) (w 0x12c400a823b0069 0x5e1fd805500d6 0x41421a826d1195 0x4fc1eb8ca1026e)))))) (q (q (q (q (q (w 0xfec00b8067012e 0x5200bc00900aa 0xf142588025047a 0x56000807107f6) (w 0x9603880890ffd 0x297c1cc80170029 0x171c6ba8010802b 0x29c01a826f0c3e)) (q (w 0x25c07c8435027e 0x26437a82b10696 0x176c02a855114be 0x12b4481800711de) (w 0x24045938001119e 0x240c46785db0842 0x5e000800711de 0x1f24086801f0049))) (q (q (w 0x2400388ef0042 0x240c0148452803f 0x7e000801f0fd2 0xa44808015164d) (w 0x4481800711de 0x3142938b40802b 0x27b43d2861706de 0xf8c05a800d0b2e)) (q (w 0x48c3f4801d14be 0x23bc2ed80291202 0x22fc4818875000e 0x7c2ab80170156) (w 0xd8c0008009002a 0x448180291202 0x1c0f388ee801b 0x400688db1206)))) (q (q (q (w 0x8841cf8300801b 0x1d40a0890311de 0x3340008007001a 0x360008902800f) (w 0x514040814f0075 0x4ec34282bd00a2 0x34003888d117e 0x5e12e806c802b)) (q (w 0x14200ec0091a21 0x1fbc129814302a2 0xaf400b801d11de 0x34003888d0276) (w 0x1e06680150012 0x43e6810b1205 0x49401e88e4801b 0x168c00340158012))) (q (q (w 0x23bc086807c802f 0x49400b87c90222 0x49200ac007002a 0x56006801512da) (w 0x173a002c0170009 0x365c017822b147e 0x301400d83f30c3e 0xdc42ed8b1f0022)) (q (w 0x1445f88ef0ec2 0x1c00480550c8e 0x46035802e800b 0x3a002c0050f91) (w 0x3400a8005164e 0x23c002c00d13de 0x64005400d801a 0x343e4400f893e))))) (q (q (q (q (w 0x35fa002c0050242 0x1c47489030026 0x342006c0090002 0x2a00ac0070012) (w 0x22ec0aa87a500be 0x266a005c0070246 0x24dc01983610cea 0x1c640918bef06a6)) (q (w 0x5e36687590d96 0x1e9407a801116e1 0x297c58f800b002e 0xa448088f500aa) (w 0xa44808b2713de 0xc0a683a50492 0x14006801513de 0x17457d4003800e))) (q (q (w 0x27bc4728003111a 0x21d40048007001a 0x236a001c00d13de 0xe006800313de) (w 0x8741e7849508b5 0x350402580bd01f2 0x2402005c39f00ea 0x2bea008c9ef0046)) (q (w 0x239452781190016 0x27bc42c800f0f4a 0x8e2005c009000e 0xd412781e504f2) (w 0x1c64614836106a6 0x2c36486cb0db6 0x3c3d2806f053e 0x1d4177805510b2)))) (q (q (q (w 0x444f788f5000a 0x2c9c0008007001a 0xc006801113de 0x2cc0ce8216800b) (w 0x27bc4468031011a 0xe0068003000a 0x1645f88530081 0x2400080070006)) (q (w 0x39c05f80608007 0x67c0cc892b1482 0x34640f085e10336 0x14e44f785451c0e) (w 0x14001800d0d06 0x60048001000e 0x4c00488e1000d 0x246b080068007))) (w 0x10006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h16 h28 h30 h44 h52 h58 h59 h60 h64 h79 h106 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,Z1810,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z177,Z4069,Z177,Z177⟩,(R u21 Z1144 21),Z2022,Z3297⟩,⟨⟨Z491,(R Z4165 u60 60),Z491,Z491⟩,(R Z1389 u123 123),Z2345,Z3574⟩,⟨(R Z669 u69 69),(R Z1577 u15 15),(R (R Z2588 u116 116) u122 122),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R Z1866 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,(R Z1205 u56 56),(R u120 Z2057 120),Z3319⟩,⟨Z521,Z1432,(R u106 Z2374 106),Z3645⟩,⟨(R u79 Z760 79),(R u79 Z1599 79),(R u52 Z2650 52),Z3909⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,Z1023,(R u37 Z1906 37),(R u121 Z3144 121)⟩,⟨⟨(R Z349 u69 69),Z4112,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1228 120),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3427⟩,⟨Z554,(R u30 (R u21 Z1452 21) 30),Z2416,Z3724⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120),Z3931⟩⟩,⟨⟨⟨Z146,Z4050,Z146,Z146⟩,(R u30 (R u21 Z1078 21) 30),(R u37 Z1961 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1316,Z2299,Z3519⟩,⟨Z605,(R u30 Z1515 30),Z2471,Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),Z1761,(R u120 Z2840 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,Z1814,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z181,Z4073,Z181,Z181⟩,(R u85 Z1166 85),Z2042,Z3302⟩,⟨(R u106 Z498 106),(R Z1393 u123 123),Z2359,Z3602⟩,⟨Z701,Z1583,Z2594,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R (R Z1870 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z291,(R Z4098 u60 60),Z291,Z291⟩,Z1216,(R u57 Z2080 57),Z3325⟩,⟨(R Z538 u15 15),Z1436,Z2383,Z3660⟩,⟨(R u79 Z773 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1038 u116 116),(R u37 Z1912 37),(R u30 Z3178 30)⟩,⟨⟨(R Z379 u16 16),Z4126,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1245 57),Z2170,Z3436⟩,⟨Z558,(R u85 Z1490 85),(R u79 Z2421 79),Z3749⟩,⟨Z817,(R u101 (R u65 Z1704 65) 101),Z2796,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3241⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1338 u122 122),(R u101 Z2311 101),Z3525⟩,⟨(R Z614 u108 108),(R u30 Z1519 30),Z2485,Z3825⟩,⟨Z897,Z1774,Z2850,(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u52 Z1828 52),(R u57 Z2926 57)⟩,⟨⟨Z185,Z4078,Z185,Z185⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3306⟩,⟨(R u106 Z503 106),Z1424,(R u106 Z2366 106),Z3613⟩,⟨(R Z720 u94 94),Z1588,(R Z2620 u59 59),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1891 101),(R u57 Z3106 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4102,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1220,(R u121 (R u106 Z2100 106) 121),Z3337⟩,⟨(R u79 Z543 79),Z1440,Z2390,Z3666⟩,⟨(R u79 Z804 79),(R Z1654 u94 94),(R u101 (R u85 Z2742 85) 101),Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R Z3205 u122 122)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u30 Z1503 30),(R u79 Z2427 79),Z3760⟩,⟨Z823,Z1750,Z2806,Z3942⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,Z1129,(R u101 Z1997 101),(R Z3260 u123 123)⟩,⟨⟨Z462,Z4152,Z462,Z462⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3547⟩,⟨(R (R Z639 u5 5) u15 15),Z1554,(R u57 Z2490 57),Z3854⟩,⟨Z906,Z1796,(R u120 Z2888 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,Z1848,(R u121 Z2940 121)⟩,⟨⟨Z189,Z4084,Z189,Z189⟩,Z1187,(R u120 Z2051 120),(R u120 Z3310 120)⟩,⟨Z512,Z1428,Z2370,Z3618⟩,⟨(R u79 Z753 79),(R u79 Z1595 79),(R (R Z2642 u116 116) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u101 Z1896 101),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z335 79),Z4107,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1224 120),(R u106 Z2148 106),Z3388⟩,⟨Z547,Z1444,Z2411,Z3716⟩,⟨(R u79 Z808 79),Z1659,Z2770,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R (R Z2220 u108 108) u123 123),Z3510⟩,⟨Z593,(R u30 Z1511 30),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,(R Z2829 u56 56),Z3946⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R u21 Z1140 21),Z2009,(R u120 Z3292 120)⟩,⟨⟨(R Z484 u42 42),Z4158,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1369,Z2332,Z3564⟩,⟨Z651,Z1562,(R u52 Z2554 52),Z3873⟩,⟨Z923,Z1800,(R u120 Z2899 120),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3991,(R u1 Z7 1),(R u1 Z7 1)⟩,Z930,Z1811,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z178,Z4070,Z178,Z178⟩,Z1154,Z2026,(R u120 Z3298 120)⟩,⟨⟨(R u106 Z492 106),(R Z4166 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1390 u123 123),(R Z2354 u42 42),Z3575⟩,⟨Z671,(R Z1579 u15 15),(R (R Z2589 u116 116) u122 122),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,(R Z1867 u116 116),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,Z1213,Z2059,Z3321⟩,⟨Z522,Z1433,Z2375,Z3647⟩,⟨(R u79 Z762 79),Z1601,(R u52 Z2651 52),Z3911⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4033,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u37 Z1907 37),(R u121 Z3150 121)⟩,⟨⟨Z372,Z4113,Z372,Z372⟩,Z1229,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3432⟩,⟨(R u79 Z555 79),(R u21 Z1458 21),(R u79 Z2417 79),Z3733⟩,⟨Z814,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z3932⟩⟩,⟨⟨⟨Z149,Z4051,Z149,Z149⟩,(R u30 (R u21 Z1085 21) 30),(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1328,(R u101 Z2304 101),Z3521⟩,⟨Z608,(R u30 Z1516 30),(R Z2482 u108 108),Z3820⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R u120 Z2841 120),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1817,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z182,Z4074,Z182,Z182⟩,(R u85 Z1167 85),(R u120 Z2043 120),Z3303⟩,⟨(R u106 Z500 106),Z1421,(R u106 Z2361 106),Z3608⟩,⟨Z706,(R u79 Z1585 79),(R u52 Z2600 52),Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z293,Z4099,Z293,Z293⟩,(R u120 Z1217 120),(R u57 Z2083 57),Z3327⟩,⟨(R u79 Z539 79),Z1437,Z2385,Z3661⟩,⟨(R u79 Z774 79),Z1637,(R u37 (R u21 Z2716 21) 37),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u116 116),(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z388,Z4127,Z388,Z388⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z562,(R u85 Z1493 85),(R u79 Z2424 79),Z3756⟩,⟨Z818,Z1712,Z2797,Z3938⟩⟩,⟨⟨⟨Z156,Z4056,Z156,Z156⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z3251⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2313 101),Z3540⟩,⟨(R Z615 u108 108),(R u30 Z1520 30),(R Z2486 u108 108),Z3830⟩,⟨Z898,Z1782,Z2851,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u52 Z1837 52),(R u57 Z2928 57)⟩,⟨⟨Z186,Z4079,Z186,Z186⟩,(R u85 Z1171 85),Z2048,(R u120 Z3307 120)⟩,⟨(R u106 Z504 106),Z1425,(R u106 Z2367 106),Z3614⟩,⟨(R Z721 u94 94),(R u79 Z1589 79),Z2636,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u52 Z996 52),(R u101 Z1892 101),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z331 79),Z4104,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1221 120),(R u121 Z2102 121),Z3339⟩,⟨(R u79 Z544 79),Z1441,Z2394,Z3668⟩,⟨(R u79 Z805 79),(R Z1655 u94 94),(R u101 (R u85 Z2745 85) 101),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,(R u121 Z1271 121),(R Z2196 u59 59),Z3500⟩,⟨(R (R Z589 u28 28) u44 44),(R u30 Z1504 30),(R u79 Z2428 79),Z3761⟩,⟨Z829,Z1751,Z2823,Z3943⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R Z3262 u123 123)⟩,⟨⟨Z470,Z4153,Z470,Z470⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3551⟩,⟨(R u79 Z645 79),Z1557,(R u121 Z2516 121),Z3861⟩,⟨Z920,Z1797,(R u120 Z2889 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4011 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,Z1851,(R u121 Z2941 121)⟩,⟨⟨Z191,Z4085,Z191,Z191⟩,Z1190,(R u120 Z2053 120),Z3313⟩,⟨Z515,Z1429,Z2371,Z3619⟩,⟨(R u79 Z756 79),(R u79 Z1596 79),(R (R Z2644 u116 116) u123 123),Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,(R u101 Z1898 101),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z343 79),Z4108,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1225,(R u106 Z2152 106),Z3399⟩,⟨Z548,Z1445,(R u79 Z2412 79),Z3718⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z1957,Z3211⟩,⟨⟨(R u65 Z434 65),(R Z4138 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,(R (R Z2221 u108 108) u123 123),Z3512⟩,⟨Z594,(R u30 Z1512 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1755 106),(R u120 Z2837 120),Z3948⟩⟩,⟨⟨⟨Z174,Z4065,Z174,Z174⟩,(R u21 Z1141 21),Z2011,Z3293⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1372,Z2333,Z3569⟩,⟨Z654,Z1566,(R Z2566 u58 58),Z3874⟩,⟨Z924,Z1801,(R u120 Z2900 120),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,Z932,Z1812,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z179,Z4071,Z179,Z179⟩,(R u85 Z1156 85),Z2029,(R u120 Z3299 120)⟩,⟨⟨(R u106 Z495 106),Z4167,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1391 u123 123),(R u106 Z2356 106),Z3578⟩,⟨(R u30 Z690 30),Z1580,(R (R Z2591 u116 116) u122 122),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,Z979,(R (R Z1868 u108 108) u116 116),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z289,Z4091,Z289,Z289⟩,Z1214,Z2064,Z3322⟩,⟨Z528,Z1434,Z2379,Z3654⟩,⟨(R u79 Z771 79),Z1606,(R u52 Z2657 52),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u37 Z1908 37),Z3155⟩,⟨⟨(R Z375 u16 16),Z4124,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1235,(R (R u106 Z2168 106) u122 122),Z3433⟩,⟨(R u79 Z556 79),(R u85 Z1487 85),(R u79 Z2418 79),Z3746⟩,⟨Z815,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z3933⟩⟩,⟨⟨⟨Z150,Z4052,Z150,Z150⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z3239⟩,⟨⟨(R u65 Z447 65),(R Z4145 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2307 101),Z3522⟩,⟨Z612,(R u30 Z1517 30),(R Z2483 u108 108),Z3821⟩,⟨Z883,Z1770,(R u120 Z2842 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,Z1818,(R u57 Z2924 57)⟩,⟨⟨Z183,(R Z4076 u60 60),Z183,Z183⟩,(R u85 Z1168 85),Z2044,(R u120 Z3304 120)⟩,⟨(R u106 Z501 106),Z1422,(R u106 Z2362 106),Z3610⟩,⟨(R Z718 u94 94),Z1586,Z2607,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u101 Z1889 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4100,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R u121 (R u106 Z2093 106) 121),Z3328⟩,⟨Z541,Z1438,Z2387,Z3663⟩,⟨(R u79 Z775 79),Z1639,(R u37 (R u21 Z2720 21) 37),Z3920⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u116 116),(R u101 Z1933 101),Z3187⟩,⟨⟨Z396,Z4128,Z396,Z396⟩,Z1256,(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z565,(R Z1496 u94 94),Z2425,Z3758⟩,⟨Z819,(R Z1734 u42 42),Z2798,Z3939⟩⟩,⟨⟨⟨Z157,Z4057,Z157,Z157⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R Z3258 u123 123)⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,(R (R Z1340 u94 94) u122 122),(R u101 Z2316 101),Z3545⟩,⟨(R Z616 u108 108),(R u30 Z1525 30),(R Z2487 u108 108),Z3835⟩,⟨Z903,Z1785,Z2858,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R Z1840 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z187,Z4080,Z187,Z187⟩,Z1180,(R u120 Z2049 120),(R u120 Z3308 120)⟩,⟨(R u106 Z505 106),Z1426,(R u106 Z2368 106),Z3615⟩,⟨(R Z722 u94 94),(R u79 Z1591 79),Z2639,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u52 Z1005 52),(R u101 Z1894 101),(R u57 Z3117 57)⟩,⟨⟨Z332,Z4105,Z332,Z332⟩,Z1222,(R u121 Z2106 121),Z3341⟩,⟨(R u79 Z545 79),Z1442,Z2399,Z3670⟩,⟨(R u79 Z806 79),(R Z1656 u94 94),(R u101 (R u85 Z2746 85) 101),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R u121 Z1274 121),(R (R Z2217 u108 108) u123 123),Z3501⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u30 Z1506 30),Z2429,Z3762⟩,⟨Z830,(R u106 Z1752 106),Z2824,Z3944⟩⟩,⟨⟨⟨Z161,(R Z4062 u60 60),Z161,Z161⟩,(R u21 Z1131 21),(R u101 Z1999 101),(R Z3263 u123 123)⟩,⟨⟨Z471,(R Z4156 u60 60),Z471,Z471⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3557⟩,⟨(R u79 Z647 79),Z1558,Z2537,Z3866⟩,⟨Z921,Z1798,(R u120 Z2893 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4012 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z1857,(R u121 Z2942 121)⟩,⟨⟨Z247,Z4086,Z247,Z247⟩,Z1193,(R u120 Z2054 120),Z3317⟩,⟨Z516,Z1430,(R u106 Z2372 106),Z3620⟩,⟨(R u79 Z757 79),Z1597,(R (R Z2645 u116 116) u123 123),Z3906⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z344 79),Z4109,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1226 120),(R u106 Z2161 106),Z3417⟩,⟨(R u79 Z550 79),Z1446,Z2413,Z3719⟩,⟨(R u79 Z810 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120),Z3928⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R Z2222 u123 123),Z3515⟩,⟨Z599,(R u30 Z1513 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1756 106),(R u120 Z2838 120),Z3949⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,(R u21 Z1142 21),Z2016,Z3294⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,Z1375,Z2343,Z3570⟩,⟨(R u79 Z656 79),Z1571,Z2577,Z3875⟩,⟨Z925,Z1808,(R u120 Z2901 120),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3993,(R u1 Z16 1),(R u1 Z16 1)⟩,Z933,Z1813,(R u120 Z2909 120)⟩,⟨⟨Z180,Z4072,Z180,Z180⟩,(R u85 Z1157 85),(R Z2034 u56 56),(R u120 Z3301 120)⟩,⟨Z496,(R Z1392 u123 123),Z2358,Z3579⟩,⟨Z698,(R u79 Z1582 79),(R (R Z2593 u116 116) u122 122),Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R (R Z1869 u108 108) u116 116),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z290,(R Z4097 u60 60),Z290,Z290⟩,(R u120 Z1215 120),(R u57 Z2076 57),Z3323⟩,⟨Z532,Z1435,Z2382,Z3656⟩,⟨(R u79 Z772 79),(R u30 Z1608 30),(R u52 Z2663 52),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u116 116),(R u37 Z1910 37),Z3158⟩,⟨⟨(R Z377 u16 16),Z4125,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u57 Z1239 57),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3434⟩,⟨(R u79 Z557 79),(R u85 Z1488 85),Z2420,Z3747⟩,⟨Z816,(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120),Z3935⟩⟩,⟨⟨⟨Z152,Z4053,Z152,Z152⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z3240⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1337 u94 94) u122 122),(R u101 Z2310 101),Z3524⟩,⟨(R Z613 u108 108),(R u30 Z1518 30),(R Z2484 u108 108),Z3823⟩,⟨Z894,Z1773,Z2849,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u52 Z1824 52),(R u57 Z2925 57)⟩,⟨⟨Z184,Z4077,Z184,Z184⟩,(R u85 Z1169 85),(R u120 Z2045 120),(R u120 Z3305 120)⟩,⟨Z502,Z1423,Z2365,Z3612⟩,⟨Z719,(R u79 Z1587 79),Z2613,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1890 101),Z3105⟩,⟨⟨(R Z297 u69 69),Z4101,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1219,(R u121 (R u106 Z2096 106) 121),Z3333⟩,⟨Z542,Z1439,Z2388,Z3665⟩,⟨(R u79 Z776 79),(R Z1653 u94 94),(R u101 (R u85 Z2736 85) 101),Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z3198⟩,⟨⟨Z400,(R Z4130 u60 60),Z400,Z400⟩,(R u121 Z1265 121),(R (R Z2194 u44 44) u59 59),Z3447⟩,⟨(R (R Z586 u16 16) u28 28),(R u30 Z1501 30),(R u79 Z2426 79),Z3759⟩,⟨Z822,(R u106 Z1749 106),Z2804,Z3941⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R Z1128 u94 94),(R u101 Z1996 101),(R Z3259 u123 123)⟩,⟨⟨Z460,(R Z4151 u60 60),Z460,Z460⟩,Z1341,(R u101 Z2317 101),Z3546⟩,⟨(R Z617 u108 108),Z1553,Z2488,Z3840⟩,⟨Z904,Z1788,(R u120 Z2887 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,Z1845,(R u121 Z2939 121)⟩,⟨⟨Z188,Z4083,Z188,Z188⟩,Z1182,Z2050,Z3309⟩,⟨Z506,Z1427,Z2369,Z3616⟩,⟨(R Z723 u94 94),Z1592,(R (R Z2641 u116 116) u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u52 Z1008 52),(R u101 Z1895 101),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z334 79),Z4106,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1223 120),(R u121 Z2109 121),Z3384⟩,⟨Z546,Z1443,Z2409,Z3689⟩,⟨(R u79 Z807 79),(R Z1658 u94 94),Z2753,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u121 Z1277 121),(R (R Z2219 u108 108) u123 123),Z3505⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u30 Z1507 30),Z2435,Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1753 106),Z2826,Z3945⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,(R u21 Z1133 21),(R u101 Z2000 101),Z3291⟩,⟨⟨Z473,(R Z4157 u60 60),Z473,Z473⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3563⟩,⟨(R u79 Z648 79),Z1560,Z2541,Z3868⟩,⟨Z922,Z1799,(R u120 Z2894 120),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4013,Z35,Z35⟩,Z970,(R (R Z1865 u108 108) u116 116),(R u121 Z2943 121)⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,Z1199,(R u120 Z2056 120),Z3318⟩,⟨Z520,Z1431,(R u106 Z2373 106),Z3641⟩,⟨(R u79 Z758 79),(R u79 Z1598 79),(R Z2646 u123 123),Z3908⟩⟩,⟨⟨⟨Z87,(R Z4031 u60 60),Z87,Z87⟩,Z1020,Z1905,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z346 79),(R Z4111 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1227 120),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3418⟩,⟨(R u79 Z551 79),(R u30 (R u21 Z1449 21) 30),(R u79 Z2415 79),Z3722⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1677 1) 37),(R u120 Z2791 120),Z3930⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1076,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3517⟩,⟨Z603,(R u30 Z1514 30),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3784⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1758 106),(R u120 Z2839 120),Z3951⟩⟩,⟨⟨⟨Z176,Z4067,Z176,Z176⟩,(R u21 Z1143 21),Z2020,(R u120 Z3295 120)⟩,⟨⟨(R u106 Z489 106),Z4161,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1384,Z2344,Z3572⟩,⟨(R u79 Z657 79),(R Z1574 u15 15),Z2586,Z3876⟩,⟨Z927,Z1809,(R u120 Z2905 120),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
