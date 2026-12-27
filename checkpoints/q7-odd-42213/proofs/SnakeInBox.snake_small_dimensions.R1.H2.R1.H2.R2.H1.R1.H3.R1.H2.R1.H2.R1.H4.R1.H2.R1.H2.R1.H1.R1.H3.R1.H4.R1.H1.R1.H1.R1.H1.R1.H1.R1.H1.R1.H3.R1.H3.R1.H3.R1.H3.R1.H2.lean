import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2753630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 101716705222823) (lf 15637995717) (lf 8781695141208057757862)) (node (node (lf 112710479126669) (lf 14227767363) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 8781650092566125265038) (lf 130857723101360)) (node (lf 163848) (lf 8254890043) (lf 8255168603) (lf 9335178535360133824700)) (node (lf 105563922071696) (lf 140200686117051) (lf 8523604055) (lf 3342661))) (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 876623) (lf 1908965)) (node (node (lf 2951695242168969052168) (lf 17046683715) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751766697) (lf 15101206673) (lf 2023651)) (node (lf 33537051025429) (lf 35738221977645) (lf 53332555767885) (lf 3187075)) (node (lf 55528894341157) (lf 106115691323553) (lf 53332622934048) (lf 3342673))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 5436448781) (lf 13429788191944845393964)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 46734814781461) (lf 17114783975)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 139103053766869) (lf 3227925)) (node (lf 8412526040113556504708) (lf 1728707) (lf 1876069) (lf 3285391))) (node (node (node (lf 2751537159) (lf 126455917625396) (lf 2751537159) (lf 2751537159)) (lf 8707709976289488437388) (lf 5436465223) (lf 16040911055)) (node (node (lf 99516339626131) (lf 16912449643) (lf 99516339626131) (lf 99516339626131)) (lf 9002839869819446395028) (lf 51682885648454) (lf 9372081034554964132026)) (node (lf 6509830161) (lf 1564735) (lf 9298154428528259072156) (lf 3309867)) (node (lf 1384489) (lf 1630279) (lf 9003074083391570215076) (lf 123154966773776)))) (node (node (node (node (lf 548871) (lf 15771861020) (lf 548871) (lf 548871)) (lf 101716168319113) (lf 127557309087940) (lf 1908841)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 15101206735) (lf 1007699)) (node (lf 3959660571) (lf 12685107355) (lf 16846135515) (lf 69826438225983)) (node (lf 417827) (lf 1581121) (lf 123710025162959) (lf 3293511))) (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 1679555) (lf 893035)) (node (node (lf 7674638247921714299016) (lf 125358553464916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 5704933395) (lf 2056403)) (node (lf 51131384602653) (lf 68723839311917) (lf 53332555702301) (lf 3260675)) (node (lf 88255274414894044026257412) (lf 869299194305118384) (lf 123710025113761) (lf 3293533))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 14027432133) (lf 16980484301)) (node (node (lf 29139004465171) (lf 15772418144) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 46734747664404) (lf 8523849851)) (node (lf 34087008157710) (lf 106115557138589) (lf 139103322218709) (lf 3293467)) (node (lf 2751782919) (lf 46734412128261) (lf 59930430971973) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 139650057355316) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 7449731143) (lf 16040714415)) (node (node (lf 117108525670533) (lf 139654889193596) (lf 117108525670533) (lf 117108525670533)) (lf 507954) (lf 122609976533143) (lf 68726792364093)) (node (lf 6509830173) (lf 4362592303) (lf 6510338139) (lf 3309873)) (node (lf 26940786663433) (lf 12027664488512300269574) (lf 57731273252903) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 127557309087880) (lf 7047258153)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 11215908654132681343016) (lf 14027448465) (lf 679987)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 16846119067) (lf 69826371108926)) (node (lf 1466531) (lf 35738289143856) (lf 140202699579599) (lf 3244363))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 1925327) (lf 1941739)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 14698586323) (lf 1728691)) (node (lf 3394345040695296950284) (lf 68723570810909) (lf 68725718556701) (lf 3178761)) (node (lf 125906229469349) (lf 869298094524989600) (lf 1013431976714698912) (lf 3228009))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14832738501) (lf 139104127590573)) (node (node (lf 5704491029) (lf 15301697636) (lf 5704491029) (lf 5704491029)) (lf 29140413874196) (lf 1098999269653364932) (lf 8523833403)) (node (lf 1318945) (lf 139101174472861) (lf 139103322218653) (lf 3309861)) (node (lf 6912532487) (lf 14295867589) (lf 468429893160960036) (lf 10939924496))) (node (node (node (lf 11342520453) (lf 117660629778496) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 4058707078566841466894) (lf 9372022478413690945710)) (node (lf 954848892909928580) (lf 105565532881064) (lf 1108007568553951382) (lf 563017030879117372)) (node (lf 4362346513) (lf 69823350956079) (lf 69825498701903) (lf 3244349)) (node (lf 57727649128457) (lf 13893165191) (lf 495453140528414758) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 745549) (lf 128108608659625)) (node (node (lf 44531361898505) (lf 1597547) (lf 44531361898505) (lf 44531361898505)) (lf 11879702697) (lf 123709085556881) (lf 2007267)) (node (lf 119859250954395) (lf 68723839311931) (lf 68725987057755) (lf 1148555359906676926)) (node (lf 55528357437477) (lf 35738154827808) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 1679437) (lf 1941613)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14698569875) (lf 16980549813)) (node (lf 121506572230805) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3326221)) (node (lf 6641602578041397330052) (lf 680003) (lf 6913040483) (lf 3309933))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14832738445) (lf 69826438291503)) (node (node (lf 29139004465157) (lf 15435915366) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 270353) (lf 139100905906333) (lf 139103053652125) (lf 3162411)) (node (lf 127004935774343) (lf 15369543813) (lf 9003074085041039229124) (lf 9664225296))) (node (node (node (lf 9887797121270329483268) (lf 12885778496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 14966972615) (lf 15906513073)) (node (lf 14362534022) (lf 1531963) (lf 1794139) (lf 1139548161054703836)) (node (lf 106113677893777) (lf 8523341883) (lf 6376087639) (lf 3178821)) (node (lf 468400752277356552) (lf 127008023109831) (lf 131407143526599) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 128104984289447) (lf 13356277897) (lf 9076843046387410583718)) (node (node (lf 112711552966797) (lf 14228676692) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 1712209) (lf 130857454665904)) (node (lf 262152) (lf 4228341787) (lf 4501428942933745877018) (lf 1139544861982818492)) (node (lf 123156108116112) (lf 140200686117039) (lf 8523604047) (lf 3162439))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 876591) (lf 745539) (lf 15638241449)) (node (node (lf 88520417992841) (lf 17047249022) (lf 88520417992841) (lf 88520417992841)) (lf 11879686313) (lf 1728595) (lf 2023635)) (node (lf 51131384569883) (lf 35738221977629) (lf 68725987057749) (lf 3195139)) (node (lf 55528894275589) (lf 106115557171377) (lf 53332622835744) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 6241755205) (lf 16980484325)) (node (node (lf 1946329107) (lf 125359358771296) (lf 1946329107) (lf 1946329107)) (lf 12550824083) (lf 51132995510293) (lf 17114783959)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 121510733455517) (lf 3277077)) (node (lf 1368103) (lf 1859779) (lf 59930162520133) (lf 3309935))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 6376005711) (lf 16040911023)) (node (node (lf 117108525670547) (lf 16913358972) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 6308946002) (lf 2072701)) (node (lf 6510092321) (lf 4362592315) (lf 1826911) (lf 3326251)) (node (lf 26940786663461) (lf 56630687948871) (lf 9003074085041038983332) (lf 125353990062096)))) (node (node (node (node (lf 548883) (lf 138548935098396) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 114362498449544) (lf 7047274597)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 35737416605737) (lf 1712335) (lf 1007667)) (node (lf 6107144219) (lf 12819325083) (lf 14832853147) (lf 69827176546398)) (node (lf 811043) (lf 35738356162593) (lf 140202833862871) (lf 3342663))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1925325) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460905) (lf 6107619411) (lf 2056371)) (node (lf 51129237020685) (lf 68723839311901) (lf 68725987057693) (lf 3293443)) (node (lf 99517413531813) (lf 869299194305118368) (lf 123709958095056) (lf 3318163))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14832771277) (lf 16980484269)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 50583239688212) (lf 8389615707)) (node (lf 51679194202126) (lf 139101174472885) (lf 123709890928797) (lf 3178789)) (node (lf 6912548903) (lf 55531042021381) (lf 59930162274341) (lf 3219847))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 5302181903) (lf 140203773452495)) (node (lf 117110136348821) (lf 409638) (lf 135804653068439) (lf 68727664902236)) (node (lf 35736342732817) (lf 532543) (lf 53332690001999) (lf 3326257)) (node (lf 57727649128487) (lf 12027736546106338197510) (lf 56631493189671) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 127557309071496) (lf 1621353597059760168)) (node (node (lf 113811198713999) (lf 15436636262) (lf 113811198713999) (lf 113811198713999)) (lf 11215841098488869093392) (lf 15101206733) (lf 67076786634802)) (node (lf 120409073885339) (lf 1548349) (lf 9224371956933029675162) (lf 1148555360443678942)) (node (lf 1859747) (lf 35738289143840) (lf 1008928926708973774) (lf 3260747))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 1794243) (lf 1958123)) (node (node (lf 369322658980069395) (lf 139652204838996) (lf 369322658980069395) (lf 369322658980069395)) (lf 1466419) (lf 14295916691) (lf 9224480056518695862450)) (node (lf 3394471143134332141580) (lf 68723570745373) (lf 68725718491165) (lf 3211529)) (node (lf 99517413499013) (lf 1597507) (lf 123709957996704) (lf 3342697))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 3556941829) (lf 15772450916) (lf 3556941829) (lf 3556941829)) (lf 32988905898004) (lf 990909030104334484) (lf 114248139091603012690067514)) (node (lf 270365) (lf 103915996946589) (lf 139103053717709) (lf 3326245)) (node (lf 88859811084653856798556166) (lf 15369609413) (lf 486444291670442020) (lf 92368640737296))) (node (node (node (lf 11342585993) (lf 123158187999296) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 14027448519) (lf 16040960233)) (node (lf 954862087049461892) (lf 12886417588) (lf 1108003719927611542) (lf 68726725247036)) (node (lf 6509830161) (lf 8523358271) (lf 6510338127) (lf 3277117)) (node (lf 468400752277372964) (lf 15503909063) (lf 4058752127208773959718) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 483373) (lf 876621) (lf 1908967)) (node (node (lf 44531361882121) (lf 1925315) (lf 44531361882121) (lf 44531361882121)) (lf 106114751783057) (lf 1843409) (lf 2007251)) (node (lf 981886983818403986) (lf 33539064504349) (lf 53332555816989) (lf 1148553160883421374)) (node (lf 29139809902597) (lf 106115691421857) (lf 53332690051105) (lf 3211601))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 5436448837) (lf 68726792429645)) (node (node (lf 12013723795) (lf 14362173526) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 1744981) (lf 16443547861)) (node (lf 103914654638229) (lf 106115557187765) (lf 123709890978005) (lf 3211535)) (node (lf 8412526040113757855906) (lf 811075) (lf 106993846205060452603936802) (lf 3342701))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 6936804533563976614036) (lf 1098999269653250196) (lf 17114816731)) (node (lf 532513) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3195179)) (node (lf 127005338427527) (lf 125908377247941) (lf 9003074085041039229092) (lf 13087408144))) (node (node (node (lf 9887797121271134789636) (lf 15772155968) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226791) (lf 16040714439) (lf 130857723298000)) (node (lf 2214764553) (lf 4228358203) (lf 6376104027) (lf 1139548161054703804)) (node (lf 123705863938193) (lf 516143) (lf 8523604059) (lf 3195205)) (node (lf 97318121824421) (lf 118211393151111) (lf 135805189808295) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 126454307012636) (lf 548869) (lf 548869)) (lf 101716705222821) (lf 14027382921) (lf 9076870068535266164902)) (node (node (lf 918820095555379332) (lf 14362001475) (lf 918820095555379332) (lf 918820095555379332)) (lf 1450033) (lf 53331750395921) (lf 129757943038128)) (node (lf 2147647496) (lf 8254906427) (lf 14967087323) (lf 2089087)) (node (lf 303139) (lf 105565935583406) (lf 123710025195735) (lf 3211591))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 12175328519692063703106) (lf 15638241449)) (node (node (lf 97317584773257) (lf 117661971955796) (lf 97317584773257) (lf 97317584773257)) (lf 106114751766673) (lf 5839167571) (lf 2023603)) (node (lf 33537319477269) (lf 68723839311925) (lf 53332555767837) (lf 3227907)) (node (lf 88253503491431971867082756) (lf 106115557171361) (lf 53332488618016) (lf 3244381))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 7315497029) (lf 15906676941)) (node (node (lf 3556941843) (lf 126458870415456) (lf 3556941843) (lf 3556941843)) (lf 837768498751226002) (lf 50583239802948) (lf 16577781975)) (node (lf 6375858209) (lf 139100906021021) (lf 139103053766813) (lf 3293461)) (node (lf 3154452519) (lf 1613893) (lf 59930162520101) (lf 3342703))) (node (node (node (lf 2751602697) (lf 15772057652) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 7449747535) (lf 17114718415)) (node (node (lf 117110136283283) (lf 17046683755) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424645268) (lf 5839142982) (lf 68727732019293)) (node (lf 2214830097) (lf 4362592315) (lf 53332690034775) (lf 3178801)) (node (lf 22542605918217) (lf 47834057990151) (lf 1892455) (lf 126453501706256)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160329) (lf 1044949476048404616) (lf 57731273498665)) (node (node (lf 9961593105863934074886) (lf 15301640259) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605713) (lf 15101206735) (lf 811091)) (node (lf 10404369013426366930962) (lf 12550824091) (lf 14967070875) (lf 69827176546366)) (node (lf 1351843) (lf 35738221944865) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 1695939) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 5839151123) (lf 1859795)) (node (lf 51131384569877) (lf 33538661785629) (lf 68725718556749) (lf 3326211)) (node (lf 125905692598437) (lf 869299194305052832) (lf 1013431976714698912) (lf 3342691))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 15906513101) (lf 15906480301)) (node (node (lf 1946329093) (lf 139653010145376) (lf 1946329093) (lf 1946329093)) (lf 32988906012708) (lf 134705007206597) (lf 8389615675)) (node (lf 51681207517210) (lf 106115557073053) (lf 139103322218701) (lf 3227941)) (node (lf 56627600613383) (lf 11953868503918561476612) (lf 486445941139456068) (lf 3342715))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 7449862223) (lf 140203773452463)) (node (lf 117110136283269) (lf 507942) (lf 1108007568553951430) (lf 68727664902204)) (node (lf 53328528777233) (lf 8523358271) (lf 69825498701911) (lf 3178813)) (node (lf 26940786647049) (lf 14430101703) (lf 61029808136231) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 647245) (lf 15638257893)) (node (node (lf 113261375774854) (lf 876611) (lf 113261375774854) (lf 113261375774854)) (lf 11215908654132681342992) (lf 1712333) (lf 2023669)) (node (lf 102265051635858) (lf 35738222026805) (lf 1810525) (lf 1148555360443678910)) (node (lf 1351717) (lf 292768064666468384) (lf 1144036915530088654) (lf 3293515))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1925339) (lf 1925347)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 434227) (lf 14698602707) (lf 16980549861)) (node (lf 86322065875085) (lf 95507501207548606221221916) (lf 105180088500219139439820828) (lf 3326217)) (node (lf 125906229502117) (lf 565315) (lf 123709823778976) (lf 3178861))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 13758931085) (lf 1957999)) (node (node (lf 5704425477) (lf 138553766936676) (lf 5704425477) (lf 5704425477)) (lf 103916265447589) (lf 1098999269653364884) (lf 17114833147)) (node (lf 4362346525) (lf 139100905971885) (lf 121510330736797) (lf 3211559)) (node (lf 96218610196615) (lf 15369674949) (lf 486445941139210276) (lf 98965710602256))) (node (node (node (lf 756683911430455428) (lf 125357211287616) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 14966989007) (lf 16040960209)) (node (lf 10134634630) (lf 12416614568) (lf 1108007568553853078) (lf 139105067049149)) (node (lf 6510092321) (lf 516155) (lf 8523620447) (lf 3326269)) (node (lf 468396903785332744) (lf 14430036103) (lf 468430992672604198) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 14227767331) (lf 1335443) (lf 1335443)) (lf 876589) (lf 647235) (lf 15638257833)) (node (node (lf 44533509398537) (lf 16912449603) (lf 44533509398537) (lf 44533509398537)) (lf 12953460911) (lf 15101206673) (lf 2007219)) (node (lf 119859250946194) (lf 68723570860085) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 55528894308389) (lf 106115691389105) (lf 53332622934096) (lf 3244369))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 6241787981) (lf 68726792429613)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 417811) (lf 51132995625029) (lf 16443547829)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 139103322218715) (lf 3244303)) (node (lf 8412490009117514285188) (lf 1614019) (lf 15504023779) (lf 3211631))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 8707854109071898083468) (lf 13503584176538449985582)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 9002857885867424759972) (lf 1761367) (lf 17114816699)) (node (lf 794657) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3244331)) (node (lf 783718705347707014) (lf 125908377182341) (lf 8707908163813707907236) (lf 116557896908816))) (node (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 16040845519) (lf 130857723297968)) (node (lf 2147647496) (lf 4094124083) (lf 8255152219) (lf 1139548161054572732)) (node (lf 123708011454621) (lf 8523341871) (lf 69825364418639) (lf 3227973)) (node (lf 101716168335525) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 116558702215196))))) (node (node (node (node (node (lf 155655) (lf 10469859356) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 14027366537) (lf 9076870067985174806694)) (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 1513254010252525584) (lf 1007715)) (node (lf 1269787) (lf 12819341499) (lf 14832853203) (lf 69827243532351)) (node (lf 319523) (lf 139650796044462) (lf 140202833862875) (lf 3227975))) (node (node (node (lf 2483101701) (lf 15301640227) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 1695949) (lf 1908905)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 6107603027) (lf 2056419)) (node (lf 51129505521685) (lf 35738221912093) (lf 68725987057741) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 123710025212065) (lf 3277149))) (node (node (node (lf 2617319431) (lf 125355600674856) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 7315628109) (lf 15906676909)) (node (node (lf 5704425491) (lf 15033262176) (lf 5704425491) (lf 5704425491)) (lf 1482805) (lf 50583239802900) (lf 2056315)) (node (lf 6375858203) (lf 106115557138605) (lf 123709890928845) (lf 3277083)) (node (lf 56628003282983) (lf 55531042086981) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 138550545711156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 6375989319) (lf 17114718383)) (node (node (lf 99516339626117) (lf 17047576702) (lf 99516339626117) (lf 99516339626117)) (lf 4161159206) (lf 6308945990) (lf 68727731888189)) (node (lf 4362346525) (lf 69823350956091) (lf 69825498701915) (lf 3211569)) (node (lf 57727112241189) (lf 56630687883271) (lf 61029942616135) (lf 9664552976)))) (node (node (node (node (lf 1106053) (lf 11275624488) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 127556637982856) (lf 7047274537)) (node (node (lf 96216999387271) (lf 15302418532) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 123709085573265) (lf 811059)) (node (lf 102814874558611) (lf 16845856923) (lf 14698569883) (lf 69827176415294)) (node (lf 1368227) (lf 292768064666468384) (lf 140202699612375) (lf 3195211))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1794255) (lf 1007723)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 14430150867) (lf 1859763)) (node (lf 2213753419977885646860) (lf 68723570810925) (lf 51132995575837) (lf 3350935)) (node (lf 99517145063557) (lf 869299194036617376) (lf 123709958095008) (lf 3211625))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 3984766962290204639244) (lf 14027432077) (lf 139104127590605)) (node (node (lf 3557007381) (lf 126459138850916) (lf 3557007381) (lf 3557007381)) (lf 32988906012692) (lf 121510330671253) (lf 8523833435)) (node (lf 51681207517198) (lf 139101174472877) (lf 123709890863261) (lf 3260709)) (node (lf 6912598055) (lf 11953940561512599404548) (lf 486445941139456036) (lf 85771570872336))) (node (node (node (lf 9731907717) (lf 116561118134336) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 7449731087) (lf 131407143362735)) (node (lf 810733704834072708) (lf 106115288703145) (lf 999917328870719638) (lf 68727664771132)) (node (lf 53330676293661) (lf 4362592303) (lf 6510338135) (lf 3195197)) (node (lf 57727649128485) (lf 15503843527) (lf 495453140528414790) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 630851) (lf 15638257893)) (node (node (lf 26939175854089) (lf 1925187) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783081) (lf 15101206733) (lf 2056437)) (node (lf 119857237680274) (lf 35738222026781) (lf 53332555817045) (lf 1148555360443547838)) (node (lf 29140078370853) (lf 35738289045536) (lf 1843297) (lf 3342667))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14430134419) (lf 16980549845)) (node (lf 103914386186389) (lf 95509714830349899919622172) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 125906229436549) (lf 581699) (lf 1859683) (lf 3195245))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 15906611405) (lf 69826438291535)) (node (node (lf 5704687637) (lf 139653278580836) (lf 5704687637) (lf 5704687637)) (lf 101716973625493) (lf 1098995421161226388) (lf 16980599003)) (node (lf 6509830173) (lf 139100905971869) (lf 139103053717661) (lf 3309863)) (node (lf 127005338443943) (lf 14295801989) (lf 130307766132933) (lf 105562780467216))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 16040730831) (lf 16040960177)) (node (lf 14362534034) (lf 12886417576) (lf 9076798001593970114710) (lf 139104127525053)) (node (lf 53330676293649) (lf 8523341883) (lf 69825364451415) (lf 3350935)) (node (lf 468400752277372936) (lf 15503777927) (lf 495453140528185382) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (lf 385059) (lf 745551) (lf 15638257833)) (node (node (lf 2951695233922430500872) (lf 16913031292) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702673) (lf 1712273) (lf 2056439)) (node (lf 1286173) (lf 68723570860061) (lf 68725718605853) (lf 3162371)) (node (lf 55528088969221) (lf 106115691389089) (lf 436900847076114464) (lf 3293521))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 51132995624981) (lf 16443416757)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 123709890977949) (lf 3195157)) (node (lf 8412526037914533249156) (lf 1630403) (lf 8634112179769926238370) (lf 3244399))) (node (node (node (lf 1140924423) (lf 125356405981236) (lf 1140924423) (lf 1140924423)) (lf 15906218125) (lf 1695823) (lf 17114718439)) (node (node (lf 83418980840616371454885892) (lf 139653412798566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9002857885867424759956) (lf 52232641470535) (lf 16846119099)) (node (lf 4362346513) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3260715)) (node (lf 1035923583015338118) (lf 8412670172895966150788) (lf 9003056068993060733092) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 14966972559) (lf 1071986469257216176)) (node (lf 262164) (lf 4094124059) (lf 6376087635) (lf 1139548160517701820)) (node (lf 123708011454609) (lf 1040447) (lf 6376054863) (lf 3293509)) (node (lf 92919941079177) (lf 14027382981) (lf 9076870068535266394278) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a369c62f0da5 0x23b60aa88eb86d6 0x23be1f1856b09c1 0xb6e16d869d05c9) (w 0xdfc172c6c90e1d 0x23ce25284e291e3 0x23d637586890989 0xe061c083830479)) (q (w 0x21a47bc6890e1d 0x1afc1ef48f988aa 0x1a5c37f48fb8d7a 0x15bc27346ff8e06) (w 0xad406b82ce8e07 0x1b0c2c884ec91fb 0x17d434782ea91ff 0x240e06b80fe9203))) (q (q (w 0x502482c57511e1 0x32483c45508a2 0x178a484c06100c6 0xb9a2eec5dd0d32) (w 0x69c114837d038a 0x1c84393874b0eba 0x178e006871f0e4a 0x242e35286af0bfd)) (q (w 0x10dc04480910151 0x1a8c35487128123 0x243e34582e8921b 0x1a4427149118e1e) (w 0x136c34d84d29227 0x136e35484d489a7 0xba248ac6b70df2 0x1b5437c4917856a)))) (q (q (q (w 0x129426349198d6e 0x247636184f09237 0x826171820905bd 0x247e252858109c5) (w 0x13be27786a309e9 0x135a27ac58907da 0xb3a490c0ed07ae 0x190c42f4923819e)) (q (w 0x1a7c37c492590ce 0x24a62dc85ee924f 0x2462495c6d50df9 0x21f443f88750c86) (w 0x1f2c3c7492d90de 0x24c624d85aa925f 0xd2c499c6b91255 0x24de25284e0926b))) (q (q (w 0x24e641d862510e9 0xf5449dc6430bb1 0x24fe31285d8927b 0x1c2a4a0c3f309e5) (w 0x251627089438d12 0x1bea4a3c3d109a1 0xfd427749498daa 0x25361b6870e9297)) (q (w 0x230a4a7c58b1295 0x1a9416f49518c16 0x2556150823c92a7 0x207c45783811165) (w 0x25661e884d292af 0x16d24adc2ab0761 0xad4168495d8936 0x258632186fe92bf))))) (q (q (q (q (w 0x258e35c86b710b1 0x10943b087ab0f29 0x199c11e49658452 0x25a616082de92cf) (w 0x11bc4a2496b81ca 0xaac1d4446f88d6 0x25b61fa8020928b 0x1bf24b7c6670cf9)) (q (w 0xd2c37e49718d6e 0xc4c37e49738d72 0x4be098812f0a2a 0x1d8e114872f0ec5) (w 0x13524bac69b09e5 0x23dc2704977895e 0x6ac1c083a892f3 0x1a3c2e8497b8696))) (q (q (w 0xd5c35c86fc92fb 0x260636c823c92ff 0x13524c1c361072d 0x10424c2c5570d6e) (w 0x8f24c3c40f0892 0x192437f498984a2 0x134a4c6c5591317 0x263e1e8855501c6)) (q (w 0x25b24c8c6d512fd 0x63c10a496d877e 0x18e437f4993831a 0x265e25284c8932b) (w 0x19ea4ccc6cf0e1d 0x1b5c289499b8c86 0x267e2a685aa933b 0x8a24d0c6910991)))) (q (q (q (w 0x76410b47618ec2 0x15444bf49a38c3e 0x269e23d8670934b 0x144a4d4c4530cf5) (w 0x1a124d5c4b90222 0x138a4d6c64b0546 0xaac10b48f791ee 0x142435949af8c4e)) (q (w 0x26ce2aa89589363 0x26d6241805d0825 0xb9a4dbc6c90ddd 0xf542ef49b986da) (w 0x1b7e36f86b29377 0xf444dec4950825 0x270634882ce937f 0x1ef24e1c1630b41))) (q (q (w 0x196c497c425125e 0x271e0ca81f2938b 0x58c4e4c373072d 0x273636a87129397) (w 0x1d744e7c7c70e49 0xd5411e49d1801a 0xdcc17249d38686 0x344e7879093ab)) (q (w 0xad416649cf884a 0x27663e3879093af 0x13824edc6870b9d 0x193c2ec49dd8ada) (w 0x278615a82e693bf 0xd661a283590479 0x168a4f1c19d0ba1 0x1cbc39649e58aea)))))) (q (q (q (q (q (w 0x131434685cc8e5b 0x279e0b185a48e5f 0x16c4f4c18f03b9 0x13141e285d893d7) (w 0x25a6070896893db 0x27524f7c19d03e5 0x1b5c35949f18ac6 0x27d606d84c693e7)) (q (w 0xdfc17349f78a4a 0x18e433d49f9856a 0xeb24fdc6c90dd6 0x193421b49fd8626) (w 0xefc341867d08e6 0x1a0c12a867a93ff 0x280e33d86531403 0x281613a820103b9))) (q (q (w 0x772503c6dd0479 0x1fd2504c18f04ea 0x120c2d24a0b81a2 0x283e31c86ea941b) (w 0x1c940064a118bb6 0x9d41d44a138e4e 0x1a442634a1584f6 0x9d41d64a1785a2)) (q (w 0x11343294a1984f6 0x168250dc67d0d06 0x1a2c1754a1d8aea 0x28860328102943f) (w 0x1bba511c4b50dbd 0x1d8c3e24a25864a 0x28a622286ea944f 0x257a515c1d70479)))) (q (q (q (w 0x27441144a2d81ae 0x35c34582ce93a3 0x8a2512ca25064a 0x1a3c173475d8eba) (w 0x131c34486ea945f 0x28ce34385cc9463 0x8f23c8c7910849 0xd0411e4a358676)) (q (w 0x21ec3fb834186a6 0x28de34486ee86a7 0x8bc1c24a39898a 0x28f629284ca9477) (w 0x19ea51fc6430bb5 0x95c16f4a418896 0x291606b82d09487 0xb12505c0d71415))) (q (q (w 0x1a2c4a642c5817a 0xb8a4dcc9b9148f 0x1c944844a498566 0x19442ed47258e4e) (w 0x24261e284c88e4f 0x292e0ba81690fed 0x32526c68b0e1d 0xbb238fc7210e3e)) (q (w 0x1494263472186fe 0x294629285a0949f 0x281a529c1690b41 0x158c2d04a078c6e) (w 0x295e03287de94ab 0x3fa50fca1f0dd5 0xdac1764a598182 0x297636a871494b7))))) (q (q (q (q (w 0x289a502c18f1409 0x1c3c139865b06ce 0xad41754a278e16 0x298634882ea94bf) (w 0xf742ef4a6389ca 0x299e069810494cb 0xb3c534c68b0ddd 0x29b61ee84d294d7)) (q (w 0x2782537c0db059d 0x3042634a7186d6 0x29d625784f094e7 0x29de187830d0d65) (w 0x1fda53cc28f0731 0xd1c51a4a7b8662 0x29f62b785a0946b 0x135a53fc3c509a5))) (q (q (w 0x59c1cc4a81895e 0x16044a64a838656 0x2a1e34785ce950b 0x113433e4a8985a2) (w 0x9f404a4a8b8d06 0x139434685ee951b 0xeac14d8a34951f 0x14c448d429b875e)) (q (w 0xe02549c0d11523 0xa961d583b1054a 0x1bec355825105b9 0xa741d74a9584aa) (w 0x2a6629884c6952f 0x426084810b12c9 0x13b254dc49b0815 0x16142764a9d8b12)))) (q (q (q (w 0x12dc2794a9f896a 0xd2c4718a349543 0xcf41a6823c9547 0x2a9615383b0867b) (w 0x1e6c3bdc7cb0ef5 0x2aa60be83b0954f 0x2aae32b865912c9 0x104a556c68d0be9)) (q (w 0x16044784aaf8936 0x2a961a38aa49563 0x1534559c4930b69 0xccc31e86f0956b) (w 0x12342c485b2956f 0x125c2a785b49573 0x161429f85ae9577 0x2afe1f08606957b))) (q (q (w 0xb7a560c58111d1 0x2ab42724ac38d56 0x2b161e285d0955b 0x2b1e018803305b5) (w 0x77613d805703b9 0xb6a564c6430df5 0x9dc4c44acb8182 0x2b3602886029313)) (q (w 0x1b0430386a70e29 0x2a5e1c08a96959f 0x2b4634c86af05b9 0x1a0a569c65f0e25) (w 0x3256ac6210936 0x1b042ff472d8e5a 0x2b662c284ee95af 0x16f430a86c50c05))))))) (q (q (q (q (q (q (w 0xc4c1b083aa95b7 0x2b7e2dc85f095bb 0x1c72521ca4305c1 0x17d2570c3610caa) (w 0x281c38a4ae38b72 0x135c1ea81bc95cb 0x5c07b4ae785c2 0x152426a40f781f2)) (q (w 0x2ba62b185ae81f3 0x2bae1a7833f0479 0xd7a576c0db1531 0x17f21afc22b046a) (w 0x1b243864aef8b7a 0x2bce3648a8495e3 0x1c6c38b8667140d 0x2374195880495eb))) (q (q (w 0x2be61b0871695ef 0x2bee34586c705d2 0x276621289d90ef9 0x1a9c2f04afd879e) (w 0x1a7c38d4aff8df2 0x9640de47198e32 0xec47c471b8072 0x2a3602a8a8c91f3)) (q (w 0x1c6a0eec18f03b9 0x18dc370471b831a 0x19c631986708dc3 0x16fa1fec3bf07f9) (w 0xef41ef45bf8786 0x23ee1de88fa87bf 0x194a0efc18f03bd 0x6340de46538c62)))) (q (q (q (w 0x6e60c681b8837b 0x7020dfc18d037d 0x6340dd41c1831a 0x269e31989a68377) (w 0x2622162c30d0589 0x18a43204989831a 0x18fe314863e8c83 0xf3a0e9c18703a5)) (q (w 0xedc1f443cf876a 0xfae1db83ea87d3 0x19720d2c1850349 0xed41e6465d8c56) (w 0x196e315865a879b 0x69a2ddc62d0b75 0x6140d441a7830a 0x268e03689a28353))) (q (q (w 0x26ea1a9c81506a5 0x1ad439349bb8d76 0x299635d8a648e4f 0x2a5257fc6b515fd) (w 0x8c44ff4a9586aa 0x11be2be846e93ff 0x25ea555c62b1555 0x6c048497b831a)) (q (w 0x178e0c285e28123 0x32395c72b0019 0x1ca400647238e46 0x1ca63ac8228801b) (w 0x8a23acc75b0451 0x1e3421242298ebe 0x1d7e3c784248eb7 0x10923c6c7930849))))) (q (q (q (q (w 0x1e5c212478f8f2a 0x16ee3d685ba884b 0x1e0a369c7cd0da5 0x1f2439447838f92) (w 0x1d6e3e4875a8e53 0x1dba39fc7cb0e7d 0x1f2c3db476f8f96 0x1c8e3e587228f27)) (q (w 0x1d7a3acc7cb0eb1 0x1f1c3a0475f8f96 0x1d363e3874c8e83 0x1e1a3bec7c70ef9) (w 0x1f1c3d847878f8e 0x1d3e3e0874e8f2b 0x8a2006c7c10019 0x1f043c642298f82))) (q (q (w 0x1d163d587448f1b 0x1dfa3a4c7ab0e91 0x1eac3c4477f8f56 0x1e5e3d5879e8f13) (w 0x1caa3cfc7ab0f51 0x1eac3c7472b8f56 0x1d4e3bb87528f1f 0x1dd239ac7770e69)) (q (w 0x1ddc39c47758eee 0x1dae3bb876a8e73 0x823bbc89b0041 0xf04010442d885a) (w 0xef61de80208783 0x823d4c8990041 0xefc01043b38766 0xf0e1e18020877f)))) (q (q (q (w 0x82214c4290041 0x20fc01044338866 0x1eb644780208f57 0x823d8c8830041) (w 0x227c01047b790da 0x1f1e45180208f83 0x823e4c8870041 0x222c01047cb9126)) (q (w 0x20fe42b80208f9b 0x823edc7db0041 0x7c21b40218ff6 0x1fee40d8436803f) (w 0x10da00ac015086d 0x20bc3fd401b8036 0x1dde4178776886f 0xb122dfc1930b7d))) (q (q (w 0x20b43d442c58322 0xece40c83b28f53 0x16ea1e1c1930785 0x203c3d545bb8316) (w 0x1eb641487ac8f57 0x1eda3d8c81f0f61 0x20cc3e047b7902a 0x1f1e41b87c68f83)) (q (w 0x1f2a3e4c8230f91 0x20943e647cb9056 0x1fee408883e8f9b 0x823e8c7d10fb5) (w 0x1ae454a40218fe2 0x206e177897a8fb7 0x2a22048c00f0121 0x541e0482f833a)))))) (q (q (q (q (q (w 0x2434332883f8036 0xdac48b48578966 0x220e0ce85d490db 0x221e0ce897d0599) (w 0x192442b858d107d 0x245425984b10c62 0x20fe35b854909aa 0x134c25983d70781)) (q (w 0x215e35b854909aa 0x222e15c82b713a1 0x223e16982cf0336 0x126c31083d50825) (w 0x290c01981bc9127 0xdac174489985c2 0x1b64151835a9137 0x190c37f86f90d0a))) (q (q (w 0x19ea44fc6230d6a 0x6a451c645092e 0x1bf248ac5870b1a 0xad4167497b84ba) (w 0x2a261b9839292fb 0x2a5624d86270821 0x18a4123844512c9 0x19f2580c5cf0ba2)) (q (w 0x2c1630e8b038cbe 0x273438b82830709 0x6bc1704b078daa 0xc9419587f49613) (w 0x2c3624685aa9617 0xf142e64b0f8b1a 0x2c4e19588ec9623 0x1bfa58ac32311d9)))) (q (q (q (w 0xf1426c4b178aae 0x2c6e15982e89633 0x2c7613b8281014d 0xf3258fc03d05b9) (w 0x1a1c3754b218ef2 0x129c4e74b238b9e 0x6542e84b258952 0x26864d082ce964f)) (q (w 0x1bfc37e82551301 0x71c0e689d09303 0x2ca636a8716838f 0x1c6c0fc805d0159) (w 0x17c2595c1e1032a 0x159c4cc4b2d8396 0x2cbe07087b09333 0x412598c6a909e5))) (q (q (w 0x72c56f4b33819a 0x2cde2b485a0966b 0x1bf2488c37f1221 0xaec4e84b398d8e) (w 0x61c0c281f29677 0x2cfe22284ca967b 0x1cb25a0c0c701fd 0x2d04081806300c2)) (q (w 0x2d1615e82e89687 0x16825a3c5170989 0x2ca25a4c5170ace 0x145c59b4b4b8d86) (w 0x2d3e34882e8969b 0x1dca5a8c6d90df9 0x1d0a5a9c3390452 0x9440de4743801a))))) (q (q (q (q (w 0x2d5e22a808896ab 0xf325acc3cd0ba9 0x2d6e2e685cf033e 0x1d725aec0c301fd) (w 0xd8c1b481030e4a 0x2cf41cc8327072e 0x9345a9472596ba 0x2d860e585f496bf)) (q (w 0x15d43884b638b72 0x3b41d94b6586fe 0x3ac26a4b6781ca 0x2dae1f688fe96d3) (w 0x1caa5b6c553128d 0x7c3db4b6f8186 0xb9a5b8c0150036 0x7241754b738d16))) (q (q (w 0x5400d87c696eb 0x1bc0564b7791ce 0x14542634b7980fa 0xde61bc870e96f7) (w 0x235a5bec0610205 0x12f43494b7f8b9e 0x62c2e78826897b 0x148c2d24b81830a)) (q (w 0x18bc37688e09707 0x1db419a4b858c52 0x2e261b083ac970f 0x1fda5c5c62f0dd5) (w 0x2e3625786bf16d2 0x1bba5c7c2bb0d25 0x2e4e18f8b918d9a 0x24825cac0c109ad)))) (q (q (q (w 0x9ac38649218d7e 0xed42624b9784ce 0x9ac3884b998772 0x28842434b9b84ce) (w 0x19043dc8797173b 0x16942d0843f08c6 0x1a025cfc24702ba 0x88c14a4ba18caa)) (q (w 0x2d343ad4ba3843a 0x1e643d0876b1746 0x2d2a3b5c389090e 0x2e8e4a4864b0702) (w 0x118c1e38a210ed5 0x2e965a187a08ed7 0xa3c43c8b430849 0xb6a5d2cba5090e))) (q (q (w 0x2d345d24ba785ee 0xf1c5c08b990ed6 0x16842318b9f0e5e 0x1d7a3b5c15d0b4a) (w 0x2e7e243879b169a 0xa5432087930ecd 0x19025d2c247087e 0x7d25d4c75b0f6a)) (q (w 0x18a45d44bab80c6 0x2e5a5d6c2471753 0x2dce133826516e6 0x2ebe14a87290ec9) (w 0x1e625d8c02d0ba9 0x2d6a5d9c4870eb6 0x1e6c3bd875f0776 0xfcc2764bb5890e)))))))) (q (q (q (q (q (q (q (w 0x91c3204bb78d8a 0x2eee0f681029773 0x2ef621d843f0baa 0xb41e6872d0f01) (w 0x7a41754781876a 0x2d6c3478bbf8206 0x1e6c3bd87931772 0x28842318bbd090e)) (q (w 0x5742d085a50ed6 0x29260ca8a488ed7 0x274a5dec62d0b9d 0x2f060c7863304fe) (w 0x195432f8b3510ed 0x2f0e43f86c3139a 0xbb25e2c65b0e19 0x2e2a5e3c26704ca))) (q (q (w 0x90c3794b8b8c52 0x1cba5e5c63d1793 0x2e7a5e6c63b078e 0x2e642d284631716) (w 0x1e5c2434bcf979a 0x2e4618c8b9097a3 0x2f4e32f861b0cfd 0x121a5e7ca21179d)) (q (w 0x1b343cb86eb0c76 0x2e2c14a8baf0ed2 0x2f562d284631796 0x1734448863917a5) (w 0xed41dd88a10be6 0x15a45d945f3876e 0x120c2f984631716 0x28cc3754bd38b4a)))) (q (q (q (w 0x2f4a519c63b0876 0xa145ea826b04ca 0x2f4e0ae85a51466 0xa541e6877f0ed1) (w 0x6140c5821f0ba2 0x28cc5e58bd30006 0x1d8210fc15d0b4a 0x28cc2318b8b17a2)) (q (w 0x121a14acb910b4a 0x17441e68aa7954e 0xa5400181850316 0x118c5e5821f050e) (w 0x87e0ae85a51466 0x37a2e2c5c50d25 0x288410f47438e86 0x1dac0ae8575179e))) (q (q (w 0x1dae0ca8ba6843f 0x87c5e5c15d0b41 0x9ac1328ade843f 0x1c6432f88dc97a3) (w 0x18c06a810497a7 0x2f5e2dc85ce97ab 0x131c26583c71649 0xd2c5d14bd99732)) (q (w 0x11b42f74ba38d72 0xd244054bdb88ce 0x2e942e74bdd8696 0x2efc5e381ed0d1e) (w 0x10ec1e64ba58206 0x2f8632f868297bf 0x2ec25f1c5b90b99 0x2eec5d54bb1833e))))) (q (q (q (q (w 0x25225d5c7b50e3e 0x2ea25f2c6b90696 0x2c042e7821b088e 0x110c22385d497cf) (w 0x31c061853897d3 0x1e3450987a717d7 0x130c2e64bed8f22 0x28845d24b5b96b6)) (q (w 0x1bf25f7c5a3174b 0xd2c5f8c2e30d56 0x15d45f74bf38d72 0xd2c4ca4bef82ba) (w 0x111c5d64bf58b9a 0xd9c3de8bc497ef 0x1a1c31689650ebe 0x2f165f485cf17ae))) (q (q (w 0x18a45dc87630f75 0x18bc315870a97f3 0x145c28d80de97f7 0x2ffe0ba8bba97fb) (w 0x2fe45fb83671331 0x2f5c3438a269803 0x30065fd8c010b9e 0xd9c3438bf90b9d)) (q (w 0x300423287110e16 0xce45444c01887a 0x1dd43bf83cd0a4a 0x17445dc87bb0f72) (w 0xc0c582251702 0x168c21e8bff1802 0x5d410f82c70aea 0xe5f7828b050e)))) (q (q (q (w 0x1c3432d85b916b5 0x1ef43be83670da2 0x8963af879112ca 0xd9c601c6d10e1d) (w 0x168c5ff8c00980b 0x2fe42ba8c0497ff 0xed41dd84170b9a 0xa1c1458003102e)) (q (w 0x24d4472400397de 0x1e025f7c8e110f2 0x2fb407f4c018986 0x2e344374c0789f6) (w 0x302622385cc971b 0x1c625f8c6b917e1 0x1afc4584c0b8cbe 0x1df43d28538981b))) (q (q (w 0x130c60083cd0186 0xaf460085d08f4b 0x2df45df80ff0d1e 0x5745dd8c0197d2) (w 0x24d44094c0f843e 0x14546078831106a 0x17f2409c003043e 0x197c30d8c0f87e6)) (q (w 0x1d7c3168b5a9823 0x1dec3c98bfd1772 0x1cfe243879b0e7e 0x2f9a5fec4af09b1) (w 0x2fa427d8c070c5a 0xf345dc85d497cf 0x31c3cd877b0f26 0x2f9c2d1873f090e)))))) (q (q (q (q (q (w 0x18c07f8be916fa 0x1e7c5f5473f8206 0x17545dc87b91756 0x7a439f841f0f4a) (w 0x2df408180ff00c6 0x127c206441f97d2 0xb1c5dd841e8e7f 0xa1c1478175043e)) (q (w 0x18e437c441f9026 0x2e043bdc6b90daa 0x17323c9c831106a 0xeec44e88a10ef6) (w 0xc3c9841f076a 0x1c2a001c21f0a2a 0x107e2b885a308ca 0x1bb23bdc6291779))) (q (q (w 0xe4a3c9c63d0486 0x12bc5b4479f86ce 0x22043fc87a58d7e 0x12bc0758b189027) (w 0x20743f785d10d7e 0x17120c2c1850316 0x574081418b8dca 0x1041de45c583da)) (q (w 0xc641b283928dcb 0x14ac0c28c008fdf 0x1e4a0c2c5150a46 0x6123c9c63d13b6) (w 0x87c00185c502ba 0x6163d288028007 0xc291852b1152 0x30426a421f8a2a)))) (q (q (q (w 0x207625785c581fe 0x2072418c64b0379 0x107a41ac6b90a2a 0x25fc46b8b818d8e) (w 0xd5c5a184251256 0x148429285171006 0x209c46888351152 0x235435c8515111a)) (q (w 0x87e001821f02ba 0x1caa41ac02b03e9 0x2efc08182bd00c6 0x223441388d10ec2) (w 0xaec5df4bab96fa 0xa2c14381751756 0x1d845be872a9757 0x90c0a381329773))) (q (q (w 0x1d0c5d782ed048a 0xaf4031806503d2 0x2efc08180ff0576 0xb1c5be85a1178e) (w 0x2eac446882711a2 0x4ce001821f02ba 0x13120a3c2471791 0x109434882458876)) (q (w 0x118c5a18b4d177e 0x209c46885a10b4a 0x87c099815d111a 0x197c38e40038006) (w 0x67c03181f88267 0x2eae1b78396843f 0xe5a5d7c1e505d5 0x2ef60018bbb86d6))))) (q (q (q (q (w 0x1f025dfc6b91819 0x20cc5514bc981da 0x197c3024aa38696 0x11541ef4be78d86) (w 0xfcc0a18b79081a 0x5e424f82af0c36 0x72c4bb87dd1156 0x3043a182bd05d6)) (q (w 0xd245be82c701fe 0x2fac40e87fc97d7 0x2e34032805d167a 0x145410f88130206) (w 0x24144ab83ac9803 0xabc1a480ad00fe 0x1f743fe8179093e 0x1945c68c010d7e))) (q (q (w 0x1454295810300ba 0x2fae5df8bea9803 0x1b5c07280910779 0x2db426a84d10c96) (w 0x12bc37f86fd1242 0x1ff4405849f055e 0x2fac40487f10f9e 0x1740328b8d17ba)) (q (w 0x87c59e88130206 0x20744374813977e 0x2ce420f4b8d977e 0x2efc26a4b398f22) (w 0x22725f5ca59095e 0x2fd61da83bb17ea 0x24ac37e8b811165 0x22b445887910696)))) (q (q (q (w 0x2df45098beb177e 0x14a45ae8b8d17ea 0x87c60088130a36 0x2ef428a8003167a) (w 0x21f44c8887e9027 0x7e4060876a96bb 0x2d6c07f476b820a 0x1b1c34387010c72)) (q (w 0x2d743c88779083e 0x1ae4509871f06ae 0x21f443588790fee 0x2d6e59e8b7d0a2a) (w 0xb0411e808f0f81 0x23e4718833057e 0x23c5aeca5905c5 0x2cac05580ad00fe))) (q (q (w 0x5e424f82af16f2 0x1745ee880b0fd6 0x4408e408f80ca 0x1b5c38d81bd0282) (w 0x25fc5f9864b0db2 0x78452c8b2b8dfe 0x20325bccbdd011e 0x24ac5bc88071672)) (q (w 0x2df45098bdd011e 0x23e59e8bd51682 0x52c0a783030219 0xabc055808b0ae6) (w 0x1fac3c88179093e 0x23c35c88e11016 0x1d1c509805d00ca 0x2f5459e8b41001a))))))) (q (q (q (q (q (q (w 0x2d6c5fa810316fa 0x149428b8bd51682 0x2ef440985230a42 0x1362006c5150006) (w 0x32047c4af01d6 0x634372400d82ba 0xc0e0f0876a829f 0x1752372c87b16e1)) (q (w 0x284c3ce4747832a 0x1945ec8487018e 0x40c3b5cb9900c2 0x118c5ea8bcd1716) (w 0x10ec21f872e9027 0xe643b783388e5f 0x89c10e88790f36 0x876032876b090e))) (q (q (w 0xe643fb835710f9 0xb1c10e83030626 0x1e74243421d97aa 0x12a403080651426) (w 0x87406884c7020a 0x168423188130e5e 0x2cf45ea8b990b4a 0xeb403f8380843b)) (q (w 0x89e363871c80ff 0x1fb219cc5710e1d 0xcac1cc476b855e 0x21ac5d582948edf) (w 0x15a45da875b0c7a 0x2cf403284870f32 0x2e2c2d084630006 0x40c00685a51466)))) (q (q (q (w 0x2f7c21d8aa68f33 0x17541368b5e9027 0xbec59e81f30ef6 0x17441dd8724954f) (w 0x1ce43d047258ef6 0x11062208079090e 0x2e9c0ca8725154d 0x3fc03280c11026)) (q (w 0xe641cb83130606 0x118c10f81e1058e 0xc0c5e1887c8607 0x158c2d280030aea) (w 0xc0e3cc800d0b42 0xabc0f28ba10be5 0x1d7c1dd87d90ba2 0x121c5da879b0c72))) (q (q (w 0x17ce24180651026 0x1c96314862d0b99 0x2eba39cc6d10e19 0x10fc2e685d50d1e) (w 0x19440987250be6 0x87c2ba85690206 0xc0c2d285a108c6 0xbaa181c00d0006)) (q (w 0x157a3ccc1f31492 0x27323cdc4d708a2 0x192c4a448138cca 0x2ce635c8355154f) (w 0x118c5a187a11739 0x2e642d285a10e5e 0xc0c0068003167a 0x1afc40e400d82ba))))) (q (q (q (q (w 0x2d041b78bb88607 0x209c468832917aa 0xe641cb82fb111a 0xc0c454881d82ea) (w 0xe64189893311aa 0x7c1df4b3d82ea 0x2dac276801b16b7 0x12bc2a185551242)) (q (w 0x1dbc40e88031152 0x158c36188d31052 0x5d459e85150b42 0x20745a588d4903b) (w 0x2cf428a85a10ac6 0xc0ba839706c2 0x235a40ec00d10ea 0x5d41cb881d06e6))) (q (q (w 0xe006800310ea 0x207621d843f11e9 0x2d345be8b41139d 0x1684231881d17aa) (w 0x209c46885230b4a 0xc0c45449cf911a 0x2cf649a88d5139e 0x1a14276840109ad)) (q (w 0x1bac3f18639055e 0x40c57d80c100ca 0x158c2d2848301fe 0x22a425786bf0b42) (w 0x23524e7c6c3139e 0x16842b189cf1746 0x234c4148b3d0a2a 0x6142958a1c939f)))) (q (q (q (w 0x1e3c3dc863e830b 0x1bac40e824d167b 0x2d2429185a5136e 0x10fc59e4b5f8d92) (w 0x26dc3758567049a 0x61428a85a50b42 0x1b2420f8b5f1152 0x273c46b888d11a2)) (q (w 0x2d7e3e2865a830b 0x2d0c21285211439 0x107c18188a91692 0x209c46886fd0d8e) (w 0x209e35c834b111a 0x209c5a1c5151439 0x273c46b818511aa 0x209e3c38790830b))) (q (q (w 0x34001815d0309 0x1c740ee84f68007 0x6161428be0801b 0x27420f8c1f10205) (w 0x148c2d049cf8652 0x297413d89d293a3 0x158c4e888d51266 0x17f435386ad001a)) (q (w 0x20a40f08be70cbe 0x235a5b8c6c511a6 0x7c45b88b799392 0xfcc30483031152) (w 0x184443a860f119e 0x295427641f18006 0x287446b4b71895e 0x1f8c24f81851703)))))) (q (q (q (q (q (w 0x183c4678609051e 0x295400641858c22 0x197c2fe86a70d5a 0x2de436281e117ce) (w 0x21d40f88515030a 0x183c46783f30c12 0x8f20c2c0030c22 0x192c3d6860303b6)) (q (w 0x39c07086a70db2 0x200c595897f0dfe 0x148c29288d517ba 0x27a20f8c8d31052) (w 0x8ac006858f0036 0x286c35386ad0916 0x24d42fe86831516 0xfcc3628be70cbe))) (q (q (w 0x29561c08714801b 0x342fe82a70d4e 0x2e041f986c50cbe 0x78418188a903e2) (w 0xfcc36288d31052 0x2ce4545855a801b 0x1c4c1c08505054e 0x197c2fe86a70e2a)) (q (w 0x3428a8b711702 0x20a43048597030a 0x233c1f986c511a6 0x57400186110c1e) (w 0x16dc58884d88007 0xc64394400d8d5a 0xf3434387790dda 0x18c0f685d50b9e)))) (q (q (q (w 0x18e4081828b050e 0x208430d865f0cfe 0x127c14284bb1176 0x616438828f0fbe) (w 0x2b7c1e6846913b1 0x7b40f485d115c6 0x22e42dc810300c6 0x184445d8885030a)) (q (w 0x197c2ff41858976 0x22e40e181f18c36 0x340ca8bd703e6 0xe6418986e9174e) (w 0x14643ff80eb030a 0x21c40f0852b0a4e 0x2972006c6bf0c22 0xc4c333839306c2))) (q (q (w 0x3445f893313a6 0x364388823117a 0x19741438273072d 0x11a41f487870f7e) (w 0x2df40e58b3515c6 0x1c1430886c11172 0x273433389d2830b 0xa2c14a43039266)) (q (w 0x18442d0828f050e 0x9b44e38ba68ab7 0x1943ff829501d6 0x40c3b783130652) (w 0xa562ad8399072e 0x16842b18303117e 0x22f40f08185001a 0x184443888211046))))) (q (q (q (q (w 0x156e18c879e801b 0x1dbe143828b0ec1 0xe5c194837112c9 0x1e3c2ad876f0732) (w 0x1b242938519083e 0xa1c3088bfe8f3f 0x89408249c78516 0x18445d68bc503da)) (q (w 0x2e9a112c28b050e 0x1ffc0ca80eb06ae 0x8924ecc52917d2 0x1e7c4e384fb0ae2) (w 0x22fc4ec82259392 0x221441081e10f3e 0x287430888711176 0xc45b800d1182))) (q (q (w 0x22fc4c887fe801b 0x22fa2b8c5230a4a 0x16842b18bcf0606 0x208c45e81850ae2) (w 0x229445b861110e2 0x892181c003001a 0x22ec44288210a42 0xa3c2318bb2844b)) (q (w 0x8742d085a50e5e 0xc0c4608b49044a 0x22ec442800d114a 0xc45b861110e2) (w 0x20840f08294801b 0x87630888710b42 0x197c112cb351171 0xa5630889cd0caa)))) (q (q (q (w 0x8740c2c8bf030a 0x3428a85a10ac6 0x87600188b710e2 0x8744528bcf0309) (w 0x3428a85a10ac6 0xc45b861110e2 0x6145a188c0830b 0x50a006c003001a)) (q (w 0x1f7c157817900fe 0xd24075810300ca 0x229445f852b0ffe 0x22f428a8571126a) (w 0x18c2f9407f9046 0x1c1445d85690206 0x169451985a108c6 0x16845e7861100fe))) (q (q (w 0x61645b807f0c22 0x1c6436086550449 0x1f2210ec611052a 0x22f400f80150036) (w 0x158c5d2859e844b 0x1fc1c48611043a 0x22f44118b390702 0xe0410e407f917e)) (q (w 0x87645e88231672 0x72c07f80c10f31 0x199438a86c11172 0x1fc10e8505044a) (w 0x2ce44a4838108ae 0x1ae41a589350daa 0x208c45e8185117e 0x230203fc8b70c22))))))))) (q (q (q (q (q (q (q (q (w 0xc006807f120a 0x22401b8bf2830b 0x2ac05481790e36 0x1943ef848b0126) (w 0x8f414e810300ba 0x192c36c86d7044a 0x145437f86fd0c92 0x1ae441188bd03c2)) (q (w 0x61445f8a1d0696 0xc006807f1182 0x1ab42fe400d82ba 0x186c1f9865f09ee) (w 0x1fe353871c806f 0x2f9c01b85fd03ba 0xde1f986c50cbe 0xb040728a4315cd))) (q (q (w 0x1312049c9210d7e 0x1cec0464185894e 0x87652382e883bb 0x2b9214ac38115e9) (w 0xc0e153829d0702 0xda2b8c5b90ba1 0x243427640378c36 0x2cd423485f48be7)) (q (w 0x1cee0e585b90c1a 0x1e6630d865f1515 0x2eda3cfc65f0606 0x1e2c1f44821895e) (w 0x271e1f984109323 0x1b6437d49d98c36 0x2b963318604948f 0x8f44e9864b0df5)))) (q (q (q (w 0x2d045ea8a1295cf 0x6c0a74b2b96fa 0x19841f786049687 0x2d1e2538b4696e3) (w 0x2dde473801f16ed 0x16925bcc0d101fd 0x14ac2d04b81890a 0xa9c14e823c971b)) (q (w 0x6440c682dc973b 0x2ce659c83809747 0x825d2c66d0e31 0x1fa25d6c0eb01da) (w 0xd245d14bb5855e 0xfd45ad4bb78fe2 0xcac1c94b5b87da 0x2ef607283be9773))) (q (q (w 0x8761b585750439 0x2eb25e1c4af1241 0x9fc4f44bad81ca 0x10425e2c6030bfa) (w 0x16fa5e7c06b093e 0xd420445bf8c6a 0xf7c20440358822 0x2f7e07284d697ab)) (q (w 0xefa58fcb1f05bd 0x12bc1fa840117be 0x1342054be79786 0x2fd6364870a97d7) (w 0x1c525ffc6651405 0x154c48c4c018cce 0x133c1714c078c92 0x2c7c41882dc981b))))) (q (q (q (q (w 0x20c634f86a50df6 0x2f9e2578be709d9 0x2a625d5c2891755 0x6241754c1381a2) (w 0x2f441cb4187830e 0x2e64440418986d2 0x2f6e5ed85a2982b 0x1ee260bc04b07d1)) (q (w 0x306631f83cf0efe 0x306e263824d005a 0x2b7c3b1804b1321 0x26462dc81890bde) (w 0x23d631d83c711e9 0x30761b481cf05cd 0x1cac60fc1d105d5 0x11842f74c218ec2))) (q (q (w 0x2f6e5ed8c2388ca 0x13b2612c28d0731 0x92c0d24c278b1e 0x30463618c109853) (w 0x30ae1e580d50995 0x472616c3250dd9 0xf540de4c2f8172 0x11fc02980949863)) (q (w 0x30ce23c83fc812b 0x1be261ac5a70df9 0x30e635a8c378c86 0x197c1814c3b8dae) (w 0x18ec3784c3d8d82 0x2b360278acc987f 0x2522620c6450d09 0x199c57583a90cee)))) (q (q (q (w 0x192c37f467794ba 0x2a941c083aa9887 0x30c61eb8c30988b 0x311e38f8779079d) (w 0x31261708a430379 0x176a625c4b109b1 0x176a626c647036a 0x12bc2794c4f8b7a)) (q (w 0x314e61884d298a3 0x315607680e50f55 0x1a0233bcb390ced 0x24aa62bc6390906) (w 0x316e1a88c598aae 0x1342237c46f08e1 0xa741d44471895e 0x317e1ea84d098bb))) (q (q (w 0x1bfa629cc5305c1 0x126c3424c618a92 0x14642b285a098c7 0xca40a3839898cb) (w 0x2d140e78b3a98cf 0x16ca59dc2ed05d2 0x13fc2634c698936 0x1d2408644ff89f6)) (q (w 0x25c14681490ec2 0x40c3ec886b072e 0x205c0a8817b02fa 0xedc272410d8ff2) (w 0x35c26447498772 0x31b61da83b918d7 0x18e432185d31119 0xed45f886ff032a)))))) (q (q (q (q (q (w 0xbbc4ad4c6f8776 0xeac185898892b7 0x56408149898762 0xabc3ec8c7180ca) (w 0x8f41418ad498e7 0x206412c8039037a 0x186c6314c75912e 0x223430885cd0c72)) (q (w 0x72c17188910d7a 0xed417482ed0566 0xd841858c750776 0x256c41e8c73075a) (w 0x22240be8143027a 0xd24637889d0a46 0x145406080d10ff2 0xee425d8c150992))) (q (q (w 0x31be6368855076a 0x1352639c5bd0d65 0x3d263ac4d1007e 0x5a42d24c778172) (w 0x31ee2918b9898f3 0xb6c16f82c1029d 0x31fe06780fe98fb 0x5d407f4c8182d2)) (q (w 0x321628589309907 0x1c6251ec0d11479 0x182c2f74c878cce 0x1c4c32a865f1122) (w 0xedc34986c91142 0x322644683bb0772 0x2212645c56f14a5 0x1afc26a4c8d8e92)))) (q (q (q (w 0x31bc647c88116ce 0x1fe2648c50b0a1e 0x16bc0a8817d18fe 0x3a41eb84d29927) (w 0x32446498854992b 0x2272648c50b0a1a 0x1a5435b86bb1912 0xb3c06787f89927)) (q (w 0x227437e831306a2 0x22843618afa992f 0x324c64b8c998d92 0x1d2444088850d26) (w 0xeec1dc82b518da 0x324e285850d0a22 0x142c2878c7b191d 0x323c4b9889c991f))) (q (q (w 0x142c2888c9310aa 0x174a647cc911112 0x90c18a82cb17f2 0x29c41cb839304ca) (w 0x2154264836b02c6 0x1ad435c8881111a 0xed440b83b90d6e 0x324644e84170776)) (q (w 0xad416783230ff1 0x2d9c1d9885501d2 0x324e26a80c1016e 0x1c40eb82990425) (w 0x44408983b3047a 0x6543fc8891107a 0x1494304860b0c22 0x223460a85cd0ba6))))) (q (q (q (q (w 0x1be431c86430c96 0x20646488c931102 0x14441dd83b5112e 0x44644e850b0a1e) (w 0x1bf4287c31311d5 0x3246285851111d7 0x227264dc1b105c5 0x12842d84c9d9922)) (q (w 0x5440af87d9193f 0x2224285850d193a 0x226c43541118222 0x1ae442a82b5193b) (w 0x323c435889d0222 0x328624d85ac8223 0xca43ac809703b9 0x1fbc5e381030292))) (q (q (w 0x205c20e83970726 0x56c1b58009112a 0x4440eec107012f 0x4ca088cc8f10d6) (w 0x1adc64941338d82 0x324e1f785fc991f 0x1742651c6c10cd6 0x1b045694ca58c22)) (q (w 0x329e1808b8e95a7 0x2fe2654c3bb0772 0x12242d64cab8486 0x32be3628c0e995b) (w 0x32c6332858d0e31 0x32ce00f80150765 0x14545cc4cb5891a 0x1ad45644cb79102)))) (q (q (q (w 0xc241a4811a9593 0x32ee652883c9973 0x329265ec3090231 0x32fe1dd83b5033a) (w 0x1aec660c3d509ad 0xfcc2de8bc49987 0x1844448888d0d8a 0x331641e86090c1e)) (q (w 0x1bfa663c25b0371 0x1b144a04cc986a2 0xeec1db8b609283 0x33361a886fc9997) (w 0xb6a65ac4971969 0xd2408c49899312 0x262644b89890612 0x333e0d882ef05b5))) (q (q (w 0x332c2ef86171121 0x1d244428cc507b2 0x13940064cd1907a 0xecc4d2888919a2) (w 0xafc160883d0236 0xb8c17786ab0d5e 0x4441dc83b705b6 0x32ea668c34b0d72)) (q (w 0xed4669c3b3035e 0x32ea66ac1950776 0x335405e82df05de 0x1ae41dd83b5111a) (w 0x2f1265dc1950696 0x1b141f98cd58c2e 0x331466588910b7a 0x333c41e8749110a))))))) (q (q (q (q (q (q (w 0x32ee1a58cd11976 0x31ec4408c3109ad 0xe042c58ba499a3 0x1acc53b86e1047a) (w 0x332c44885bd0d8a 0x44444b8819198a 0x222464686e1907a 0xecc05f80bd19a2)) (q (w 0x1af40db81b50362 0x32f253bccbb113a 0xbbc4c482df02fa 0xeec1da8ca4974b) (w 0x158c64c86ee994b 0x5a43a485a1110a 0x2e9465ec8890a56 0xb7c18983490ff2))) (q (q (w 0x2de43fc4ba585de 0x22244c4815102fa 0x2e9435f888118f6 0x2f4652883d05de) (w 0x29dc4468cd3111a 0x4441dd83b5032a 0xd24c4ccbb113a 0x186c44483f30936)) (q (w 0x332c442800d1122 0xbbc41e861109ca 0xedc1d98cb905b6 0x84253bc88d0772) (w 0x2e9615582ef0c4e 0x332c571883d0386 0x329644683b70c16 0x323465289411121)))) (q (q (q (w 0x2fe53b80bf0172 0x1ac425b8cb905c5 0x331615f811c94ef 0x2fc35e8cb905c6) (w 0x220265cc1111312 0x1b844448c7b1982 0xb8417182ef068e 0x227453b8cb9017a)) (q (w 0x32ec4c480bf0d7a 0x220205fcc8d0222 0x2fc0608b670992 0x110205fc3b50772) (w 0x41409885a50136 0x22240b4895f0342 0x107437e85150a92 0x31b4440888d000a))) (q (q (w 0x224463b89408263 0x4c2220c4af0c16 0xc4c198889d0d6e 0x31b444080cf12fa) (w 0xee415a86930d8e 0x155c38041318776 0x2f2c44446e18d6e 0x228464c85630b16)) (q (w 0x1b8444e86c90316 0x18e43638749110a 0x22341da85cd0ba2 0x62e1dc83bb0d26) (w 0x228433386c314a9 0xd3419e889d0d92 0x4c43fc818b06a2 0x220422086930d8e))))) (q (q (q (q (w 0x20643a48c6d110a 0x41c1dd83b9112e 0x223405f8855056a 0x110601a8bd48263) (w 0x1b86631849b0c92 0x1b544c4c34f0df5 0xd841744a558d6a 0x29563288a5494ef)) (q (w 0x7c18485530df9 0x2d2c2c88119022e 0x1b5452a8c5b0702 0x295635d88971032) (w 0x31b444086bb186d 0xee4363869297ab 0x1d340d34c778776 0x1e44f0873703ca))) (q (q (w 0x1694196809b0e0e 0x414167812f0b42 0x22240b4895f0d26 0xee45ea85150a92) (w 0x41c20b83bb000a 0x221452a88a10b82 0x31dc3fc80cf0e92 0xad463688810d76)) (q (w 0x1a4c3638c9680f3 0xee437180790aae 0x220435d82b50776 0x5e4055407998da) (w 0x20f43ec82ab0137 0x22c04c805d0906 0x52c08185a30396 0x32642b1815d05d6)))) (q (q (q (w 0x22242c58c988133 0x1acc2de88910132 0x1b1c36488a10d86 0x41c1dd83b90d26) (w 0x1d2444284af0d76 0x33c19882ce825f 0x227409787f90297 0x4c4636888100f2)) (q (w 0x2fc42a82c5056a 0xad449140798222 0x1e40ee886a817f 0x32a4655412f913a) (w 0x205c1cb83930ba6 0x4c620b83bb076a 0x4c2162c6d51349 0x6c411e888d04c6))) (q (q (w 0x6540d5836b02b6 0x43c16f82e305ee 0x21ac44b881906ae 0x1ae405e80b70dc6) (w 0xe5c1348148821f 0x6540d8888d0262 0xc2416f82e305ee 0x2dc083811906d6)) (q (w 0x21ac3fc8167017a 0x1e408886b9021e 0x3e205ec12f0dc6 0x21b442a410f8d6e) (w 0x1e443580bd0233 0x4c62578c8c817b 0xecc35b854918ea 0xb8c0d782f684d3)))))) (q (q (q (q (q (w 0x192437c441785be 0x331420b47078a2a 0x30406887f906ae 0x31b442a86b90992) (w 0x9a444083b50772 0xecc09780790222 0x14544994269817a 0x1fe41ab84bb182a)) (q (w 0x31b442a83b5147a 0x32a41218b528e9b 0x29561cb839316e6 0x28f43a688a106da) (w 0xed444a881718da 0x1d3643581750dc6 0x215220bcb67082d 0xc341848417162a))) (q (q (w 0x21ac088811f0236 0x22243a688810d6e 0x1e405e83b304d2 0x4c464740bd825e) (w 0x220405e87f90aae 0x4bc13488890e9a 0x16ca03cc07910d6 0x12842da40bd891e)) (q (w 0x135422884d68223 0x4c63cd84d4825f 0x9a64488ccb1079 0xc36187830b0e2d) (w 0x17ba187c28f072d 0x225c65a474d8caa 0x2f5615a86928f37 0x16c263bc37f122d)))) (q (q (q (w 0x151c2694c8f82fa 0x32ae32f8890992f 0x13c265ac15b0205 0x6a02cc4ed00b2) (w 0x16ba65cc497091a 0xfec2774cbb8a9e 0x5c2a8811687f7 0x33160b183969983)) (q (w 0x1a0a668c32511f9 0x15d44504cd3855a 0x168400d8b6b19af 0x4bc26a85150a16) (w 0x2db266cc4af112e 0x336e2578b6d8d6e 0x46a66ecc6f1101 0x45a66fc6d90a22))) (q (q (w 0xee45ea4ce18a1a 0x122c2094ce38776 0x339e1b08c8699cb 0x189c4d7805b179d) (w 0x10425e7c06d05de 0x120c31389af00b6 0x2f3c3ec81730b46 0x325e7c2ef00da)) (q (w 0x11c44424ce98e92 0x33ae2d085150e92 0x20f467483d502ba 0x4e40774bcf979e) (w 0xf542688cc30273 0x12bc42a8cbf111a 0x134409c84d699db 0x1b9c241859c8273))))) (q (q (q (q (w 0x1bf4304889d0822 0x133c16781370316 0x1b1c15a80c101de 0x12bc09c83d519c6) (w 0x4de42a8749110a 0x4dc09cc15d19b1 0x33b441e83f500da 0x3c5e78749110a)) (q (w 0x32ac38a4137802e 0x245c08b83610132 0x143436488851142 0xad46448ce30e92) (w 0x1aec35b8855113a 0x41c34a86970d7e 0x316c18681148133 0x326444e8cd70d86))) (q (q (w 0x158c00b809919c6 0x4e607581388317 0x1fe40b48a5919b1 0x2640c588550272) (w 0x26409b8c8d002e 0x31b442a4099802e 0x26604c8cdc826f 0x1ae409bc1371101)) (q (w 0x1afc08c41398d6e 0x4e444e8c7b1102 0x21ac04b889c8317 0x25e08380790132) (w 0x5c36c85110239 0x1bf42858116823b 0x4740ba850f002e 0x264435818b012e)))) (q (q (q (w 0x32dc4bf451180f2 0x1b9e4408c6d10aa 0x1444373855711d5 0x21ac0c58175023a) (w 0x25e04b80790132 0x14342c4845b0035 0x1adc07989310286 0x1bfc08e89a50dfa)) (q (w 0x225c2a8817d06a2 0x24c204cc00f002e 0x330208ec01719c2 0x26408e818b8a16) (w 0xc2409c86fc8133 0x62c00b8cdf0236 0x59c09c8c908237 0x264435811b0ff2))) (q (q (w 0x225440b8a548237 0x1aa402c411d86da 0x154449841398d3e 0x22243a488850236) (w 0x53208dc079012e 0x46c2b1815b06d6 0x1e4083809910d6 0x1d2444280971112)) (q (w 0x2640ee889c8133 0x16bc24989148237 0x3384642414d8b6a 0x25c4448017022e) (w 0x158c478411780f2 0x253c27788a10317 0x7763a4888507ea 0x2154184cc771141)))))))) (q (q (q (q (q (q (q (w 0x225c2a587a5029a 0x162c634414d82fa 0x3dc0a68cdc8a17 0x46c435811703ba) (w 0x25c4448099113a 0x152c60a407980f2 0xd2466740978a2a 0x5f41a4813c8133)) (q (w 0x45e0ad839281ef 0x4f6189811b86d6 0x34442a80f70ff1 0x132463685150182) (w 0x22041da83b9182a 0x536155868481ef 0xb820eec34b12b5 0x2c4c3fc45118362))) (q (q (w 0x12cc02883c08dcf 0x317c4dd80330812 0x206424d889307aa 0x1f641b5830e91d7) (w 0x1fe40be817b10d6 0x23ac44080ff01a2 0xc4c1c948eb82a2 0x23e41b58141129f)) (q (w 0x1fe40be817b10d6 0x1e407f80c101a2 0x26ec44048f982a2 0x176c32385df11f2) (w 0x1af4475883d0362 0x1e6e00d879a91d7 0x257247cc3d509a5 0x32a408648eb91d6)))) (q (q (q (w 0x1f6408d8bab06d6 0x21ac06887f902f6 0x22541dc80f70992 0x1e421183b50016) (w 0x257407bc4bb02a2 0x43462f8880821b 0x188435e88eb0d5a 0x108e2c585aa821b)) (q (w 0xa6439482f90479 0x69433f874b0546 0x18e4125865504e2 0x17442e685ef0bea) (w 0x182c665883d0c4e 0x1d2444289d91122 0x205c44b8819076e 0xeec1da8005112a))) (q (q (w 0x13523ecc49b058e 0x12bc4a048eb8966 0x2eae02e810294ab 0x544086888d0fb2) (w 0x1b9a086c49b0b6a 0x30542a4889d012e 0x208444840978a2a 0x221404b886b194a)) (q (w 0x30542e88749032a 0x169c28a83bb076a 0x208444040978b82 0x169c3a4888501ee) (w 0x43404b860b1122 0x40c02e8892812f 0x22340a880f71102 0x6c6594097812e))))) (q (q (q (q (w 0x1854311826881ef 0x5ac1cc42698c12 0x1f663218a468dcf 0x1e6e24688970f35) (w 0x2ae407b4a478896 0x16cc2b184e1110a 0x305429d8547148e 0xee444b83b7012e)) (q (w 0x3da04bc10d0a2a 0x9dc34040f7912e 0x291e2598cc2821b 0x4da5e7c5bd0bbd) (w 0xdb41c84137812e 0x316e35b8c5a990b 0x2212644c17d1939 0x158c2c28c9189c2))) (q (q (w 0xedc67186c70a26 0x1e6c25880790772 0x322455d854b0b6a 0x4dc04b8855056a) (w 0x11d423b87188f37 0x3dc25880f89577 0xe041678abb0182 0x24ac12e844d0626)) (q (w 0x225c40c86b71232 0x32260a5889c81f3 0x248a07cc2b501f2 0x227435b86fd0626) (w 0xad407c88a10d92 0x2c5443540f98d8e 0xc2207ccce301f2 0x16ac3a488850b16)))) (q (q (q (w 0x1e6c3fc813701f2 0x322207cc09710aa 0x1e6c3fc80f90a92 0x25c42a82b5026e) (w 0x3e61f78408812f 0xba209bc6a90df1 0xfcc302430986fe 0xdb4174479b8d8a)) (q (w 0x322625a80589247 0x2b2264cc3250599 0x2040564c9d8daa 0x32961ab89608103) (w 0x32ae36a83571591 0x14541ab89331141 0x28f460a87f9023a 0x227425d83b502ea))) (q (q (w 0x215404b888918f6 0x31bc435411d98da 0x158c648411d823a 0x199452e87190d86) (w 0x150432580f70702 0xedc49589490aa6 0x1adc1dc88971032 0x1fe40b48a1c982b)) (q (w 0x305445085150aae 0x25c444811d1102 0x31b62458682982b 0x8f42e686690c12) (w 0x192c32480f7173a 0x223436b86d90c72 0x30544b086fd0dfe 0xeec1da88971032)))))) (q (q (q (q (q (w 0x305608e88810d6e 0x1a14637c4770cf9 0x215405f87f89923 0xc4c1a583511967) (w 0x3056435889d182a 0x5743768c570b45 0xa5438a85630d8e 0x8ac14e83830cce)) (q (w 0x228436188971032 0x28d419e8cb298af 0x225c40c831318ae 0x22243a4888510d6) (w 0x32f262bcc15012e 0x1a741884cb3812e 0x2ff4503823d0702 0x3040a089070106))) (q (q (w 0x57407b80ff0aaa 0x225c40c858f0b22 0x228404b888900f2 0x215428a87a48623) (w 0xc4457d8ce30dde 0x4744408cb30ff2 0x221445086c310d6 0x1a7662b8c150e92)) (q (w 0x37c19a87410ee1 0x57407f8afb19c6 0x1fe41888295047e 0x2c00288971032) (w 0x1b0c435811d1102 0x315c3a488851142 0x25c444869d1952 0x18e45f38684800b)))) (q (q (q (w 0x16942418afb0dd6 0xa9c08e88810d7e 0x225c2d08563052a 0x22243a488850d86) (w 0x21ac40c8c15012e 0x14ac34e833110aa 0x2224450800502d2 0x502002cc15012e)) (q (w 0x1fe434080c108b6 0x1454295848301fe 0x5442d085a301ee 0xeb42b1858f0b22) (w 0xa741c18667052a 0x1b0c62b80050456 0x1e444b88191142 0x22243a4888510d6))) (q (q (w 0x30544828c15012e 0x105a002c0971112 0xdac44d82b3129e 0x222400281750712) (w 0x47444086bf012e 0x197430589908017 0x1d543de888d03a6 0xb8c3ac883d0362)) (q (w 0x40c189824303d2 0xaec1cb8bc70236 0xdac10e889b14b6 0x2d9c00583b30582) (w 0x2444a8817083a 0x25c444800502ea 0x47444084dd0d7e 0x2dc4282801a8013))))) (q (q (q (q (w 0x20840ec84d5025e 0x182430588910d8a 0x225c0d8888d0ba2 0x12bc35f83bb076a) (w 0x330c674400b832a 0x25c444800b107a 0x2408e8881095e 0x2c0608c828017)) (q (w 0x2e04b8889000a 0x14542b181390a25 0x122c2d285a301ee 0x1b44c384110906) (w 0x222403c83f50c4e 0x47444084af012e 0x25c444800502ea 0x158c02c40798012))) (q (q (w 0xf544dd8ceb0d42 0x1e441e8ce904d2 0x222400281750016 0x220425786bf012e) (w 0x4646468009023a 0x158c2d14005800a 0x18841ea84088013 0x1772005c3ed0916)) (q (w 0x19a433e4079832a 0x3de0b78392812f 0x17f208ccabb0d01 0x58c1c9411d87ee) (w 0x7a61ea84708273 0x176210ec4b509e1 0x331c2ec42698d5a 0xc4634d86ad0bbe)))) (q (q (q (w 0x105e35a86d5186d 0x134220ec2710cb9 0x2462238c5490d6e 0x1634409469d8a92) (w 0x1dc612c81b88e83 0xe4a3fcc35705c5 0x114c1ef4813864a 0x2ffa40bc409006a)) (q (w 0xbaa448c427091a 0x7c3d848979226 0x241e457801b002a 0x6c44c3c2bf05b9) (w 0x255614b89549323 0xd6433182990cf9 0xa6410b4b678dfe 0x12942724b7183ae))) (q (q (w 0x11ec02883fc97cf 0x17f25fec4090826 0x1b043024bff8d82 0x25fc4294c158cbe) (w 0x30de06880d70fee 0x1fda62bc0410371 0x3743964c8d86ae 0x148c51c4ca98196)) (q (w 0x32ce48982e89473 0x1be412e83070479 0x54c63f4cb78dfa 0x222e44582ce997b) (w 0x309a0f4c6bb03d1 0x168a613c6c3096a 0x151c4a34cc182c2 0xb3412586f2928f))))))) (q (q (q (q (q (q (w 0x12c2724cc7865e 0x11841f54ccb85d6 0x33662b788f299af 0x33762c0837311ed) (w 0x2c2635f80ed1611 0x138a66fc3131511 0xfcc56d4ce18ac6 0x250e4a184e295b7)) (q (w 0x412671c5bd1821 0x19244a44ce980ca 0x1b0c2c58b2899d7 0x33be0da872699db) (w 0x2972678c4af1985 0x33d632f8cf38d82 0x1c62607c5bd181d 0x1c2a67bc6550ac6))) (q (q (w 0x246a67cc6c90ada 0x75c5724cfb8a46 0x24e259809295cb 0xbbc35e833b1321) (w 0x26460b281048677 0x31145528a971469 0x1aec1ea84d8952f 0x152c0be85b4954b)) (q (w 0x57453e4c458936 0x31b63328c6c99fb 0x13624cac3131329 0x30453f4cff8d52) (w 0x34063338aea94ff 0x19c2681c4750b69 0x341633e868508ee 0x341e32484970d09)))) (q (q (q (w 0x43a684c4a10b65 0xd444c64d0b895e 0x1e0e3c187789a1b 0x23a1ddc3bb0b75) (w 0x182c571408f8d7e 0x2b7e3058ade8b77 0x1f6262fc6bb18bd 0x18745b847d98d6a)) (q (w 0x2b9630e8ae496e3 0x24a687c60b17ad 0x14b447a4093803a 0x2246218889091eb) (w 0x20c23cfc6c10f3d 0x1ae457348318d2a 0x3446306857095cf 0x314a3c9c2410f25))) (q (q (w 0x18745b34c539486 0x1804350860496cf 0x18163068b348c03 0x2f323cfc42b0f3d) (w 0x10f43974b358a5a 0x28ce21e8a328e5f 0x19da40ec52d1039 0x1afc62946778d72)) (q (w 0x183c30888ce979b 0x1f8c30587e498a7 0x2a8605a8aa09a27 0x109268ac19d12bd) (w 0x278a28bc5170a42 0x3345b749e38b72 0x15446524b6f830e 0x2d0e00f8b42994b))))) (q (q (q (q (w 0x155c07584db12fd 0x182c4f144db8d6e 0x345e0e58a5e93c7 0x311a68cc7bf0cb9) (w 0x15144bf4c47830e 0x1e5c3dc4d1b8dae 0x347e22986fe9a3b 0xb9a690c4ad09c9)) (q (w 0x17c2691c2fb05fa 0x9ac1338a2f945e 0x192c1aa86fe9a4b 0x349e308885086ab) (w 0x13545dec0ed1779 0x1b0c25a84f69a53 0x109428e84c49a57 0x34b60c3872d188e))) (q (q (w 0x1312697c2bd05d5 0x273a698c52d1452 0x131c26286ef005a 0x9040d449cf830e) (w 0x15d42b788c09a67 0x16041bf88f69a6b 0x1ffc5c688be91ef 0x55c0b087ce9a6f)) (q (w 0x5400f87d09a73 0x16ba69dc7e90036 0x15443804d039a06 0x1b0c2c584f69a7b) (w 0x350606b882e9a7f 0x30926a1c3290ddd 0x1442774c2582e2 0xfcc54f4d45809a)))) (q (q (q (w 0x15dc3854a9f8d8a 0x16044a14d478d9e 0x352e2bc84e29a93 0xfaa6a6c90f0e19) (w 0x3543968d4f8f16 0x2d0408180ff0092 0xf242644d51830e 0x1e143af872301aa)) (q (w 0xbb45a2804b07d6 0x15e42728d51028a 0xf260c384a511e6 0x61c2bb857d12c9) (w 0x126424780149aa3 0x1a6435684d89aa7 0x168c21e85a09aab 0x289e0c38a26887b))) (q (q (w 0x2aaa084c1870211 0x61c4474aab830e 0x71e0c381c6911f 0x1c7a580c1871601) (w 0x61c391471f830e 0x2c960c38b248e47 0x284a396c1870e59 0x61c3954a13830e)) (q (w 0x1d860c387608e57 0x1d723b1c1870ec5 0x61c394475d830e 0x1d660c387588e53) (w 0x2f62114c1870451 0x61c4b24bd9830e 0x1dbe0c3876e92cb 0x2caa5a9c18716a5)))))) (q (q (q (q (q (w 0x61c5f64b2b830e 0x1d0e0c3874297db 0x2fe23c0c1870f01 0x61c6104bf9830e) (w 0x2cee0c38b3a9843 0x32a2445c1871115 0xdcc08b4187830e 0x1cac3ab81d29953)) (q (w 0x35663c687a69aaf 0x26ea607c617181d 0x1cac3b04d5b8c42 0x1efe50987be9abb) (w 0xa344b24d5f8cb6 0x6744214d619766 0x94433f4d63916e 0x1c7c3984d6584b6))) (q (q (w 0x1cac3a8473180ce 0x6c3e64d67834e 0x35a6464801f002a 0x35ae32484950cf5) (w 0x1dba6b6c72d0849 0x35be1c9839906c6 0x2aa25c6c16f1719 0x5e41d64aa9867a)) (q (w 0xbac34785f09ae3 0x35d61b089169ae7 0xb4268fc4511a3d 0x340452e4d77833a) (w 0x35c06787fc9a03 0x97c12e81429af3 0x28ae0c78a2a9af7 0x1e8c29a4d7d8c02)))) (q (q (q (w 0xac6b345358eb6 0xeb26b3c2cd059e 0x1e4212ac25d04aa 0x196a6bfc56b0aca) (w 0x36c535465b84d6 0xc8c5374d818a62 0x360e29189c294df 0x213255fc1c3157d)) (q (w 0x126c33d4d858556 0x238a6c3c6310c66 0x18c428a85230dfe 0x362e060895e9b13) (w 0x4726c6c6150bfd 0x186c6c7c6350c66 0x17fc15589e89b23 0x18d411b86330c36))) (q (q (w 0x1e1c1f54d919b22 0x1b041c34d938f22 0x8ee11d82371b22 0x7da6c8c1cb05cd) (w 0xad46c84d958396 0xbb26cbc3611b23 0x1945da4d998396 0xd846cc8d84976b)) (q (w 0x176211dc23b11b6 0x18d431883d50d76 0x5b429285a49b0b 0x10ac2188d691012) (w 0x16926cdc8af086a 0xd246c48d9d82e6 0x36146b488af1b36 0x19ec62b84831b0e))))) (q (q (q (q (w 0x18cc11885d90bb6 0xabc69d86350c62 0x188421584350862 0x148c2ba859c9a77) (w 0x19ec6c384831ad2 0x10c421586330c42 0x1c544738631086a 0x22bc47186330c6e)) (q (w 0x34ec34a86bb0d6a 0x225a457c8d30476 0x18346ca48d38396 0x34ec5da884c9a77) (w 0x22be457884d050a 0x22ba5dac70905d9 0x5fc2da48af8556 0x361636087149a77))) (q (q (w 0x70c6c4c3e10c01 0x35a42b6889709ce 0x18d465788bd1b0e 0x239c2158431086a) (w 0x8ec45788db1b0a 0x353a11dc6370c66 0x186c46d442b8e5a 0x1baa11dc23b115e)) (q (w 0x1d8c5af44318d92 0x22be6c789e8886b 0x17f40e183e114c5 0x32bc45e8b5f8bfe) (w 0x17626a7c6330c6a 0x239a62bc5db18ae 0x22f42ff86c111ee 0x22bc2ff4d87995e)))) (q (q (q (w 0x363e02b89e8915f 0xb8a6cdc1551391 0x128433d4d9f8626 0x8c415886310c66) (w 0xefa6d0c23b046e 0x239a01fc03f016e 0x2de46482851396 0x272e11d887b1b42)) (q (w 0x18cc4e586c1115d 0x2722457c2370c6a 0x186c45749cb82b6 0x21ea6d0c61d115f) (w 0xb9a05bc23b016e 0xd846624da3949a 0x232405b86c10e3a 0x21ec14286330c6e))) (q (q (w 0x3843bb40b78476 0xcac16d880901ce 0x238c1b083910626 0x18dc36089cd0e3a) (w 0x8ec43d82850c66 0x22bc0fd820103b2 0x1dde1b682ec81c3 0x21ec0e180e111ce)) (q (w 0x2d3c27240e18476 0x18cc0708d869b4b 0x1a5469e40e18c6a 0x70c47188090bfe) (w 0x278418983250646 0x18c431986370722 0x8ec43d82850c6a 0x239c360871c9013)))))))))) (w 0x18cc31b836106da 0xc6f 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026938924687958057),(2,67),(4,122602056712224),(5,125908511531215),(6,1026920227353051177),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,127557309087877),(27,1148544913472413864),(31,7342691439533838475398),(44,1108007568553951367),(60,1062977070777794597),(63,9408947493957323702462),(64,62871706577752443885592712),(71,8117535783463230546077),(72,38884340957047103400135936313234882695),(73,959367887847751827),(74,122607224676495),(75,1062977069301235887),(76,8449478080004202143892),(77,62871263855893024783581320),(91,1058472921059279025),(94,1013431975841890449),(95,4026966045),(112,8671014676765531873457),(123,436884902144081949),(124,1044962121103302852),(132,262466865186185465618499870747),(134,1071986467646464175),(135,1139534415078768788),(136,123709823385745),(139,4362584124),(140,9408911464059450671280),(141,532540),(142,9076870068535266394247),(151,1098995421161300116),(152,623995532539951397781544075412),(153,1148555359436914878),(155,1139544861982818515),(156,53330676531260),(158,1548353),(163,68725651152941),(165,68723033915421),(166,1062977069368484009),(167,108312969494662),(194,50583642480708),(195,15089819494550180372486),(196,3837386693622905561120),(197,14966317181),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599370608644),(220,810742502202318980),(221,1026919682631073957),(222,1026915284316102788),(223,1026919682362613892),(224,1026919682631049348),(227,2150190453584585897409895756611588),(233,10847144907794660253702),(238,1139516820744904864),(239,126455515504774),(244,125908847091925),(248,1148553160413692070),(260,73751411787513494880026761),(270,1108007568822427798),(271,468429889805295621),(274,981902380337037398),(275,9408947493956987895931),(276,1806001728584532012),(285,15772164273),(290,414377900465856589),(298,1067459227310989472),(308,9003074085041039106244),(330,77078097852481246535712930),(333,579414276066945884368210755729),(338,631420149317281386353048944785),(354,1148557008301367453),(365,846777897163456660),(370,69827377741886),(385,77078097870502242115002530),(388,1040434),(390,1148553159809392795),(391,292768063391268881),(392,70126147096801536703266948),(412,572024229395554366),(413,1031430430090764457),(414,8633945525139679756445),(416,8633927506343123763357),(425,7084401004151520624668),(426,139102986346669),(428,9335106447525364908189),(431,1135011022027219100),(444,69827176415291),(448,9408893426020367302818),(473,80273342496835),(477,224307217989731),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,3911169158622877433922),(486,1459212463857246212),(487,1459221259950268420),(495,1026937276964839556),(500,1468220762757849094),(501,1468229558850871302),(509,999917328668999815),(510,1035945575865442438),(523,140204712960220),(526,1648386740299874343),(527,572024229395554336),(529,1148541614803312848),(530,15053020595190753755202),(532,923326993851793540),(533,30830486412040401280090116),(534,932334193106534532),(536,69827377856604),(537,986377388634980484),(538,33551602663459632861003820),(539,119860593524899),(542,53332622811168),(544,8560316187478465282246),(567,38387453479846891496267846),(568,1139534415078768836),(606,4501446957881608413234),(617,120960574849172),(621,139102516584605),(631,122060220711062),(634,123709488226454),(639,52232909922324),(645,140202833797280),(647,12684107808),(648,73752924434039987816964244),(651,123314344747336099095494722),(666,2150173130585465956269840052797468),(685,572025876515348512),(696,468430992873914404),(733,56631627399206),(735,15436906723),(738,1098999269653364768),(750,1062977070777794724),(753,172881056695185275556332245608118544809988),(761,9408947493956988100806),(768,1071984270166769830),(770,60480052568105),(795,1058472920923775039),(799,1639370194458083372),(800,1639378441399271468),(809,1135037413527748780),(813,1648378493358686257),(814,1648386740299874350),(824,1144045712428351662),(827,631425893670486598186979205282),(846,1148557009039925461),(873,15053110685878018850874),(879,74357940935341590908985522),(880,76473118406819920859414704),(882,981897982156210240),(883,292766964349378577),(895,139104060407996),(897,6510272582),(899,1139548161054449757),(908,140203706269886),(909,125355601207437),(911,1751936540138848260),(912,1040422),(913,1769950938648330244),(914,58830852235332),(915,9335097462319832473764),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,468429892288651341),(920,19948751844240868136501252),(922,3350793),(924,69826370846779),(925,56631627472937),(927,1044943978355630216),(928,1148557009711014095),(929,207993875794555023565875363844),(930,3318037),(931,743153319124181060),(932,712771),(934,1076417492459208774),(935,3285285),(937,3350821),(940,1769972931565568044),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(949,1144020420103487504),(951,14905446628855839596585),(952,810740302977540228),(954,3350845),(955,8523358246),(957,58830852235300),(958,3252549),(959,3318085),(960,3099395315889445421062),(961,2679109),(963,3252551),(964,3318087),(966,14794766178158820032578),(967,14942340130748496445506),(968,14610298737421724516418),(969,563007134804353069),(970,3252585),(971,3318097),(972,140203236368560),(973,1071984270166909094),(975,1148544912331382946),(978,990910129817165981),(980,80273342496875),(981,756685010740740136),(982,1026900988382969956),(984,954843394345042004),(987,864771401797632064),(991,1652857348336697348),(992,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(1000,657604719426961424),(1004,139103590383803),(1005,1139511872942645421),(1015,68723839295520),(1020,76473560916982665657426068),(1021,810728206269186100),(1028,71032952232064886105423925),(1033,562985691710398496),(1035,8744801651410431770822),(1037,631425893227580086235621040293),(1038,68725181653069),(1040,127008492937429),(1043,12064648055249806393410),(1047,3984965149811403989012),(1048,76473671809121789301661864),(1050,3837107435808439205893),(1055,9408979012006949699732),(1067,9335065928322052685958),(1078,532533),(1089,3984965149812410720297),(1091,3837377668281373466665),(1093,2150098844208105591415719610859524),(1095,2150098844208105591415721020260358),(1096,9408974512256620175567),(1097,125909182619784),(1099,6308945958),(1100,604183654732200676539210301577),(1101,532530),(1103,626466878999079603339101806748),(1105,1071984270032773325),(1111,129208119861416),(1129,56631157776425),(1141,1098999269652856979),(1142,4362567709),(1143,463924093772251215),(1144,8523849822),(1145,6308946005),(1146,68726255427661),(1147,1040471),(1148,125908847075476),(1149,1103494072113733764),(1150,5704745013),(1151,1148536116574019782),(1152,57181517430822),(1153,5704687648),(1154,8523849825),(1155,981901280825409620),(1156,108307600261140),(1157,1071984270166614182),(1158,140203706269907),(1159,1007678),(1160,1040478),(1161,6308945971),(1162,9408893443614701092999),(1163,507957),(1164,1148557009039884501),(1165,50583374045204),(1166,1148539965200285846),(1167,8523538517),(1168,117112082702469),(1169,8523358258),(1170,1067452076055625780),(1171,1139546511787262172),(1172,495453140528439366),(1173,1148557009576755388),(1174,66498004196050638557839424),(1175,13540387581146570522690),(1176,15101313244),(1177,1148557007965880501),(1178,1148557007965921461),(1179,51682885673030),(1180,1049444273005002792),(1181,9335151507164830122180),(1182,9335151507164830122197),(1183,9003074083391570215081),(1184,127008023134358),(1185,69826371108951),(1186,869299194305118377),(1187,1099002018432434381),(1188,1148557009576886460),(1189,122060220317831),(1190,69827176415297),(1191,103908211408928),(1192,1026943867390058592),(1193,9113790554088039424148),(1194,8633945523490613698722),(1195,7822288786995836600404),(1196,120960574922900),(1197,869298094323605664),(1198,15101296800),(1199,3557064724),(1200,139103590645948),(1201,139104663273524),(1202,262470492037476332793191841836),(1203,9408915966558156980386),(1204,9002857885867424587923),(1205,9002970478057333629075),(1206,968383332164452484),(1207,1148547662922252463),(1208,1139548159443902652),(1209,1139548159443738805),(1210,1108020212937572502),(1211,1098999269787607188),(1212,572008835561603134),(1213,9335178535360200933549),(1214,4026966036),(1215,1139548159443640477),(1216,626471412987466033258678304930),(1217,105007722922016),(1218,1139527817807241364),(1219,9002857887516893552804),(1220,9335178535360133603501),(1221,139102986543292),(1222,139101979771037),(1223,117111746961555),(1224,15944260919304),(1225,1044936279962443912),(1226,139102985756733),(1227,47834460618772),(1228,69825498669118),(1229,1139541563179573456),(1230,9335052421375286984858),(1231,1139534415682732237),(1232,382843355748802580),(1233,1040432680804884615),(1234,1139548159779184797),(1235,1144045712428294318),(1236,1071984268623323333),(1237,9224371956933029240979),(1238,1139538263033618601),(1239,869295894495019144),(1240,74357940935342691024781490),(1241,117111746961556),(1242,127556502822921),(1243,69827377725500),(1244,69825297129510),(1245,1044961022799683748),(1246,127557107744904),(1247,127557644689544),(1248,45633759518740),(1249,53332622934081),(1250,274854729019115366590001463342),(1251,1044962121573073032),(1252,69823350833184),(1253,8523358256),(1254,1148557009711120606),(1255,1393962650317358500624415881583126218140696582),(1256,563003286044188704),(1257,9335106447525834768546),(1258,69827377741889),(1259,4026966052),(1260,127008023117960),(1261,554002134774620196),(1262,572010484829143110),(1263,76473561146694288360972484),(1264,4161183782),(1265,463926291520200745),(1266,69825498578976),(1267,53332488618049),(1268,95668787273862),(1269,109413085282471),(1270,604186074354943536038968729682),(1271,3837377660034230853670),(1272,122604070346817),(1273,76473634987712128990462130),(1274,414377900465627165),(1275,436895898602479645),(1276,8523259942),(1277,8781695128557029662812),(1278,869299193499615293),(1279,8781695134059420057773),(1280,130857454665901),(1281,76171108339870595209101516),(1282,101716705206406),(1283,1148555905367113890),(1284,97318054715526),(1285,98966516178965),(1286,114905475416096),(1287,130300517498972),(1288,604184865318429912086009036892),(1289,1787965337157812228),(1290,869298094524981415),(1291,414377898519330836),(1292,869298093920936096),(1293,76171108339870595208839340),(1294,69825498677280),(1295,68726725247014),(1296,2751725585),(1297,74357940935341591244529842),(1298,563000536660975669),(1299,314473646127153998484904353836),(1300,563017029805252677),(1301,8634116660276118233255),(1302,5704687652),(1303,495453140528119846),(1304,563009333223923732),(1305,563007134804615245),(1306,8633945525140149616802),(1307,68725651431484),(1308,563003285440069692),(1309,105565935485101),(1310,53332018757661),(1311,9335151507164830122148),(1312,1071986469257322701),(1313,9002839869819446468756),(1314,46732801359908),(1315,125908376780947),(1316,9002857884215941685285),(1317,105563586043937),(1318,69825297104947),(1319,436895898602283028),(1320,436900846605959197),(1321,53332622934045),(1322,127008023158934),(1323,963849490866184201),(1324,1220640),(1325,532518),(1326,1148557009711120574),(1327,434214),(1328,679974),(1329,5839044646),(1330,8560320698775009263749),(1331,29139205685253),(1332,68725651243059),(1333,563000534983155732),(1334,1031445275242299525),(1335,382841706011574301),(1336,4362510374),(1337,81919790981202),(1338,1108007568553975958),(1339,1564722),(1340,292766963879641105),(1341,7084252354570109820981),(1342,53332488675360),(1343,120960573808661),(1344,1098996520874180756),(1345,68723839205405),(1346,69827176357953),(1347,486445941139071012),(1348,69823350931488),(1349,130857454641328),(1350,13825794191),(1351,495453140528324678),(1352,562997787881611284),(1353,68725315903517),(1354,123708347064456),(1355,77077654945955001257967776),(1356,562996688168656916),(1357,123708347285640),(1358,9076811512392852299974),(1359,127008694296791),(1360,1108003719121903763),(1361,869298644079460476),(1362,1031445275242807444),(1363,1148557009576493229),(1364,579423947584183263095891968157),(1365,314470321470415540720478142508),(1366,468430991934406694),(1367,127558449922184),(1368,8523849815),(1369,123709823754400),(1370,139103322087584),(1371,4612235513113438691357),(1372,123709488226464),(1373,140201759989950),(1374,1013430327111319709),(1375,9076870067985173766183),(1376,1144052852139483223),(1377,9261364506677715837076),(1378,887266307975430180),(1379,846777897163235461),(1380,139105000005820),(1381,846777897163456533),(1382,9076843046387410083975),(1383,9408911461310067622054),(1384,1022420481855627428),(1385,140204511650014),(1386,130857253478576),(1387,9408911461862038323366),(1388,1013430327111630998),(1389,127008962699430),(1390,869295893890195517),(1391,60480052568102),(1392,9408965512753543241791),(1393,468430992873930790),(1394,1108012515215138985),(1395,76473782516606729610182818),(1396,123709823385695),(1397,9335106449725394895010),(1398,562996688168853533),(1399,9076870068535266418886),(1400,69827377872958),(1401,69827377684545),(1402,9408947485158747242658),(1403,9298194926832661831741),(1404,1148555360443547711),(1405,140204243140731),(1406,262473514794756239832709087236),(1407,9335115476717939490980),(1408,17282012711237326575327518455906025508),(1409,1148547662922703024),(1410,1148547662855143593),(1411,9408979023552426016954),(1412,7859141737249454235781),(1413,810733703222796349),(1414,123709958095055),(1415,140202833838287),(1416,887268507200036962),(1417,8389140509),(1418,4362510365),(1419,1139540462392541341),(1420,9003002017000365129797),(1421,1466430),(1422,7047444454062500708488),(1423,9002857885867424759941),(1424,1747442840008957956),(1425,4612172464368527310884),(1426,262468981064678267941168398340),(1427,743151119899574340),(1428,1148557009710989502),(1429,1787975785739788320),(1430,495453140528414761),(1431,64079746868077093224218708),(1432,1130538760830238870),(1433,17594132267013),(1434,563007134804648013),(1435,53332488708128),(1436,77078356106882335416688802),(1437,32040334546338520517099524),(1438,269902968788186869195566759980),(1439,490942942623146004),(1440,5704515603),(1441,8634058124478226407589),(1442,507923),(1443,53332421550148),(1444,572010485097603104),(1445,1148557008100319422),(1446,53332421550112),(1447,679998),(1448,1139544860908814523),(1449,307041168527758110209454997532),(1450,1026918033095172228),(1451,887303695062114436),(1452,802217790291433690200889655300),(1453,70730204196258027511496836),(1454,9002857884217955876896),(1455,9076870068535266394199),(1456,468430992672604201),(1457,468430992873930793),(1458,8523726945),(1459,626468995135876361187879043229),(1460,9003002017000365400221),(1461,140202162667727),(1462,139102516822221),(1463,1823994134915096582),(1464,1040432680737775752),(1465,8523227183),(1466,3355779079),(1467,1144034165945630846),(1468,5704515613),(1469,121501739794452),(1470,2751725575),(1471,76775201828339497806086180),(1472,436899746557460497),(1473,563003285440167968),(1474,16912310332),(1475,117268165960611931365933084),(1476,869298093987987519),(1477,8389484636),(1478,563003286044024861),(1479,67076786634811),(1480,68725651284027),(1481,68725651234845),(1482,1098995421161226261),(1483,69827176046639),(1484,6174711875),(1485,69825296998447),(1486,1053948428160475298),(1487,2150175604047360819385106782486544),(1488,129756332163183),(1489,1098981675520925859),(1490,869294245227577508),(1491,7084396500551491420308),(1492,37480722203628425615786028),(1493,1122336),(1494,959366236432547868),(1495,27490542460937),(1496,3984965149810598518789),(1497,32039854998555396720312336),(1498,69826438225958),(1499,9002880403865561489436),(1500,562985691710226461),(1501,4362469408),(1502,7859209291242790887558),(1503,134702322122836),(1504,1139542110049312935),(1505,118211795656837),(1506,74357498236005667501834374),(1507,401455),(1508,76170185763930494244798588),(1509,6510329948),(1510,66498779220541854063067284),(1511,9003056070092773687460),(1512,468430992873758767),(1513,9408974506756511072358),(1514,67076786634805),(1515,486445941273698340),(1516,262473817100029646078455365636),(1517,3837386691975785865248),(1518,869298644079050780),(1519,9002970490152766840979),(1520,1148545463832150192),(1521,486445941273698372),(1522,1148557009039663285),(1523,5839167558),(1524,468429892825489444),(1525,936857587298787463),(1526,20605184100368234123130393486312914948),(1527,8117382613242311696448),(1528,9335043396581295685780),(1529,9335043399330074755220),(1530,69827377872990),(1531,37480722217145821701881905),(1532,37480722140567033904218156),(1533,8523702366),(1534,8818588628804915822788),(1535,9408911461862038323398),(1536,1148555360443285679),(1537,69825297104955),(1538,69825297129531),(1539,140204712829133),(1540,3837377684776262672452),(1541,140203236507838),(1542,604181540181999570305777287332),(1543,1108016365720871127),(1544,140203236540631),(1545,68725181661213),(1546,1148545463832068262),(1547,1468220762757849127),(1548,4021840609817492029444),(1549,269901155104287026273338302525),(1550,56629211316271),(1551,6912622599),(1552,2150190453584585924434242635448324),(1553,468430992672694351),(1554,35738154803217),(1555,140202431144134),(1556,10773389459995748507652),(1557,55531511914501),(1558,563017030878896181),(1559,119859250946199),(1560,959375034069352613),(1561,1035950524204638342),(1562,76473782561664169179316385),(1563,76473782453559626918526997),(1564,139105000005852),(1565,139103590645979),(1566,9408893446911222489250),(1567,4612235513113438953532),(1568,1044961021591658672),(1569,139102986404013),(1570,123709353894045),(1571,30225949706249592599789572),(1572,604183654732200676539210301572),(1573,9003002020299101733012),(1574,9003056068993060610221),(1575,9003074085041173471396),(1576,1108003720128938134),(1577,126459138875433),(1578,7859128219301800099880),(1579,604186074354943536044875022504),(1580,9408979022452310376605),(1581,1148557007496159389),(1582,869299194305118383),(1583,125908847075538),(1584,1139540463198052540),(1585,129757943177392),(1586,563003285842878496),(1587,563000535318634528),(1588,15101313184),(1589,46734747664437),(1590,140203303493808),(1591,1062977069435707568),(1592,335889),(1593,75566940623003906559590578),(1594,1098999269653364869),(1595,1040437),(1596,53332488618013),(1597,68725986992195),(1598,73751743860435318383739014),(1599,3557031965),(1600,6509994013),(1601,6510092308),(1602,69823350931504),(1603,140202632265903),(1604,1108007568822427783),(1605,53332488675357),(1606,9334917296341484306460),(1607,8302034753246813757597),(1608,129757943029936),(1609,9076870068535266394319),(1610,120960574529669),(1611,1013427027905642644),(1612,562985691106394148),(1613,73752924452054386326446228),(1614,140204712960188),(1615,1013431976714305681),(1616,123709958095008),(1617,1148545463832297679),(1618,1139536614907093149),(1619,53881573187643),(1620,8523358268),(1621,1148557008569802909),(1622,1013431976714690720),(1623,1071984270166999255),(1624,140202833731774),(1625,6308945982),(1626,532488),(1627,626473226745193404664540151970),(1628,1053966022494265479),(1629,1013431975707672733),(1630,434205),(1631,55529833930793),(1632,53332622835729),(1633,125908377288852),(1634,53330676531248),(1635,563000534513369133),(1636,1139540462862344349),(1637,47834259144711),(1638,9335178535359059861661),(1639,8449478083853298245780),(1640,68725181521973),(1641,1071984268623028369),(1642,74357461333510320827990150),(1643,1468229559052197894),(1644,6510272597),(1645,139102651064525),(1646,8523538497),(1647,103912372183072),(1648,14965989458),(1649,140203236565207),(1650,127557241962632),(1651,140202632142911),(1652,22542136016913),(1653,1148557009576632508),(1654,1148557008301646014),(1655,9335097462319832539309),(1656,125908511531156),(1657,1148557009174192318),(1658,140204712976574),(1659,140200484135007),(1660,572025879535558743),(1661,563003285574426644),(1662,6510313559),(1663,9261364524271848161428),(1664,631425893670486598187381924002),(1665,123709823770784),(1666,9372008966515296960686),(1667,1139538264174731440),(1668,123709957603473),(1669,1139534415213011092),(1670,139101979811997),(1671,59380540940324),(1672,463926291520102436),(1673,1035953268285317136),(1674,55528894308372),(1675,6912647209),(1676,1783494729120989230),(1677,139102919237789),(1678,2990417),(1679,139101979844796),(1680,5839044627),(1681,4094124070),(1682,468430989384081446),(1683,1144006672785416293),(1684,604181237950603219490953248902),(1685,9408839397120100843670),(1686,170158797759864816824706172686144343425028),(1687,311315),(1688,563017029335531597),(1689,10773348927599706152964),(1690,139652338819167),(1691,76170222544800060187263008),(1692,85771571437601),(1693,1013430876397641873),(1695,9408852905719624155286),(1696,3984965149813551570985),(1697,563017029805154349),(1698,122060220211335),(1699,69826371084375),(1700,8523726935),(1701,6107619410),(1702,8523726910),(1703,135255702700263),(1704,2576128491667288936085707345477676),(1705,8634089656273022886021),(1706,1022438075987951764),(1707,252559716987521837668862312452),(1708,12876304794493026664514),(1709,125909249728676),(1710,262463237744553761983627837444),(1711,274853519207743932435632537604),(1712,17614096561584327188230061121174118446),(1713,8412679160296561352741),(1714,1071984268623061157),(1715,2028404386586195586886435954900998),(1716,1008926177124515936),(1717,139104194724045),(1718,262470492037476332790507159556),(1719,14905446628855973748768),(1720,7121298999746992775313),(1721,60480119693350),(1722,1564725),(1723,454892702778335252),(1724,116558701961237),(1725,8744747577974843482260),(1726,589330189420618157237992784041),(1727,119687567288493311217205314),(1728,562996686692458525),(1729,563003286044188737),(1730,1148555359906750654),(1732,1071984270166507591),(1733,9999654948),(1734,9076870067985376362662),(1735,95668787273879),(1736,56629010014249),(1737,262474119257666047147430658054),(1738,468430989316923400),(1739,105010273099817),(1740,6912720937),(1741,69823350833181),(1742,53332488618001),(1743,9002826357370357186621),(1744,129208254521521),(1745,69825297104934),(1746,5839044670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753630,get4 s2753630 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753630 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc070880910c9 0x187411d887b0c6e 0x12bc23840b7915e 0x239c1b6897881c3) (w 0x1802238c5ff0d82 0x239a31bc6331b42 0x70c1018bff1372 0x21ec31a86330c6e)) (q (w 0x2dc2b188af0476 0x186c2fd8d4e8407 0xfcc45e84710406 0x158c10183e10c36) (w 0x21ec31a8633016e 0x2b1426c40b78476 0x11c60ad83968407 0x173a2fdc02b0349))) (q (q (w 0x1fa231ac249049a 0xdac1cb82ad02be 0x18de11d887b050a 0x18c4319849f0cf5) (w 0x8dc11d82310562 0xf9c55642318c6e 0xac61248398846f 0x18de365851d0dd5)) (q (w 0x236a404c56311e5 0x21ec1b580b71b32 0x8c4313884d0476 0x1a5435282dc816f) (w 0x8ee0e587768463 0x1bb23bbc1950599 0x65416948658d92 0x22be25284c490f7)))) (q (q (q (w 0x19f245ec19d0599 0x2dc31886330c4e 0x238e0b9810291b7 0x127c3f488e780ca) (w 0x25e61b08d988fd3 0x18cc05b87e90d01 0x1fa646d884d0c62 0x1a043f4849b1191)) (q (w 0x2de05b86310c66 0x34c318c0c51841 0x1fa601e81b88c67 0x1732426c56d09cd) (w 0xb32464c5d11852 0xaec17342b7856e 0x6963a881a491b7 0x1ed2556c51d0309))) (q (q (w 0xf2c2e84ac58e52 0xf9c2dd419f833e 0xc4c65441cd839a 0x25de35b89769853) (w 0x284a69ec0d71341 0x1baa6a7c75d0392 0x1bb26c3c6cb09f6 0x1bfa6d0c6cd063a)) (q (w 0x5d44094da78626 0x36ae2958a529b53 0x36b6024804714c5 0x1d826d7c04b0e59) (w 0x34c21b3c37106ce 0x18f44b24db1894a 0x36d62a88cc89b67 0xbb2536c0e914d9))))) (q (q (q (q (w 0x72c52d4db78386 0x36ee25086809b73 0x17c26dec2410599 0x244c44d4dbf8d0e) (w 0x149c5c04dc18ade 0xe440f189e09703 0x8de0e882369b87 0x371613682730be1)) (q (w 0x270a6e3c15714a1 0x1ad42ed4dc98a2a 0xd840e189e09b97 0x373e34a84f09b9b) (w 0x257a6e8c0dd1425 0x15bc2714dd3832a 0x375e03081009bab 0x3766024804b03ed))) (q (q (w 0x56c07f4ddb87d6 0x3ec15881a89bbb 0x139207dc1f703e6 0x237a0d4c72d07ce) (w 0x231440288dd058a 0xf1c60484c48563 0x1a3c32e85f09813 0x1e343d385369bbf)) (q (w 0x1e9e18983988f1b 0x3786212873500cd 0x37663968dd909c9 0x378e28e86cb0ddd) (w 0x21426f2cd4b0849 0x15446f3c92b19ba 0x1bb26f4c6b906ae 0x12465a4deb8c7a)))) (q (q (q (w 0x34bc3158d6c9bdb 0x1d7a6f7c1cb0c0a 0x34bc3c281e50ef6 0x36b46f7842b07d6) (w 0x40427f84430796 0x119c3a484c70992 0x1e1647984a509ca 0x284c1b4836d1a31)) (q (w 0x34660e68d990c0a 0x31c06a84670855 0xbb41c581f69bdf 0x37bc5be81c900c2) (w 0x1e1406a80c71a32 0x129427284670e92 0x36b46f041f791e6 0x13fc22183cb02e2))) (q (q (w 0x131c26480ff0202 0x129427284670e92 0xda459d438b91e6 0xaec42789cf1a86) (w 0x140442286931bd2 0x284c2128d7f09f6 0x16e41f381a91812 0x129427284670e92)) (q (w 0x1fcc06380d511e6 0x7dc425838b01a2 0x119c0fb884b0792 0x12943a484e511e6) (w 0xe2e1a58c8c83ef 0x140629f854f0dc9 0x2f9c3d184670eb5 0x132422184ff0a6e)))))) (q (q (q (q (q (w 0x3fa29bc4a5098e 0x1e8e25284c70b36 0x7d24e7cdd70e59 0x323603084e50096) (w 0x16e40d48c091bc9 0x129427284671a33 0x1e1406380d511e6 0x129427284670792)) (q (w 0x1bac4704d4391e6 0xd2415982e30d72 0x201c34981950986 0x18b43bd872510f2) (w 0x3446a186290c5e 0x129400287850182 0x56403341f783ee 0xf2c6d684250e6a))) (q (q (w 0x3fc08084ff0886 0x139423384c70992 0x346239ac8f3094a 0x1394233884b107a) (w 0x32823c2c8f3094a 0x211268cc17d0aa2 0x119c1e44de18ade 0x31c3c284a509ca)) (q (w 0x20f4425873501aa 0x7de0fb878591e6 0x379638086c70e15 0x329646b8ca51199) (w 0x10326f4c6cd0dd9 0x1f9c6f7c49d0c42 0x166c57e88d1118e 0x119c02e806300ca)))) (q (q (q (w 0x139408080ff07c2 0x13fc1e283b50886 0x7dc25284c70992 0x154443e4df191e6) (w 0x1cb46998c8c9be7 0x1c323a9c7531bb2 0xd5c4954dd986da 0x1fdc43e887f0d7a)) (q (w 0xbfc0a44df590ea 0x1dbc04683650726 0x14b4212408d850e 0xbfe28a88791bea) (w 0xdac5be8d990855 0x160417f8df782b6 0x139423380d109f6 0x31c3a4875311e6))) (q (q (w 0xb1c0fb8df101aa 0x90c0fc42ff894a 0x1bcc36683350492 0x34cc6ed43359a62) (w 0x1c7c3a783e7191a 0x1d4c3c5876d0ee6 0x365469981f48e9f 0x1cac21587510396)) (q (w 0x1fdc6f98df48edb 0x111419a4d3390e6 0x1f5a19ac4a5098a 0xcd402e80651bde) (w 0x21cc212874f1a66 0x13941f0887510f2 0xf1416387490ea6 0xcd62528d4b098a))))) (q (q (q (q (w 0xcd23a7c621081d 0xbfc2b785811bee 0x31c06a80d103ee 0x139423387491be2) (w 0x235217fc8f3094a 0xcd640188c31a32 0x29266658a491919 0xd245248b2d0855)) (q (w 0x18b446888070d7a 0xdec6ef4a498c56 0xf240e58d9905d6 0x1d4c3e284e51492) (w 0x160425282c70e92 0x139423380d10182 0xbfc25280d5018e 0xbfe0fb88f31be2))) (q (q (w 0x2bf23e2c029188d 0x139408084670052 0x110c47984ff1493 0x2cb625284c70992) (w 0xbfc0fb884b107a 0x91612285a49a67 0x21442de86c119a9 0x1141f385771092)) (q (w 0x212c41e8c4715fa 0x335623383e1108e 0x1d3a2f6c5ed05d9 0xf1465a874f80ba) (w 0x13941f081f7108e 0x376e17f883b094a 0x20f42128ded0e59 0x20ec27284671096)))) (q (q (q (w 0xd5c6f34ddf89f6 0x14546ef852d109e 0x211c35e8ddb098a 0x1fcc06380d503ee) (w 0x12944798d3301a2 0x33526edc2ff1076 0x129427280c701aa 0xbfc69981f711e6)) (q (w 0x10940d483c899ab 0x20f466a84c509f6 0x119c06380d51096 0x34cc47984a509ca) (w 0x10c44274cd585fe 0x1a7c36089a510a2 0x21242de8617178a 0x377e1f0804507ce))) (q (q (w 0x8fc1c082af0759 0x5640a287d31676 0x2144407884b107a 0x40a6f3c0b70b02) (w 0x377c2158de70e9e 0x20f41e284c3088a 0x119c1f080c701aa 0xd2447984a509ca)) (q (w 0x21140be81f7108e 0x34cc06887f31bb6 0x21a6efccd505fe 0x35ec2d881b7093a) (w 0x50c4278db517e6 0x377c26285150a5a 0x21140be8cd50872 0x3040fb8847094a))))))) (q (q (q (q (q (q (w 0x376c1a488f30ac6 0xbfc69980d10fe6 0xb4a0fbc8f30ade 0x35040ce82ff8dd2) (w 0x18bc616887899ab 0x8a43b94d338c52 0x7c3fd4229866e 0x14dc09480fe8ee7)) (q (w 0x35040ce82d30c52 0x129426384c9076a 0x35ee6ee88528253 0x218c52441298252) (w 0xae43494a49876a 0x2cb43e2862f0c5a 0x4a43e2ca490202 0x110c1da84ff1bae))) (q (q (w 0x4a625284c70992 0x12942638cd51af5 0x4a60fb88f30252 0xed427f8dd70f89) (w 0x129426384c90886 0x1f1664f87d489ff 0x40407f806502a2 0x131c28a856310ba)) (q (w 0x1eec3204a49894a 0xb4c15c8635139e 0x35040ce85c3148a 0x132422183b51492) (w 0x170e27f84a5098e 0x5f408080650f89 0x2a4466a87f510ba 0x145427f81290b86)))) (q (q (q (w 0x158c0fb84a5098e 0x21546a1412991e6 0x1be227fc0d710c6 0x160443486d5124a) (w 0x1ad4505885d0aa2 0x35c27f885f10ce 0x1d440e380fa8b87 0x1cac1f5808d18ce)) (q (w 0x184032852d0e7a 0x1fbc27284251656 0x15fc6a5815b196a 0x31c06b87530f16) (w 0x218c42985c3094a 0x35c42a88f309fe 0x21a046c12903ee 0x1b5c244849d002a))) (q (q (w 0x16c40a1825f0c9e 0x36d41a886b50dfa 0x21e05b817d0aa2 0x3ee00a801b0ee5) (w 0xf241f3874f0ed9 0x109429684c5078a 0x13941f084671a96 0x1d4c046808710ce)) (q (w 0x218c42e84ff10be 0x35c50580c710aa 0x7dc25281290182 0x402046c8f30ac6) (w 0x234094c0d500c6 0x684169408d99b2 0x2343c241c78642 0x35c425883d165a))))) (q (q (q (q (w 0x7de0fb808d1072 0x102227fc3291bd5 0x1cf630d85c38936 0x1a123a7c61b0811) (w 0x217a3a9c6430c42 0x1db64338869082e 0x200a3b9c3191bd1 0x1e1636a841712fe)) (q (w 0x1bfc5f886390e8d 0x1f1601288348e8f 0x20d6012802b03f1 0x203465283570e8d) (w 0x18bc31686928e8f 0x292630d8c14939f 0xde2548c72511a1 0x198c30343798da2))) (q (q (w 0x2fc631084088da3 0x67415a81970bc5 0x329623085a28bc7 0x185432f85bd17fd) (w 0x14b428e879099ab 0x230c2a888029a83 0x190c31085dc9a87 0x376e2a884169baf)) (q (w 0x1d7215bc31d056d 0xd961b28ddf86de 0x379e35a86f70bc1 0x37a606e819b12bd) (w 0xb9c182c3050d25 0x2fbe5f788629bd7 0x21d26f7c68b0dd5 0x23726f8c87d082e)))) (q (q (q (w 0x335c2ce4df39492 0xc4c43d8afe9beb 0x259a43dc64312c2 0x1a8457a89cd060e) (w 0x375c2ec818d04ae 0x2b2432186b50c42 0x1dc24b3c0b70daa 0x197c6c247718072)) (q (w 0x1bcc222863e9baf 0x16f432f8d8c9bef 0x72c2fb4d8d8d82 0x37ee3bf87509bf3) (w 0x14f42a6874101f5 0x2dc42e88690eda 0x37f635385d881f7 0x23644688d8d11c9))) (q (q (w 0x380630a85d89bff 0x217c4348d8d10c1 0x3816016842a9c07 0x70c0e58d8d11b9) (w 0x38260e583ea9c0f 0x4b609681270725 0xe02700c5bd1c01 0x2dc11e4381816e)) (q (w 0x24605b8090847b 0x286a40dc0b71035 0x2dc1ac4a1b816e 0xd0605b834086b3) (w 0xcf251ac0b71469 0x2dc501433d816e 0x2bae05b8aea9407 0xa6a4e9c0b713a5)))))) (q (q (q (q (q (w 0x2dc00a429b816e 0xa9605b82a4802b 0x6a4c0c0b71301 0x2dc00f401b816e) (w 0x245605b8914803f 0x2b9a181c0b70605 0x2dc14a4ae7816e 0x19de05b8676852b)) (q (w 0x2a5a5cec0b71739 0x2dc59c4a97816e 0x30f605b8c3c9673 0x32da5adc0b716b5) (w 0x2dc4aa4cb7816e 0x2d9e05b8b6692ab 0x354a65cc0b71971 0x2dc5a14d53816e))) (q (q (w 0x2aa605b8aa89687 0x28aa6bec0b71af9 0x2dc6804a2b816e 0x340615d8dea816f) (w 0x2e3a6f5cb8b11c1 0x543fd4b8f8d9a 0x38361b487609c17 0x383e002802d15f9)) (q (w 0x2e1a046c1e10119 0xdd44b24b878e52 0x384e29886f29c23 0x5470ac01f0f81) (w 0x385e24984891972 0x3866249848916ed 0x5400f801b0f95 0xf1c0d484249c37)))) (q (q (q (w 0x131c2628b99018e 0x28d270ec4a51856 0x19543414e1f8cce 0x388e24d86271c43) (w 0x38961a4817d12b5 0xf22684c17f1a11 0xb6a1e4c7491c3a 0xd4e06080d106a6)) (q (w 0xf262bc857f0791 0x214c713c0d7098d 0x389e71388689c53 0x61c715c2b51995) (w 0x387e70f83a89c5b 0xebc1d883470701 0x28d41c083aa9c5f 0xa8671782970542))) (q (q (w 0x34446180991001 0x1a9414a40998182 0x333c1708bb7068e 0x34440181b10d7a) (w 0x30417785631c4a 0x203204cc1f70132 0x235c0688ccf0692 0x7dc1e480990182)) (q (w 0x26625284c70ade 0x382a717c6470701 0x31b4718c01f0036 0x188c6508cbb0a7e) (w 0x217c0be85630556 0x15bc50580d710ba 0x26471381f70792 0x26625284c7094a))))) (q (q (q (q (w 0x1bc2713c4dd1a69 0x18e457d82e30626 0x177c2ee86a10d5e 0xf1435e81b10c46) (w 0x21f42b180c1098a 0x38a4046883b10fe 0xf2404c8875094a 0x282a04cc4a5098e)) (q (w 0x282a68cc85d1a32 0x30442f885d010e 0x333c19a408781ae 0x30406880870696) (w 0x12942b784c70dc6 0xf240fb80990ac6 0x206c15f8954810f 0xd2c5d182db05be))) (q (q (w 0x2ce44a243358d72 0xf2635c834b1746 0x206e00a801f0f55 0x103c7028e1d1271) (w 0xf841e2805d1b5a 0x31c25284c509ca 0x387443b494590d6 0x1cc207861f1272)) (q (w 0x251408181730fae 0x131427283c507c2 0x20ec2b585650f46 0x131a49cc4a5011a) (w 0x21cc4d287f701a2 0x1b542528e291272 0x21e04c808710fe 0x26635282bf160d)))) (q (q (q (w 0x38b249cc69512a5 0x1f40214945894a 0x1f619286f28087 0x254e396804909c9) (w 0x12940ba80c70206 0x381634582cc999f 0x279c667843b0849 0x1294262802d1732)) (q (w 0x254c65a443b9236 0x1421284a5018e 0x21c262802d0afe 0x254e2bc891b094a) (w 0x296c5a28daf09c9 0x15fc2bc842506d6 0x36c4345889a9733 0x2f3a667c08712a6))) (q (q (w 0x4f417146198c32 0x1af431285df0d5e 0x254c1e388d50362 0x13141e28ccf109e) (w 0x234252891b0182 0x6c70a413d810e 0x9041c84953802a 0x74a5e7c2cd1ace)) (q (w 0xc843b04d678bd6 0x21b44334daf862a 0x4f6043813d199e 0x2172667c32b0fe5) (w 0x38143774e1581ae 0xf1c0168b989c3b 0x129404384c7098a 0x24a420e85ba9c53)))))))) (q (q (q (q (q (q (q (w 0x38a60028e28883b 0x10ee2b585650875 0x38b631186430bb9 0x158c3c289671a85) (w 0x131c068843b027a 0x129404384c5078a 0x1abc31285de8877 0x20340d8835705c6)) (q (w 0xf1421d86b911ae 0x131c26280c101a2 0x7dc09e84a51c52 0x350e18988ec8877) (w 0x129442f83c71731 0x1314016800510da 0x1294043843b098e 0x2494350893e9733))) (q (q (w 0x1ad42e086e301f6 0x24fe32a871881f7 0x4f404680fb1071 0x129421d84c5078a) (w 0x1fca07dcb990ade 0x376e04688451bb6 0x2b2471683130eed 0x3ec15a80db1bb6)) (q (w 0x4f436a856f1732 0x129426384c5078a 0x3ec436886881f7 0x1bfa043c43b010e) (w 0x189c63140fb86b2 0x40c6d68bec827b 0x5f4150443b81aa 0x3546d6872c8eef)))) (q (q (q (w 0x2e6607f81031682 0x35439ac7351659 0x2d14176804b1426 0x2345f38b99028a) (w 0x15fc596c4250f22 0x13ec29680051733 0x14b45cc4ddb810e 0x367a5ccc08709f6)) (q (w 0x23541c786bd0362 0x1a3c59d8c09051a 0xdac44d842b0566 0x40c43e87eb1b5a) (w 0x12940a8817d02f6 0x3540638ca117ce 0x1e3422184c90182 0x232c4058be708ce))) (q (q (w 0x14542b184a51bb6 0x7dc002808709f6 0x2cee0a980fe83ef 0x7de0fb8d9f81a2) (w 0x226c3478c090f09 0x1e3422184c9186e 0x1b8c2b784fb094a 0x21c28a89350daa)) (q (w 0x14bc59647858afe 0x13ec0fb857f0f0a 0x7de002856f010e 0x14be35e81b10c31) (w 0x1e8a30cc0c11bb9 0x13ec2cd85210876 0x1db221dcbe708ce 0x214c44d868f1812))))) (q (q (q (q (w 0x344505878d02fa 0x1454252815101fe 0x21745f3846709f6 0x21c42a8b990876) (w 0x2e6421d885d1942 0x215404385150ac6 0x17c08141f783ee 0xdec1978e108a43)) (q (w 0x10944a2891712fa 0x222429684fb0b37 0x1e160fb80870a46 0x1e8e14c82a30479) (w 0x1e12596c6270426 0x222429b47858afe 0xb1c2b78e15197a 0x166a29bc78503ee))) (q (q (w 0x14b400284fb0afe 0x1a4a2cdc1f7010e 0x1c8c36987551ace 0x132406e80cb128a) (w 0x13941bd83750886 0x15fc48b878d05d6 0x21c27d808d0b36 0x129471585370b2e)) (q (w 0x14de0fb8005056a 0x1d2c34985c7034d 0x2cc396871f0da6 0xbc18d8123065a) (w 0x14c44af82cf0992 0xad4002853701b6 0x23425281f71c56 0x2032059c08709f6)))) (q (q (q (w 0x1d1c43441239676 0x30426180d101ae 0x1454046843b0e6a 0x376c47488a1010e) (w 0x335c2d140878166 0x7de15583ac8167 0x164a043c08711e5 0x10ee5948a5d08fa)) (q (w 0x274a29bc5450dc9 0x1bec342859b84f2 0x1ae432484951ad6 0x1e8c33386808da7) (w 0x1bec225834313a6 0x1ae436a86490df2 0x1e163d084868e8f 0x5400f801b0041))) (q (q (w 0x29246e68cf48f43 0x2e660ca85ce9653 0x260a604c6cb0a05 0x189c3414983850a) (w 0x6c40d4c378936 0x335e13681d29037 0x30da6b3cd2f168a 0x3736155862717fa)) (q (w 0x1ae41a58ac312e5 0x376e28e89c49587 0x217c49286230cf9 0x31c06a872c924b) (w 0xe5631a83949c23 0xe42043c8f7010d 0x1ad46fe4e15972e 0x38a661c86230c86)))))) (q (q (q (q (q (w 0x14426dec2431b79 0x1c9426488d10182 0xb845cc8c468a23 0x23425ccc0c1005a) (w 0x144639285110d7a 0x18a437584c31bb9 0x18bc34982b30a22 0x1294046884b0c5a)) (q (w 0x3772623c08710c6 0x311c47086b91732 0xaf444a841b0c52 0x18bc34982b30a22) (w 0x1294046884b0c5a 0x1392288c08710c6 0x144625285111bda 0x148c4038777118d))) (q (q (w 0x20b431486eb0a62 0x29cc19a47778c5e 0x1ddc5f788e10a2a 0x212c252851110f2) (w 0x247c4728863011a 0x1af464d4511810e 0x304261872511a2 0x1bb437583131bba)) (q (w 0x218c17788790c52 0x1a4c159808d1096 0x18b4252862f0a22 0x1dec4684725810e) (w 0x201a3bbc1950362 0x30406882e306ae 0x1c944708ddd0d72 0x1a4c15982ef10f2)))) (q (q (q (w 0x1ddc31684a50c5e 0x23442588630a22 0x12945ea408d810e 0x234043862d0c5e) (w 0x236068880c810f 0x1e32288c0d11001 0x2edc40a47258886 0x1c9e0d687268eef)) (q (w 0x270a3c6c6630bfd 0x387c38c49c38ade 0x19a43404a738556 0x274c37b82991733) (w 0x2fbe2b688f2976f 0x311e32186230bb5 0x10aa328c6510479 0x6ac11e4c9b8096))) (q (q (w 0x37b616f82db057e 0x21a270fc3e109c9 0xd444294e339562 0x11c3984e358fea) (w 0x38e628a89309c6f 0x327a71dc0471aad 0xa0c65b4c9f82f6 0x12345db4e3d939a)) (q (w 0x19ac36089cc9c7f 0x199c14c8ad49c83 0x19141e985dc9c87 0x391e2b18ad29c8b) (w 0x1e32118c1b10461 0x2492724c3af04f6 0xd141ac87a30cce 0x38c2492c6e31022))))) (q (q (q (q (w 0x3852725c53d0a9a 0xf842704e1586e2 0x393e32a86009c9b 0x177a728c02f1341) (w 0x326a729c6950d42 0x139447982eb08ce 0x37d449b4c9b894a 0x14744b249379afe)) (q (w 0x171c2644df58a5a 0x2b16562863e8b8f 0x318a72ac4950d09 0x56c4814e57902e) (w 0x6340c782109cb3 0xf9c1f18d6c9cb7 0x397e0e88d5c9cbb 0x131a727c3e11c9d))) (q (q (w 0x248a392c4c90e4a 0x192c11e4923856a 0x38361b18e0c9cc3 0x1ad461c86a7188d) (w 0xd643d180969cc7 0x125c5a14345868a 0x227c71486d7091a 0x1be244fcc391cc6)) (q (w 0x1ad432783d31bfa 0x399e15a8a6e9ccb 0x8a24fec36113f9 0x36c4064e698492) (w 0x14de2ac85369cd7 0x178a736c18d188d 0x1a9c56445e38336 0x16e40ce85ce9cdf)))) (q (q (q (w 0x39ce1a8892a9ce3 0x206a73ac17319d1 0x26544174e778a7a 0x1984300499585a6) (w 0x39ee1ef840c9cf3 0x72c3904e7d809e 0x3a0632583809cff 0x1a0a741ccf51292)) (q (w 0x198433d4e858cc2 0x3a266ba8cf49d0f 0x19f2745c2750c01 0x30f432f8cf51d02) (w 0xf640db85de9d1b 0xf4c6488b429d1f 0x176c2ec86d7173a 0x211430888c29923))) (q (q (w 0x19f424d86431d23 0x28fa749c6090d06 0x18444148a3f8d6a 0x18240c68193101e) (w 0x264c4aa82169d2b 0x1f643538c909327 0x324632186b51592 0x201463189f71189)) (q (w 0x324419f8351173a 0x18244248c530c86 0x349c46b49f79056 0x3a5e6488e8d1a4f) (w 0x235a74cc6091d2a 0x198c308867d0c86 0x2e747468aeb10a2 0x3a6e19f86091d2a))))))) (q (q (q (q (q (q (w 0x3a62679c66d19e5 0x19b42ff4e999d36 0x2bac5ce896e9d37 0x314c3218ac9067e) (w 0x25be36a882b0c12 0x3a7642f86111071 0x212274bc6091d2d 0x3a644b7c8df12de)) (q (w 0x137469a88f29d33 0x242606089089d3f 0x3a864078c91108d 0x2b2428a86a713d9) (w 0x27b635a864312c2 0x3a8e16381e105e9 0x33ca752c61b1d19 0x33ce575834f0702))) (q (q (w 0xf22648c6211921 0x126c3a94ea785de 0x3aa664888c28ea7 0x25ba755c1e11d29) (w 0x183c0f0891f1d2e 0x3a4a756c0871d56 0x27dc749cb9d0cc6 0x2fbc75581e1094a)) (q (w 0x21824fbc0870c1e 0x7845f789f71d26 0x3a640438eab0c1e 0x3ab419f834b15d6) (w 0x21c0f0860f1d56 0x1e3461b88c493ef 0xafc11e8a150506 0xb6c16f81ab0d5e)))) (q (q (q (w 0xea435c80c11272 0x25ba50ac2ef0556 0x203c7508e970c16 0x3a34434496f8c12) (w 0x324446b4e9390c2 0x2e260a88b889d2f 0x218a68cc0d71a31 0x2f56317862d17aa)) (q (w 0x3a6625287490e6a 0x3a62755c2ef1745 0x158c4fb856f1a32 0x1b644b94d1991e6) (w 0x26b43318515047a 0x285424d8c37098e 0xf2446f8e27119a 0x182417784a50556))) (q (q (w 0x21c305896f010e 0x26b63048ea092df 0x26b417783c91d2d 0x203a1e4c08712de) (w 0x346435c83c91d56 0xf264fb88f3123e 0x3a4a4b7c8fd10bd 0x21c47e860b0c12)) (q (w 0x293c721885c935b 0x23f441c88690fea 0x2bac4d684a512de 0xc4c1a583511416) (w 0x25be1e4891f13ee 0xd2c4b788fd1021 0x21ea1e4c3c90626 0x1f645ce496f8a2a))))) (q (q (q (q (w 0x1b5c33086e4935b 0x94468f8ac90cfa 0x176c62b85d904ae 0x21dc35a86430b7a) (w 0x784308860f10ea 0xfbc73c49f78c12 0x21fc7448852942b 0x14da527c3c9123e)) (q (w 0x1fda1a2c815068a 0x2b2428a834513ea 0x182c43a8df10c86 0x1b8c2528a4f10ee) (w 0x27dc41d88530c12 0x21c48f887f0daa 0x28ac74d43458792 0x277a4fac6c1047a))) (q (q (w 0x7ec1a949df87a6 0x2854341820103ae 0x2634372848b0cc2 0x7ee06887f71a36) (w 0x1a12100c48b1d09 0x80437284950c92 0x205436b86d90f46 0x1bf428a891a86a7)) (q (w 0x21dc1a986b903f6 0x1824308883b0c16 0x7ee1e48087068a 0xa6461b8bef10e5) (w 0x20540fd89d30cc6 0x21dc308883b068a 0x7ee1e480870c16 0x21fc48dc80915a5)))) (q (q (q (w 0x20ec43b835303f6 0x21c30486110c16 0x122c33d41fb8792 0x1b5c11e86e50cc6) (w 0x190c40a8ac90fb2 0x19f41ff8e8a86a7 0xd4c4e986630cf6 0x16f467785d907a6)) (q (w 0x182440a860f10ee 0x2cb21a9c6430d72 0x19f43428bc1080e 0x2b244e983430532) (w 0x6c471685db0d4e 0x21d432183531076 0x21c304881503f6 0x7ee1a286b90792))) (q (q (w 0xd1632f866116ed 0x1a6c34b81130a25 0xf263308c9286a7 0x39c24fbc2750cf9) (w 0x18345eb4a4f8c1a 0x2f06334867a965b 0x176a4fbc27f13ed 0x1c025ebcc5704a2)) (q (w 0x393a649c6d70a8a 0x2ad473b4d198386 0x389e68b88de9be3 0x1942627c615189d) (w 0x156437c46518db2 0x1e3c1b34e4f8c9e 0x1be43538c569ce3 0x39e62f182cc9cef)))))) (q (q (q (q (q (w 0xd6437e86510dfd 0xd6e183835a8ca3 0xb32328c5510ca1 0xec5ab4e85832e) (w 0x2d5e2c78d2a8077 0x3912607c6c5181d 0x186c50a4d2b8c42 0xcd61778334942b)) (q (w 0x39b2623c6b5188d 0x1af47474e458326 0xf2630d83c89cdb 0x2c92727c6b51c9d) (w 0x91c5fc4b258772 0x352e2558d4a97f3 0x10aa6cac60f1b29 0xbbc150442b876e))) (q (q (w 0x37b65d18dec8543 0x34a2328c6b50ca1 0xed457e4d298d7e 0x364e1db8d9295fb) (w 0x3972539c2ef14e5 0x1d4c3704e5d876e 0x34960e78d248dc3 0x359a745c60d13dd)) (q (w 0x2fec5134007800e 0x34b65928d2c944f 0x25a264dc7491935 0x39126b3c6b906ae) (w 0xcc46c04e458d6a 0x24961ab89249b03 0x3982747c56318d1 0x3a4e37e86ff0db2)))) (q (q (q (w 0x19a43414e9786b2 0x6c46234e998916 0xf146fe87009d37 0x188449d4dfd8a2a) (w 0x3a860b380fe9277 0x19ea755c0451b25 0x2824100459b8b36 0x54504c61b142a)) (q (w 0x5c40814ead801e 0x1742064eaf80ca 0x1fc2759c1031d63 0x141438c4eb581a2) (w 0x1b4c33e855d04ee 0x32ac61c86430c42 0x1b5456489d30cce 0x1b4e06887f28abb))) (q (q (w 0x10aa735ce6b10d1 0x35427282ed0096 0x382a75bcb45094a 0x382e2c38915003e) (w 0x1c4275cc0d11009 0x274c6f64ebb86da 0x211c30588489d7b 0x37f42634ebf98a6)) (q (w 0x21c30484a5132e 0x211430788c49bfb 0x214430788de9d83 0x3afc36a891a9d87) (w 0x34643884ec5810e 0x368e2b689dd1b46 0x21c762891f1a4d 0x324c73589969d8b))))) (q (q (q (q (w 0xf141e489df16ee 0x182462b82570bb2 0x190c62785bd010e 0x11a45134e6b8d6a) (w 0x12942b689dd1bca 0x289e38086c703f6 0x1ad41e489df1ad1 0xf245bb49df8b7a)) (q (w 0x13126f2c69f0dae 0x190c35a87010a2a 0x28141ff867e9d8f 0x198c3c685fd03b6) (w 0x3b1c34f86d9047a 0xf141788cef05aa 0x12942de8c4f0bb2 0x3a540fd83890c12))) (q (q (w 0x3b1432186b5010e 0x274c333867a85ab 0x1b542ae8ac90936 0x166c4f6455d8c86) (w 0x2fbc760849b0ea6 0xb54178855d1d86 0x129425d8ec50c86 0x3a540fd83890c12)) (q (w 0x39345ff42d5810e 0xdb46d142f18ac6 0x2f5c5818e6a8b37 0x190c35a80870c12) (w 0x3b1a502cec50b7a 0x315c50282570d3e 0x17641e28c4f094a 0x3b1432186b50b7a)))) (q (q (q (w 0x1e32502c0870c12 0x14544fb8c390d3e 0xf144f684c513a6 0x190c35a85bd0bb2) (w 0x3a5430484a5140a 0x259a4fbcec5010e 0x145426283c519c2 0x12944fb8ec3082e)) (q (w 0x277a4b3cec5010e 0x3b1c513869f0dae 0x313c2f2823f04ae 0x17641e284c50a2a) (w 0x3b1432186b50b7a 0x259c25280870c12 0x21c304859a93ef 0x277a2cdc1fb094a))) (q (q (w 0x20041ab8c931272 0xb542cd836d025a 0xf144cb80c1098a 0x27dc62b89670bb2) (w 0x3b1432186b50b7a 0x1294043860903f6 0x4b45f78ec0825b 0x315a096c967010e)) (q (w 0xb562de8c4f04ae 0xc4c3a982851909 0x3b14096896713da 0x21c0fd8609094a) (w 0x166e2be8eb6825b 0x27d249cce9f1199 0x2b4a4b3c7a313fe 0x24e436a865f05e2))))))))) (q (q (q (q (q (q (q (q (w 0xbc60438609094a 0x1a9c49c8ce115a5 0x21a2178c4a505e2 0x24e60fd8ddd01ae) (w 0x1a6465b89e11c95 0x2ffc57281c3031e 0x158c27083e1182a 0x2b4c360874106c2)) (q (w 0x24e436a8cf50cbe 0x21c30484a505e2 0x182c46f4939825a 0x182c43049df91ae) (w 0x254446249f790be 0x24e443689f692a3 0x24e648f81fb010e 0x131428a84171d3d))) (q (q (w 0x247c17849ff894a 0x190c2a88b66940b 0x126c7434a279c8a 0x227c29e854d1686) (w 0x313c2ec8a05144e 0xe2404386090b7a 0x190c35a812d03f6 0xc4c4eb489f9272)) (q (w 0x289e43681fa940b 0x1a12581ca0b01fd 0x2d9e1cc8285141a 0x145418987f502de) (w 0x1db442e8949124a 0x7ec3718a2710d2 0x1ad42e080870c12 0x249609689390c86)))) (q (q (q (w 0xf1416981951c59 0x12946fe84c90626 0x289e32186b5025a 0x160438885e709c1) (w 0x12945f788c506e6 0x249444f81fb010e 0x1944733880c89c3 0x7ec72287530532)) (q (w 0x179e096893909c2 0x15445058b7b082d 0x24e425285e7082e 0x38ac5e745e789c2) (w 0x27b4189836d056a 0x179c0028a270196 0x21c30481fb094a 0x24e42e0812d03c2))) (q (q (w 0x1fd40b58b028bcf 0xab414c87d50ca2 0x391427085e70ea6 0x138609681fb1272) (w 0x179e2b58dad0855 0x2542388c6b91d79 0x7ec04382f11b82 0x166e2cd88f285e3)) (q (w 0xbc244fc60b1005 0x27fc28842f1923e 0xf147638357132e 0x6c462386a71c5a) (w 0x4b417884e1094a 0x274c5a8823c85e3 0x182c41549258d72 0x197c56b49399052))))) (q (q (q (q (w 0x27b60c78193106e 0x8d43318e1f1af9 0x20b439a49ff8c12 0x78404389ff124a) (w 0x14541aa8005025a 0x27fe27084a5098e 0xd5c353898d1bc9 0x2ffa513c08d134a)) (q (w 0x7c00a83c3077e 0x1d1c2c3858d122a 0x289c36a865f15a6 0x166a3a3c60913da) (w 0x1d1c2f281fb06da 0xbc44ff8087025a 0x227c158459b89c2 0x1b544d28ea10563))) (q (q (w 0x165c27086e313be 0x21c2cd81fb05e2 0x1cd43158d4c8e8f 0x4b40f0874706da) (w 0xac23a3c1fb000a 0x165c37189df058a 0x166c3a380d119ba 0xbc427081fb010e)) (q (w 0x7c00a83c283f7 0x2b2471f82b18036 0x311c29e854d0d4e 0x7ec0d88e451cc6) (w 0x4b609684e105e2 0x7ee35386990df9 0x222a162c19d1329 0xbc60e382d30346)))) (q (q (q (w 0x206a270c6d70df1 0x33222cdc5410aa6 0x33cc49547478aae 0x245601e84d2913f) (w 0x24624cac3dd14ca 0x25ee35b86d512f6 0x269629e854d120d 0x27fe2de86171375)) (q (w 0x1e82513c2770479 0x155c532c5410aa6 0x15242a887fc95af 0xc5c193876096a3) (w 0x12ac3678502862f 0xcb43b043278aee 0xa42e8431b8636 0x192409b8b6c8a07))) (q (q (w 0x19546c48da4826f 0x852367cdb71a9a 0x4040e1805d0c3e 0xad44af819505d6) (w 0x1d625b6c2f31af6 0x355c3aa84ad139e 0x36b412482fb03a6 0x4044be826d004e)) (q (w 0xad44af891705d6 0x34644a141d3800a 0x2dee42688971287 0x3fa5e7c0e30ff5) (w 0x152442e8c4782d2 0x21a462d889f0fea 0x2164408896311ee 0x4b40f08b6d03a6)))))) (q (q (q (q (q (w 0x2ebc0e94b6d8bca 0xa925d7c2b512be 0x214c47b886919e6 0x204403287d51bba) (w 0x3fc0a88baf1072 0x17945b682f50202 0x2db62b68b7a854b 0x139a5bdccf31d05)) (q (w 0x16525d7c2eb0096 0x24c450a89850962 0x7c1de45958a92 0xf741ed84370036) (w 0x315e25184e287bb 0x1b3a642cb7d16dd 0x5943ea4c938c36 0xedc1dc89dc9993))) (q (q (w 0x27764d5801e8773 0x1d0432485870f41 0x1b54360869d15a6 0x21ca679c80d1002) (w 0x34664668c5b10da 0x215c74b81db0b29 0x76e2ab86b7106e 0x161c00d843710ad)) (q (w 0x1a7456987410c92 0x34640ed86d50d82 0x33c06084dd19e6 0x32ca0edc8f7054a) (w 0x2b4c2cac3610ac6 0x22cc34ec6d519ea 0x76e47b812d03b6 0x179e27185e709c9)))) (q (q (q (w 0x2fb242bc26d1aad 0x10f40248cf388c2 0x352c67e81030b46 0x228469a815d0e06) (w 0x1b8c74484dd11ca 0x76c15280d311ee 0x34662a98e3083b7 0x216415280c1107d)) (q (w 0x23dc434812d1022 0x253c42942a583b6 0x258c408889f0dfa 0x21740ae86d5025a) (w 0x21a467a8361054a 0x33f244fc8f703b6 0xa9442e889f0a2a 0x150468c41db83b6))) (q (q (w 0x227e25584e2854b 0x25724a7c4ad09c5 0x2a1c45e4d198a92 0x1be44618639033a) (w 0x30458c4a879872 0x2c6635b82c5110e 0x29fe4438a7f05a5 0xc6c06480d90e55)) (q (w 0x35f615a88bc9af7 0xf5431082691985 0xb8a134c6b70c86 0xae43c04d89837a) (w 0x12c426842b985a6 0x3fa6d1c6b70a82 0x200c31c8d0f0596 0x1b541898ac91292))))) (q (q (q (q (w 0x2994332867c9b6f 0x299620b86430c46 0xdd46f2c1a11841 0x16e465982cd1b8a) (w 0x31453288030c16 0x5746db80ff01a6 0x1adc64088070ade 0xaac62d8005056a)) (q (w 0x36de65e880494cb 0x36dc6408a650fe5 0x72c1754a6598b6 0x299468b8db69bfb) (w 0x391449c4a6598b6 0x182c4684db79d2a 0x252474083a89c3f 0x30462b89849c5b))) (q (q (w 0x57465e80ff0fee 0x164a4c2ca650ade 0x1c642a086f70232 0x299630d89ec8233) (w 0xb5271fce891309 0x38b216ac6430c2a 0x29945bd4e2d8556 0x1a341014e4d8e0a)) (q (w 0x3a9c6c442038946 0x4c40889490c96 0x18e45884d898322 0x246426889f70b72) (w 0x46435184170eda 0x8f41c08667016e 0xcfc4088861173a 0x3934371834b069e)))) (q (q (q (w 0xec26b476d8d6e 0x83407f80a90182 0x38b41d686830306 0x11fc46988390556) (w 0x55c3328abb0e32 0x301c62d87f51c62 0x192c1c0843b0d46 0x1db449585411292)) (q (w 0xee26e86b70b2e 0x654171815d14b1 0x234c42340a99a1e 0x1a9401d8ea70152) (w 0x1b5456483810876 0x192c31c892b0a82 0x13742cb876d1292 0x234c62a403b8d6e))) (q (q (w 0x644088d891d4e 0x1db456486b70076 0xee36a84dd0b2e 0x139c4a78bb10855) (w 0x212475f8b7d01fe 0x386c753815708be 0xec4308805119e 0x2b247268c0718b6)) (q (w 0x18e449585410daa 0x13742cb876d1292 0xea201dc56f0d6e 0x1b42054c2ab05de) (w 0xd540fd89250d3e 0x32ca106c34b12e6 0x2144054843b86c2 0x2dda368c34b11a6))))))) (q (q (q (q (q (q (w 0x8342a08553142a 0x225c27381c307c2 0x1b4446f8869106e 0x1a8c2e2420d90d2) (w 0x1adc26e8a5d0232 0x234c41d82990cce 0x165c21d881513a6 0x136c3fb81570ade)) (q (w 0x188433d411990a6 0x21dc21d8cf48da3 0x4662b781190edb 0x1a94687819516b9) (w 0x246421d8a5c9233 0x21d435b89490c72 0x1b9433286d51592 0x301c42989330a82))) (q (q (w 0x55c2b781190eda 0x46642984db0fee 0x2423b6cc0d0bc1 0x8bc1c3406980d2) (w 0xe0405b40918456 0x8ac51d40b7869e 0x1adc2ab8ccc9233 0x38a436b83dc9477)) (q (w 0x7c0774abb9872 0x2c643548a869623 0xf144414a878d6e 0x1aa431c84d91633) (w 0x2a1c18986fd0dfe 0xb1635b82c50182 0x1342543c0151621 0x188473b4b118d52)))) (q (q (q (w 0x1a025aec34f0c86 0x154c6b486690916 0x2bac5ce8b5d0a82 0x190c41286b7067e) (w 0x2d762e088251d52 0x1adc26c80c110f5 0x32b423e868090f7 0x1fa426c4bb1891a)) (q (w 0x2e745cc47e98bc2 0x2b4a19fc33f15d6 0x158c4694b998b0e 0x23146b486650e32) (w 0x24d459c8e4d0a82 0x301c42288250d6e 0x1adc0b385c4981b 0x29722e2c4db1002))) (q (q (w 0x1714351890d0b2a 0x171641289d30cce 0x19ec30d8db91189 0x150437b8d690916) (w 0x20944e986670b8a 0x16544e645c5980e 0x199417b883114ba 0x171449985411ad2)) (q (w 0x21146038c0d10e6 0x20941a58ea88b2b 0x54452c45c58b82 0x20c62a4895d021e) (w 0x2002606caeb1d25 0x13543548a3b197a 0x25f2656c85d0d6e 0x2332666c92b0626))))) (q (q (q (q (w 0x3046668d8991ee 0x32b635b885d195a 0x35a424880690f99 0x60c32480e501da) (w 0x256c37f8ac30dae 0x136c1a582ef12e6 0x1adc606822b195a 0x2542034c2ab104a)) (q (w 0x3fa248c6090402 0x21724adc9171712 0x2432561c87310da 0x30426a84a319c2) (w 0x2004333816701fe 0x25ec56184db124a 0x25ee43988250d6e 0x21cc0b38c7f10b9))) (q (q (w 0x2c0412087609587 0x352c1c7868f0576 0x98c18b836b1136 0x117c0b388c71112) (w 0x231423a8ad2871f 0x82c1028d0f0d06 0xafc31c82e3032a 0x274c3888ae71292)) (q (w 0x40c6d68b6f071e 0x1b5444480ff0182 0x82e332882502ce 0xe3e2a085531ad1) (w 0x25c11e47119576 0x1a9c36c87270f46 0xb7204bc6230c86 0x6340c8834b05de)))) (q (q (q (w 0x2c0624b85aa8e4f 0x20fc2c3813b150d 0x152435b8c071256 0x12c430c84d48277) (w 0x341c3338b7710fe 0x249414c8627186e 0x20fe2a483550d6e 0xab44c083590301)) (q (w 0x11f441b8c370532 0x1adc4ae8931161e 0x25c55d49818a92 0xbbc11840979872) (w 0x72c53142318696 0x2a3c1b0893e950f 0x2d4077493f9b4a 0x2e2605b892a9577))) (q (q (w 0x139a606c4370781 0x16347204cad8ac6 0xd561aa8924999b 0x207c3308663134a) (w 0x24fe656893e99c3 0x241a714c4450799 0x26144224e2d8c92 0x390635b8e4d0712)) (q (w 0x252418982b91179 0x278c2e784450c72 0x4b42dc819d039a 0x16562ca885c9cc7) (w 0x203267bc36119ed 0x138c6bd82030aae 0x1adc47b891706f6 0x80e060877b0e92)))))) (q (q (q (q (q (w 0x21fc26e8d350419 0x35ee0a98102841b 0x16926b7c3171add 0xa1c1cb45298a52) (w 0x35be6b783691cd7 0x39de75289850075 0x23dc41d880f10a2 0x184471f82029d03)) (q (w 0x2dd42b78d15033a 0x214a101c2b5117a 0x80c741c20d0076 0xec08c42039d02) (w 0x466163820d058e 0x235a101c8f70406 0x23dc43a88291cee 0x398c46242038406))) (q (q (w 0x209435b8ea50b2a 0x362474888c3108a 0x3704101c20310e6 0x2cb40f18ade841b) (w 0x834436859483c7 0x1b5c6b445958406 0x198c37e82011516 0x231418982850c36)) (q (w 0xdb411d8393072e 0x1adc162885d06aa 0x230c7488845104a 0x8342ca88cd0406) (w 0x80630d82009cc7 0x8ec1cb88c5050a 0xdc47354e7786da 0x398c73b838e86e3)))) (q (q (q (w 0x16544668203108a 0x5544004595841a 0xb1442e84db1cc7 0xb142ab8e62858b) (w 0x21144618e910b2a 0x35a2101c203041a 0x390401d420d87a2 0x1fa201dc83b10a2)) (q (w 0x1aa41a7834b07aa 0xb1661c89610d4e 0x294a2cac6430d6e 0xec2b685950a2a) (w 0x190c41d87470fe6 0xb14496403b8406 0x170435b812d0dc6 0x145453e42c58c86))) (q (q (w 0xb544c24747858a 0x1fa632186b71292 0x155c3f481571019 0x4647418747058a) (w 0x253c1bb8e788233 0xee40abc2b516ea 0x1c3c4b0831317f6 0x4642b68c390d8e)) (q (w 0x168c24186d0858b 0x165442984db1496 0x1b1c3858655058a 0x4642b686431872) (w 0x2dd460185e2858b 0xad44a78157059a 0xee42b6831317f6 0x1fc40b687d082af))))) (q (q (q (q (w 0x26b400e80130032 0x1c2c32a8681055e 0x190c0ab8ac90d8e 0x155c52585570ada) (w 0x204419f8e3082af 0x1db440843b98696 0x195434089ad031a 0x1a9c35586c70e16)) (q (w 0x190c35b83b91592 0x55c52585530a82 0x155c2d0859d0906 0x4642b682c50a2a) (w 0x21ea01dc2030076 0x46661c86a907aa 0x1adc57f82d909b1 0x105c321886907aa))) (q (q (w 0x55e4b08c390d52 0x30e4162c6c71509 0x270a08cc11902ae 0x80c01d81190a2a) (w 0x80c2e28b5c8077 0x365c46241198076 0x155c6a1880082af 0x190c35b84171292)) (q (w 0xec08c88730406 0xa7e14f823c85b3 0x233408c8a8510e5 0x30e4363803b05b2) (w 0x55466f43b98406 0xee42ab880110e6 0xec16c88cd0232 0xee41628ac88773)))) (q (q (q (w 0x46443982d9119a 0x38d201dc2030076 0xf0c6f341198716 0x6c00a83dd003e) (w 0x1bf2101c5530a82 0x2042162c6b71622 0x72c6b942d99746 0xee62cb803a8717)) (q (w 0x221a26ccd590a71 0xae60ce88bd0572 0x299a26dc0631665 0x2fec472453980c6) (w 0x15b632a867e8aa7 0xeba2cac3e11d65 0x155c20b45c582a2 0x34c062872c8bc7))) (q (q (w 0x21e419a88628da3 0x118428d8bec8e17 0x168c2d0843d09ce 0x35fc24285288a37) (w 0x1c8c39980670a36 0x19e01280c31426 0xcd619a8c5b0fe9 0x46419a8c590fed)) (q (w 0x3046d6870b00ce 0x1adc37180ff0206 0x38fc0ae800503c2 0x33ca033cdc10772) (w 0x168c2d0843d0956 0x34d42a984e709c6 0x3fc0818dad004a 0x19c00284dd0dc6)))))))) (q (q (q (q (q (q (q (w 0xcd63c4875680cf 0x1032033c15d00cd 0x140a1dcc62507aa 0x1732281ca670346) (w 0xc4c5b3451b805e 0x190c20b8ac90a2a 0x11242ec45298daa 0x11d44e64449889a)) (q (w 0x80c3508bb70cca 0x3a6c72284171592 0x21d2101c6d50362 0xf022a9c8770c16) (w 0x315c418470b802a 0x1cce2a489310ac6 0x1adc09b47478076 0x14420441378a92))) (q (q (w 0x3a9c6c447578826 0x1a1437b895a8edb 0x217406786270916 0x155c1c788010eda) (w 0x1d1c43982ab00d2 0x1fa6399876d80ce 0x2b0a418c981107d 0x155c1c788010416)) (q (w 0xe2435b88cd12f6 0x52105c0671186 0x82a41fc48b092a 0x1fa43a3873319ba) (w 0x2604418813a90f7 0x24c44ae8cdd13be 0x21ec4a889390a92 0x1fa41c4874700ce)))) (q (q (q (w 0x39142a480968277 0x5346378710812f 0x21cc31186430556 0x178c400471180ce) (w 0x178e0338711162a 0x178c3f4ccdd1199 0x21722f1c71100ce 0x1fa403385e30406)) (q (w 0x4ec04b80670e22 0x18d45a940978e8e 0xec105876c8277 0xe3a01dc76d19ba) (w 0x21cc15580690922 0x1a6033803b1d22 0x1b3a101c69d1199 0x1a4101820b86da))) (q (q (w 0x25c033803b0c12 0x8d41aa403b8e66 0x1c9c40a40678472 0x242c13c821280d3) (w 0xef4515823d159a 0x80e35282c1057e 0x16f430b86b71279 0x1d9201dc03b012e)) (q (w 0x2142248c2930e52 0x162c27645e386da 0x1c461898b848d3b 0x1c9e1f9861f0c05) (w 0x1ea2399c5230ddd 0x1d1e00d8015003e 0x13b23b6c60f0bdd 0x198457747e9895e))))) (q (q (q (q (w 0x21ee34d84ec9063 0x35c443c14501fd 0x24b64e084c69217 0x30b249ec1c51a9d) (w 0xc8c169495b8c72 0x34c49e82ea92f7 0x17f24c0c2b5018a 0x4524c2c5ff13d6)) (q (w 0x14f449841158472 0x27ae03289909383 0x28ae0c881930d65 0x1f5e0ad81590fad) (w 0x310a08ac01d0229 0x4b442d434f869e 0x4b43d84a7d90b2 0x644118ac38076))) (q (q (w 0x13b2566c01d0026 0x16245864aef87da 0x2c460a8810495ff 0x1cf2577c58915dd) (w 0x5470d83bd16b6 0x22da599c01b003e 0x241a5aec8430c22 0x13b25b3c225025a)) (q (w 0x1b0c4e64ba38d5a 0x2fb624b8e30976f 0x7c21b83bd01c1 0x12646a989070036) (w 0x2f62c480bc97f7 0x2702493c695124d 0x1a5443d4c038b0a 0x310e361869c90f7)))) (q (q (q (w 0x77262bc0f51281 0x366434f881b186a 0x300c07a837f09e6 0x13ba61ac34b0d72) (w 0x31dc3fd8c3501ea 0x1f1c2168c570f96 0xf7a61acc0316b6 0x351420584110c42)) (q (w 0x2bfc2c4854918af 0x2d6c61a8cb90036 0x3d427a4c359806 0x22ca62cc019086e) (w 0x315a637c8691a7a 0xf0465c801b0b12 0x31645ad8c35095e 0x5445814c359806))) (q (q (w 0x31dc42c4c5782fa 0xc4c1a58c6f18ae 0x13420583c51a3e 0xfd455a849319b6) (w 0x2cc634f8b3098af 0x2cc449389750df1 0x15341fa8c570c92 0x2fcc63b87fa924f)) (q (w 0x249c21487c7031a 0x336c55a817d01e2 0x543fdcc350a9a 0x3c07a4927803e) (w 0x2ffa598c7fb12eb 0x2fa335c66b07f2 0x9407f40bf8662 0xf9c5314bf38206)))))) (q (q (q (q (q (w 0x2e443ae4a6383a2 0x5fc0554c3598ce 0x335402d8d8c98af 0x31be1978e8498b3) (w 0x40c02380490be9 0x34d61448bb299e7 0x35726a1cbc7072d 0x2fcc08182bb008e)) (q (w 0x2d146a182e905da 0x1a9435884ec808f 0xefc1e084ec9a9f 0xdb467687c69aa7) (w 0x23c0104d5986c2 0x1454291852b0f62 0x365e30e86849b13 0x379e0608c471759))) (q (q (w 0x21c271ac36b0271 0x256c2ee4e3f810e 0xb4c16781950d16 0xec453495b864a) (w 0x28d46f64e41825a 0x344214ded85de 0x180a735c85b1c8b 0x1b141f9818f0326)) (q (w 0x163c7184e779046 0x3a0601b8e798b22 0x29f642d803b14f9 0x1d72741c53f086d) (w 0x34043ac4e858f0e 0x2cb412381f29d0f 0xaec3ac4b2d8332 0x3a2632e87bd05d6)))) (q (q (q (w 0x3a460e58dc505d9 0x24346214e939d12 0x1adc5154e958b16 0x153c7414e9b895e) (w 0x3a6e36a8e9a9d07 0x39da74fc58b176d 0x14543794ea58c36 0x3a6e3618e9a9d53)) (q (w 0x3ace2c78591086d 0x131a6e8c0cb1ba1 0x3af60658eb78952 0x356e0c9818d1ab5) (w 0x131a760c5471565 0x1ae416c4a37946e 0xb8a762c8110696 0x1ce2763c811175a))) (q (q (w 0x1fe4408473986ee 0x64406080d71d6a 0x209c1f447f9831a 0x17ba1f4c82d1032) (w 0x20422f7c5f1182e 0x1fe606b87f90d72 0xb6417080eb06b9 0x8e40c68191045a)) (q (w 0xcac76342399022 0x640c88313064a 0x152c3d2435d831a 0x45e1b081168f4b) (w 0x209e2a3853b086d 0x305e06380d50e55 0x162763c6bf09a1 0x161402c4ec98b12))))) (q (q (q (q (w 0x1b744b38bfe9d97 0x197c30e86a70db6 0x1a24272496795a6 0x312e35f8c4a9d9b) (w 0x1d0a69dc4a11a75 0x3b3e0028b45122e 0x29e2768ca691179 0x18345ed4a7982ee)) (q (w 0x148c4744ed38b72 0x20c61fc88309dab 0x2d0c1a2848b1ac9 0x104c24f87ec9daf) (w 0x3b6e02e80651db3 0x8ac128825b1a09 0x245602089149dbb 0x3b7e66183d50621))) (q (q (w 0x326241fc83f0825 0x3146ab4c99856a 0x3b8e067895e9dc3 0x102c05a804d01e9) (w 0x2d6c5bb8e1909ea 0x12bc41b89470a76 0x3ac623880c9c33 0x38644668d8b10d2)) (q (w 0x7a41ea86bb032a 0x22cc678803d0182 0x15542a180149c33 0x1fb40a880a69dcb) (w 0x25428a88e70b42 0x12bc27689150ac6 0x8ac12883f30066 0x137400681bf0376)))) (q (q (q (w 0x256362871b10a2 0x29e36283f91539 0x24542a3853b0029 0x1afc25789468377) (w 0x1c6c54f8b768e37 0x233405381bb037e 0x344204ac4af012a 0x12bc763871b878a)) (q (w 0x1c6c26b4a9d91ae 0x152c406815314b2 0x6540df86bf153a 0x237c42888d7095e) (w 0x1a54577471b812a 0x10401e81bb09ae 0x21a238dc4af0e36 0xc04a88511c4e))) (q (q (w 0x25638d88cd10a2 0x214426e800d037d 0xcc470e471b9c32 0x11e45bb8555101a) (w 0x13cc27888e90a0a 0x135c28a86950d6e 0x1042578195122a 0x5a40824a9d807a)) (q (w 0xc54e88689a23 0x386404a88510e36 0x16246e740039166 0x12bc01e81bb09ae) (w 0x1f1c2c483fa8377 0x151c29d80e516ee 0x6fc35f8ec709ae 0x2d0a0ddc4af0376))))))) (q (q (q (q (q (w 0x252c2c48585128e 0x1afc25780e50f8e 0x23340dd8041037e 0x22cc70c80950006) (w 0x14ec27a8b4287f7 0x1afc1fd84d5025e 0x23340dd8041037e 0x22cc25780950006)) (q (w 0x277c2b840039c32 0x6544a0809591be 0x6ee1e288d7095e 0xfee0a08ee31019) (w 0x1f1a38dc195185e 0xfec05c850d00b2 0x8bc12b82590e36 0x1afc26688690382))) (q (q (w 0x12bc02081950d2a 0x1414410809484af 0x65404a425991ae 0x7fc30043fb91ae) (w 0x187c23a847d0822 0x2d6c5a183fb1042 0xf4412b84d504b2 0x12bc0ca88370376)) (q (w 0x235a0ddc041078a 0x29640dd4095812a 0x21a4075880d02a6 0x22cc0dd80c11ba6) (w 0x35520ddc0031c32 0x1f1c3938505016a 0xcc02681ff16ee 0x1024207848b092a)))) (q (q (q (w 0x1b1452a83f31042 0x23320ffc60913be 0x95e204849b11c6 0x96611589a71ac9) (w 0x7041fdc6bf17bd 0x95c1f9840504b2 0x1cc03687ed0f8e 0x189c257805d0066)) (q (w 0xfec76e81c084af 0xc6c40641c18f8e 0x14542a1877f1c3a 0x6bc48a83cd10d2) (w 0x111413881c10046 0x17442e785f51252 0x2ddc2dc8da311d2 0xfcc1fa849511be))) (q (q (w 0x103c20983e107da 0x654472862704ae 0x6ec0ff88d7095e 0xe4598e190006) (w 0x8e12682470731 0x6ee067833105a5 0xb7c06080eb0245 0xd8435f82e90566)) (q (w 0x48e17788b30152 0x30fa0e0c6091435 0xba4212868b17d2 0x33406180490e5a) (w 0x40c6d2857f0af2 0x54c0e08cb31676 0x228447283610506 0x33618988d711d2))))) (q (q (q (w 0x343c0e0c4450f01 0x36b45b888df012a 0x3fc08180c300ba 0xc46088d7032a) (w 0x203406682ef0b8a 0x20dc51a82970692 0xec0d881ab0246 0x65400188c11166)) (q (w 0x48e25983fa819b 0x9b46ab804b0e05 0x2334062891705d6 0xcc44068c4512be) (w 0x23a40f082b51142 0xcbc18e8c210076 0x275c13680c501a6 0x239448b82eb12be))) (w 0xad401d88e91142 0xffc869032a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144032513926086740),(2,67),(3,161635054714899),(4,122602056712224),(5,125908511531215),(6,1026920227353051177),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,59927746158624),(26,127557309087877),(27,1148544913472413864),(29,16980287575),(31,7342691439533838475398),(33,59243416400319521383055493),(35,3911007016940120408096),(44,1108007568553951367),(51,139102986395829),(52,9335151479123256565824),(60,1062977070777794597),(62,563009333223759925),(63,9408947493957323702462),(64,62871706577752443885592712),(67,6980034645),(70,1144000075715485717),(71,8117535783463230546077),(72,17047216301),(73,959367887847751827),(74,9371981942711529275428),(75,139103657697367),(76,9408979010356273127603),(77,62871263855893024783581320),(83,1040455223410835663),(84,869299194305093801),(89,98531217871284160153518086),(91,9408979023550479835298),(94,1013428127551193233),(95,8389042205),(102,76773910803985856841367636),(112,1139534415213011140),(123,436884902144081949),(124,1044962121103302852),(125,9335115471767049879709),(132,262466865186185465618499870747),(134,1071986467646464175),(135,1139534415078768788),(136,123709823385745),(138,10940022939),(139,12818325564),(140,1139514613868953628),(141,532540),(142,9076870068535266394247),(145,117111143178387),(148,5704589317),(150,16979255381),(151,1098995421161300116),(152,623995532539951397781544075412),(153,1148555359436914878),(155,139103322153165),(156,53330676531260),(157,20605184127606240271214904322329788444),(158,129757473013929),(163,68725651152941),(165,68723033915421),(166,1062977069368484009),(167,108312969494662),(171,8486511185232728072233),(194,50583642480708),(195,15089819494550180372486),(196,3837386693622905561120),(197,14966317181),(207,3837377684775725506565),(210,14905203422929881440260),(211,10773348923201055662084),(212,123616465476733269268643844),(220,810742502202318980),(221,68723033800733),(222,1026915284316102788),(223,1026919682362613892),(224,4021768548371941965830),(227,454899300049461268),(230,463926292795170823),(233,459414994304696340),(237,139103724535895),(238,1139516820744904864),(239,126455515504774),(241,4058770141607484596265),(244,125908847091925),(248,1148553160413692070),(251,869299194304995488),(253,139103456428220),(255,628937922378121611956928364631),(256,15503843504),(257,315820422545321557051095735418349363150980),(260,73751411787513494880026761),(261,1044962115666501697),(262,8265123246852460290144),(270,1108007568822427798),(271,468429889805295621),(274,981902380337037398),(275,9408947493956987895931),(276,307041168638452088749129302044),(280,9335165016312028504233),(283,57181517570055),(284,76171329606201894363226164),(285,69825901109289),(286,102266259734690),(290,3579082728200118837280),(298,1067459227310989472),(308,139103590588564),(330,9408947485158948569250),(333,58337681387915715420618897),(335,837766849014022289),(336,9408708771837098868896),(338,9335047913926496256052),(344,124809201172684),(347,68723436593188),(348,257522056647699677509469937670),(354,1139531666299584700),(362,76473561142190686250369192),(364,1098981675520778292),(365,846777897163456660),(370,69827377741886),(376,2150185501824687082370019671310342),(383,4612176961917619044372),(385,9408947493955041632418),(386,441397847687389234),(388,1040434),(390,1148553159809392795),(391,292768063391268881),(392,70126147096801536703266948),(395,14905446628856040898589),(403,572007736318550042),(410,2679079),(412,572024229395554366),(413,1031430430090764457),(414,869298643609600157),(415,76473265890690621108625570),(416,851279847053607069),(418,1076487319165960318),(423,139102986444973),(425,9039904516195933970589),(426,1139531664151920802),(428,1139514621251829917),(429,7084410015749225414812),(430,9002970464309477908541),(431,1135011022027219100),(434,1783483730917580844),(435,14905541226988472623148),(440,571992889958408224),(444,8523595835),(448,1148524020670759074),(453,60480119693353),(455,9335061429123894853728),(458,257522057164158973076612423712),(473,80273342496835),(476,8449568166842102784136),(477,224307217989731),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,135255434215631),(486,1459212463857246212),(487,1459221259950268420),(494,1031444175731146949),(495,1026937276964839556),(500,49267047950581860596768774),(501,1468229558850871302),(510,1035945575865442438),(523,140204712960220),(526,110621361542676137166618694),(527,572024229395554336),(529,1148541614803312848),(530,15053020595190753755202),(532,923326993851793540),(533,3763487110841554223108),(534,932334193106534532),(536,69827377856604),(537,986377388634980484),(538,33551602663459632861003820),(539,119860593524899),(541,12818563159),(542,53332622811168),(544,8560316187478465282246),(548,9003056068993060839629),(567,38387453479846891496267846),(568,4362584112),(584,32038674262801896899411984),(606,4501446957881608413234),(617,120960574849172),(620,2515281262251981731506388558430236),(621,22542136090629),(624,1139544861982818523),(631,122060220711062),(634,123709488226454),(639,563017030409134125),(640,8302030241949530955840),(641,3837377684773577949189),(645,140202833797280),(647,12684107808),(648,1008892084881104917),(651,123314344747336099095494722),(653,3984965149814423855109),(656,2147622919),(660,77078356097894921062064160),(663,1040457421158785193),(666,2150173130585465956269840052797468),(667,9335047910077265846336),(668,29139809861637),(681,1035953271506542656),(685,572025876515348512),(686,77078356097894928780533922),(694,1062977069368344687),(696,468430992873914404),(714,1044949475913162784),(717,9335047913926496157736),(733,56631627399206),(735,15436906723),(737,127558449938628),(739,3726688205987186515988),(750,1062977070777794724),(753,1144006668691431464),(755,30831187460381592374026244),(758,61029808136254),(759,98531513050719486512644174),(761,9408947493956988100806),(765,10773132750418941878293),(768,1071984270166769830),(770,60480052568105),(780,1220673),(792,17614360195764928003663795611616059396),(793,2150190453584585937947240675246101),(794,468429893160902701),(795,68726725238869),(799,1639370194458083372),(800,1639378441399271468),(808,9335083949318437355677),(809,1135037413527748780),(813,1648378493358686257),(814,1648386740299874350),(821,9408884439714182652111),(824,1144045712428351662),(827,77078356160925530475372706),(846,9408947486809692717254),(871,1044962115666501694),(872,1842008535035191302),(873,756690505009790997),(879,74357940935341590908985522),(880,9335097460119869898928),(882,981897982156210240),(883,292766964349378577),(895,139104060407996),(897,6510272582),(899,1139548161054449757),(901,65894242622850079749456006),(904,16912982123),(908,140203706269886),(911,1751936540138848260),(912,1040422),(913,1769950938648330244),(914,20605184107795874617124120365495451668),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,468429892288651341),(920,19948751844240868136501252),(921,563017030140862524),(922,3911101603527679868948),(924,8523726907),(925,56631627472937),(926,127008694124740),(927,1044943978355630216),(928,1148557009711014095),(929,207993875794555023565875363844),(930,3318037),(931,119860593524843),(932,712771),(934,1076417492459208774),(935,127007553274052),(937,139103590686896),(939,127557309071495),(940,1769972931565568044),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(949,1144020420103487504),(950,495452590436827177),(951,14905446628855839596585),(952,98967322140813),(953,68726725025851),(954,3350845),(955,9002839869818438942748),(957,58830852235300),(958,3252549),(959,3318085),(960,3099395315889445421062),(961,2679109),(962,1837513183423201296),(963,3252551),(964,3318087),(966,9076843046387410395302),(967,14942340130748496445506),(968,14610298737421724516418),(969,563007134804353069),(970,3252585),(971,3318097),(972,140203236368560),(973,1071984270166909094),(975,1148544912331382946),(976,981897982155915292),(977,102266461036706),(978,1013428127954018461),(979,103908211294240),(980,80273342496875),(981,756685010740740136),(982,1026900988382969956),(984,954843394345042004),(987,864771401797632064),(991,1652857348336697348),(992,1134987379439861884),(994,468396903785209861),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(1000,657604719426961424),(1003,12886081569),(1004,139103590383803),(1005,1139511872942645421),(1012,1108007568553976006),(1015,68723839295520),(1020,139099160354837),(1021,76776124611458376238514308),(1028,14965989461),(1033,562985691710398496),(1035,8744801651410431770822),(1037,981897982156013608),(1038,68725181653069),(1040,127008492937429),(1043,1013431426489106595),(1047,3984965149811403989012),(1048,9076843046387612049615),(1050,468400752277233669),(1055,1044954973471834245),(1062,69825498636358),(1067,252559717614711136174987067396),(1074,69827377856572),(1078,532533),(1085,134705074331846),(1089,3984965149812410720297),(1091,6375858196),(1093,2150098844208105591415719610859524),(1095,2150098844208105591415721020260358),(1096,9408974512256620175567),(1097,125909182619784),(1099,6308945958),(1100,604183654732200676539210301577),(1101,532530),(1103,6308978775),(1105,1071984270032773325),(1111,50583374045252),(1118,454896551270432809),(1124,722988418740655753939327975428),(1129,56631157776425),(1133,4161232934),(1137,6509699080),(1139,6509895697),(1141,1098999269652856979),(1142,4362567709),(1143,463924093772251215),(1144,8523849822),(1145,6308946005),(1146,68726255427661),(1147,1040471),(1148,125908847075476),(1149,1103494072113733764),(1150,5704745013),(1151,1148536116574019782),(1152,57181517430822),(1153,5704687648),(1154,8523849825),(1155,981901280825409620),(1156,108311895253074),(1157,52232507088949),(1158,140203706269907),(1159,1007678),(1160,1040478),(1161,6308945971),(1163,507957),(1164,12886466733),(1165,1148555359435808853),(1166,1148539965200285846),(1167,8523538517),(1168,117112082702469),(1169,8523358261),(1170,9335043392732535292066),(1171,628950012817080541043446350017),(1172,495453140528439366),(1173,1148557009576755388),(1174,414377898989232148),(1175,13540387581146570522690),(1176,15101313244),(1177,1148557007965880501),(1178,1148557007965921461),(1179,539061437393782748522743209248337298997254),(1180,126459139350633),(1181,1139544861513105604),(1182,262463237744544753136515039236),(1183,1148475086497046598),(1184,127008023134358),(1185,70126220505419381507416103),(1186,15089828512195668254741),(1187,1099002018432434381),(1188,1148557009576886460),(1190,69827176415297),(1191,6308945939),(1192,1035953273654026336),(1193,1135026966690889852),(1194,869296994543542434),(1195,7822288786995836600404),(1196,120960574922900),(1197,70126147029208501911461908),(1198,15101296800),(1199,3557064724),(1200,139103590645948),(1201,139104663273524),(1202,262470492037476332793191841836),(1203,1148544913472037026),(1204,9002857885867424587923),(1205,9002970478057333629075),(1206,968383332164452484),(1207,9335083933370082041876),(1208,1139548159443902652),(1209,1139548159443738805),(1210,10134634629),(1211,1139531666433941652),(1212,12818636841),(1213,292763115253374996),(1214,4026966036),(1215,1139548159443640477),(1216,32038969451243321189277717),(1217,105015239254048),(1218,74357719601440902301991080),(1219,9002857887516893552804),(1220,9335178535360133603501),(1221,139102986543292),(1222,139101979771037),(1223,117111746961555),(1224,15944260919304),(1225,70124818818631641123307656),(1226,8560320698775479427205),(1227,47834460618772),(1228,69825498669118),(1229,1139541563179573456),(1230,9335052421375286984858),(1231,1139534415682732237),(1232,382843355748802580),(1233,1040432680804884615),(1234,9335065932723455115348),(1235,1144045712428294318),(1236,1071984268623323333),(1237,9224371956933029240979),(1238,9335083931727190958242),(1239,869295894495019144),(1240,74357940935342691024781490),(1241,117111746961556),(1242,127556502822921),(1243,69827377725500),(1244,69825297129510),(1245,1044961022799683748),(1246,127557107744904),(1247,127557644689544),(1248,139103322226907),(1249,53332488675393),(1250,274854729019115366590001463342),(1251,1044962121573073032),(1252,69823350833184),(1253,8523358256),(1254,1148557009711120606),(1255,7181320242),(1256,563003286044188704),(1257,1139514621721690274),(1258,69827377741889),(1259,4026966052),(1260,127008023117960),(1261,554002134774620196),(1262,75566055071188231870718099),(1263,1144040764491153513),(1264,4161183782),(1265,463926291520200745),(1266,69825498578976),(1267,53332488618049),(1268,95668787273862),(1269,22541934690321),(1270,127558852305022),(1271,3837377660034230853670),(1272,122604070346817),(1273,76473634987712128990462130),(1274,631419546256495266526410383522),(1275,1035953270701236276),(1276,8523259942),(1277,8781695128557029662812),(1278,869291495843684413),(1279,127008962683044),(1280,130857454665901),(1281,9298230997419579539660),(1282,12684009508),(1283,1148555905367113890),(1284,127007485919366),(1285,98966516178965),(1286,114905475416096),(1287,130300517498972),(1288,604184865318429912086009036892),(1289,1787965337157812228),(1290,15503843494),(1291,414377898519330836),(1292,869298093920936096),(1293,9298230997419579277484),(1294,69825498677280),(1295,68726725247014),(1296,2751725585),(1297,74357940935341591244529842),(1298,563000536660975669),(1299,860289795288826018),(1300,563017029805252677),(1301,1126035163149123747),(1302,5704687652),(1303,495453140528119846),(1304,563009333223923732),(1305,563007134804615245),(1306,869298644079460514),(1307,563000536660934676),(1308,563003285440069692),(1309,1139548158973976733),(1310,53332018757661),(1311,1139538264443338916),(1312,1071986469257322701),(1313,9002839869819446468756),(1314,46732801359908),(1315,125908376780947),(1316,140203236311206),(1317,105563586043937),(1318,69825297104947),(1319,486445391383273513),(1320,436900846605959197),(1321,53332622934045),(1323,963849490866184201),(1324,1220640),(1325,532518),(1326,1148557009711120574),(1327,434214),(1328,679974),(1329,6912925703),(1330,15503483006),(1331,29139205685253),(1332,68725651243059),(1333,563000534983155732),(1334,1031445275242373253),(1335,382841706011574301),(1336,4362510374),(1337,77077212224100530763669666),(1338,1108007568553975958),(1339,1564722),(1340,436884902009708561),(1341,7084252354570109820981),(1342,139102583685172),(1343,544757996422839463842024857636),(1344,1098996520874180756),(1345,68723839205405),(1346,69827176357953),(1347,56630687875113),(1348,69823350931488),(1349,130857454641328),(1350,13825794191),(1351,495453140528324678),(1352,125351507066948),(1353,68725315903517),(1354,123708347064456),(1355,9408708773487171616928),(1356,562996688168656916),(1357,123708347285640),(1359,127008694296791),(1360,1108003719121903763),(1361,869298644079460476),(1362,1031445275242807444),(1363,1148557009576493229),(1364,68009198625294443101831325),(1365,314470321470415540720478142508),(1366,68725584339012),(1367,127558449922184),(1368,8523849815),(1369,123709823754400),(1370,139103322087584),(1371,4612235513113438691357),(1372,123709488226464),(1373,810733704968315012),(1374,1013430327111319709),(1375,9076870067985173766183),(1376,1144052852139483223),(1377,1139490979067232343),(1378,32947139744644019507281964),(1379,846777897163235461),(1380,139105000005820),(1381,846777897163456533),(1382,16980295843),(1383,9408911461310067622054),(1384,1022420481855627428),(1385,140204511650014),(1386,130857253478576),(1387,1139532216055480348),(1388,1013430327111630998),(1389,127008962699430),(1390,869295893890195517),(1391,60480052568102),(1392,9408965512753543241791),(1393,468430992873930790),(1394,1108012515215138985),(1395,9335178503470605254818),(1396,123709823385695),(1397,1139516821281816738),(1398,562996688168853533),(1399,1108009217821393103),(1400,69827377872958),(1401,69827377684545),(1402,9408947485158747242658),(1403,9298194926832661831741),(1404,1148555360443547711),(1405,140204243140731),(1406,32040223973969267557703684),(1407,123709823836367),(1408,123709958095053),(1409,98966516178976),(1410,1148547662855143593),(1411,9408979023552426016954),(1412,7859141737249454235781),(1413,810733703222796349),(1414,123709958095055),(1415,140202833838287),(1416,10804690952),(1417,8389140509),(1418,4362510365),(1419,1139540462392541341),(1420,7268503610982702424105),(1421,1466430),(1422,7047444454062500708488),(1423,9002857885867424759941),(1424,1747442840008957956),(1425,4612172464368527310884),(1426,32039670540121858879045636),(1427,743151119899574340),(1428,1148557008704159797),(1429,1787975785739788320),(1430,3837386693621563334694),(1431,64079746868077093224218708),(1432,76776124611458376238555282),(1433,68010121102126211715580006),(1434,563007134804648013),(1435,53332488708128),(1436,9408978994413287415970),(1437,237588),(1438,269902968788186869195566759980),(1439,490942942623146004),(1440,5704515603),(1442,507923),(1443,53332421550148),(1444,572010485097603104),(1445,1148557008100319422),(1446,53332421550112),(1447,679998),(1448,1139534415614607388),(1449,307041168527758110209454997532),(1450,1026918033095172228),(1451,1148538315932745878),(1452,802217790291433690200889655300),(1453,8043748802220791185540),(1454,1026938374059794518),(1455,9076870068535266394199),(1456,468430992672604201),(1457,468430992873930793),(1458,8523726945),(1459,9335034403677772824780),(1460,9003002017000365400221),(1461,140202162667727),(1462,1044962115666583639),(1463,1823994134915096582),(1464,1040432680737775752),(1465,8523227183),(1466,3355779079),(1467,1144034165945630846),(1468,5704515613),(1469,9408979022453518377122),(1470,2751725575),(1471,76775201828339497806086180),(1472,563003284902903825),(1473,563003285440167968),(1474,16912310332),(1475,262462633392378466706752110620),(1476,77078356160953570437898402),(1477,8389484636),(1478,563003286044024861),(1479,68726054076475),(1480,68725651284027),(1481,68725651234845),(1482,1098995421161226261),(1483,69827176046639),(1484,1148555359436939483),(1485,69825296998447),(1486,106115355779234),(1487,2150175604047360819385106782486544),(1488,129756332163183),(1489,1108010317802823878),(1490,869294245227577508),(1491,7084396500551491420308),(1492,37480722203628425615786028),(1493,1122336),(1494,959366236432547868),(1495,51682885386247),(1496,8707876633667238756512),(1497,32039854998555396720312336),(1498,69826438225958),(1499,1148557009174118615),(1500,562985691710226461),(1501,4362469408),(1502,7859209291242790887558),(1503,134702322122836),(1504,1062977069368598703),(1505,118211795656837),(1506,74357498236005667501834374),(1507,401455),(1508,76170185763930494244798588),(1509,6510329948),(1510,66498779220541854063067284),(1511,64381941429492603098791988),(1512,468430992873758767),(1513,9408974506756511072358),(1514,12080472146),(1515,604186074354943536044875063464),(1516,262473817100029646078455365636),(1517,3837386691975785865248),(1518,869298644079050780),(1520,1148545463832150192),(1521,486445941273698372),(1522,1148557009039663285),(1523,5839167558),(1524,468429892825489444),(1525,936857587298787463),(1526,8302016732800855998516),(1527,69825498636373),(1528,125908041646276),(1529,262149),(1530,69827377872990),(1531,37480722217145821701881905),(1532,4575283464424686755886),(1533,626465669999504546960073957460),(1534,8818588628804915822788),(1535,9408911461862038323398),(1536,1148555360443285679),(1537,139103322202327),(1538,69825297129531),(1539,140204712829133),(1540,4612109407376003186714),(1541,140203236507838),(1542,65894242622850078675615876),(1543,130857387729111),(1544,140203236540631),(1545,68725181661213),(1546,1148545463832068262),(1547,1824004582758588422),(1548,4021840609817492029444),(1549,269901155104287026273338302525),(1550,56629211316271),(1551,6912622599),(1552,2150190453584585924434242635448324),(1553,468430992672694351),(1554,35738154803217),(1555,140202431144134),(1556,12684615745),(1557,55531511914501),(1558,563017030878896181),(1559,119859250946199),(1560,959375034069352613),(1561,1035950524204638342),(1562,119688268305298858082418720),(1563,130856984641705),(1564,139105000005852),(1565,139103590645979),(1566,1148544911525945506),(1568,1044961021591658672),(1569,1148541614467727558),(1570,123709353894045),(1571,6509797396),(1572,604183654732200676539210301572),(1573,8117553797861740028052),(1574,9003056068993060610221),(1575,1099008066954502308),(1576,1108003720128938134),(1577,126459138875433),(1578,7859128219301800099880),(1579,68009752068149049088393352),(1580,140203236565127),(1581,1148557007496159389),(1582,869299194305118383),(1583,125908847075538),(1584,1139540463198052540),(1585,129757943177392),(1586,563003285842878496),(1587,563000535318634528),(1588,15101313184),(1589,46734747664437),(1590,140203303493808),(1591,562979093835259945),(1592,335889),(1593,75566940623003906559590578),(1594,1098999269653364869),(1595,1040437),(1596,53332488618013),(1597,68725986992195),(1598,73751743860435318383739014),(1599,3557031965),(1600,6509994013),(1601,6510092308),(1602,14942159959822279352341),(1603,140202632265903),(1604,1108007568822427783),(1605,53332488675357),(1606,3837314625581896466439),(1607,8302034753246813757597),(1608,1139536612759666850),(1609,127002116546622),(1610,120960574529669),(1611,1013427027905642644),(1612,68723839246372),(1613,3763527650936929533956),(1614,140204712960188),(1615,1013431976714281105),(1616,123709958095008),(1617,1148545463832297679),(1618,436900846203625504),(1619,53881573187643),(1620,8523358268),(1621,1148557008569802909),(1622,14965989446),(1623,1071984270166999255),(1624,140202833731774),(1625,6308945982),(1626,532488),(1627,76473782561661418252648610),(1628,123709689569415),(1629,1013431975707672733),(1630,434205),(1631,55529833930793),(1632,53332622835729),(1633,125908377288852),(1634,53330676531248),(1635,563000534513369133),(1636,810727101253820445),(1637,47834259144711),(1638,1148557008704381135),(1639,6198808639032118452264),(1640,68725181521973),(1641,1071984268623028369),(1642,140203236565190),(1643,10847144917140509089798),(1644,6510272597),(1645,139102651064525),(1646,8523538497),(1647,103912372183072),(1648,76473376674747751675109460),(1649,140203236565207),(1650,127557241962632),(1651,140202632142911),(1652,22542136016913),(1653,1148557009576632508),(1654,1148557008301646014),(1655,9335097462319832539309),(1656,125908511531156),(1657,468430992672292871),(1658,140204712976574),(1659,140195182403647),(1660,572025879535558743),(1661,563003285574426644),(1662,6510313559),(1663,9261364524271848161428),(1664,53881573171238),(1665,123709823770784),(1666,9372008966515296960686),(1667,1139538264174731440),(1668,123709957873809),(1669,1139534415213011092),(1670,139101979811997),(1671,59380540940324),(1672,53328260268040),(1673,1035953268285317136),(1674,55528894308372),(1675,6912647209),(1676,139103322153120),(1677,139102919237789),(1678,2990417),(1679,139101979844796),(1680,5839044627),(1681,4094124070),(1682,57181517258799),(1683,1144039660952993897),(1684,66498779337645340180627590),(1685,15369609380),(1686,20771337617170997999964174930765987844),(1687,311315),(1688,563017029335531597),(1689,105561505751093),(1690,2150158271677774314969489882882095),(1691,76170222544800060187263008),(1692,85771571437601),(1693,123709823656081),(1694,46733808074805),(1695,9408852905719624155286),(1696,119688268305299409180672066),(1697,35738289037344),(1698,122060220211335),(1699,69826371084375),(1700,8523726935),(1701,745559),(1702,8523726910),(1703,122060220711091),(1704,2576128491667288936085707345477676),(1705,74357129229031411410845828),(1707,252559716987521837668862312452),(1708,626465669888513292906875330623),(1709,15369674915),(1710,262463237744553761983627837444),(1711,274853519207743932435632537604),(1712,17614096561584327188230061121174118446),(1713,8412679160296561352741),(1715,1139511872942481555),(1716,1008926177124515936),(1717,139104194724045),(1718,262470492037476332790507159556),(1719,14905446628854698606621),(1720,7121298999746992775313),(1721,60480119693350),(1722,1564725),(1723,454892702778335252),(1724,116558701961237),(1725,237576),(1726,55529364168745),(1727,119687567288493311217205314),(1728,68725181423645),(1729,563003286044188737),(1730,1148555359906750654),(1731,68726725271643),(1732,4361203391989789400602839052197981),(1733,9999654948),(1734,140203236565158),(1735,95668787273879),(1736,56629010014249),(1737,32040297760945562395926534),(1738,56628070391816),(1739,1062976519612530857),(1740,6912720937),(1741,69823350833181),(1742,53332488618001),(1743,696349),(1744,68726724976693),(1745,139102919499972),(1746,5839044670),(1747,139104060407869),(1748,563003284097843253),(1749,68725987065885),(1750,5838544903),(1751,14905446628856040955950),(1752,563017029469773901),(1753,20771398479259925572409339057071931438),(1754,1139540463197888669),(1755,139103657287785),(1756,6912745513),(1757,1071986468787191953),(1758,29140413980717),(1759,554003234286264358),(1760,6510272577),(1761,2398355985748044619813),(1762,468430992672546863),(1763,53332622876701),(1764,121502545199169),(1765,9335115478367811158180),(1766,69521536626559029465325737),(1768,14647097636781151133702),(1770,6510272594),(1771,140204511649982),(1772,69827176546369),(1773,20771439044079435217917081348699865134),(1774,532500),(1775,14610298723676822388780),(1776,1008898681883779112),(1777,68725584339004),(1778,144296839433610434885718817571138760228868),(1779,959366236432547937),(1780,46732801286149),(1781,16912310364),(1782,73751596254952032952402068),(1783,68726725247027),(1784,76472860120867243220533288),(1785,9408974493560760926310),(1786,2535563671855448907461402672087084),(1787,110016861721360227189096492),(1788,495453140528185385),(1789,2662693),(1790,6912622633),(1791,747666814557536356),(1792,1099008066954502340),(1793,6641575533349660557364),(1794,67623992074276),(1795,9408974510600371904551),(1796,12027628455864977121286),(1797,77077323039681759478710324),(1798,1819512527936544812),(1799,32040223973969267557703701),(1800,1842018981268070406),(1801,563009332753956893),(1802,572024227247915055),(1803,1135030815786934396),(1805,1035947774888738918),(1806,563000534983155748),(1807,125351507075175),(1808,127557308907631),(1809,123706870669423),(1810,1013416031178530973),(1812,1459226208289464324),(1813,47834259169287),(1814,9335119974269716119636),(1815,9408906956610593087650),(1816,981897982156111924),(1817,1144013269787926580),(1818,6510092348),(1819,19948751938817560292696068),(1820,15101313117),(1821,252559716987521837668862337028),(1822,5172640922157994983524606187921570),(1823,963875880353570880),(1824,139103254085719),(1825,1148543814161785001),(1826,8412679167448890220630),(1827,140204511649887),(1828,4990047236500344221100623531466912),(1829,9335065932723052249140),(1830,1148557009576845505),(1831,1139548160047816861),(1832,3136216737647807332357),(1833,1112516666678870180),(1834,129757943013552),(1835,70126110266372582039666864),(1836,5704785973),(1837,1044936280432255139),(1838,262474421489161483201370275844),(1839,2150190453584585906418744278794244),(1840,1139541010336301218),(1841,1008892084880941089),(1842,1139538264443289805),(1843,46733606690845),(1844,307041168638452088749129244700),(1845,8412679160297299820596),(1846,1044961022799421573),(1847,139103590703292),(1848,2576128490155799620174094575067180),(1849,9408979022452780179613),(1850,53329065574417),(1851,127558852304982),(1852,9408843898519966613556),(1853,574473094822490829554969542788),(1854,4706083592785844875714312574918788),(1855,8523669545),(1856,77077544364580745852026932),(1857,1013431426018992285),(1858,1472735356159115308),(1859,118780872928278789386240038),(1860,38085258972469627065827366),(1861,3800484171886811750438),(1862,9408979015856448610466),(1863,15100805215),(1864,468430992672415785),(1865,20937592543553154533933292813021421606),(1866,1148548761964437702),(1867,9335151500564068843677),(1868,127557241798831),(1869,1148557007630540963),(1870,1026919682362122292),(1871,1148557009174143191),(1872,4362313748),(1873,12415574057),(1874,15503482966),(1875,1148557006153883817),(1876,121504424362044),(1877,40805157581154006321430599),(1878,1040451374381596805),(1879,4362412049),(1880,1044949476048404489),(1881,1148540514956050595),(1882,89620667342869),(1883,50583239294995),(1884,1035913683047981077),(1885,69826371108929),(1886,50583239565331),(1887,126459139391593),(1888,123709353992352),(1889,1144040760464621673),(1890,1139516820946182196),(1891,990909030104334517),(1892,9076811512392852299911),(1893,9076811514592211124359),(1894,8255103046),(1895,3099332242954673766404),(1896,4612140932571314167849),(1897,3800484196078147936288),(1898,9372080965826292457557),(1899,574474001738198451162887528574),(1900,9371990932319269535760),(1901,9371990932318597750793),(1903,70126147105799939059515524),(1904,2068969203677620443952951140073476),(1905,3557064733),(1906,995412629462950021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753630 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fa0a2c14509cd 0xc46088b3019a 0x7fe18e893c819b 0x275c63780c501a6) (w 0x95e15a82eb12be 0x65445088e510d2 0x966428803b11d2 0x40409281270de5)) (q (w 0x31144068edb0206 0x1032092c03b11d2 0x291a093c3f700d6 0x127c09387c71bce) (w 0x49446688e70fda 0x16f41ea85d90c72 0x18247618d27036e 0xc6e12c86bf10a2))) (q (q (w 0x19721fdc0e5148d 0x35cc5e380630f7e 0xf8c69781f303ea 0x49a0faca870396) (w 0x239c4664127893e 0x18e409387ed024a 0x1140fa88df1c02 0x18841ea83fb0f8e)) (q (w 0x23040ca88a1036e 0x1cf446641258d7e 0x186c09387ed11ce 0x119c6c9440587ee) (w 0x143627184e5099b 0x3b5c346863b09f2 0xf141e885d10baa 0x3c02281bd080a)))) (q (q (q (w 0x235c428819511ca 0x14322bcc61b0bca 0x1a3431d84f916ea 0x17442ea8ed70d1e) (w 0x6541e28c3107a2 0x1f1a2bfc61b0bca 0x23320d9c1b30246 0xcc76c88e7155e)) (q (w 0x15e42bf81b3037a 0xec47488e50c36 0x96418d812511ae 0x7d20d9c8511182) (w 0x235c0d988df039a 0x21440ca88a1024a 0x496460831b04b2 0x330c1e285d111ad))) (q (q (w 0x6ce251868d09ae 0xc45980cd0249 0x4965b78d6e819b 0x23040668dc110fd) (w 0x15fc46b41cd8006 0x7d446f873d07aa 0x23a40ca88a111ca 0x32341f081e10076)) (q (w 0x73446681b309ca 0x96435f81950182 0x22cc00188c103c2 0x6ce066887f1bba) (w 0x25ac55283131d51 0x18e43e384b301ca 0x6dc1ea8e01080a 0x23a40d98ec31a4e))))) (q (q (q (q (w 0x1afc06682f70076 0xc46081e104b2 0x6c45bf41b39166 0x275c37688690d0e) (w 0x332c26641f5832a 0x1a2427e8ecd09c6 0x172437986ed0886 0x1bb434385d284b3)) (q (w 0x59c00380de8637 0x46d681030202 0x1d643a2875519ae 0xda41b182eb1c1a) (w 0x96418d400185d2 0x326400083290c7a 0x5746a140078c16 0x1e3c29a89651c1a))) (q (q (w 0x361c22183290656 0x23946f786ed0ba6 0x21a40d888d71142 0x6cc42881951932) (w 0x119c15d868f0d16 0x23a4489869109ca 0xc46088b30076 0x283206fc0cd10fe)) (q (w 0x2a544668d9702ba 0x3ac10482df040a 0xc4c374832b101a 0x21a435f887f11d2) (w 0xf8406f811b0c72 0x1c159869109ca 0x6c446b88e513be 0x33443f8c9910d2)))) (q (q (q (w 0x2304459803b11d2 0x6cc42881950006 0x2ff4103867e800f 0x179404a83c5155e) (w 0x18f400086270936 0x6c446b88e50c72 0x33443f8c9910d2 0xc460803b11d2)) (q (w 0x23340d98851032a 0x204ac8b3039a 0x2540fa8d0f0652 0x21a40d888d711ca) (w 0x23a4066887f1932 0xc46088b30076 0x1c0d98851032a 0xf8431385c28003))) (q (q (w 0x1a442e884e5078a 0x73446680010d1e 0x21a40d888d7000e 0x6540d988511932) (w 0x2304459803b11d2 0x6066887f0006 0xa4a001c4b309ad 0x1d6439587670a42)) (q (w 0xe641c982670ec2 0x16842318486800f 0xcac37340958b4a 0x131c1e2896e819b) (w 0x161410e40df8992 0xbbc15582108367 0x7d61f9873c839b 0x1352102c54309a9)))))) (q (q (q (q (q (w 0x96635f84b301ca 0x1692187c15f061d 0x395218dc523103a 0x188c34244058c9a) (w 0x10bc2af44c98c8a 0xfb400a442f884e 0x112c71844cd96b6 0x325a23ac50508ea)) (q (w 0x14ec71843db87b6 0x12642478e3089fb 0x14d6141823c8a43 0x38c22bcc00f01dd) (w 0x2ae42bfce4b1566 0x12345f645c59806 0x1b9e0bd85b48ba7 0x392c3fa80bd1991))) (q (q (w 0x1f5238dc1510aa2 0x1c6c2da852102b2 0x174a290cc0302a2 0x1c6e2d785b50b0a) (w 0x1f52393c3e11251 0x14d239ec17f18e2 0xc1c342868304ba 0x30dc32a8bf48a6b)) (q (w 0x13f22c0c5810556 0x1d1638d8ab91d82 0x5f43ea8a0b19d1 0x20e23acc15102fe) (w 0x1946ca47bf9b32 0x2456142883910c2 0x252e0be8e491551 0xeb24b7c3831801)))) (q (q (q (w 0xaec49e4a0d867a 0x2a760f285d094ab 0xcf41a686631435 0x2d0e0b987d49567) (w 0x252c42e852319f9 0x219c04386091022 0x282c54c494b825a 0x219c252894b0fea)) (q (w 0x36c4755494b825a 0xf842338577178a 0x21a43648be711e6 0x2044431894b187a) (w 0x16f409688670c12 0xbd40438e9d10c2 0x252c3608e329297 0x2184096886703c2))) (q (q (w 0x3a024a5c0870c1e 0x1e664088c3d0f32 0x217c1f085b90ed9 0x1a1432a8645102e) (w 0x1e6443084bb1516 0x12540f0894b10b6 0x181439d8e928edb 0x188442f85b9165a)) (q (w 0x183c0e588630eda 0x216c434879910c2 0x17ca3b6c1e11296 0x18142dd865507c2) (w 0x37e22f9c1cb0d86 0x38c432a8c2707c2 0x18843238c6d0cfa 0x218430785f310be))))) (q (q (q (q (w 0x39e414a81e10f32 0x20444a5885b0d86 0x17cc15382948be7 0x216c36188111cf2) (w 0x34ac42f45f39296 0x7cc32a819515be 0x17cc3b682850606 0x1e6443081cb0c1e)) (q (w 0x21a436181e11022 0x31020f9c94b10b6 0x2bac4d645f3892a 0xf44718476d853a) (w 0x12bc05381f5153e 0x2c4a384fc8f33 0x1e644fb86bb03d2 0x1b1441844fd895e))) (q (q (w 0x20c63228e008f33 0x11d4204494b87ba 0x169223ac82107e6 0x1fd40b681e90a2a) (w 0x12543ea8e310a86 0x7a40058483093e 0x1f540b9810482db 0x5b4209805d00e6)) (q (w 0x20e41ea8cf10182 0x7a423a88610c1e 0x1f520b6c60907aa 0x276402e807311c6) (w 0x127c66087d488eb 0x20842b184750906 0x5b60b689f71d3a 0x5b60b684fd10b9)))) (q (q (q (w 0x23b223ace791239 0x367442e44fd9616 0x120c24f849b0faa 0x243447f48e38a2a) (w 0x11ce23b8473135b 0x399223bc6471c01 0x27dc1f68e311c96 0x126c0fa84091806)) (q (w 0x2b4a4ecca7d0c12 0x2bac6484b5b9cf2 0x2c0e581885895d7 0xd643fa816702da) (w 0xfcc74e86c515ca 0x2b964088a7d13ee 0x1b5432f8d6b16b5 0x27925adca7d0c12))) (q (q (w 0x5d44f24b7f8906 0x27964fb8b5b10d2 0x26e250ec1751439 0x16640fd86030386) (w 0x18244f28a1d0a2a 0x29f457283f30d8a 0x16664fb8b5b10d2 0x126c4ec8d1f0881)) (q (w 0x1824572859910ba 0x29f44fb83f302da 0x180e32a8b648b33 0xaac370885d0d06) (w 0x182474e859910a6 0x21a453e83f302da 0x2dfa4dcc9f716b6 0x21744dc849f1686))))))) (q (q (q (q (q (q (w 0x166442982ab0dc2 0xfcc74e816d0c12 0x27dc5ad886914fa 0x26e661d8e308b33) (w 0x17cc3428e9911c6 0x1824408876d15d6 0x26e24ecc5990c86 0x17cc34288e30916)) (q (w 0x26e62cc86430c12 0x21824f2c5751d75 0x20e45eb860f0b7a 0x5dc1cb4a1d8c12) (w 0x29f4601885c95cb 0x2d6e29488689687 0x2b960bb8ae506da 0x217432881810b89))) (q (q (w 0x287414c82ad13b2 0x20442cc86b50c86 0x2d6a328c9b914fa 0x2b943284b5b9392) (w 0xa1450e82ad0faa 0x190c4ec88531372 0x166630485990d6a 0x29f40f4800b0549)) (q (w 0x26e60ba8b5a8ca3 0x26e442e8aef1c95 0x1ab4350828514fa 0x190c31086b517ae) (w 0x30e4408876d10a6 0x190c35a8bd70d4e 0x1e9c38049b98c42 0x2d6a380c6430d6a)))) (q (q (q (w 0x20443b68853050a 0x17142a881808f4f 0x1c043d38a7d10ba 0x1e8c3ea86d902e2) (w 0x1db442989b9055a 0x1c063108811050a 0x1d4c42e862116b5 0x58c42e47a38e02)) (q (w 0x27923d3c7010ea6 0x168c5cd8d6108ca 0x218c42a8c05087a 0x14a44348b490f46) (w 0x1d4c42e87a70c42 0x194632888590e02 0x19423d1c6550bdd 0x1e9c29488690aea))) (q (q (w 0x1884380875310ba 0x38c447184e08ca3 0x2bac2f986851d32 0x1884380865110a6) (w 0x138635a88110c86 0x29f42578cdb08e9 0x5f457f857e88eb 0x15fe53e8c030aa2)) (q (w 0x29f42908cdb1605 0x15d448845218afe 0x126c72585aa8aff 0xfc4ce465190ba) (w 0x12bc66d84d1099a 0xfd4408885912c6 0x216428a897714fa 0x2442380ca510b42))))) (q (q (q (q (w 0x337c42947a78ac6 0x143c42949b98dfe 0x29443fa8d0d131a 0x11d442e885902c2) (w 0x1e9c434858b1cf2 0x1f5453e856309d2 0x2aac6b0839488eb 0xde421e85a31332)) (q (w 0x2edc434857506e6 0x2f6c2fa865504e2 0x166443188551252 0xfcc43085b907c2) (w 0x19440b084e110be 0x1f5453e83ed08ea 0x13a62bf8868872b 0x1bfc34a864b052a))) (q (q (w 0x133436b85450dfa 0x204408f81191a1a 0x29f41f684750ca2 0x1c0208cc39510a6) (w 0x19545db88690aea 0x138442f85991252 0x5841f9886107c2 0x29f41f684750ca2)) (q (w 0x46608c87f50faa 0x53641c86270299 0x58624f862719a5 0xab43138b270425) (w 0x70c571439580e6 0x104c1e285b9072a 0x217c2cc862700e6 0xfcc43083e109c2)))) (q (q (q (w 0x46653e8119093e 0x16e41f0859916c1 0x217c53e83f310c2 0x46608c883909c2) (w 0x1924290854d1371 0x29f442e85c502a2 0x1e243d18680872b 0x2a246cd8317050a)) (q (w 0xf140518a9a862f 0x19cc3ea8be30902 0xdcc18b830f0c72 0x1d642dc885306e2) (w 0x189c30d883910c2 0x154442c84410fea 0x117c2c48aff0a92 0x137443183951c62))) (q (q (w 0x464270885f0b32 0x17140a8849b1686 0x1942051ca7d10ba 0x21a436187410b16) (w 0x28e53e885d0146 0x102c02e8a0b1a21 0x4646138e3108a2 0x238c3fa8a7d0146)) (q (w 0x32da152c2a510b2 0x46440882a510f6 0x29f45db8b4b0506 0x398208cc8690daa) (w 0x151474b86ff06a6 0x20441ac898d1c62 0x2d2c5db82830232 0x53208cc86914fa)))))) (q (q (q (q (q (w 0x3ec3fa414d83e6 0x9e42d08a510a2a 0x125440886851ad6 0x29f466d88590c92) (w 0x369c53c40fb8146 0x2d342d18bb30a2a 0x20e44308ed30b42 0x58c07d86270c36)) (q (w 0x336c42c814d10a6 0x39e421c84950c92 0x215443481190ac6 0x138442f8a7d10c6) (w 0x15fc05140fb8146 0xabc6b840fb81f6 0x13a43328bb68233 0x5360518a7d01f6))) (q (q (w 0x29f40a6859109d1 0x2eda051c0fb0146 0x1e6207dc6650b22 0x174c2d5414d8c2a) (w 0xa962958c8a8507 0xc3e2d988e30b5d 0x2a9a18bc6c30529 0xdc63618317016e)) (q (w 0xee21cac1751511 0x36ea1dcc06d07e2 0x23c44344475855e 0x13cc27786c30ac6) (w 0x12bc1fa80a310ce 0x217454a87be89c3 0x21a4430837f0afe 0x1341fa86c30d8a)))) (q (q (q (w 0x1e9c02c44e989c2 0x134a287c4af09d2 0x574471852194b2 0x1a741e8885d0816) (w 0x16428788691cf2 0xfd4270804d09d2 0x28c43344e1895e 0x3a60748bce89d3)) (q (w 0x14542aa8a530fe9 0x16662b18bca8a1f 0x151c71845af8a2a 0x16bc42e85890b8b) (w 0x62c43345af8a0a 0x12bc2d784d50d6e 0x92612485d48b5f 0x2f2a2eac57f10b9))) (q (q (w 0x194628a85f58aea 0x2aac4b28dc50e19 0x33c442f85b90c76 0x219c364886310aa) (w 0x1a760b684af021e 0x1f5434082ab1229 0x15ec5fa865508ea 0x214c21886390d3a)) (q (w 0x26dc585831f0666 0x117c3fa810f10ce 0x38c425780a710c2 0x1454471854b0a76) (w 0x2e4219410f8baa 0x12bc26683d70a26 0x21ec2788059063f 0x135426986950d2e))))) (q (q (q (q (w 0x16bc2578811021e 0x143a2d7c959021f 0x16bc2a3885d0aea 0x1384074410f821e) (w 0x5c2bc450f8fea 0x134401f85128af3 0x16142c48e30807f 0x17560608b3a8b5f)) (q (w 0x43e087850f021e 0x11c1ca8243072d 0x21721cac17506da 0x5443a2850f82ba) (w 0x219c35b8b888d3b 0x21a436188110a56 0x1c063fa8515021e 0x21a43a2c58b1261))) (q (q (w 0xf4418f4789821e 0x3a426a84d30d2e 0x204453a84e109da 0x43c43486c3095e) (w 0x1e6634b8712863f 0x13841e880e909a5 0x2174380831f1cf2 0x145408788690f12)) (q (w 0x1386121804681d3 0x218c42a8139198a 0x162c42e870182ea 0x214c087886906d6) (w 0x38f438b47a381d2 0x145414147bf8daa 0xdac38042838f46 0x24560bd85ac8e03)))) (q (q (q (w 0x21724ccc6b70f7d 0x3a4380c8530e02 0x14543d1831e9373 0x219c57c8bb8863f) (w 0x1fd40b386db1382 0x26e40748853063e 0x43c43486c30f46 0x1712141c9b90506)) (q (w 0x33cc6ae431f8a76 0x289a2e2c5b917a2 0x7c2129c30704a6 0x257a0f8c6990d2a) (w 0x1e8e53380d3004e 0x216c4dcc0cf0ffd 0x287601483cc93b3 0x4460bd854b0221))) (q (q (w 0x289e44e803b1101 0x1b7a4d8c4b91361 0xcac3fe44b98972 0x1af462646df90de) (w 0x27ce25a89f294a3 0x210a533c1670209 0x21f253cc841025a 0x57c3f04a7b94f6)) (q (w 0xf761ee85d8954f 0x2b8e42c808710b5 0x11721eec6bb07b9 0x150c2bc445d8ee2) (w 0x1dc625884d709a2 0x2b96253851d1811 0x2bae29d85471035 0x11de35d83d508ed)))))))) (q (q (q (q (q (q (q (w 0x1bcc133843f12c9 0x319c5c883990726 0xfac19a8cd695f3 0x28541f78e7c866b) (w 0x282430d8c911d5a 0x393447b88b287d7 0x1b8c0ed8bbf0076 0x38b437c4a09825a)) (q (w 0x333438989a50b0e 0x337445986d50d82 0x33845df8a0910de 0xec09686e303b6) (w 0x2f60bf80bc9413 0x284a4c8c0cf1321 0x27d2581c4db16fa 0x203a4fac6a70dba))) (q (q (w 0x245c6cc8811174a 0x2994415818f031a 0x2c2e1c083610e0a 0x12bc2d58b6b104d) (w 0x2042593c58b0936 0x36a41ae8b438d7e 0x20cc59388250272 0x45c40a4b279d36)) (q (w 0xd741928b429693 0x2b0c4198b4906bb 0x741b08b271046 0x2b0e40a80190026) (w 0x2c9e33283ed1359 0x126c2c585ab1d06 0xb8c48485de9687 0x129430489390d7a)))) (q (q (q (w 0x64c0c68191010e 0x20a449c85c49213 0x31c06a82e30d7a 0x33140ba80ff0182) (w 0x24243e48b43104a 0xcac19488110042 0x741898319064a 0x63400c80130322)) (q (w 0x2994415882d1032 0x20541b081170e0a 0x372a08bcac3103e 0x64c0c686430c42) (w 0x10dc38384c69213 0x64451589f30946 0x6409687c90326 0x17120c9c01d0026))) (q (q (w 0x33140ba85031682 0xc540108b43104a 0x20440e3811b0646 0x20a42dc81930d72) (w 0x1b0c07d8db71212 0x4b436a87f90f92 0x2b0c40f81171066 0xd843828a651056)) (q (w 0x206400c8013003a 0x3b3a08bc815105a 0x3fc1768bf30096 0x9dc50341939b4a) (w 0xbb20e3cbe115a6 0x31ca2e2cda50bd2 0x1d3438e47078d76 0x1bb2343c6c70d0e))))) (q (q (q (q (w 0x1d361948391048e 0x2066172827317e9 0x120402a827d13d1 0x15244d240558c02) (w 0xe3e2a4838e84fb 0x25a034c6b900d1 0x1afc4b540978bca 0x20b62a38b009053)) (q (w 0x17ca4b5c4b51d95 0x186c09345f38c42 0x11ce2c88472824f 0x2fea16ac6b505a9) (w 0x94c29a49a5891e 0x26b62c889ac8a6b 0x10d219ac04b0669 0x18842ae44358c56))) (q (q (w 0x28ae21b8b328abb 0x350a561c60d1659 0x88c69a4b0186d2 0x80e0c882028447) (w 0x30d2111c2231ac1 0x182c6794b2d9716 0x2be65c58af89667 0x2d2646e860b11a9)) (q (w 0x2f825adc56314e5 0x13247184b7f8936 0x182424d82ab18da 0x2e6e00287349713) (w 0x74a5d2c0d710cd 0xad4175895f03ce 0x1e25dbc08701ae 0x130c03e8e1d0c72)))) (q (q (q (w 0xb8a03cc325078a 0x4b44cb80c10e22 0x21f410588e880fb 0xf9466a84c51a82) (w 0x12940968be707c2 0x82e00280870c12 0x202c4748e430681 0xb84177820a87cb)) (q (w 0x1e543d980c11c22 0x17942e081e10c26 0x2944101807d000a 0x21c30485bd1cda) (w 0x1af40d8852f078a 0x1f629783c5132e 0x21a2101c57d0ebd 0x15dc101420b976e))) (q (q (w 0x218c36488f31b62 0x80e002812d10ce 0x33544b383e11959 0x1f42f28a650416) (w 0x80c06b81d28417 0x184c3d7807d0416 0x179404385c103c2 0x191422e8d2a80fb)) (q (w 0x131c5c58e0e8407 0xf4c418420b898a 0x18dc60d818488bb 0x129420c851d1bc6) (w 0x541df8cd48833 0x14be5bb801f0036 0x14bc1f7880900a9 0x126c0438609068a)))))) (q (q (q (q (q (w 0xd1648f8a6500fa 0x19fc2ff82751309 0x21a4576880c8a5f 0x153c297865f11d2) (w 0x117434a86bd0406 0x4b41a283d30c8a 0x126c0438609094a 0x80e48f807d0b7a)) (q (w 0x20321a2c6db1731 0xd1409688e91526 0x11a388c91f0406 0x20c60ad87af8652) (w 0x1fb2576c11b06d6 0x16c443f817b1d5e 0x1c4429f8809191e 0x247c101834510a2))) (q (q (w 0x171203ec49b00fa 0x2024647420386d6 0x202624d853f0e23 0x2024406808d1531) (w 0x1294043820310fe 0x23dc46f812d11d2 0xf9c708480980fa 0x21e443b84250e6a)) (q (w 0x2e663458d3087cf 0x183c2f483e705d6 0x119c252808710ee 0x21a1f3c8f317ce) (w 0xdac3d742038406 0x14fc2d881510236 0x126c10188d9100a 0x20242c3800500fa)))) (q (q (q (w 0x14fc64747af9526 0xd845398a0a9773 0x183c2e287350fe6 0x2ee440388050fe2) (w 0x21c54987af07ce 0x1427c807d0936 0x8f22e2c8090b0e 0xb8c35782bf14a2)) (q (w 0x2e941f286bd0362 0xf9641980c101a2 0x16c43d7c15101fd 0x390c1f284c70a2a) (w 0x171446e860f109e 0x21c30484a5025a 0x161c382807d0936 0x183c41d45c59012))) (q (q (w 0xf945cd47f190ee 0x213c48f88e91c86 0x4b447088dd0c1e 0xf9603e80870c12) (w 0x35c43f8e2510d1 0x239440687350406 0x2a4c002807d11be 0x35c5c4480987ca)) (q (w 0x8f439a87b70676 0x1d1c00a801b0406 0x31b470d8437003e 0x171403e88091c86) (w 0x1a1432385f3000a 0x1d1e24d80870c12 0x2cb21f3c00507cd 0x5c43ca8b011a82))))) (q (q (q (q (w 0x119c46c87e50c26 0x21c47984e50406 0x1403e83e7094a 0x80e2e083e50832) (w 0xd843cac15f072d 0xaac15682029013 0x2e6472e42038e8e 0x17a406a80c705d6)) (q (w 0x21c20c8be70e6a 0xe7438c4747894a 0x1d1a1cecc6d0cca 0x80c3a3c8491096) (w 0x141f2807d0b82 0x1d1e00287468407 0x1d1c2c08cdd07cd 0xf942e0841900fa))) (q (q (w 0xe7470d42038406 0x20ac0be8a971976 0x1bac0e28df4873b 0x243c3a682ed05f2) (w 0xd8413b8639047a 0x9de38c867b1402 0xf4c65d81510b29 0x9da1f3c5630936)) (q (w 0xf9c70d8c6d0cca 0x247c761839d0fe2 0x158c2338a93100a 0x126c30488f317ce) (w 0x218441581e10b8a 0x23641f28005176e 0x1f404382030c1e 0x191c1518c6280fb)))) (q (q (q (w 0x22446a488de8407 0x30dc32a8609025a 0x1f40438ebf0556 0x2a4c388880484ef) (w 0x21c0968b490936 0xaac342845700fa 0x21c304807d1d7e 0x3ae454c439d8936)) (q (w 0x19c42c38bb9100a 0xe7470d86530456 0x4b45a484a504ee 0x30dc24d86090d0a) (w 0x1f40438ebf0556 0x4b45498b4884ef 0xba21cec08700fa 0x217c15a88fd13fa))) (q (q (w 0xe74401817d1c4a 0x3afc15582770c16 0x3ac213bc07d010e 0x18244cb8101078a) (w 0xe765f383e1010e 0x10340b880731a25 0xf8475f86090b2a 0x10ac70f842487cb)) (q (w 0x56c08180491c22 0xf14262851d0a5a 0xe7406a80c707ca 0x2f9c47983b708ce) (w 0x9dc2a9849b094a 0x21c096807d1692 0x10642e4818484ef 0x616043851d0c6e))))))) (q (q (q (q (q (q (w 0xe7646a8611109d 0x2f821dbc9a91405 0xe1c12a43e5987a 0x2a212ac22f02fa) (w 0x20346c08869070e 0x194c117825d04aa 0xaac3428be111d2 0x2a4c47442558cc6)) (q (w 0xc2c1d64387825a 0x20340be8ab3027e 0x116c22b823d070e 0x30dc33182550c9a) (w 0x4b41558be10d0a 0x1f424d80870c12 0x17fa12ac27714ca 0x1b043538a0704ea))) (q (q (w 0x197c5f0891b04eb 0x299424d80870c12 0x21fa1c3c277123e 0x21c693825515da) (w 0x23a445088e500fa 0xe1c03ec12d123e 0x1f432f8a0084ab 0x182424d827704aa)) (q (w 0x1234240407d810e 0x219412589d684ab 0xf4c5154277865e 0x17940fa814d153e) (w 0x1b2c27d86ee870f 0x162c43d87be87cf 0x13ee09688a88833 0x9042e7451d916e)))) (q (q (q (w 0x21bc03e88708b03 0x185c1ec85de8b2b 0xbf417d82e88b8b 0x1b2e07188ea85fb) (w 0x6c4297c3ff0a5d 0x313c2de86c50bfa 0x1c4635e86151c02 0x22aa3a3c5e91935)) (q (w 0x1fc645c812d0076 0x1196232846317e9 0x2c417587811539 0x18428686910d1a) (w 0x3fc4a7874280c3 0x5740818dad17e6 0x1436291852b0ade 0x25e3fe80971015))) (q (q (w 0x23ae427803b1081 0x246e13682730bed 0xad41748add059d 0x10242288440932f) (w 0x26a62a58c948883 0x27f630781cb1201 0xaec05883051689 0x23243a587290e3e)) (q (w 0x15c45f1802b0496 0x32ec26640b18b72 0x219c3108e6c860b 0x202c1f880cf0f82) (w 0x14ec2a586ad12a6 0x23e41ed8a471986 0x22fc03e88b10182 0x12c429d8c5e87b7))))) (q (q (q (q (w 0x1f444988b08e3f 0x1d2c02e81008e97 0x23a21edc8bf07b6 0x2a3c2738709127e) (w 0xf6c3a5cb491b4a 0xf6e45f85e507c2 0x23a23a5c5e50e95 0x158c2c38cb306fe)) (q (w 0x189c68b884e927f 0x13542088bbf10ce 0x3fc08180c100ba 0x14ec49f85ad02a2) (w 0x126c03e88b10962 0x340413987608b5b 0x18140cc84df05da 0x213c2e888d30396))) (q (q (w 0x1742058a95078a 0x202c07f810316de 0x24c42d9854b02a2 0x1f4458889d11c2) (w 0x2d2453188d50b72 0x1d2e24d874b0bca 0xf441db847d12a5 0x234c42786270812)) (q (w 0x126c2d6874b0ac6 0x2fc21dbc07d1162 0xedc1ea871f1c2e 0x22fc03e88b107b6) (w 0xcec4aa8210876f 0x1faa1edc2ef0362 0x174039810302e6 0x2fa455288d48b5b)))) (q (q (q (w 0x3974242859f0a2a 0x40c5f980c10e62 0x128c255815d01fe 0x15bc4a784e309ce) (w 0x21c458889d11c2 0x188c1ed448594c6 0x167e0e58e8a87b7 0x12940d485e70205)) (q (w 0x145c12284248353 0x23cc2b585650352 0x238407f80d5018e 0x1f446584a5113a) (w 0x6a603e88cb02ba 0x2d145f385e90669 0x6e2122c0871a5e 0x27fc03787c107f6))) (q (q (w 0xe741ea812708ee 0x1be427860f11ba 0x1c1c360884d11d1 0x312c3e085090582) (w 0x16f44198e6d177a 0x49e25883e107aa 0x18241ea806f0825 0x26a037c49f073a)) (q (w 0x2a344f2887d055e 0x10341e28a3d1016 0x53456d83f3093e 0x19542de8c1111d2) (w 0x26e1c388cb181e 0x1b1404d806b1789 0x22c40d488bf07e6 0x23742de860900de)))))) (q (q (q (q (q (w 0x1ae1ce884f0c1e 0x1fac24d88e71195 0x1faa037c84f00d6 0x213c035809b91ce) (w 0x1c7c07c895280d7 0x1174037806b1196 0x6a445886bb07aa 0x183c46e839d0c12)) (q (w 0x180c607406b909e 0x232c2de8c1111d2 0xe7403588bf070e 0x1ae427860f11ba) (w 0xe1c32a8b651195 0x1be66a88e9181e 0x1540e18563112d 0x15650a848b0cc2))) (q (q (w 0x254c38f8b6d1195 0x22c435d845d00aa 0x23a403788bf0352 0x150c552405599aa) (w 0x6e4640803d1016 0x12c4465812710ce 0x11dc22e89530e3e 0x6a445886bb13fe)) (q (w 0xfcc1f783f7117e 0x15cc3c8405580aa 0x3e6002839480df 0x2f8a047c557011d) (w 0x116c32941278c16 0x42c572425f84be 0x18f432c8aab170e 0x1bbc5fa83790872)))) (q (q (q (w 0x14542b185af0862 0x21643ac871b061e 0x2154431810f0d92 0xfb418f410b8712) (w 0x162c42c87e90b56 0x42c43481f30d86 0x186c43080a310ce 0x42e313849b1072)) (q (w 0x18ec5558109064d 0x10c45fa8819156e 0x117c2c688690d92 0x145418f85631726) (w 0x31144ae830f0fea 0x42c42d8ae30e7a 0x28c433885510c6 0x218431388390c12))) (q (q (w 0x18d4432410b8c36 0x107459e430f8c7a 0x93421f878f0f86 0x215443186ef0dd6) (w 0x1a1a193c16d021e 0x15a4193868b14ee 0x2084276886107c2 0x16642d085a508c6)) (q (w 0x1b0c0b684af01d2 0x5b634e810f10d2 0x3a4408859906e1 0x12ec4b1810f10d2) (w 0x71a074c16d10ce 0xd1438c85d31402 0x2c820b6c8110cbe 0x5d45c141c78eb6))))) (q (q (q (q (w 0x2df43c080fe864f 0xdc60ac8b2a866b 0x26ea14fc2a9053d 0xaa635683110066) (w 0x18da1bcc523115d 0xe763dd84250c7e 0x313a1fdc02310c9 0x17c509440d8d76)) (q (w 0x145e2958c7888ef 0x9941358dbf0dd5 0xdbc0c483970c7e 0x1ee43f78c6712ca) (w 0x148c274436f8f1e 0x2bcc43345998b42 0x16be087885b14fa 0x17da301caf90b49))) (q (q (w 0x246c1cb826504d6 0x18d65f98e5c8bef 0x15bc0ae8703129e 0x42c310885e8d0f) (w 0xa401781f88217 0x7e6322867e8053 0x21542868cfd10b9 0x217426e8a7d10ce)) (q (w 0x219c0ae89d08a1b 0x217407488590146 0x166234ec50d10b6 0xa0c2d0459982ea) (w 0x214c0ba859910b2 0x143442d885d0d3a 0x40c02f8e108507 0x3fc2b484251766)))) (q (q (q (w 0x143c18d8b8308c6 0x3a4051885910ce 0x217442a88630e02 0x17e141850d10b6) (w 0x3a6155861d17c1 0x2582141c5af10a5 0x2e8c65742d585aa 0x143636283f30c36)) (q (w 0x27c432a823b10c2 0x216c051886715e2 0xdb4141885900fa 0x8ee41c885300be) (w 0x158c2c58cb310b5 0x186c0b6428380be 0x8ec434805f0506 0x21820b6c85306d6))) (q (q (w 0x214c41c816d1b72 0x46e418811a82db 0x218c4088af506c2 0x1b0c02f858b10aa) (w 0x13c0ef423b90a6 0x188c0d682110432 0x11042d5404f8546 0xf8424d86270fd2)) (q (w 0x13c42f89f71252 0x19540b682f30476 0x1b0c02f858b0cce 0x382a0d6c86109d2) (w 0x189c5fe893107a2 0x1f442c831f0936 0x5b433281ad10b6 0x1e543ea41ad80be))))))))) (q (q (q (q (q (q (q (q (w 0x5b461b8161050a 0x214c0d6805f06d6 0x10c43b98df4835b 0x18e43a686590cae) (w 0x1f5211dc6c915e2 0xa1415689c902e2 0x19fa0b8c85302da 0x126c31388670476)) (q (w 0x43c42c81710146 0x5b402f885510c6 0x6b4434836d10c2 0x17b46d2417190a6) (w 0x216c53e886715e2 0x195457884e88477 0x21a41b6823b02e2 0x5c64298861035a))) (q (q (w 0x8845c8852d1bb5 0x10d413882ec835b 0x1d34172846d035a 0x216c087885915e2) (w 0x28c43386c90d9e 0x214c42a886306da 0x5b40b8861d0bca 0x1a0c1428470821f)) (q (w 0xd1432f85d306d6 0x5c430e810f10d2 0x43e02f885302da 0x1e242578aef063d) (w 0x5b6434805f0d86 0x1bc404581210291 0x2cec6d283e104aa 0x1b1c1b0863902a6)))) (q (q (q (w 0xc0c38987190d02 0x152c332858d0fea 0x204428a88e3063e 0x17a090c05f021e) (w 0x24c402f4171961e 0x335c0308e02835b 0x12ac21c87551cba 0x138c71887230386)) (q (w 0xa0c4a7889709ce 0x36b40d685630b0e 0x218c07f810317e6 0x5c425d805f10aa) (w 0x216c53e88670242 0x2572030c86902da 0x48402f806102a2 0x5b442d8a7d10ce))) (q (q (w 0x2ff4451406190d2 0x38c43cf83d113ee 0x182424d89310b0e 0x2044090817100c2) (w 0x29f4433885b00be 0x186087886902da 0x24c44a38b0f1c15 0x25e441c412180be)) (q (w 0x1c641c082a7186e 0x48418f86650b1a 0x1a5435186c110c2 0x17c087881100c2) (w 0x1c9c220406190d2 0x189c101865510be 0x43c155805f186e 0x259c430831711c6))))) (q (q (q (q (w 0x204403e885b0b16 0x21640f9883910d2 0x48602f810f00c2 0xc5c304820313ed) (w 0x216c2c58967021e 0x17c408885900fa 0x5b4090893082db 0x7cc42d88390b16)) (q (w 0x21a4030885900fa 0x2444030c05f021e 0x125c26441218ac6 0x17c090893082db) (w 0x2bc432a89fa8243 0x28c433837f0216 0x1454030805f021e 0x245202fc12111c6))) (q (q (w 0x2ed444b40618a96 0x42e21b84cc8147 0x43e45a8dc70ffd 0x2c74055844f0111) (w 0x28d41a382530502 0x2ae19f86fa8113 0x1a02090c76d0ea5 0x123438c817184a6)) (q (w 0x1534112858d0cca 0x30e43218ac90a7a 0x1bfa0d6c6d51046 0x18c20b8c64902e2) (w 0x366445c41f386ea 0x16f430a89848407 0x3652110c6c10cbe 0x8ee14282af14ae)))) (q (q (q (w 0x80a140ca3500bd 0x2292141c8430442 0xc7e3ff80db1a32 0xcfe189835112fa) (w 0x28ea090c8230241 0x2292227c6b719fe 0x220c1e2844f148a 0xc7c2a88db50c72)) (q (w 0x2d746b18d770182 0xad44218121116e 0x2d9c50a82028243 0xd5436b86491432) (w 0xd2c41189730dfe 0x80e1b081dd1086 0x2f642638691183d 0x117c10080d11172))) (q (q (w 0x15346158b670ffe 0x80c28a853d0aa2 0x22941a588bb075a 0x15341f58b668407) (w 0x8ec03388b90a7a 0x22dc24d8203173a 0x774421834b1046 0x33d445c41dd9a32)) (q (w 0x126c30d83e48407 0xcee19d805e863f 0x5c21f2c49b1b99 0x2b4c11285a90b4e) (w 0x33d41a2865f199a 0x8920b8c6d51046 0x17a1f5c53d0a9a 0xcfe19f834b8696)))))) (q (q (q (q (q (w 0x25f2221c4431451 0x28d419e805f13b2 0x892227c3131046 0x28da264c5870b1a) (w 0xf6a274c53101a2 0x7543e0450f9066 0xb845848aa301ca 0x70c17582b305ba)) (q (w 0xbbc01d86bf0a1e 0x20a45e441d58362 0x20cc35f8a351bda 0x100c001450f85de) (w 0x1c430087c1177a 0x143c5b881d70cc6 0x18245a482ab1346 0xe17788330d7e))) (q (q (w 0x1cc08181650fd5 0x166630f899300ba 0xa5c4aa8a35130d 0x12142d68195041e) (w 0x7541db80031196 0x20cc35f81e109ba 0xec46e82ef0076 0xede01d8ac0841f)) (q (w 0x12160ec81d70a1d 0x143e07585d51015 0xec35f88331bda 0xe9c2cc8bdc8b53) (w 0x12c6ab8bf302a2 0x139c44b894f06c2 0xbbc0f0889d1966 0x187c4fa45998bca)))) (q (q (q (w 0x1b041c1866d0e3a 0xa5c2cc8563076e 0x16a4115823504c6 0x8d601d8833090a) (w 0x28c44b8b5b11d1 0x237441980031ae6 0x83c13d803b0386 0xe2d481d5046a)) (q (w 0x2220eac0e51791 0x1fac02e8b1d0072 0xd244198c710206 0x2f740a9839b1546) (w 0x213c35f82df05c2 0xacc53b40398a1e 0x24843e040398072 0x157a044c6b10582))) (q (q (w 0xf84205844b1c2e 0x12bc28388bf09ca 0x111419a420f8946 0x135a11ac5d10b9e) (w 0xd240198041041e 0x75404482e105be 0x185c02a40418d7e 0x225c26f8dd480ab)) (q (w 0x1f02107c1cb150e 0x2f32020c0410126 0x10602081d50112 0x2264b58ec90035) (w 0x17406088931891 0x1afc0a981031676 0x1a943d2880b001e 0x175409741d58082))))) (q (q (q (q (w 0x1e9440581d50112 0x4be25780410d7e 0x3040758c471015 0x2e741d341d59196) (w 0x340ea8cf0852f 0x213c26e812f1196 0x75610788ca825f 0x1a3417581e50469)) (q (w 0x30c62485e70566 0x40c07f80630182 0x75446e805511aa 0x1ac42788cb02d2) (w 0x1fac0bf829a80ab 0x213c6bd883300ca 0x4bc45f80550072 0x12ec35f8041001e))) (q (q (w 0x15641982968083 0x5440bc8a210fd5 0x3ac16f82bf00aa 0xe40208bdd1016) (w 0x1d0a01cc84f0d7e 0xb40e340418f8a 0x16f430a8a5080ab 0x1ae01d84fa80c7)) (q (w 0x38ea097c1750731 0xaf452a41d586f6 0x22fc0d488b083cb 0x148c6158bd8846b) (w 0xa6e1e289e2852f 0x127c1d68e2f0d09 0x23dc4524335855e 0xede06b8d14874f)))) (q (q (q (w 0x25b2242c3a31565 0x137e36d858f1356 0x39a212bc19d04ad 0xbac17482fd04da) (w 0x13ee2228c1885fb 0x331c70e86f30b96 0x29ac34480dd098a 0x141e15a85230e66)) (q (w 0x14543748b1909a5 0xbc2e58c188a1f 0xbe4af8a310996 0x245c175826d1cbd) (w 0x163c10e4599856a 0x151c4ac45a98d86 0x151c1e885208b5b 0xfc61f884088b5f))) (q (q (w 0x29a22e8c16916f1 0x174e0a583310a56 0x118402486870855 0x319438185a3087a) (w 0x5745f981030ade 0x10ae0ae89028093 0xd22eac4570ca5 0x120201ac61b07e6)) (q (w 0x2192240c3ed0b12 0xa9c20245e78662 0x210463887dc8c2f 0x14142da461f80fa) (w 0x35c50b46318b66 0x230403e88b28cdb 0x207c03e88228d13 0x1ffc03e87fc8d3b))))))) (q (q (q (q (q (q (w 0x89403e89068de3 0x1c1e32a8af08e03 0x1c6e45c807d1155 0x187c4218c710fbd) (w 0x1c9e1578c568c3f 0x18fa39ecae700bd 0x121e21f84871a3a 0x22fc11a80030071)) (q (w 0x148c29587fc8007 0x1d2e018842c8073 0x22d226cc43d09b1 0x1ac45b47559c82) (w 0x15c42228a1c80d7 0x12e400f44459a1e 0x1d6606b8cfa8973 0x143a3b6c68b1859))) (q (q (w 0x674591882f0182 0x126624c85b48a1f 0xb3a3b9c3290ec5 0x4b43ff476d8eda) (w 0x67453f47898ffa 0x1e5428a8ed08f2b 0x36006805e8f2b 0x39e3fe80e7165d)) (q (w 0x1ee60968cfb0351 0x194a373c5510dcd 0x394171425d84ba 0x159444f47c58582) (w 0x1f56192897c8acb 0xbb23f4c3251c69 0x79600282e903ca 0x374002832f03fd)))) (q (q (q (w 0x12c410241ff8196 0x1fd60ca89d6840b 0x1ffa408c9db1859 0x32e438548198aae) (w 0x3032385c4930912 0x333c427482f802a 0xcac3ff48319076 0x391445a483990e2)) (q (w 0x12660bd8498909b 0x214e437812d10e1 0x272242ac1c31829 0x6c4174859972e) (w 0x16d242dc4b9105f 0x5fc05e89a504fa 0xb0e16184b890bb 0x1bb225cc36b1025))) (q (q (w 0xb2425e48138662 0x104c259870a897b 0x1c2e1ea871f18be 0x126242fc15b1075) (w 0x161440d44998a9e 0x218e2cd897090c3 0x206a433c34900bd 0x444ba48698b1e)) (q (w 0x227e47b88429107 0x164447f847b1399 0x2dc43148af8d86 0x210c36184af115e) (w 0x218e40786d50076 0x213c295856314a5 0x23fe6ba871691c7 0x1afc38b8d7500bd))))) (q (q (q (q (w 0x174c42749158d2e 0x6d42fc85be9237 0x3d416087c50d66 0x1c4c38b8381068e) (w 0x315409884d50a12 0x203c48a891b00be 0x164431811f0b2e 0x12bc36184f109da)) (q (w 0x13c6428886311c6 0x210c43182a5109d 0x2102278c85109e2 0x206a278c4f10ba2) (w 0x29e42ac854501f6 0x21a414a450998b6 0x1bfc07d864b0c92 0x1b0c1a8880f0a12))) (q (q (w 0x2e1a284cc5b14f2 0xba448b86ed0576 0x211c56f81cf15f6 0xe2442586390c8e) (w 0xd844078317047e 0x195456988490e2e 0x17e636186db0e26 0xaec599826f1ab9)) (q (w 0x2d140a48bf31ae6 0x182c2dc815d05d2 0xb8a137c84b107a 0x6d413081351636) (w 0x8fc13788470d7a 0x17c08382a7069a 0x12d4289880f062e 0x2b4c424871706c2)))) (q (q (q (w 0x1b0c36d87130caa 0x1fcc284884f0bf2 0x1b6c38b8361122e 0x11dc3c841078d86) (w 0x2d345a085731766 0x4d60ae89d11706 0x5044208c2f14e9 0x3fc5f980c1026a)) (q (w 0x574425883d0206 0x8bc3618509109e 0xc5c1a680830872 0x2c9c40d4141901e) (w 0x41e3f981070282 0x50622584731035 0x1c4c34086c7141d 0x8be0ae85a4836b))) (q (q (w 0x2c942f78b8f1d09 0x7440e7822f08c2 0x15c456f89290796 0x211c75f81950b72) (w 0x15542f982611082 0x206c21c864d0106 0x213c42586550cca 0xa9c1a6823f0a12)) (q (w 0x6d2041c8490a2a 0x1454361884f0282 0x137428480370106 0x20e4078317054e) (w 0x40c18d8bf30269 0x150c420813582ba 0x212c41e81070106 0x20e3f98509109e)))))) (q (q (q (q (q (w 0x2060bc82af0101 0x210407f80c11365 0x163c40d815d026a 0x212c41e80830b22) (w 0x13c43f98509109e 0x253c024408390a2 0x213c42580498ade 0x172410541078a12)) (q (w 0x5062528db10dd6 0x504345874705d5 0x1ee41228be7005a 0x506291808706f2) (w 0x1fcc04181071085 0x17a041c85109e2 0xd2417a4107963e 0x2baa0dac3ad075e))) (q (q (w 0x82e2d985b50b1a 0x2102117cb6f0ec1 0x142c421424580fa 0x126c105884100fa) (w 0x9be36980fe8417 0x2144105817d02a2 0x17a1a4c083108a 0x245c07f825b1596)) (q (w 0xe841cd839f0d02 0x32c433283610702 0x206a1a6c1510936 0x2bac49885870b5e) (w 0x5441a48841069a 0x214404188450416 0x82e44f8083901e 0xd262b182e5109d)))) (q (q (q (w 0xdfc2d985b51be2 0x20b21a6c0830936 0x20c1bf81370692 0x5440be826f1082) (w 0x21844984349869a 0x9bc4208aeb0692 0x82c1a6815102fa 0x42404581488693)) (q (w 0x196431d863d0902 0x213c57884310caa 0x20842a488471092 0x20f413788410016) (w 0x20c24d837f1096 0x14540a8858908be 0x2ae40be87f315fe 0x20a045c20b0692))) (q (q (w 0x2112084c8450afe 0x22e041808b0afe 0x29120a4c61b0f35 0x35c347868d0b8e) (w 0xd261fd836684df 0x3ec4cc8c0710d1 0xc9a1a6c6c3101e 0x33c4420831b0446)) (q (w 0x88e425883d1d7e 0x25943b28b810525 0x15a411185f70e52 0x124421883d0ae6) (w 0x56c42487ef1096 0xffc2b689288447 0x2dfa1b3c3e10802 0x20c4476439b8c36))))) (q (q (q (q (w 0x17a1d0c7f31076 0x22c41d43cb8f4a 0x46a1ffc61907f7 0x20ec1bf884b107a) (w 0x3ac02f44018116 0x2ae455a881a81d7 0x11ce24b899e88c3 0x436333810d0e29)) (q (w 0x17a23bc32514d5 0x14642d042c18582 0x142635d894a89e3 0x15b6470803b1159) (w 0xe6461682411c09 0x85a011c3210046 0x3fa10bc21305ae 0x6ac02f42d79496))) (q (q (w 0xb7616e805e8357 0x17a170c2e100bd 0xd1c02f42df85be 0xb8e171805e868f) (w 0x3ba16dc2db00bd 0xb1c07940ef858e 0x16be47d805e81e7 0x17a072c0e500bd)) (q (w 0x1ae402f40ed81da 0x172635f805e8b8f 0x17a2fbc6bd00bd 0x6bc02f42ef85de) (w 0x826104805e835f 0x17a15fc2bf00bd 0x6c402f43438686 0x6de0db805e8363)))) (q (q (q (w 0xbca17ac2c705e9 0xb1c0dc42f3858e 0x6fe16381be8373 0x17a1abc35700bd) (w 0xd0402f45f992fe 0x1966563805e8683 0x17a35cc7db00bd 0x274c02f46bd9486)) (q (w 0x1d1e568805e8d7f 0x17a1afc2c706bd 0x24cc02f47659132 0x1e965d3805e8f37) (w 0x17a049c09300bd 0x24d402f47db9242 0x21865ee805e905b 0x17a431cbad00bd))) (q (q (w 0x2a5c02f46778cee 0x226659c805e90d3 0x17a44fcc7d00bd 0x32ac02f48e392e6) (w 0xc46163831091db 0x17a47dcbc300bd 0x346c02f49159a52 0x24865de805e9237)) (q (w 0x282a04cc09900bd 0xa8402f4933858e 0x24d6712805e8543 0x17a3bbc77700bd) (w 0x25a402f493f9d4e 0x2556677805e9297 0x17a4accd6700bd 0x8c402f49639cda)))))))) (q (q (q (q (q (q (w 0x15762ae805e8463 0xd6a492c92500bd 0x2a402f435b858e 0x76e16381da8153) (w 0x17a034c06900bd 0xd5402f406780ce 0x259e6c4805e86ab 0x2aea4b4cded00bd)) (q (w 0x96402f4971858e 0x25ce763805e84b3 0x17a4bacc4900bd 0x48c02f41cd839a) (w 0x20a6414805e8247 0x1dc24bfc2c717a9 0xb1c2bc4771858e 0x13f616384fc8af3))) (q (q (w 0x17a16ac2c705a9 0x23c02f47118e22 0xaa616382a8811f 0x17a001c00300bd) (w 0x39c02f47c58f8a 0x261e5f2805e81cf 0x17a163c2c71dbd 0x18c02f41dd83ba)) (q (w 0xf6e1ed805e80c7 0x17a426c84d00bd 0x85c02f499396d2 0x19544bc871880bf) (w 0x162c0e5860f1ae6 0x22e24bcc8ab042f 0x367c45242218442 0x26962a889a38de2)))) (q (q (q (w 0xeb22e2c5bd0b89 0x4841a782ab1616 0x269463b8689067e 0xd2c4b081dc9377) (w 0x1bc20eec9a51376 0x22940ee817d1b3e 0x268e0be89a283bb 0x23f41898a7703ed)) (q (w 0x7de45289a3056a 0x1a4460989350de1 0x8d40fb88a505d2 0xa84344837f03ba) (w 0x7de41181f71346 0x14541bf8ae905c9 0x24d64d181dd046a 0x221445d83710f21))) (q (q (w 0x1f7c23681f71086 0x1b24386865508ea 0x15ec49a84310c72 0x22940ee823505ca) (w 0xb945a78d3085cb 0x77411a88a50d92 0xc7c45c42e586fe 0x210c41182ed0396)) (q (w 0xdc6172868903ee 0x208c0e58c3d1171 0x187e08c861e8f23 0x8d429886f110ce) (w 0xd840fb88a503ba 0x375c45c493586e2 0x1a2c36382eb0396 0x77411a89350dde))))) (q (q (q (q (w 0xb9434481f71086 0x1a4a49ac37106c2 0x61c37783bb097e 0x24f40e481cb0d9a) (w 0x32c6378d7d05d6 0x24d415a897d01ba 0x77411a88851176 0x61e0fb8843114a)) (q (w 0xeb40fb87911085 0xdc41b081870626 0xb9617286891346 0x1a44609861f0de1) (w 0x61c18982e505d6 0x7dc45281dd046a 0x22e20c3c37106c2 0x1d820eecc3d0476))) (q (q (w 0x7de395837506f6 0x37606e8e5105a5 0x30dc4d7827f12d1 0x32f402e80c10b92) (w 0xaac411810301fe 0x61c0a8817d0ffe 0x111c6d988b68477 0xf6c2c1857b0576)) (q (w 0x219447882e90dde 0x9ec46086c918ee 0x22fc22782630706 0xec41b08313067e) (w 0x208c45d823b075e 0xbba11dc2ab110a 0xbba172c23b1aea 0xdc6421823b122e)))) (q (q (q (w 0x22dc1ba8de51171 0x132424b816d01d2 0xaac44288bb190e 0x12120b6c263056a) (w 0x308445c861d081a 0x9dc43283770c72 0x98c1b8816d1182 0xac4dc80c5089e)) (q (w 0x275c4be88bf032a 0xb941d68313067e 0x61c44288231176 0x8ec17782b50556) (w 0x26e407f402b9086 0xac0b6c15102fa 0xae421823b05de 0xba41ba8981132d))) (q (q (w 0x5b409088bf18de 0x221445d82b505ea 0xb3a090c02b03c2 0x5b618983511372) (w 0x8ee36e82bf0d65 0x2daa13bc3190ee5 0x2fac62842e5895e 0x2fc406431987ea)) (q (w 0x1f0219fcc7711d2 0x325407187c70316 0x1a5418c85ad19b6 0x124c1e884af128e) (w 0x336c19f418b8e8a 0xf44257874512e6 0x62c07a8a74867f 0x1a5418c833f01c6)))))) (q (q (q (q (q (w 0x124c1e884af128e 0x2d407a418b8b5a 0x7401f801e8633 0x25c407784f509de) (w 0x12bc34a869f18ea 0xdfc578403f8316 0x6cc08584f2867f 0x42e577808901ea)) (q (w 0x45421b85850a25 0x1a7c07a83bd09ea 0x2b6400d41158216 0x24c20d9c3f509ea) (w 0x4540d9c1b309d6 0x42c34a8c7509a2 0x87208ac18b095e 0x13d400f8585007e))) (q (q (w 0x62c00b8259016a 0x62c0d9403f822a 0xa143138e5a8367 0x1edc6bb89cb101e) (w 0x1f1c62282b505e6 0x13440d987ad077a 0x7a425786950d86 0x38c1e58c950182)) (q (w 0xfc071810b007e 0x7a01fc18b095e 0x1f1a0d9c9dd0b0a 0x6cc2e4874518ee) (w 0x1a54044869715de 0xf5c0c584af09aa 0x22608a803f09a6 0x161410e80b90a25)))) (q (q (q (w 0x1a5c5778089003e 0x62c01f84d50d2a 0x18a42cc403f895e 0x68c4be8127063a) (w 0x22615a82d10342 0x2240678c771019 0x22463b88e88113 0x200c05f88d48113)) (q (w 0xcc453540898112 0x1404440b9819e 0x456155813c8113 0x97408a81810b65) (w 0x353c54a80730412 0x21ec26b83c50112 0xb942448589095e 0x33c42a580af099a))) (q (q (w 0x14ec00f84f5016a 0xfc2a48547003a 0x1f143908000827b 0x22c0e585b3074a) (w 0x12ec09e809305ee 0x21ec26b83c50112 0xb942448589095e 0x152c057801d099a)) (q (w 0x7c27a80b519e2 0xfc2a485470a76 0xe9408a89748113 0xc4c4db40938b66) (w 0x2bdc4db413d91ba 0x96c5d0418191ba 0xbbc0de8b5515e2 0x227c3e2818110ee))))) (q (q (q (w 0x237c1bf8917027a 0x152428a808911ba 0xb9400b80110a96 0x135c67880a70912) (w 0x74266858910f6 0x14ec00f84f5016a 0x46257803f0a8e 0x133c2058d450e95)) (q (w 0x4f619f88d48113 0x12040c0c37f0e0d 0x135c1eb87cb00a6 0x237446f882b0112) (w 0x126c008803f0a92 0x21ec05384f505ca 0x62e25783ed0b12 0x4f419f8605109d))) (q (q (w 0xb8c04982f6827b 0x44288d1712ea 0x19cc25d813d0936 0x22454a84110902) (w 0x64007804d00a6 0x4401f854901ea 0x13d400582e50936 0x1a941f6858910f6)) (w 0x2260c584af15de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,9298122889585092427828),(2,67),(3,17613609744134317460637572168098660356),(4,122602056712224),(5,125908511531215),(6,1026874047126208553),(8,123709488275603),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,562985691106353184),(20,468412297619251205),(21,1013427576855248936),(23,37782326446714477592543252),(26,127008023117957),(27,1148544913472413864),(28,954848891298914397),(29,16980287575),(31,123709823836373),(32,17281667831034415822194456043303616518),(33,59243416400319521383055493),(35,3911007016940120408096),(36,68726591070295),(39,8486533699387809702057),(42,262470492258846274375257702421),(44,1108007568553951367),(47,70124191552762044386181172),(48,8302034749398522765457),(49,127008962355252),(51,139102986395700),(52,1139503625396551732),(53,139103523487844),(55,119687567288493311418531906),(60,574473393843658247406673633301),(62,15100207189),(63,9408947493957323702462),(64,7674768878700193783944),(65,106114147401768),(67,6980034645),(68,1013428127954231406),(69,12953387048),(70,1144000075715485717),(71,9335020892328060756020),(72,17047216301),(73,2721012178662671360916039765119698462674288692),(74,12396648917279309037584),(75,5755942653981862035484),(76,9408979010356273111092),(77,1134986279256858665),(81,69826438160422),(83,1040455223410835663),(84,869299194304995380),(85,626473226745202405267799023778),(88,144297005627761386033050421403847577739270),(89,98531217871284160153518086),(91,9408979023550479835298),(92,68725651185693),(94,1013428127551463569),(95,8389042205),(102,562985690770677777),(110,46733271146501),(111,9335083872346448502804),(112,1139534415213011140),(114,117107988783156),(115,7822090597270244720668),(116,1148544912532709545),(117,117108525670452),(118,117107988668468),(119,702643465285042229),(121,954845044417790005),(123,436884902144081949),(124,69826102698049),(125,140204712845519),(131,9002857885867223064628),(132,123158255697960),(133,9076811512392852275346),(134,9408965512754483560623),(135,8265105201110352314453),(136,123709353599121),(138,129757473153193),(139,140200619008163),(140,869299194304897169),(141,563008231967301694),(142,9076870068535266394247),(144,1013427576855248949),(145,117111142899764),(146,262463238002785654421093261318),(147,59380540940356),(148,5704589317),(150,16979255381),(151,53330676514864),(152,623995532539951397781544075412),(153,1148555359436914878),(154,563008234047840322),(155,139103322153165),(156,53330676531260),(157,20605184127606240271214904322329788444),(160,37782510936679262286626856),(162,47833453944865),(163,68725651152941),(164,130857387614374),(165,68723033915421),(166,127008962699471),(167,108312969494662),(171,8486511185232728072233),(176,15973294225),(182,76472454166387480691384370),(184,77078356093389130263961686),(192,16040059005),(194,68725584355413),(195,1013427578131193942),(196,3837386693622905561120),(201,391859351230611484),(207,3837377684775725506565),(210,14905203422929881440260),(211,10773348923201055662084),(212,138546787311701),(213,95119098552372),(214,9408979014206778687574),(215,92919806599220),(216,125905424130100),(218,7121298993149386162333),(219,125905155432500),(220,774711505958502453),(221,68723033800733),(222,1026915284316102788),(223,1026913085091250229),(224,4021768548371941965830),(227,262470492258846274375257702404),(230,8560158537849188417588),(233,459414994304696340),(234,252559717614711136174987091972),(237,139103723774005),(238,77076917076188203309514793),(239,126455515504774),(241,4058770141607484596265),(242,477415648314859524),(244,125908847091925),(248,140204176105638),(249,17614360195766439160938313898084442116),(250,127008694264004),(251,32038969473756369778688004),(252,8781695140107338227888),(253,139103456428220),(255,309517049491786097645614063637),(256,15503843504),(257,9408979005958091751510),(258,1098998719897116820),(261,117660697559080),(262,8265123246852460290144),(263,56631359103017),(267,1148541614466850857),(271,468429889805295621),(272,77077470573084357906186326),(273,313087694357281005289860508914884247126056),(274,981902380337037398),(275,9408947493956987895931),(276,307041168638452088749129302044),(279,262463237744553761984366157830),(280,9335165016312028405812),(282,138552828133500),(283,57181517570055),(284,76171329606201894363226164),(285,77078097897519442973646900),(286,102266259734690),(290,1013426475665907752),(292,3984965149812410785837),(297,105016045478050),(298,8781663611061588770958),(299,4612163455517655998505),(300,120960574447668),(303,138554371768461),(308,139103590588564),(311,55531981676597),(314,631425288912419899384035377314),(315,15089999660526313381934),(318,1139534415615606868),(320,869298643609600052),(321,77077470573084357906055230),(330,9408947485158948569250),(331,309517050082244055185573969926),(333,887265758219247657),(335,102266460979345),(336,9408708765239559323700),(338,68725987008541),(340,574473397090852727758504665141),(344,124809201172684),(347,68723436593188),(348,257522056647699677509469937670),(351,12550823988),(352,12013690932),(353,74357940935334443680751763),(354,1139531666299584700),(355,70126147105793340647440437),(362,9335092958719802409013),(363,105563586043924),(364,1098981675520778292),(365,846777896022474804),(366,9002857885867223318580),(367,9002857885867223187508),(368,9002839868169239298100),(369,9002857882567748780084),(370,140202162692303),(375,106115288604724),(376,2150185501824687082370019671310342),(377,12886417461),(378,12416516149),(382,37480611406061045452939292),(383,4612176961917619044372),(385,9408947493955041632418),(386,557140121105158535093331165341),(388,1040434),(390,1148553159809392795),(391,4686036001857030864941),(392,70126147096801535897665589),(395,9408839394919600980130),(396,10134659206),(397,563003285440143392),(399,1148544913673560226),(403,563003285440168001),(410,631419546182559672542709416081),(412,572024229395554366),(413,1031430430090666036),(414,869298643609600157),(415,8523849838),(416,851275997957562420),(417,139100906020916),(418,140203236532443),(419,106115557072948),(420,1000293939749523462321034723360),(421,139101174472756),(422,77078356043844036737695784),(423,139102986444973),(425,9039904516195933970589),(426,1139531663682060340),(427,139100905775156),(428,1139514621251829917),(429,7084410015748688412725),(430,959356339216719933),(431,1135011021691519029),(434,1783483730917580844),(435,71333966048710348304605285),(439,170158797841039024103484407978871717634080),(444,563003285574426692),(448,1148524020670759074),(451,127008962781399),(453,60480119693353),(455,1139532216055480416),(458,572015433302425665),(461,140203236532400),(462,8275532635339926829490472726577196),(464,1135012670489198632),(467,117661972291668),(473,80273342496835),(475,55531041890345),(476,8449568166842706763911),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,135255434215631),(486,1459212463857246212),(487,1459221259950268420),(494,71335183677961896652873934),(495,1026937276964839556),(498,8486515701483451195561),(499,68725852823612),(500,49267047950581860596768774),(501,9335065932723589333078),(504,1044949476652384391),(509,11274813480),(510,1035945575865442438),(511,11275509800),(512,92367500582952),(514,127557107581101),(523,140204712960220),(524,631425893670446080635820359842),(526,110621361542676137166618694),(527,572024229395554336),(529,1148541614803312848),(530,15053020595190753755202),(532,923326993851793540),(533,6510256181),(534,932334193106534532),(535,1135030266232430748),(536,69827377856604),(537,986377388634980484),(538,4095636594410358423596),(539,119860593524899),(541,12818563159),(542,53332622811168),(544,8560316192426536075462),(545,68727664648261),(546,97926828775478587331739657),(548,9003056068993060839629),(551,963876435814367318),(558,134155922612429),(560,76472860107361392140746792),(562,69827377635407),(567,38387453479846891496267846),(568,4362584112),(569,139103322226893),(570,1071986468787331217),(571,563000535318700052),(579,4021840612566875078672),(584,32038674262801896899411984),(588,123708816728209),(604,68723839246368),(606,302086991699690587105714937893),(612,9408852910117939150934),(614,981902929958592674),(617,120960574849172),(620,168797668231356120405593561662920270807068),(621,22542136090629),(623,631415919036265032420110344324),(624,32038969482773467524112416),(628,68725181480989),(632,563003286044237856),(634,123709488226454),(637,490947339595644932),(638,702630265709043741),(639,563017030409134125),(640,8302030241949530955840),(641,3837377684773577949189),(643,563003285440004149),(644,8523427206229543993549),(645,140202833797280),(646,130857387671767),(647,527400239652400104080677445673),(648,1008892084881104917),(651,68725986951197),(653,3984965149814423855109),(654,1139536064413335652),(656,120960574849056),(660,77078356097894921062064160),(663,4990062093292194452270970431905960),(666,1044949475578585250),(667,9335047910077265846336),(668,29139809861637),(681,1035953271506542656),(685,572025876515348512),(686,9408979014205905846324),(690,6510305367),(694,68176902283348),(696,468430992873914404),(700,85771907293237),(703,1040481),(704,3984965149814423953453),(714,1013427578131185728),(716,262474420603587150627922395140),(717,9335047913926496157736),(719,463926290513526825),(724,140202431144086),(726,123709353992340),(727,1103494072113332276),(733,56631627399206),(735,15436906723),(737,127558449938628),(738,1099005318040682629),(739,16980549684),(740,16443416628),(744,6510256157),(745,68725986730013),(746,1135037413527888044),(750,1062977070777794724),(753,1144006668691431464),(755,572025879400980509),(758,61029808136254),(759,98531513050719486512644174),(761,15369609392),(762,8523620444),(763,16443547700),(764,1139548159443443764),(765,10773132750418941878293),(768,1071984270166769830),(769,2535541388632694783153534759567392),(770,60480052568105),(779,127557107720365),(780,1220673),(792,123709756670112),(793,2150190453584585937947240675246101),(794,262474421489161483201370390546),(795,68726725238869),(799,1639370194458083372),(800,1639378441399271468),(808,14832099425),(809,1135037413527748780),(812,846777894210412596),(813,1648378493358686257),(814,1648386740299874350),(821,9408884439714182652111),(822,50583239565348),(824,1144045712428351662),(827,77078356160925530475216948),(835,3911173667720398561356),(836,1144038014773264510),(846,123709421158563),(860,1139511872674177076),(862,9002839868169843277876),(863,1139514621251829812),(869,1098999269652930707),(871,1044962115666501694),(872,1842008535035191302),(873,756690505009790997),(879,7822284264151601283133),(880,9335097460119869898928),(882,981897982156210240),(883,1139534414742790289),(888,1013427578130890780),(895,139104060407996),(896,8302016735550037934284),(897,6510272582),(901,70126147159865127840530568),(904,8781713155606768705588),(908,140203706269886),(909,1035951623716372582),(911,125909182669013),(912,1040422),(913,1769950938648330244),(914,20605184107795874617124120365495451668),(915,8301971688004395319432),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,468429892288651341),(920,19948751844240868136501252),(921,563017030140862524),(922,3911101603527679868948),(924,8523726907),(925,56631627472937),(926,9335178503470135394356),(927,1044943978355630216),(928,1148557009711014095),(929,207993875794555023565875363844),(930,140202833838295),(931,1022420481855488052),(932,712771),(934,563017027993190445),(935,127007553274052),(937,139103590686896),(938,139103255052384),(939,127557309071495),(940,563003285574426677),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(946,604183654732187160241427783732),(949,1144020420103487504),(950,4612172442925298786324),(951,14905446628855839596585),(952,9002997513399798128693),(954,3350845),(955,9002839859916190416924),(957,58830852235300),(958,3252549),(959,3318085),(960,3099395315889445421062),(961,2679109),(962,1837513183423201296),(963,3252551),(964,1139528367697264668),(966,9076843046387410395302),(967,14942340130748496445506),(969,563007134804353069),(970,64379912048927321551708201),(971,3318097),(972,1148553161353314526),(973,1148557007965880372),(975,1148544912331382946),(976,981897982155915292),(977,3557031941),(978,7084396493404397273140),(979,1826943),(980,80273342496875),(981,756685010740740136),(982,1026900988382969956),(983,1318932),(984,954843394345042004),(987,864771401797632064),(988,53332153114644),(991,77078356160953570572337314),(992,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(1000,657604719426961424),(1002,68723839246356),(1003,12886081569),(1004,139103590383803),(1005,117112082309172),(1012,68725986828341),(1015,68723839295520),(1016,139103657705574),(1018,11073454133),(1020,139099160354837),(1021,76776124611458376238514308),(1028,105007722922001),(1032,37782916828106973918961700),(1033,563017030878797853),(1035,8744801651410431770822),(1036,9335047914476721061916),(1037,981897982156013608),(1038,68725181653069),(1040,127008492937429),(1043,1013431426489106595),(1044,959370087072161844),(1046,1148557007965921332),(1047,981900731069595794),(1048,9298023796647515365416),(1050,468400752277233669),(1052,7896071240446439505981),(1055,1044954973471834245),(1062,8412724221587105693748),(1065,1139528367697559616),(1066,1148545463832068135),(1067,252559717614711136174987067396),(1068,572024227247808544),(1069,4990076945549834728880645088960690),(1070,76472860107361393818345556),(1071,105564390883361),(1072,869298640253255708),(1073,959348643239198748),(1074,69827377856572),(1075,106115556941876),(1076,9408708773485896532020),(1078,532533),(1085,134705074331846),(1089,1237125),(1091,6375858196),(1093,2150098844208105591415719610859524),(1095,2150098844208105591415721020260358),(1096,9408974512256620175567),(1097,125909182619784),(1099,6308945958),(1100,9408978994413287260212),(1101,532530),(1105,1071984270032773325),(1111,1148557007630516431),(1118,454896551270432809),(1124,722988418740655753939327975428),(1129,56631157776425),(1133,4161232934),(1137,1139548159443738676),(1139,6509895697),(1141,756672912958324776),(1142,1148557008569606196),(1143,463924093772251215),(1144,8523849822),(1145,6308946005),(1146,68726255427661),(1147,1040471),(1148,125908847075476),(1149,118211795263540),(1150,5704745013),(1151,1148555360443547701),(1152,57181517430822),(1153,5704687648),(1154,8523849825),(1155,981901280825409620),(1156,16980418723),(1157,52232507088949),(1158,140203706269907),(1159,1007678),(1160,1040478),(1161,6308945971),(1162,66498779337645338905329716),(1163,507957),(1164,12886466733),(1165,139102919041076),(1166,1148539965200285846),(1167,8523538517),(1168,7859209280796557885492),(1169,8523358261),(1170,9335043388884110295092),(1171,628950012817080541043446350017),(1172,495453140528439366),(1173,1148557009576755388),(1174,414377898989232148),(1175,13540387581146570522690),(1176,15101313244),(1177,85767611654165),(1179,539061437393782748522743209248337298997254),(1180,126459139350633),(1181,1139544861513105604),(1182,262463237744544753136515039236),(1183,1148557006153785396),(1184,127008023134358),(1185,70126220505419381507416103),(1186,15089828512195668254741),(1188,1148557009576886460),(1189,9002857885865813893172),(1190,69827176415297),(1191,6308945939),(1192,1035953273654026336),(1193,1135026966690889852),(1194,9335097462319832473652),(1195,7822288786995836600404),(1196,1139511871331786804),(1197,70126147029208501911461908),(1198,15101296800),(1199,3557064724),(1200,139103590645948),(1201,1044961022799028276),(1202,262470492037476332793191841836),(1203,4361203381411245748106015319760948),(1205,1108009218089869447),(1206,968383332164452484),(1207,1148555360443310255),(1208,702644564997996597),(1209,990909030104334388),(1210,604183654732187160241427742772),(1211,1139531666433941652),(1212,77077507516134644167376937),(1213,292763115253374996),(1214,4026966036),(1215,7181320245),(1217,105015239254048),(1218,74357719601440902301991080),(1219,1148557009039663156),(1220,9335178535360133603501),(1221,139102986543292),(1222,139101979771037),(1223,117111746961555),(1224,29139004432392),(1225,9003002017000365203508),(1226,8560320698775479427205),(1228,77078356160941475810156706),(1229,1139541563179573456),(1230,9335052421375286984858),(1231,1139534415682732237),(1232,382843355748802580),(1235,1144045712428294318),(1236,123709353599109),(1237,9224371956933029240979),(1238,1148548761293283526),(1239,869295894495019144),(1240,74357940935342691024519315),(1241,117111746961556),(1242,127556502822921),(1243,69827377725500),(1244,963856087936049173),(1246,127557107744904),(1247,127557644689544),(1248,139103322226907),(1249,53332488675393),(1250,274854729019115366590001463342),(1251,1044962121573073032),(1252,69823350833184),(1253,8523358256),(1255,7181320242),(1256,563003286044188704),(1258,69827377741889),(1259,4026966052),(1263,1144040764491153513),(1264,4161183782),(1265,463926291520200745),(1267,53332488618049),(1268,95668787273862),(1269,22541934690321),(1270,127558852305022),(1271,3837377660034230853670),(1273,76473634987712128990503090),(1276,8523259942),(1278,6912786473),(1279,127008962683044),(1280,130857454665901),(1282,12684009508),(1283,1148555905367113890),(1284,139103724904535),(1286,58337681351883070110957725),(1288,604184865318429912086009036892),(1289,1787965337157812228),(1291,414377898519330836),(1293,9298230997419579277484),(1295,68726725247014),(1297,74357940935341591244529842),(1298,563000536660975669),(1299,68175560081475),(1301,8302016736099391078502),(1302,5704687652),(1303,495453140528119846),(1304,563009333223923732),(1305,563007134804615245),(1308,563003285440069692),(1310,53332018757661),(1311,1139538264443338916),(1312,1071986469257322701),(1314,46732801359908),(1315,125908376780947),(1316,140203236311206),(1317,105563586043937),(1318,69825297104947),(1319,486445391383273513),(1324,1220640),(1325,532518),(1326,1148557009711120574),(1327,434214),(1328,679974),(1329,6912925703),(1331,35736074223624),(1333,563000534983155732),(1334,1031445275242373253),(1335,382841706011574301),(1336,4362510374),(1338,1108007568553975958),(1339,1564722),(1340,1139528367697362984),(1341,9298023790044271583285),(1344,1098996520874180756),(1345,68723839205405),(1346,69827176357953),(1348,69823350931488),(1349,130857454641328),(1351,495453140528324678),(1352,125351507066948),(1357,123708347285640),(1359,127008694296791),(1360,1108003719121903763),(1362,1031445275242807444),(1363,1008885487811174433),(1364,68009198625294443101831325),(1366,68725584339012),(1367,127558449922184),(1368,8523849815),(1370,139103322087584),(1372,123709488226464),(1374,1013430327111319709),(1375,9076870067985173766183),(1377,463926289976598566),(1378,32947139744644019507281964),(1380,139105000005820),(1382,16980295843),(1383,9408911461310067622054),(1385,140204511650014),(1386,130857253478576),(1387,1139532216055480348),(1391,60480052568102),(1392,9408965512753543241791),(1397,8302030245798761267240),(1398,68726590816321),(1399,1108009217821393103),(1400,69827377872958),(1401,69827377684545),(1402,9408947485158747242658),(1405,140204243140731),(1406,32040223973969267557703684),(1407,123709823836367),(1408,4362461216),(1409,14647012054642926526482),(1410,1148547662855143593),(1411,9408979023552426016954),(1413,140200686117036),(1414,123709958095055),(1415,140202833838287),(1416,10804690952),(1417,8389140509),(1418,4362510365),(1419,1139540462392541341),(1428,1148557008704159797),(1429,1787975785739788320),(1430,14610384306913283522592),(1432,76776124611458376238555282),(1433,463926293533294599),(1434,563007134804648013),(1435,53332488708128),(1437,237588),(1439,490942942623146004),(1440,5704515603),(1441,1148541614467342493),(1442,507923),(1443,53332421550148),(1444,1135033565236396137),(1445,1148557008100319422),(1448,1139534415614607388),(1449,307041168527758110209454997532),(1451,1148538315932745878),(1452,802217790291433690200889655300),(1454,1026938374059794518),(1455,9076870068535266394199),(1456,468430992672604201),(1457,468430992873930793),(1459,9335034403677772824780),(1463,1823994134915096582),(1465,8523227183),(1466,3355779079),(1467,1144034165945630846),(1468,5704515613),(1469,9408979022453518377122),(1470,2751725575),(1472,563003284902903825),(1473,563003285440167968),(1474,16912310332),(1475,262462633392378466706752110620),(1477,8389484636),(1478,563003286044024861),(1480,68725651284027),(1481,68725651234845),(1482,1098995421161226261),(1483,69827176046639),(1487,2150175604047360819385106782486544),(1489,1108010317802823878),(1492,37480722203628425615786028),(1493,1122336),(1495,51682885386247),(1496,8707876633667238756512),(1497,32039854998555396720312336),(1501,4362469408),(1504,1062977069368598703),(1506,74357498236005667501834374),(1513,9408974506756511072358),(1517,3837386691975785865248),(1520,1148545463832150192),(1521,486445941273698372),(1523,5839167558),(1527,69825498636373),(1529,262149),(1530,69827377872990),(1531,37480722217145821701881905),(1532,4575283464424686755886),(1534,8818588628804915822788),(1535,9408911461862038323398),(1536,1148555360443285679),(1537,139103322202327),(1538,69825297129531),(1539,140204712829133),(1541,140203236507838),(1543,130857387729111),(1544,140203236540631),(1546,1148545463832068262),(1547,1824004582758588422),(1550,56629211316271),(1551,6912622599),(1552,2150190453584585924434242635448324),(1553,468430992672694351),(1554,35738154803217),(1555,140202431144134),(1556,12684615745),(1557,55531511914501),(1558,563017030878896181),(1561,1035950524204638342),(1564,139105000005852),(1566,1148544911525945506),(1569,1148541614467727558),(1570,123709353894045),(1571,6509797396),(1576,1108003720128938134),(1577,126459138875433),(1580,140203236565127),(1581,1148557007496159389),(1582,869299194305118383),(1584,1139540463198052540),(1585,129757943177392),(1587,563000535318634528),(1588,15101313184),(1589,46734747664437),(1590,140203303493808),(1592,335889),(1595,1040437),(1597,68725986992195),(1599,3557031965),(1600,6509994013),(1601,6510092308),(1602,14942159959822279352341),(1603,140202632265903),(1604,1108007568822427783),(1606,3837314625581896466439),(1608,1139536612759666850),(1609,127002116546622),(1610,120960574529669),(1612,68723839246372),(1614,140204712960188),(1615,1013431976714281105),(1616,123709958095008),(1617,1148545463832297679),(1618,436900846203625504),(1619,53881573187643),(1620,8523358268),(1624,140202833731774),(1625,6308945982),(1626,532488),(1629,1013431975707672733),(1630,434205),(1631,55529833930793),(1632,53332622835729),(1633,125908377288852),(1634,53330676531248),(1635,563000534513369133),(1638,1148557008704381135),(1640,68725181521973),(1642,140203236565190),(1644,6510272597),(1645,139102651064525),(1647,103912372183072),(1649,140203236565207),(1650,127557241962632),(1651,140202632142911),(1653,1148557009576632508),(1654,1148557008301646014),(1656,125908511531156),(1658,140204712976574),(1659,140195182403647),(1660,572025879535558743),(1662,6510313559),(1665,123709823770784),(1666,9372008966515296960686),(1667,1139538264174731440),(1668,123709957873809),(1669,1139534415213011092),(1670,139101979811997),(1671,59380540940324),(1674,55528894308372),(1675,6912647209),(1679,139101979844796),(1680,5839044627),(1681,4094124070),(1682,57181517258799),(1685,15369609380),(1686,20771337617170997999964174930765987844),(1687,311315),(1688,563017029335531597),(1689,105561505751093),(1691,76170222544800060187263008),(1692,85771571437601),(1693,123709823656081),(1694,46733808074805),(1695,9408852905719624155286),(1699,69826371084375),(1701,745559),(1702,8523726910),(1703,122060220711091),(1704,2576128491667288936085707345477676),(1705,74357129229031411410845828),(1707,252559716987521837668862312452),(1708,626465669888513292906875330623),(1709,15369674915),(1711,274853519207743932435632537604),(1716,1008926177124515936),(1717,139104194724045),(1718,262470492037476332790507159556),(1719,14905446628854698606621),(1721,60480119693350),(1722,1564725),(1724,116558701961237),(1725,237576),(1726,55529364168745),(1727,119687567288493311217205314),(1728,68725181423645),(1729,563003286044188737),(1730,1148555359906750654),(1733,9999654948),(1734,140203236565158),(1735,95668787273879),(1736,56629010014249),(1740,6912720937),(1742,53332488618001),(1743,696349),(1744,68726724976693),(1745,139102919499972),(1746,5839044670),(1749,68725987065885),(1750,5838544903),(1751,14905446628856040955950),(1754,1139540463197888669),(1755,139103657287785),(1758,29140413980717),(1760,6510272577),(1761,2398355985748044619813),(1763,53332622876701),(1764,121502545199169),(1768,14647097636781151133702),(1771,140204511649982),(1772,69827176546369),(1774,532500),(1775,14610298723676822388780),(1776,1008898681883779112),(1778,144296839433610434885718817571138760228868),(1780,46732801286149),(1781,16912310364),(1783,68726725247027),(1785,9408974493560760926310),(1786,2535563671855448907461402672087084),(1787,110016861721360227189096492),(1789,2662693),(1790,6912622633),(1791,747666814557536356),(1795,9408974510600371904551),(1796,12027628455864977121286),(1798,1819512527936544812),(1801,563009332753956893),(1802,572024227247915055),(1808,127557308907631),(1809,123706870669423),(1812,1459226208289464324),(1813,47834259169287),(1819,19948751938817560292696068),(1820,15101313117),(1823,963875880353570880),(1824,139103254085719),(1827,140204511649887),(1831,1139548160047816861),(1833,1112516666678870180),(1835,70126110266372582039666864),(1836,5704785973),(1841,1008892084880941089),(1843,46733606690845),(1845,8412679160297299820596),(1847,139103590703292),(1848,2576128490155799620174094575067180),(1849,9408979022452780179613),(1850,53329065574417),(1851,127558852304982),(1853,574473094822490829554969542788),(1855,8523669545),(1859,118780872928278789386240038),(1860,38085258972469627065827366),(1862,9408979015856448610466),(1863,15100805215),(1864,468430992672415785),(1866,1148548761964437702),(1869,1148557007630540963),(1871,1148557009174143191),(1872,4362313748),(1873,12415574057),(1874,15503482966),(1881,1148540514956050595),(1882,89620667342869),(1883,50583239294995),(1884,1035913683047981077),(1886,50583239565331),(1887,126459139391593),(1888,123709353992352),(1890,1139516820946182196),(1894,8255103046),(1896,4612140932571314167849),(1898,9372080965826292457557),(1904,2068969203677620443952951140073476),(1905,3557064733),(1906,995412629462950021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753630 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195412a805301e9 0x162427a80110112 0x39fc575405387da 0x310c2048b770c4e) (w 0x209c00a83bf077a 0x126c0298a2b0036 0xfc29d85470022 0x15342664011895e)) (q (w 0x250c273403f8a7a 0x28c6b94053912e 0x1b3c38480528113 0xb9c3478b6080a7) (w 0x4f650488aa8147 0x22cc666827d0f35 0x22ac0ed88f70696 0x4f609e88a48317))) (q (q (w 0x29c27a84b71661 0x124c01a40a7999a 0xbbc03a840a806b 0x171c1a582df1a3e) (w 0x2a844a080bb18ee 0xd43fd8017096e 0x241c20c84931166 0x2a7c42e80a704fa)) (q (w 0x22ac362881f07e6 0x91c2c04035827a 0x353471188a6814f 0x2a445983610afe) (w 0x2ee1a582ab127e 0x344538e7f0069 0xd2c40f8c9111ee 0x158c44b88a4806b)))) (q (q (q (w 0x195452e87190d86 0x33d445581cb0c0a 0x22a401a88b31132 0x21041a5881f1922) (w 0xbe45fc40358176 0x8f46c88a4f04ce 0x199c4c388a90b3e 0x29743248ac91156)) (q (w 0x22c436a8cf5016e 0x20205dc439103e 0x19401c87dd092a 0x57408185a100ba) (w 0x164445389070176 0x255c2b1858b0b1e 0x22cc361881f062e 0x1b6c2c787128103))) (q (q (w 0xd2c64840bb8d86 0x1ac4160810a827b 0x22b4576410b8d4a 0x4b40d441b39102) (w 0x158c488887e8353 0x2cfc01742098b16 0x307c0fb402f9462 0x87634884a905ce)) (q (w 0xbb2051c1cb0145 0x310c3548d7315c2 0x21fa12ac6c30b16 0x183c0e582550e42) (w 0x9541f0890084ab 0x176212ac60f0396 0x9761e986450c42 0x190419b87750f75))))) (q (q (q (q (w 0xc8c40c88be84fb 0x111c31f4337864a 0xdc620f896486a3 0xe9631281b10bb9) (w 0x19f21ddc621107d 0x28e2129ca5d04a6 0x148c23b832500f2 0x183c1108b5c80f3)) (q (w 0x9cc4f042219086 0x5543ff43cb84e2 0x57e0af87de87af 0xadc6d0819d06a1) (w 0x6ac585421b8436 0xbbc14081cd0752 0x3140e042b78556 0x29142e7895f0ae2))) (q (q (w 0x70615a85b90c16 0x28404f816500f5 0x17bc20a8c2308d6 0x1da439b878b0522) (w 0x2bc3958a130e5a 0x1cc03687df0f92 0x68c109805d00e2 0xadc0e081950342)) (q (w 0x70c0e781d10c4e 0x182c2dc8adf1252 0xaac0f088851046 0x22e4333865510e2) (w 0x12c4552407b8cbe 0x17cc06082250a86 0x22d409a80ff114a 0x22fc0a587ff02fa)))) (q (q (q (w 0x113c1d68c9d02a2 0xad444288bb14ee 0xcec027823c813f 0x1ec45b809f05de) (w 0x208c332865f0cce 0x34da027c8710556 0x1c64054856310ce 0xa840a8893f1616)) (q (w 0x296416d407b9046 0x1ec0d58347013f 0xbbc0f0802b116a 0x1ee41182a102a2) (w 0x1a0c3ef84831981 0x1c642b1862702c2 0x22d403d82b514ee 0x784155804f0056))) (q (q (w 0xd7c227402b90e2 0xebc1d4817902da 0x1884426404f85ea 0x239c3ef407b8b2e) (w 0x1ec15a8843009e 0x191c15a8e6a809f 0x1a040278b0b14ee 0x1746bd404f8d06)) (q (w 0x5fc0da80ad0ffe 0x132422d8c710fbe 0x22d434088430e32 0x146c2e7404f809e) (w 0x191c34781e5116e 0xd845858a77047e 0x182442188bb009e 0x13e34086390d06)))))) (q (q (q (q (q (w 0x120c24f8cc10fbd 0x125c264407b8ac6 0x1ee38c807b116a 0x128448b82831099) (w 0xd841c18c710fbe 0x77203dc84300f6 0x13a050c8431046 0xe2a027c0a100f6)) (q (w 0x197c33388b90442 0xac421804f0caa 0x15fc45a402b90e2 0x21c203dc121009f) (w 0x112c2af40a1866e 0x48669c85a48153 0x157c158864307b9 0x5866ce87ce8297))) (q (q (w 0x1f820b2c9910fd5 0x5920b6c8011322 0x5b40b0805d0ba6 0x127c245814b0a82) (w 0x174241844b0936 0x18841ea840f0812 0x362c66141618a2a 0x11740ca855f0962)) (q (w 0xec21783fd13fe 0x165c0b086bb09ba 0x16944da810482cb 0x5cc19a87ce836b) (w 0x194440681b502a2 0x256c53587f70626 0xf546ad8ad71016 0x30400585150c42)))) (q (q (q (w 0x368c0a541dd99e2 0x2c31083d519b6 0x8860b481b48017 0xf5467880c103ba) (w 0x1ffa0eec5150c42 0x5940ee89b90442 0x59628a862107aa 0x6ea0eec5490ea9)) (q (w 0x10bc1fe89ff032a 0x7740b088cb1002 0x1f5c08241bb82ca 0x81c23d868283bb) (w 0x96c07781b9003e 0x394c2ec8cc30066 0xf5435d86a10d46 0x151c38f849b0c42))) (q (q (w 0xc403a42219126 0x16cc154817f1986 0x18841ea8c3307ca 0xefa141c8930936) (w 0x27fc1e48033003e 0x772148cd5b0b7a 0x1a0a0eec05d00e6 0x77403a85b3014a)) (q (w 0x356c1df8a470182 0x188424d8bfd1866 0x884148828307aa 0x6ec449871f0a8e) (w 0xaa466140a582c2 0xc61ea80710062 0x18840dd8893014a 0x1b2431c8812814b))))) (q (q (q (q (w 0x247435088cd0bb2 0x12bc1ea86bb14ea 0x81c0dc41618022 0x157c69585f304a2) (w 0xc44b881610a0a 0x2c4658cf10c42 0x59405280111002 0x33c405a81608373)) (q (w 0x2ec2f388cc82c3 0xf42ee86390cea 0x2a428281610866 0x232c40081b90826) (w 0x29467880110016 0x18841ea8d5b02ca 0x974449855e8017 0x9a416386ad00da))) (q (q (w 0x3c2bc87711986 0x18841ea86bb0016 0x12cc4ca80ee8017 0x2c26884d30d5a) (w 0x2e31083d50d76 0x9740368ce50035 0x1ab425883110782 0x356c2688a6d0d96)) (q (w 0x2c31083d50d76 0xf0424583b8807b 0x356c259882f0622 0xfc2052c62107aa) (w 0x6d20b0c01b0916 0x102424f87d102e6 0x30407183bf0f9a 0x14546ad80a51986)))) (q (q (q (w 0x15542a181610a96 0xf54310800b007a 0x29401883ba814b 0xf54005803d0a86) (w 0x258c216400b8c42 0x814356882f02c2 0x356c07589b31986 0x2c09186210d76)) (q (w 0x126c0a5403187aa 0x10b41e0840912e6 0x18846ad83bf0852 0xc41ea800b0246) (w 0x58424a8756807b 0x258c35687da814b 0xf54052803c81c7 0xf6310800b01c6))) (q (q (w 0x20043f089eb1089 0x1c7c01884830242 0x127c28a8cc30182 0x188407184330eae) (w 0x2c4b981231ab6 0x29601e84b107aa 0x2941d2867900bd 0x10cc3ab805100b6)) (q (w 0x330c0918d5b01c6 0x1884005803d0962 0x34e43f0405187aa 0x103c02e810502b2) (w 0x30438f803100a2 0x1d5c24f84b11986 0x356c071803d0866 0xf54310800b0246))))))) (q (q (q (q (q (q (w 0x183c0e580888017 0xf6350807e8063 0x1b42028cbc10d7d 0x1a1a02dc0ff16fa) (w 0x6a4475405f9a96 0x2261a4839280ff 0x1fc55880830741 0x29600888430076)) (q (w 0x1842c68ab110a1 0x44421807f014a 0x2c3c4284061891e 0x14cc28f8e70814b) (w 0xd846588851136e 0x5ac0668393051a 0x20f4425883b1062 0xec04587f308be))) (q (q (w 0x1f4c008884300fe 0x5f4681406180c2 0x20ea066c0610a96 0x152c06680a515e6) (w 0x44421807f00c2 0x296008820a80c3 0x1b240528a851075 0x296008884300fe)) (q (w 0x161c40d83ff0b59 0x2bac05288511262 0x2414041406180c2 0x184422807f1076) (w 0x1fe03088451b82 0x1464123855b06e1 0x5d470a83990a4e 0x1b2419289b7185a)))) (q (q (q (w 0x3362b384f0814b 0x20ea071c0610211 0x212c41e80e315da 0xd3407d859a81c7) (w 0x38c427807f1086 0x20f4425839480ff 0x20ec030884501c7 0x18603f88510116)) (q (w 0x1bf403fc31311f9 0x426030884111c6 0xc4c23081511511 0x38c42289611806) (w 0x27540d4884f1086 0x38e1fd80611082 0x214420b8d83109d 0x210407180831076))) (q (q (w 0x193c40d412180c2 0x1b0c2c587be8297 0x1844078a790d6a 0x38c3a2885082c3) (w 0x210a071c121108a 0x48442280e300fa 0x206a071c0611082 0x185432f83451146)) (q (w 0x210403e8843029a 0x178c578412180c2 0x1954427865f10a2 0x5ae32f885082cb) (w 0x10c4375822710a1 0x6d431c8710836b 0x17fc4c2827b00f2 0x38c2b1883b02ca))))) (q (q (q (q (w 0x213c29186c50b7a 0x20a03cc0611082 0x1e607180790aea 0x21420b2c57501c5) (w 0x1e603c8165082e 0x160c1bf89c515e1 0x13e429689e904c6 0x213c428881b0862)) (q (w 0x18e432181210c8a 0x1794071883d1096 0x1e442280611082 0x17fc2fe83f9023a) (w 0x1762090c6c50b7a 0x16f42fe81210a5e 0xbfc33641218d8a 0x27e4428416581ae))) (q (q (w 0x17dc4f4827b0e3a 0x17fc0e181210d2e 0x16f40718563023a 0x213c0c0811d8d8a) (w 0x4740b586b50243 0x6e60b5811c836b 0x38c0dc890b15e1 0x47432a80611082)) (q (w 0x6e416a884e8373 0x37643638c388373 0x52a0b0c16110a2 0x249437f86d70cde) (w 0x58441d834b0212 0x21142de880f12aa 0x6d408e865500f2 0x4740b581210372)))) (q (q (q (w 0x4264ac87f280f3 0x37a03cc61500f1 0x37e06d8a6f0d22 0x4762bd85830849) (w 0x158c2ba89311089 0x53c2ed412181c6 0x104c22484cc8297 0x1a6c2ef8033081e)) (q (w 0x18841ec84b50d5a 0xa343984033901e 0xe5c023810317e6 0x1141b5885f1682) (w 0x212c25b80330782 0x184420883d101e 0xce09080831076 0x39646cf8109109d))) (q (q (w 0x212c17b836b0236 0x20ec0308841107a 0x1d141118844808b 0x1f4c1cc8c25109e) (w 0x1e94021831306ae 0x30406b805d036e 0x367c07f81030fe6 0x20ec42880e310be)) (q (w 0x18442081210106 0xf6427683e100f2 0x16404180450f56 0x1b0c07185630066) (w 0xdba019c12110a2 0x1f46f0404382c6 0x2104019884301c6 0x212c576403380c2)))))) (q (q (q (q (q (w 0x15cc0214045907a 0x27471b40478ad2 0x35465a8a5b1776 0x20f40ba80ff018e) (w 0x14544f380611082 0x91203cc3fb0066 0x3a8441d408380c2 0x21043f986d30116)) (q (w 0x1141fd409d80c2 0xcc04e8551109e 0xd62019c079108a 0x1254324898d021a) (w 0x2e7a03cc81b008b 0x3afc2d2872f1846 0x184420883d1096 0xcc42388490b72))) (q (q (w 0x3ec36a8078813b 0x11a03cc6c3101e 0x212404e8ebf1702 0x148c4e88563006e) (w 0xe5442881750066 0x184420808b1076 0x2c1a019c84b107a 0x12d42c7899d0226)) (q (w 0xcc42780790a8a 0x212c1ca88510d86 0xce045883b107a 0x214440d8c291319) (w 0x24c42c2858b0b12 0x2114045883b0aa2 0x9dc08e40378066 0x9ac47a83930e1e)))) (q (q (q (w 0x56c36489c915e2 0x1004427404786e6 0x26b201bc851006e 0x206c03cc4cd0cca) (w 0x162c2d5854f0a7e 0xcc422849b006e 0x3041714033901e 0x2761268248806f)) (q (w 0x38e06a8c170349 0x210a084c6e90995 0x502041c0330106 0x44e0d488f30ad6) (w 0x148c04589c31075 0x210c0d48083108a 0xce03088410066 0x18442086d31d41))) (q (q (w 0x22c41d80330fe6 0x288c2a6885a8067 0x2c1c3df85bf0476 0x3a7c2e380990cbe) (w 0x1862c586c30e82 0xbf2041c54d1315 0x257c07f82cf02a6 0x2ad45bb408b856a)) (q (w 0x3fa08dcc031572 0x46c0a8817d011a 0x354a046c0111166 0x7c21b801b002a) (w 0x1b0c2c580fb133e 0x236601849b011a 0x2304096803b1165 0x4b40c3411d811a))))) (q (q (q (q (w 0xe2401541218976 0x5866bc897c8283 0x24ac4168e730626 0xd46bc8b3a82d7) (w 0x48401d855116a2 0xd6046811d0282 0x3140698de50381 0x22c531837506f6)) (q (w 0xad435a806b122e 0x62c01a882d02d6 0x4840a0856d0076 0x1b8c002808d023a) (w 0x169c27640358712 0x1bec37f869f0d52 0x23660189268117 0x5c205862700e9))) (q (q (w 0x205c05e87fb07be 0x44046848907da 0x104402e80fc823b 0x3f611886251af2) (w 0x1d420585d70821 0x5c25b8aef01fa 0x5f444187fb023a 0x13d455c80bd02a2)) (q (w 0x192404683ed0912 0x2f600880350e0a 0x1fec37a801d0155 0x2bfc43d88830116) (w 0x122427a85891572 0x2f401a870507da 0xc4c0b0834a8117 0x22c046854d0dfe)))) (q (q (q (w 0x1c1400880bd1b6a 0x23dc0c3408b806a 0x2c32046c08b006a 0xd401d82250f4e) (w 0xf4447186d70116 0x2342a4834b058a 0xd401d807a8157 0xd6055808d0116)) (q (w 0x1ee0c8818d05c5 0x3fa045c375122d 0x15f4237408d82ba 0x28c2055c4650cae) (w 0x70c52f40bd8a46 0x22cc09688c081fb 0x3406b8e74823b 0x301c26489308243))) (q (q (w 0x337c43841418a92 0xf243f84161806a 0x1b5c1e28225024e 0x1bf416286390d3e) (w 0x5440b08c6103f6 0x152445b895d026e 0x2c0a088c10d6e 0x30e4363894c826f)) (q (w 0xd443881ad1182 0x5862a883d68283 0x158c01a88710282 0x37c33486be82d7) (w 0x12341cc82850d02 0x208c2a883eb0ffe 0xc4c321803510e2 0x69614289c88317)))))))) (q (q (q (q (q (q (q (w 0x190c01a88711762 0x5020dac1ad1182 0x89424b85b10ac6 0x62c61c86d7036a) (w 0x16c20a0c00b114a 0x5ae0a0849702d6 0x8945d8829f02bd 0x30e436b86d902d6)) (q (w 0x190c01a88711046 0x21c40a081610282 0x54466f4141806a 0x230401a88710282) (w 0x19543864141835a 0x5541b981a50d02 0xfac36387ff091a 0x5044b08ac90aa2))) (q (q (w 0x21c40d686431182 0x216413b4141806a 0x3343c784250112 0x22636481771702) (w 0xca066c02b1181 0xd2c16f41558432 0x115c4a4415f8b8e 0x5862e3834b105a)) (q (w 0x5ae34c86af05bd 0xca0bbc2ab0065 0xa741d8418b8362 0x6b61bc81a8834b) (w 0x1eb43d88611010d 0x6d62b788a68363 0xca0dbc2150065 0x1a9c56941b9935e)))) (q (q (q (w 0x35a40ddc5910cd6 0x2c14074861d089a 0x197c05d8825187a 0x13dc6c7860681d3) (w 0x2b4c48683830d4e 0x197c2c883f91816 0x1e7c6b441dd8d82 0x197c07480bb03ba)) (q (w 0x10ec45a40e9904a 0x1b6c56980e90ac6 0x1e7c61e82011ad2 0x70c44b41dd904a) (w 0x302c2b18479159e 0x3a445a865f03ba 0x1c5436d8c0b0b26 0x3a432f86c103ba))) (q (q (w 0xbb41f0885483bb 0x2d7c01e83611b4a 0x2e8a01ec6c10cbe 0x7ee3608c1107e6) (w 0x80638a89831515 0x982103c19d1021 0x192c4c4420b854e 0x37642368434842b)) (q (w 0x19c210cc68b149a 0x88633d86850532 0x88e4058ea110f9 0x2a9a112c1751cc5) (w 0x1f43ee422782c6 0x110c09342318fbe 0x18844cd42458c76 0x1ad449d42478936))))) (q (q (q (q (w 0x41435b8b948493 0x19409081730f62 0x127c24d87d10f9a 0x48668b800c820b) (w 0x1ec43d080d114cd 0x4401a86e704aa 0x102c02e80751ad2 0x1374090882f020a)) (q (w 0x2c4455a41058066 0x336c21487b10ff2 0x3c46a7876484a3 0x94437381050b12) (w 0xbdc54d805d00ea 0x171c601849b0022 0xd412a8d591b22 0x1f2c26e81210f9a))) (q (q (w 0xf8405140758066 0xd412a8d5900ea 0x13743e581210f9a 0x1d601987ad0c22) (w 0x186c36283f31789 0x1fe43d78ab481e3 0x1f3400887b107be 0xcc03a8121077a)) (q (w 0xf0c07887cb09ba 0x18840a5824880eb 0xf0c03a86b50c86 0x16142c4843680eb) (w 0x3ad45a1883681e3 0x3c471c84cb0862 0xef41e2800b0f62 0x2984635410587a6)))) (q (q (q (w 0xf1431085db0bee 0x1d8c15d8c1e8243 0x16ec2128e9107d2 0x2cd42dc8ac30e76) (w 0x183c55681210f5a 0xf141d983c30f52 0x3a943e581cb029e 0x443d883bd09ba)) (q (w 0x11f441341218066 0x24c4ae86810297 0x25d417182f70746 0x40c08081510182) (w 0x24e6ad849b0322 0x11d4684814b1a75 0x52c17b82388297 0x16bc04980650fa2))) (q (q (w 0xf443d6865304ae 0xecc3d4869d1ab6 0xef4116814f0066 0x41432940938dc6) (w 0x1f04090863908a6 0x4161de822d00ea 0x109c4cf858b0441 0x162c02387c68243)) (q (w 0x1f0449883b30f52 0x189c08a88150242 0x114c22887ad0936 0x3a9400887b107be) (w 0x11e08283bd09ba 0x2d0c0a88eb501fd 0x269c43d41058a16 0x10c431c85db0cf6)))))) (q (q (q (q (q (w 0x4143e385ab0a2a 0xf4c31087c101e2 0x126c3d880471212 0x53c1e18ea50022) (w 0x11e26e83bd0466 0x24a082cd5b0779 0x1f040828653022a 0x11c1de822d006a)) (q (w 0x2bcc3e4409387a2 0xef40498815008e 0x209c08b8cb0820b 0x10da049c093077a) (w 0x24c4988b0f0b0e 0x20ca049c3d1077a 0x24c3e381050076 0x24e1de80470f92))) (q (q (w 0x1f24049807d0f61 0x278c0064047808e 0x2ea407182968127 0x20540ba8bdb1666) (w 0x92c2dc818f039a 0x2f6c5d440e38066 0x132c0a1852302a2 0x34f407980d70626)) (q (w 0x24c019862701c6 0x15c45f180210496 0x24e42dc8a3d168e 0xecc3d48ea50f96) (w 0x1eb41de814f078a 0xf7c22a84510872 0x38e3d880470f9a 0x11c3e683c50359)))) (q (q (q (w 0x82071c0e30f62 0xe6463f8313162e 0xa14155881502ea 0x3ce1de80470f9a) (w 0x8cc07986271a09 0x1f2c093863901c6 0x3ce3d683c5077a 0x1ed42b38c050e51)) (q (w 0x1692082c6411752 0x2f6c082843f088e 0x20ca082c1750312 0x1a2079c3bd01e6) (w 0x92c01980f3020a 0x16e409385710126 0xf141d987a90f96 0x38c74d87c70f5a))) (q (q (w 0x20cc02387cd0f92 0x1a61de8ea5077a 0x1a43048e771b6d 0x24e2034c3bd1066) (w 0xef2079c6091cee 0xf9c27841059d4a 0xa4c3b3875f022b 0x5d40c4835d0732)) (q (w 0x84c2038684822f 0x189c0c7814f0556 0x3acc2764121877a 0x2241b388370d86) (w 0x2f6c1cc8117050a 0x48440a817506ba 0xcc31c863b07a2 0x15c40498be30496))))) (q (q (q (q (w 0x3cc08287cb0b72 0xf141d987a900d2 0x1eb402387cd077a 0x1a607187c9095e) (w 0x1ea401d80490f81 0x11c3e680e300d2 0x132c189803680d3 0x132a01bc5231472)) (q (w 0x148c01b809381ae 0x242441940378322 0x17da071c3bd00d2 0x38c29180370126) (w 0x1f340a783c50f62 0x356c1de8069008e 0x2b3201bc069077a 0x2a02023c7c100ea))) (q (q (w 0x3043fc881f0d6e 0xfb4128843680d3 0x2abc601840900ba 0x1a464187cd0936) (w 0x20543e080370c4e 0x11e3e08acd008e 0x1a601a857f0f99 0x3fa03ac7c1008e)) (q (w 0xd43e6815d0ff2 0x2b32023c7c1008e 0x20dc023881f1d36 0x8ea023c7c100ea) (w 0x1b0c600823d18fe 0xe040b4803b0f92 0x1b5462d82150042 0x1adc02383c10786)))) (q (q (q (w 0x1d63e080350f9a 0x1f0403a80690f8d 0x13442ab80ee80d3 0x24e01d87c080eb) (w 0x1adc54080c105ad 0x23c03480e10f9a 0x24c3e487c1006e 0x1a403a8a8080d3)) (q (w 0xdc35b80930f92 0x1a602383c10f82 0x1f3203ac6270065 0xefc1e08c43011a) (w 0x2d9c06b8c770f8e 0x11c21684290866 0x23e03487b10f82 0x15b2049c1a9144d))) (q (q (w 0x7402340e18352 0x38e43180e6808f 0x3242073c58b0991 0x6a404b41059212) (w 0x45e3ac81a8812f 0x1422090c4a10e4d 0x17244c94143884e 0x53e2a58c9e8297)) (q (w 0x19da0c8c38318b9 0x2c2ae41cd9d8a 0x8863148ac4842b 0x259a116c0110dc1) (w 0x6140d44233806e 0x8e631589c4830b 0x1520e3c3b5038d 0x47c27e4055876a))))))) (q (q (q (q (q (q (w 0x9566ad870a84a3 0x9f2130c3250ed9 0x182c20e4269849a 0x14637b805084d7) (w 0x7da055c3e30155 0x16e459941f7800a 0x9f6287879484ef 0xca141c2a30065)) (q (w 0x188c01941ab8356 0xa4630e8032851b 0xca149c2ef0065 0xa640194297855a) (w 0x1ce03980328533 0xca036c06d0065 0x75c01941af835e 0x7660ec803283af))) (q (q (w 0xca038c0710065 0x84401941fd83fa 0xce10980328423 0x6f2109c1e113d1) (w 0x7840df41bd83c2 0x7860f082f6837f 0x2c40938bf70995 0x226c3db429f8c16)) (q (w 0x1acc39e82b312de 0x1f1c36186d50476 0x23c2e383c30afe 0x10b42198b670782) (w 0x1f04023842900d2 0x272c2708ca88477 0xe4a150c36d02b6 0x1f1a151c39709c2)))) (q (q (q (w 0xd403087b70542 0xecc3d4823b0f9a 0x10b42198b67011e 0x1a43e080470852) (w 0xf0c01b824880c3 0x2cda030c0610f82 0x62c2ef40698a32 0x4d46b4408f8bee)) (q (w 0x1ea400585c30f62 0xefc03080370766 0x188421684330852 0x1d4039873e8477) (w 0x5cc5d5840e8493 0x170c6b482490fa2 0x10a41df803700ea 0x177a154c42d0866))) (q (q (w 0xaa2155c28d0d76 0xab60c6800b037e 0xac61e581cf0be1 0xade308800b0f59) (w 0x23a162c27b0425 0x10c43e3408f851a 0x3a9411d42c799aa 0xedc3d687cb09ba)) (q (w 0x3c471c42d59a2e 0x18e451885230f9a 0x1774322806101ae 0xa3401b823b031a) (w 0x3cc15440f185aa 0xefc2fe40f389ba 0x1f1c1e1865f13da 0x172c0848d3c85af))))) (q (q (q (q (w 0x2192084c0d702ca 0x1f1c3648431097a 0x2f43e682a91686 0x173c6c085cd0042) (w 0x184079826f0212 0x3c43d682d501ae 0x1943ce809481e3 0x278c1e681030efa)) (q (w 0x16842b188210f96 0x1e5413e863b0dd2 0xadc29c800b0f5a 0x42603080f10f62) (w 0x6340c78bab0065 0x4240bb82a900ea 0xa4436282d682cb 0x1edc0ae816484df))) (q (q (w 0xb5614882d682cb 0x180c06285271ad9 0x9dc5ed850305e2 0x45416a87cb0b72) (w 0x3cc1cc813904ce 0x1b0c15682ab0f5a 0xc9408480a50f8e 0x1ea41d9816502ea)) (q (w 0x1ec403083c3006e 0x443e640a581e2 0x29607887b1014a 0x3c66228cbd0041) (w 0x134c067851508ed 0xdc03080ef0042 0x134a077c0f10f6e 0x1edc077854b0c32)))) (q (q (q (w 0x3232077c03701e2 0x3c616682b90d22 0x1f2403087a90091 0x3be07787cd014a) (w 0x284c3b7821b1659 0x1eec44780c50e56 0xc9402d8b7d0a72 0x45636082d48213)) (q (w 0x1f2403e81170f99 0x29607787b1014a 0x1eb2077cb970921 0x182403a862116c6) (w 0x102c3e5841307c2 0x17401b81f50936 0x23c43e341658206 0x184634850b0ac6))) (q (q (w 0x8620b2c16502a2 0xba417682bb04e2 0x118c1f3860283eb 0x158c57d42198b4a) (w 0x1b0c0ae85a10dde 0x1f3411985f50f8e 0x86e03080a502ca 0x30427b807b077d)) (q (w 0x3d42d080ff0ac6 0x5743d884af0b92 0x8cc2fa87c70d86 0x18405281650f9a) (w 0x2f207ac21b0626 0x1ec2f080c10c72 0x17dc11d8867031a 0xf0c01b800d03c2)))))) (q (q (q (q (q (w 0x174401084dd014a 0x3d403081650f9a 0x6245098b2c8043 0x3e4137407b84ee) (w 0x3fc063807b0f96 0x3cc3db8c2b02ea 0x8404782930f5a 0xf0c01b87a90766)) (q (w 0x1f3407a80a50466 0x1ea010c06102ca 0x1edc0b980ff018e 0x1f2c03981770fa2) (w 0x6340c781b70422 0x30ac15480751d4a 0xecc3d6800d01e6 0x3d4052823309ba))) (q (q (w 0x8403081650f9a 0x3ce10c85a0817b 0xb643bb831302ea 0x8405e85f70476) (w 0x1f3411980f50ba2 0x18405283b302ca 0x1f2c1df82c68043 0x1764307818d0c72)) (q (w 0xdc2fb808f0bbe 0x21c30480a50786 0x1f2403e87cd0a46 0x1f1a047c0610042) (w 0x1f2c5f780bd822a 0x23c3d681b10c16 0x12ec043807d0f9a 0x1f22047c0210f92)))) (q (q (q (w 0x3d605e802111ee 0x1ec415b860b0f96 0x71c46440f9811e 0x17ec0138100822b) (w 0x154080418d814a 0x4540c68571088a 0x1e3c3ad87510ef2 0x23c05287a90766)) (q (w 0x1b2412285b9061e 0x3e407a87cb0156 0x2ae01087c900c2 0x2ac255857709c5) (w 0x1f22055c0210f92 0x18d208ac0211a96 0x170c3e68173048a 0x13941f082490fa2))) (q (q (w 0x1ea43458691057a 0x1f2c08a8075006e 0x843e4806101ea 0x2e0402a80b0831b) (w 0x1f443e6817301fe 0xf841f182490b86 0x29401b87a90766 0x8dc08a8075011e)) (q (w 0x1f2c0c682eb039e 0x1f2403080f901ea 0x24bc13540378042 0x3b34273846d048a) (w 0x1ea41d98037151e 0x3d43e580ab022a 0x843e4806101f2 0x15667b82ec806f))))) (q (q (q (q (w 0x72c30280ab91a6 0x1b0430d8b5e8163 0xf0c05887cb0cbe 0x2c601087c9006e) (w 0xdb46ec84ff03e9 0x324c3e540f58d92 0x1f2405887c70062 0x14a08ac0370042)) (q (w 0x1f2c01087c90c36 0x14cc04e8b8680a7 0x18ec221843110ca 0x87c5ac409d8d92) (w 0x18f43c981990ef2 0x15f404e8d510eb6 0xddc0298d4717ea 0xc407a811506fa))) (q (q (w 0x3e401b80b10f8e 0x18405287a90766 0x1eb404780210f92 0x8604787b10016) (w 0x552001c2930005 0x254a018c17700ea 0x3b0431885b308fe 0x1943f5817f0242)) (q (w 0x202c6bd849b00ba 0x232c26e8235188a 0xb42001c003117e 0x9e0698101004e) (w 0xa4201bc49b138d 0x1a9c2fe86070426 0x1caa029cad30cbe 0xa4c1d440619d6e)))) (q (q (q (w 0x2c61418154813b 0x3d614182990479 0x1a3427285eb14bd 0x45603e83a681f3) (w 0x1f3428280b509a5 0x122c03680711ad2 0x2d6204840f092a 0x1f32090cc271ad1)) (q (w 0x3252091c8fb0246 0x8146b441739dca 0x6362e480eb1366 0x5cc613854309bd) (w 0x774439418f85ca 0x24ac457838e8363 0xc4c19888cb0d6e 0x335446141b7895e))) (q (q (w 0x76430041c78c22 0x2a420541f587ee 0x35a466d83d112e6 0x2a617284af184e) (w 0x4c41f985bf1361 0x2484005838f0582 0x2a41fa891512da 0x1b0c41285c90fb6)) (q (w 0x2d2054c2e5095e 0x309c62884ed041a 0x1d417284af0d86 0xf442018120816b) (w 0x674169412185ca 0x33c0db800b1186 0xfd40268c50836f 0x4840db81238246))))))))) (q (q (q (q (q (q (q (q (w 0x6dc05442058d86 0x48a0dbc801040a 0x2a636180a90242 0x89a090c37f1a99) (w 0x18844de4123852e 0x119c271420587a6 0x383446d420d89ca 0x173a109c28b0ede)) (q (w 0x231210dc63d0342 0x3a6466887301d2 0x135210fc00b12a1 0x89e25786b7071e) (w 0x7da05bc6c3016d 0x229a0fbcd9116ea 0x3fc06085110262 0x163c0a986970d52))) (q (q (w 0xa0418b880112de 0x1b0c412834710ce 0x30840d088c28467 0x2a2c68b8375051a) (w 0x1b6c2c88d69122e 0xe0c4b78667190e 0x200419e8263053a 0x2fc4eb80c501a6)) (q (w 0xc4c119897d056a 0x232c41288c71112 0x8ce36181dd118a 0x1d419787f50065) (w 0xdd4062805d1842 0xeb40a880ff0206 0xd840bb81c304da 0x245c68b8a5f004e)))) (q (q (q (w 0x231415a88c71112 0x6ac04f423783ba 0x2744348b0b02a2 0x27e41281770526) (w 0x5445f98b7d0e45 0xc0c32e83ad0f7a 0x11a413982bd06c2 0xe2c17582ed0caa)) (q (w 0x27c11dc1cb13fa 0x23144128889046e 0x8cc04fc6c303ba 0x112c08642339196) (w 0x192467586f90d7e 0x16fa086c5c70daa 0x27cc5a583070fb2 0x163c5698099160e))) (q (q (w 0x20942e3810d1ad2 0x1d5436180fb0daa 0x2b4c0ab42379196 0x1b543aa858f1696) (w 0x67406f88c282af 0x301c45380db12f6 0x1d5407d81571ad2 0xc4c6be88c281bf)) (q (w 0x37c400898d1c9e 0x21cc11b81571ad2 0x232c3aa80fb0daa 0x2c1c1a987be81bf) (w 0x55e361858f0a8a 0x20040ab80451ad1 0x1b0c07d86d5104a 0x89a11bc8cb0eaa))))) (q (q (q (q (w 0x399c4be88a70182 0x3ec11b83230eaa 0x89e43988cb0eaa 0x1afc37286670175) (w 0x2dc07d86c3021a 0x21bc06d892c846f 0xc4c28a85410493 0x3ec20b85370fee)) (q (w 0x98e64e8237016e 0x98c3728c070491 0x14dc3fb83130a2a 0x8dc05b80fb082e) (w 0x640234237993a 0x292c5bc40478026 0x14dc3fb854110de 0xa5c69c80fe8493))) (q (q (w 0x21bc3fb80db0d0a 0x434225807504c7 0x9243728c070c92 0x3ec29b80470d86) (w 0x192412986fe84cf 0x197c14880bb0dca 0x98a135c0fb0d86 0x94c3338359092a)) (q (w 0x301c361810d0c92 0x94e32486ff00ea 0x144c333830d0709 0x1b942c780bb1696) (w 0x1b0c36a826704a6 0x11c01084b701f6 0x36c2928a1684a7 0x1fdc4378263833a)))) (q (q (q (w 0x9244d5899906aa 0x1b542c780bb0cce 0x8dc43a80fb0d86 0x26341898d7c8493) (w 0x43443782630fee 0x94c12486e5180e 0x8dc07d86c310ea 0x35f2124c021008e)) (q (w 0xbe44028d0f04d2 0x82c585823d19ea 0x200c02381bf033a 0x5dc03a868484a7) (w 0x1b544b7825304cf 0x112c0b08d0d0872 0x94e32486ff08b2 0x285c0cd82c903ed))) (q (q (w 0x2344467892d065a 0x2bc12980db04c6 0x82c5858cf50a2a 0x1bfc22c8161037e) (w 0x82c04080210c92 0x112c22c8267037e 0x301c32481610dfe 0x1b0c02380b7046e)) (q (w 0xe2c45540af8492 0xec40a8890302c3 0x66e1538c531d46 0x1ff20dfc93312bd) (w 0x82c0ca81bf1dc6 0x1d4342849f010a 0x192c2a285410336 0x195444c834f054e)))))) (q (q (q (q (q (w 0x2ec5a58ad3062e 0x2dc057801f0b1e 0x3ec36a80210492 0x3fa042c047046e) (w 0x21dc686815d1af2 0x1bfc2258266815f 0x21ba05bc649016e 0x37f405b419b8856)) (q (w 0x301c15a80af0336 0x2be07d858f002a 0x2be0578d751695 0x98c37f82911481) (w 0x2de32487f706b6 0x263413583131179 0x246415a80b70ab2 0x197c67a887510de))) (q (q (w 0x2de361810d180e 0x66e2c786c31911 0x39ea0dfc1ab1615 0x2d5c18b804d0c8e) (w 0x3c4b6801b0b1e 0x3e33a8673002e 0x5e03a865f03e9 0x197c3cf80bb12a5)) (q (w 0x1a9c608404d808e 0x8d432f81f59b0a 0x17cc4a941f78976 0xc0c05d87190b22) (w 0x254a105c6c3008e 0xa4405d8a8b18da 0x92611a81770cbe 0x1e32129c00b1691)))) (q (q (q (w 0x28ba133c29103ae 0x7c0b242698396 0x153429e80150036 0x9be01a886e84d7) (w 0xdfc05185ed04d1 0xa667378a3e84e7 0xa762c486610a19 0xa3432382830d09)) (q (w 0x13343328e948507 0x24c42a7853f12a6 0x1e62154c0470b16 0x280413a42ab8d2a) (w 0xab632f8be104eb 0x29215bcd9911b9 0xae600a801f0036 0xae2163c17d1975))) (q (q (w 0x162c65887170db6 0x2fc40242b98d86 0x5f450642c991ba 0x14ec2c385b0859b) (w 0x6c00a802085a3 0x2a2c2468015803e 0xd14148817717c2 0x15c69f401b8cbe)) (q (w 0x243436080530c0e 0x162c56986a70cbe 0x125c3268680803f 0x7e00f83f9002a) (w 0x7400980190149 0x16cc2c6801480a7 0x15e760849b05a2 0x2962c685870029))))) (q (q (q (q (w 0x18c42da84570029 0xe7c10842d19572 0x96c00782b903be 0xc7c2c583170c2e) (w 0x199c6368c6300a6 0x1d424d81770d06 0x96e71f886e801f 0x8a61ba837b0451)) (q (w 0xa8e002836b0545 0x5216ac28d0a51 0x1ec27d42d7821a 0x2ab431b80c701aa) (w 0xb9c2438dee80f7 0xda41cb828904ca 0x1694231839d0ec6 0x31ec2d0831b18ce))) (q (q (w 0x31e2918b8b1722 0x220401c86df01e5 0x3566e088a48073 0x8c1c983630b31) (w 0x2c5440540f3864a 0xa260ad82a284cb 0x9aa16cc4730029 0x52177c7bf0e82)) (q (w 0x238414442f18a9e 0x4c00c816485eb 0x23641444165803a 0x1b0c2c582ee85ef) (w 0xbe646c813485df 0x3ec0ab80450029 0xba022c6c30daa 0x240a017c2b5198e)))) (q (q (q (w 0x148c017415782ea 0x14c022887d05ff 0x55c06b85d10fee 0x200402288ca82af) (w 0x55c4398e6719a2 0x37ec0d3415780a6 0x14b412585cb079e 0x98406e82d31342)) (q (w 0x37606b8325144a 0x12e20d3c0fb04d5 0xaa4405424b82a2 0x16cc0d38e670496) (w 0x55c2c5849b1262 0x131c2518aee8497 0x24b2130c5150a02 0x14540d3826114f6))) (q (q (w 0x1b0c12580d71262 0x1ff20abc1570b16 0xc9419188b1008a 0x3ca125c86f00a6) (w 0x11416788b1018a 0x1ff415a87a30496 0x22b4029817518fe 0x22ac453886f1102)) (q (w 0x153c15c404582ae 0x2e41c987fd06c2 0x69c45883250a2a 0x126c211850b02a2) (w 0x1160ab886f008a 0x2e63aa80dd1195 0x2bf440e856f0b39 0x6b43dc88ef005a))))))) (q (q (q (q (q (q (w 0x148c2528879030a 0x21c4439860b046a 0x21dc2ca825b10a6 0xe2016c0451cb2) (w 0xe643787fd02de 0x1161c98c2506c9 0xb406ec86d10dd 0x3ce19584e8805b)) (q (w 0x542c7809913e5 0x3ec10a810d0b7e 0x10a04cc6c30b8e 0x207463380ff00f6) (w 0x2c2021c9d108c6 0x26417a407b8356 0x130407f4047808e 0x329c66284a7053e))) (q (q (w 0x142e8813b06c6 0x5d45ed82770312 0x37ac14440b18b72 0x11e02386e30a46) (w 0x3fa09dc8c70511 0xd8c0538761182e 0x29e00283930732 0x11e01680470275)) (q (w 0x21cc04c813510f9 0x140238879102a 0x6240534047805a 0x22dc05885b904ee) (w 0x21c45d823505aa 0x10c19340a782ea 0x22d40ba80a70a46 0x96c45c88bb110a)))) (q (q (q (w 0x10e043802d008e 0x5ec208853f0609 0x59424e8073193e 0x5940168098808f) (w 0x14fc03c8014814f 0x162c49881650a9e 0x202c068822280f3 0x2bb45bc87f68163)) (q (w 0x1e400280b11716 0x24c4285851502a2 0x10e021858b014e 0x2c637888391c25) (w 0x21c068c8bb0511 0xa8a021c04304b6 0x55e46588e102ea 0x5960ad80c70275))) (q (q (w 0x170430582f912a1 0x264002815702ca 0x23a0abc02d0086 0x23e00e80130032) (w 0x69e46585d11015 0x4d20abc08f02ad 0x21cc43e887910d6 0x23c016809902ae)) (q (w 0x16a418c82e28133 0x42c2b0853512d6 0x17dc1418d2b15ea 0x1e424d86c30316) (w 0x2bb2085c58b1262 0x140858b491716 0x182401689310a2a 0x29c2c5808f0086))))) (q (q (q (q (w 0x42c2a941578132 0xb404c80a702ae 0x26604780430c12 0x23b4053c60b116d) (w 0x44a085c12d0fe2 0x29c45c4113830a 0x31a0abc9510226 0x17040b240c782ea)) (q (w 0xb4085823502ae 0x29a085c0990086 0x23c09687f1042a 0x22d42888734814f) (w 0x8d42e080c7118e 0x42c0538157000a 0x31e04c8043005a 0x31c438811310e5))) (q (q (w 0x2bb411a40c78132 0x165445d8885014e 0x10c04c80c700fa 0xa24437402d805a) (w 0x52016c02d115a 0xe2417e40438b1e 0x1f40c34099918e 0xba40f9808c814f)) (q (w 0x10f402f40c7856a 0x22b40da805f82ba 0x1b6c47f410b914e 0x17cc00a858f0227) (w 0x1b0c03a817718da 0x84403681de825b 0x1d40c8815782aa 0x2bc042416582ee)))) (q (q (q (w 0x1b8c68680150336 0x21602983890e0a 0x10ac4a8809f0131 0x257c15a8705023e) (w 0x23f4189812d01ae 0x10ac6cf88008133 0x1cd204cc02d0132 0x26401584a512fe)) (q (w 0xb41c4800501ae 0x29c007850a8133 0x3082007c02d0132 0x22c430585b90436) (w 0x214454826d06ea 0x314096891705d6 0x40c07f80251af2 0x1d40bb8c6d02ba))) (q (q (w 0x22ac44088ad005a 0x9600788a7056a 0x94042c10b1149 0x1ff2012c00f1156) (w 0x245c05f8361059a 0x9bc34188b10cce 0x1d41c480250936 0x3c029802d02ee)) (q (w 0x2740df8164801f 0x60a012c29302ee 0x286c3418ad5093e 0xd2c43482810cce) (w 0x207a029c34710ce 0x14c012408f811e 0x3c03a81770526 0x29c2007c08f005a)))))) (q (q (q (q (q (w 0x48c10040258386 0x3ec05d80151516 0x2ec372402d8daa 0x197c43e80fb016e) (w 0x197c01281488133 0xbfc04c4025801e 0x338c012887301ae 0x4e2012c00f011e)) (q (w 0x151449580998626 0xfbc3c481f1002a 0x27845948e670386 0x22d467a8d6b06c2) (w 0xa4432f81a9046a 0x141c05c409f801e 0x27e012809f064a 0x1ecc30983c7126d))) (q (q (w 0xbc4a28dd10f16 0x12942918e2b098a 0x96c429887110fa 0x27c435887910e6) (w 0x9600785e5004a 0xab433584970029 0xd142c58ad30d4e 0x1c5440487de813f)) (q (w 0xe6c1568285052e 0x1f432f86c10936 0x3c1488025013e 0x9404f8595011e) (w 0x96007808f0522 0x197c05d81bb0029 0x16743638e46814f 0x29c11a85230dd6)))) (q (q (q (w 0x2a2c74684830c72 0xa440ee8be10cfa 0x3c04781770cbe 0x3c012801b004a) (w 0x43405d8014804b 0xbd443e40af81f6 0x2de360865f015e 0x37ac05cc0050269)) (q (w 0x197c05780bf8a46 0x9404780b70d82 0x70c52d40b7801e 0x75c1a0816a8217) (w 0xa4432f8c1517fe 0x21cc08581488247 0x2de007865f016e 0x2dc0d480d110e1))) (q (q (w 0x8f416180bc81a3 0x11742e282671946 0x16f4031818b0bee 0x5c14886c10e0a) (w 0x2fe37180be817b 0x158c01e40d181a2 0xa4406888b511e6 0x29a05bc00f016e)) (q (w 0x5dc32f82911516 0x9242418b8281a3 0x21a40e68be102a2 0xa4c0bb829103ba) (w 0x3c360808f016e 0x1d0416b40b7804a 0x2f604780bc8217 0x8040a8813f0161))))) (q (q (q (q (w 0x19ec31c807d0b2a 0x97c1858307092e 0x19ec07a85d51bae 0x125c5458a01055a) (w 0x8d405e8891002a 0xa441a2809f0216 0x3c360808f0cbe 0x2dc00d80b7004a)) (q (w 0x3140ea4025801e 0x245c1758bf30206 0x23615a815d011a 0x4bc14280fd0421) (w 0xc9464c819505e6 0x344437802d1162 0x197c01288a70d82 0x215a016c00f0522))) (q (q (w 0x34c0628a5f175e 0xf40e989170ac6 0x179401688a5056a 0x3c14880251102) (w 0xb400d80dc805b 0xb8a016c025001e 0x1abc091834103fa 0x304407181d70d32)) (q (w 0x47c00b814907e6 0x22c404f88a70072 0xa4432f80d1015e 0x23c00786c1005a) (w 0x229c06a8017804a 0x391c4894039804a 0xdac24b82e9055a 0x2f408588910e02)))) (q (q (q (w 0xa443608039068a 0x3c0168017114a 0xf201cc025011e 0x54424188a70012) (w 0x5dc4348be10036 0xa4401c886f0526 0x3c0168017114a 0x21f2004c025011e)) (q (w 0x3744445400f8512 0xc743668732802f 0xdd41bd875c8037 0xafc511402583ca) (w 0x232c67a88c4805b 0x2c610182348073 0x18446298cf511a9 0x8dc46e40b78012))) (q (q (w 0x23c30780b719c6 0x97400a40bd8012 0xc6c034806e81a3 0x31ec0ae8b2b13a2) (w 0x32e065893c80df 0x2d2c07d810d0085 0x37dc51c40438d86 0x2b0c74440d58a46)) (q (w 0x3760e586050e76 0xdd45ba80170eb9 0x5e15a800506f6 0x23c470823711a1) (w 0x246f4801681c7 0x5e0d4802b01c6 0x1d8406d852500c1 0x141bd8b750452)))))))) (q (q (q (q (q (q (w 0x5c17d82b51bd2 0x6a4015800901c6 0xbec3bd80ca802f 0x35f40ce8d1513de) (w 0xac05e8005002e 0x37a41b0836b0352 0x65c51640618012 0x26a030c00900c2)) (q (w 0x17440d388610232 0xac030804310fa 0x241b0808f0352 0x24f452f406186d6) (w 0xa441a84ca8137 0x148c6f5806e8053 0x18603080090dc6 0x10a037ccd90055))) (q (q (w 0x232c01c88b51a2e 0xe6004808f0352 0x338c1f08be71169 0x184446288c3038e) (w 0x8ca05ec0090c1e 0xdac43940cb8e0a 0x21c45a80cb01b7 0x18401c86e3017a)) (q (w 0x186c13a406186c2 0x126c32f8dd70736 0x3f610b88dc81c7 0x974467410b8012) (w 0x1a9c34b8009042e 0x1b6c00a87190cbe 0x162c3618cb10e2e 0xeb2086c07d0056)))) (q (q (q (w 0xa9c1898eb90f5e 0x38e443b86ef058e 0x23c57a80090c0a 0x1c6432f86550d8e) (w 0x1b0c38b86db002a 0x32c403e802b0b16 0x197c085810d821a 0xac676858b0e32)) (q (w 0xd84030807d06d6 0x1a9c36d80d080c3 0x27c38b8c530d2e 0x2404786c30b16) (w 0x1c6a085c6091962 0x23c307810b01c6 0x18423840e38012 0x2d2c6cc8bd28217))) (q (q (w 0x34346e388048233 0x7da091c8dd10ee 0x246c8812319ea 0x163c2c880150ac6) (w 0x21f402682b68247 0x4642c881230086 0x136004808f0072 0x1a9c36d80d10019)) (q (w 0x1c6438b86650d2e 0x792068c6c30012 0xa62918deb0052 0x48e371800900c2) (w 0x48c096c0cb10e5 0x184085804d0dc6 0x363462c82c48247 0x3411b82b6827f))))) (q (q (q (q (w 0x320b2c009011e 0x2448b8165027e 0x1b8c0144165810e 0x24091806102ca) (w 0x364444c40298216 0x21cc074823302d7 0x1c14091810b0052 0xa60308009011e)) (q (w 0xa40158cc51169 0x37a014c08700c2 0xe5c1c8832902c6 0xa403080090712) (w 0xac0b2804c8247 0x934375404d810e 0x34401541658dde 0x148c487816481a3))) (q (q (w 0x48c0148061009a 0x2c2c6c8804282cb 0x59443980e90466 0xa411f81230056) (w 0x184004808f0e0a 0x270416c4029810e 0x10e2c586c30e82 0x1841cb81510a15)) (q (w 0x154437841238052 0x20c07381671942 0x14576408382a2 0xc4c04182351176) (w 0xa41c88123072e 0x462041c08700c2 0x21c015858b021a 0x4a40f2410d8012)))) (q (q (q (w 0x236443b8b0b047e 0x366408681fb0012 0xac2c580610012 0xa601480870106) (w 0x882041cce3016d 0x237205bcdef1a62 0x257c18981ff020a 0x314c4f081e713ae)) (q (w 0x2372086c60f11b2 0x21dc0868215026a 0x1840478c5311b2 0x1401480bd0c1e) (w 0x8d2086c10b0012 0xfcc34c81ff16f6 0x17fc4eb895f10ea 0x79c6c68dff182a))) (q (q (w 0x23c38289e10386 0x1844307860900c2 0x1b0408580090052 0x29a030c10d0cbe) (w 0x3432f87110c8a 0x29e004860909ba 0x434030806f80de 0x18601480bd0216)) (q (w 0x142c0a88eb901fd 0x183c38d80790217 0x43603080290012 0x27c08cc13f116d) (w 0x18403e80e3021a 0x23c01486090c22 0xc6c04a40298012 0x1e5c3da80d5071a)))))) (q (q (w 0x148c5c887610e52 0x2560b1809480c3 0x327405786670d7d 0x305c64140af8d86) (w 0x238410940d5800a 0x5d45be80d51c0e 0xa4047886d015e 0x78c46c40e38012)) (q (w 0x436314862b11a2 0x38c091c86d0019 0x339a071c0870012 0x1ffc08780f70ac6) (w 0xc4c03f88ed0d7e 0x1fe043808f193a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(1,9298122889581065666612),(2,67),(3,17613609744134317460637572168098660356),(4,17114497064),(5,1876181),(6,1026874047126208553),(7,138551351017578),(8,15101255893),(10,14631420108),(11,42373442543519524070254592224638967852),(13,563003285439995957),(15,5172603778213643898598333277913261),(16,9798992004),(17,562985691106353184),(18,1783483729508114436),(19,3557179397),(20,140201960316976),(21,140202094542912),(22,74357940935341591244529716),(23,563000536660877332),(24,869295894159228968),(25,8560081975006121230376),(26,16980385985),(27,1044962122244219016),(28,77077286096645214696112213),(29,16980287575),(30,1148545463832264791),(31,9335065932723656384674),(32,17281667831034415822194456043303616518),(33,140204712927447),(34,14610298723676620849169),(35,70125999572398986744700968),(36,68726591070295),(38,5172569110146419509003023379071038),(39,123159664648278),(40,626467785730337810705343070260),(41,631419544854376082639028502580),(42,140195182403622),(43,140202833780896),(44,1108007568553951367),(45,1842008535035355168),(47,477438191860432983),(48,20771337617174625035627886910353276944),(49,127008962355252),(51,139102986395700),(52,68725987041312),(53,139103523487844),(54,9195020328),(55,631419243323519103579135148084),(56,9195003944),(57,9731907624),(58,1908776),(60,140202833797277),(61,8560118007649551155240),(62,15100207189),(63,42374274382318163056189977688399323201),(64,64987585093062865529241641),(65,77077544364585144569266281),(66,1008923978503086164),(67,6980034645),(68,314474552821496182661750202385),(69,483381),(70,459420492735356968),(71,1736867),(72,17047216301),(73,8322211907),(74,12396648917279309307920),(75,702629718503645212),(76,103910358917182),(77,262463237744585287182563033092),(78,7121298999746991915048),(79,9408884439714115543202),(80,66801047699544089108652085),(81,468430990793490473),(82,140202833862860),(83,77077544364585138864791604),(84,77077286110168660109426740),(85,9408339433781197086758),(87,9408979014206107172916),(88,77076917161763740505129046),(89,98531217871284160153518086),(90,77077286110168662927999016),(91,20771662135726772305156717921708654636),(92,68726591070293),(93,140203706245335),(94,9408848400463682076757),(95,8389402709),(99,262474421747321311995067990020),(101,77078319168370286485373024),(102,117656200593472),(104,631416523240807776631885660212),(106,1824011181103783942),(109,123158187999295),(110,4649056944766935482409),(111,9408848389469840867369),(112,8322375767),(113,631414407620326217304452538433),(114,117107988783156),(115,1148541615004549206),(116,8265109688217842221120),(117,117108525670452),(118,117107988668468),(119,314473646126955815360006520848),(120,2109620688964945342835172097466404),(121,68725181521949),(122,102266460979240),(124,56631493320757),(125,140204712845519),(126,77078319195397383284293673),(130,139103590424764),(131,9002857885867223064628),(132,20771337532985029777001431222964264992),(133,77077507516134640409428053),(134,1035953265801830441),(135,8265105201110352314453),(136,123709353599121),(137,1148553159809654837),(138,1013427578130653271),(139,53332153114677),(140,77077544360069994029695017),(141,9372085523859664797822),(142,1144053407936053374),(144,1040494),(145,1026874047126315049),(146,262463238002785654421093261318),(147,59380540940356),(148,5704589317),(150,77078319168370280512618560),(151,53330676514864),(152,623995532539951397781544075412),(153,1148555359436914878),(154,563008234047840322),(155,1139534415145902166),(156,53330676531260),(157,15033172033),(158,1139536612759453748),(159,1148544913941979177),(160,1139536614907363414),(161,1040457422635442381),(162,47833453944865),(163,68725651152941),(164,130857387614374),(165,990909030104014900),(166,127008962699471),(167,1013431976244519057),(170,8560118009300698333224),(171,70126183868681498664402984),(175,9334921797192131969076),(176,8486457097507515826217),(181,631425891714938054541922779177),(182,8264843985735029006344),(184,77078356093389130263961686),(185,117111814070405),(187,12953460776),(192,16040059005),(195,1013427578131193942),(196,3837386693622905561120),(197,125905154768936),(198,8265100725002743578676),(199,9408825884122060963997),(201,391859351230611484),(207,3837377684775725506565),(210,869298094524981408),(212,8322211925),(215,90718635196456),(216,1148544913605656640),(217,116556621840449),(218,1008922871139590228),(219,77077286110168660109426729),(220,869295894293446696),(222,1026915284114505769),(224,463926290513428486),(233,459414994304696340),(236,127004801294376),(237,139103723774005),(238,1148544913606451296),(240,12886417449),(244,125908847091925),(250,1148548762367090878),(252,8781695140107338227888),(253,140203236507863),(258,15369609352),(259,37782916828106973918961705),(260,1013432526134837312),(261,631425591143861283447427809404),(262,5839142991),(263,56631359103017),(264,8560118009300832780328),(265,14905446628855235551270),(267,1148541614466850857),(268,309514329777766464941046857760),(269,4612154448320548741165),(270,262474421304676022566395363332),(271,1035951073892573280),(274,123155771826209),(275,9408848389469840867381),(276,37480611406062145702821916),(278,9335097460120071225520),(279,262463237744553761984366157830),(280,1013427578130792464),(282,138552828133500),(283,9408979014206107172928),(284,33551455035463848864268334),(285,42374132316308372414724405368986288169),(286,102266259734690),(290,563017030543646797),(291,139104194699489),(296,68723839246365),(297,1135033564229763177),(298,8560320698225723613320),(299,4612163455517655998505),(300,120960574447668),(305,3726679198785985650717),(306,1134992876326363189),(308,495453140528119849),(309,1139534415615680718),(311,1139534415010627648),(313,69825968529449),(315,56631627087879),(318,64379912066943372080095273),(320,869298643609600052),(324,868417),(326,15638241320),(328,15638257704),(329,106115287646248),(330,9408947485158948569250),(332,1139538264443027620),(333,887265758219247657),(334,127008694264015),(336,69826102444097),(337,7114072096),(338,68725987008541),(341,140204176163038),(344,468430992672464943),(352,12013690932),(356,1135033560404377653),(360,1067476821175042208),(365,846777896022474804),(366,9002857885867223318580),(367,9002857885867223187508),(368,9002839868169239298100),(369,9002857882567748780084),(370,140202162692303),(375,9408979022453115904162),(376,1013431426824650909),(379,15435874369),(382,37480611406061045452939292),(388,1040434),(391,4686036001857030864941),(395,9408839394919600980130),(399,1148544913673560226),(412,572024229395554366),(415,8523849838),(417,139100906020916),(418,140203236532443),(419,106115557072948),(451,127008962781399),(453,60480119693353),(461,140203236532400),(486,1459212463857246212),(514,127557107581101),(527,572024229395554336),(533,6510256181),(538,4095636594410358423596),(544,8560316192426536075462),(558,134155922612429),(569,139103322226893),(588,123708816728209),(614,981902929958592674),(617,120960574849172),(620,168797668231356120405593561662920270807068),(621,22542136090629),(646,130857387671767),(651,68725986951197),(654,1139536064413335652),(656,120960574849056),(668,29139809861637),(681,1035953271506542656),(685,572025876515348512),(690,6510305367),(696,468430992873914404),(703,1040481),(716,262474420603587150627922395140),(726,123709353992340),(735,15436906723),(739,16980549684),(740,16443416628),(744,6510256157),(759,98531513050719486512644174),(763,16443547700),(764,1139548159443443764),(770,60480052568105),(793,2150190453584585937947240675246101),(812,846777894210412596),(813,1648378493358686257),(814,1648386740299874350),(836,1144038014773264510),(860,1139511872674177076),(862,9002839868169843277876),(897,6510272582),(904,8781713155606768705588),(908,140203706269886),(909,1035951623716372582),(912,1040422),(914,20605184107795874617124120365495451668),(918,1842008532686258180),(920,19948751844240868136501252),(924,8523726907),(925,56631627472937),(929,207993875794555023565875363844),(931,1022420481855488052),(932,712771),(934,563017027993190445),(935,127007553274052),(937,139103590686896),(938,139103255052384),(942,1783483730447679532),(949,1144020420103487504),(951,14905446628855839596585),(957,58830852235300),(959,3318085),(960,3099395315889445421062),(961,2679109),(962,1837513183423201296),(963,3252551),(969,563007134804353069),(970,64379912048927321551708201),(971,3318097),(975,1148544912331382946),(977,3557031941),(983,1318932),(1002,68723839246356),(1003,12886081569),(1004,139103590383803),(1012,68725986828341),(1015,68723839295520),(1016,139103657705574),(1040,127008492937429),(1044,959370087072161844),(1075,106115556941876),(1078,532533),(1091,6375858196),(1096,9408974512256620175567),(1099,6308945958),(1129,56631157776425),(1139,6509895697),(1144,8523849822),(1146,68726255427661),(1147,1040471),(1148,125908847075476),(1149,118211795263540),(1150,5704745013),(1154,8523849825),(1160,1040478),(1162,66498779337645338905329716),(1163,507957),(1165,139102919041076),(1167,8523538517),(1168,7859209280796557885492),(1169,8523358261),(1173,1148557009576755388),(1176,15101313244),(1182,262463237744544753136515039236),(1189,9002857885865813893172),(1191,6308945939),(1196,1139511871331786804),(1202,262470492037476332793191841836),(1206,968383332164452484),(1211,1139531666433941652),(1212,77077507516134644167376937),(1214,4026966036),(1223,117111746961555),(1228,77078356160941475810156706),(1236,123709353599109),(1240,74357940935342691024519315),(1247,127557644689544),(1252,69823350833184),(1255,7181320242),(1259,4026966052),(1263,1144040764491153513),(1264,4161183782),(1279,127008962683044),(1282,12684009508),(1283,1148555905367113890),(1288,604184865318429912086009036892),(1289,1787965337157812228),(1293,9298230997419579277484),(1295,68726725247014),(1302,5704687652),(1305,563007134804615245),(1311,1139538264443338916),(1316,140203236311206),(1317,105563586043937),(1324,1220640),(1327,434214),(1329,6912925703),(1345,68723839205405),(1352,125351507066948),(1359,127008694296791),(1362,1031445275242807444),(1364,68009198625294443101831325),(1366,68725584339012),(1372,123709488226464),(1374,1013430327111319709),(1375,9076870067985173766183),(1377,463926289976598566),(1385,140204511650014),(1386,130857253478576),(1398,68726590816321),(1400,69827377872958),(1407,123709823836367),(1408,4362461216),(1409,14647012054642926526482),(1413,140200686117036),(1416,10804690952),(1417,8389140509),(1418,4362510365),(1442,507923),(1444,1135033565236396137),(1449,307041168527758110209454997532),(1463,1823994134915096582),(1465,8523227183),(1470,2751725575),(1474,16912310332),(1478,563003286044024861),(1480,68725651284027),(1481,68725651234845),(1493,1122336),(1497,32039854998555396720312336),(1529,262149),(1537,139103322202327),(1539,140204712829133),(1541,140203236507838),(1543,130857387729111),(1544,140203236540631),(1550,56629211316271),(1558,563017030878896181),(1564,139105000005852),(1570,123709353894045),(1571,6509797396),(1577,126459138875433),(1592,335889),(1595,1040437),(1600,6509994013),(1601,6510092308),(1602,14942159959822279352341),(1612,68723839246372),(1614,140204712960188),(1618,436900846203625504),(1620,8523358268),(1625,6308945982),(1626,532488),(1630,434205),(1631,55529833930793),(1634,53330676531248),(1635,563000534513369133),(1645,139102651064525),(1649,140203236565207),(1658,140204712976574),(1660,572025879535558743),(1662,6510313559),(1667,1139538264174731440),(1669,1139534415213011092),(1670,139101979811997),(1671,59380540940324),(1674,55528894308372),(1675,6912647209),(1680,5839044627),(1681,4094124070),(1682,57181517258799),(1686,20771337617170997999964174930765987844),(1687,311315),(1688,563017029335531597),(1689,105561505751093),(1702,8523726910),(1707,252559716987521837668862312452),(1711,274853519207743932435632537604),(1719,14905446628854698606621),(1721,60480119693350),(1725,237576),(1726,55529364168745),(1727,119687567288493311217205314),(1730,1148555359906750654),(1740,6912720937),(1743,696349),(1749,68725987065885),(1750,5838544903),(1751,14905446628856040955950),(1758,29140413980717),(1761,2398355985748044619813),(1764,121502545199169),(1772,69827176546369),(1774,532500),(1775,14610298723676822388780),(1780,46732801286149),(1781,16912310364),(1785,9408974493560760926310),(1786,2535563671855448907461402672087084),(1796,12027628455864977121286),(1808,127557308907631),(1812,1459226208289464324),(1824,139103254085719),(1835,70126110266372582039666864),(1836,5704785973),(1853,574473094822490829554969542788),(1855,8523669545),(1859,118780872928278789386240038),(1863,15100805215),(1873,12415574057),(1886,50583239565331),(1896,4612140932571314167849),(1898,9372080965826292457557),(1904,2068969203677620443952951140073476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753630 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x67c3de821d1d0d 0x1cec30285b90cba 0x8d40e5807f116e 0x37c07188b91176) (w 0x1c141c482870516 0x21c00480050052 0xa46de801680ff 0x38e32a838a802f)) (q (w 0x8dc46e887d0416 0x21c0158009011e 0x3de03f804d06c2 0x35f413182430451) (w 0x2401482b5002e 0x13407b810d001a 0x21c03f80090052 0x232c1b0816a802f))) (q (q (w 0x5c46280df0072 0x26a00bc009011e 0x146f4801b1d7a 0x148c0a386e31bd6) (w 0x1e5c47a80948037 0xa1c5c8876f00c2 0x51c3718deb051e 0xaec05b40398a46)) (q (w 0xaec6fa868b0d22 0x9a405182e708d2 0x72c463800501b6 0x374439828b1a4a) (w 0x231445a80cb1a4a 0x5c37180bf118e 0x240148705010e 0x327450280ae802f)))) (q (q (q (w 0x1fe0d488dd1172 0x51c147828700c1 0x2e403f40618a46 0x236404781ef18a6) (w 0x2f400480290c1e 0x48c6718017802e 0x17e203fc009010e 0x21b42b1810f1b92)) (q (w 0x1fc11a86d515a6 0x7d203fc087002e 0x1fc026802b06c2 0x13604380170cbe) (w 0x2402681dd01bd 0x120c0fc404d802e 0x158c2c7859d002a 0x18540a6813f01a2))) (q (q (w 0x148c00b865f050a 0x13400d80390056 0x3404380090052 0x21c01480090036) (w 0x36c6e1401b809a 0x1b8c0658c99064a 0x179438280e9009a 0x2404388b5002e)) (q (w 0x163c09940398036 0x1c4432280150db6 0x1fe32f814d027e 0x17340f684c30201) (w 0x16dc33f86390b9e 0xa1430d8c11093e 0xa414787e10cbe 0x230c2f2870501d2))))) (q (q (q (q (w 0x21c45a803900fe 0xe600d8009002e 0x70c33f8639143d 0xe430d8149093e) (w 0x22d4074828f0fc2 0x1c14043804d0036 0x179401482850012 0x2c200dc0170cbe)) (q (w 0x29a01cc5e50232 0xe4041836113c2 0x7ac30880170352 0xe600480290036) (w 0x37ac0308a5f00dd 0x5c01c86e30a46 0xa400d81eb0c22 0x5e00d80bd0012))) (q (q (w 0x23c177886d0b8d 0x2400b80fd002e 0x5c01482850736 0xe6c06e871a8037) (w 0x22ec11a81410a3a 0xa1438282870036 0x2400b807d0052 0x345c1a3823a8037)) (q (w 0x1b0c00287050073 0x162c021887d062e 0x23c03e801b0056 0x7a026c009002e) (w 0x7e115865f068a 0x7c46e860f0099 0x162c021887d062e 0x24047801b0056)))) (q (q (q (w 0x5c03e8029050a 0x1e410b88048037 0x2400b801b01e6 0xb7408381bc8087) (w 0x30b4376831303c2 0x5424b86810c72 0x281c13d860707f2 0x185435386ab0d8e)) (q (w 0x2b4c00f82ab0e32 0x10c32f809f068a 0xe2400d8285011e 0x162c36180290012) (w 0x1264073401f802e 0x1ffa021c17b0b66 0x6c03e80431626 0x2414782310942))) (q (q (w 0x6e00f80170052 0x2403c82170215 0x5c03e801b0056 0xa4142839a8037) (w 0xe6200bc01b002e 0x42200dc28b0652 0x674078401f850e 0x5c45682888053)) (q (w 0x4bc011801e8087 0xe4040401f82ea 0x220404787050d86 0x5c021886f0c1e) (w 0x5c45580850012 0x16443cf80148073 0x7ec32f80bb011e 0x5c021886f0072)))))) (q (q (q (q (q (w 0xd840da8cb2809b 0x18600b804d114a 0x1a9c44b8abf09cd 0x1846058d850ac6) (w 0x229401c865f0d82 0x25e201cc017009a 0x582026c009002e 0x134452889700aa)) (q (w 0x24455860f0396 0xe418f80170072 0x5c021886f011e 0x26642a080148013) (w 0x5e3618c0701f6 0xcac5c6852b0431 0x10e12888008073 0xce0c5828d0065))) (q (q (w 0x7400980190041 0x660b780388027 0x63c4b6898f0999 0x7600982e502e6) (w 0x1fda01cc26510f9 0x2e4c2cc404d8fd2 0x25f406c80c9198e 0x94443c8877056a)) (q (w 0x1402683310a56 0x1340218872809b 0x1b0c276801d0072 0x4c0048017095e) (w 0x13b408984cc8073 0x5dc14a8075080a 0x2425786c30072 0x4c201cc1fb0026)))) (q (q (q (w 0x7448a82c11362 0x13b42df896d1242 0x1b0c00588fb00b2 0x4c2e48017095e) (w 0x208400480390087 0xe600480110012 0x2400b8d170591 0x13b400e80130072)) (q (w 0x2425786c31042 0x244108042802f 0x5e0048011002e 0x1d3a01cc1431185) (w 0x1454290404387e6 0x541e885630b42 0x2400b85910b1e 0x1cc0b6404d82ba))) (q (q (w 0x2d44df801d00ba 0x542c5804d00ea 0x2400b85910b1e 0x7a42aa81b6803b) (w 0x1e54192812c80ab 0x336c46580551186 0x16442c780150012 0x15600b858b009a)) (q (w 0x1543088039043d 0x163c00a858b0012 0x7402680170b22 0x740c680a8803b) (w 0x5c2c58591009a 0x22407740178012 0x18ac6ec401d8ab6 0x2bfc00a40398c5e))))) (q (q (q (q (w 0x22ca026c4731806 0x155c4bb40559daa 0x186009823c80b3 0x1332037c0130501) (w 0x4c55440798026 0x206009831e80ff 0xfa041c0130279 0x4c028403f8026)) (q (w 0x14e009805280a3 0x8b2009c01301e9 0x2166018d0700f2 0x5201fc03f0881) (w 0x13642d040898a8e 0x1c40368020811f 0x30e43538a3e80e3 0x26e00588d6812b))) (q (q (w 0x1ffa04fc7f111b9 0x21e2051c80b0076 0x23944708dd9006a 0x21c2053c62f0c56) (w 0x9bc45840a9806a 0x2a605488be815f 0x30406b8d0b1165 0x1a2401d88e88163)) (q (w 0x5c45c40b589ba 0x161400a40b791be 0x23a400b88be8173 0x18ac67c88c68177) (w 0x21fc00b8870817b 0x22d400b88cc817f 0x22844728aec8193 0x12446240cb802e)))) (q (q (q (w 0x3660d880d191b2 0x13206dc28d0531 0xad4319404d8a92 0x37e11388cc81bb) (w 0x3a645d801711c9 0x3be44280171141 0x232a058c0170161 0x2c406f40f19c82)) (q (w 0x2a445a40b18176 0x3ce05788a68153 0x230440680591165 0x5c01a88cc81eb) (w 0x1c207bc0bb0152 0x8242768411096e 0xfcc14886c50936 0x235c00b88b681f7))) (q (q (w 0x2fc04680f681fb 0x14544bb410798ee 0x42607f85a10182 0x41a085c8210ac6) (w 0x3964459410d9246 0x2dc00b81750216 0xc4c050892a8217 0x33d435b83610272)) (q (w 0xe2408588c10012 0x17458840a1816e 0x5c05880370236 0x15a058c0bb01be) (w 0x2c4460800902e2 0x2ec14880a101be 0x41c1c4810d016e 0x158c0ae81088143))))))) (q (q (q (q (q (q (w 0x10ac45940b19042 0x28600280a081bf 0x36b402581450205 0x297c1368d570097) (w 0x74c48b80d3018a 0x2012049c0a10126 0x35c06788ab00b2 0x31dc05d40598182)) (q (w 0xc4c08240a189ba 0x233c49182cf10ee 0x137405b80591a2a 0x174417e4059856a) (w 0x2c445988fd145a 0x5c074887f01ee 0x3a414482b509ba 0x1374049805918ee))) (q (q (w 0x21b401540598142 0x27c63b81db1182 0x27fc46a402b80b2 0x2864eb8d7d032a) (w 0x5e405083130755 0x32041b087eb0146 0x24c48b88e71d46 0x21f402c8235013e)) (q (w 0x32f440540b18056 0x2c4078805702fa 0x16445f823510fa 0x2c60158c7711d2) (w 0xd8c06283211279 0x245c64180a114be 0x5d429c88e1113a 0xac11a809f0126)))) (q (q (q (w 0x53a04fc0b100b2 0x3043f585ad014a 0x27c0788ddd18e2 0x23a40588b150146) (w 0xac45f823518ee 0x31a015c09300b2 0x16e40e081a10562 0x57404d87a304ee)) (q (w 0x142f28c7713be 0xf343c185ee80b3 0x343c093860b0346 0x106c315862d11a2) (w 0x2c02c86290842 0x16601584bb002e 0x16400b8c7701bd 0x1642bf80cc80b3))) (q (q (w 0x2447b811c80b3 0x16602c84dd0076 0x320c06080d701e9 0x5c26e8b151246) (w 0xc5406e409380b2 0xad460e80050642 0x9041b180dc8137 0x26c1cc839313ae)) (q (w 0x307400281751906 0x38445d409b856a 0x47204dc09b013f 0x24c04d40a18012) (w 0x231a02cc0590056 0xec0574093814e 0x26e3aa80a900fa 0x31dc051c0f7017d))))) (q (q (q (q (w 0x173a04dc09b09ba 0xb2c3bf85711c52 0x26a052c5b91b5e 0x95202cc05910da) (w 0x87c453409b851a 0x233400888b2814f 0x238402f40b1802e 0x31dc05d805f8ade)) (q (w 0x25a063c02b00b2 0x21f402b817d197a 0x1cc204bc8cb0012 0x6240528a13008a) (w 0x31404d88d504ee 0x56c6ee8bf300ba 0x2c54405854b196a 0x227406388cb012e))) (q (q (w 0x2412981a911c2 0x31dc05d85e511d2 0x2352022c02b00b2 0x30447c84d30536) (w 0x25c132854b1bba 0x2402280c71196 0x16463b80bb11d2 0x2f4024402b8056)) (q (w 0x203400b87fe808b 0x236002808c80b3 0x3f204bc0091165 0xcbc4eb81a10016) (w 0xdd407f81cf01ba 0xad40ae82eb05d2 0x26e48280e9000a 0x22cc02a80d7005d)))) (q (q (q (w 0x1b8c482809b0012 0x112017c08d0056 0x2a9454840458b2e 0x145425180c10f02) (w 0x273c07f85e9129e 0x1c0c2b78cfd0836 0x297c0e8804902ba 0x45c0228097056a)) (q (w 0xbe015808d005e 0x21c2022c1770d05 0x395a02ac87701f6 0x1ebc168408d87e6) (w 0x126c058868501ae 0x324066807502ee 0x26e0178c77017e 0x2963a48ee103a5))) (q (q (w 0x221c0ac894f0e61 0x86a05ec0ff0202 0x201c40180dd0c16 0x154c10d80dc818f) (w 0x31c622887910ea 0x3e43a485e50016 0x230a063c0d7012e 0x29c06e800b0436)) (q (w 0x35c04b80c7118e 0x29405e85e501f2 0xbac013837b0096 0xad43a489170116) (w 0xac04d8cbd18ee 0x1d240034027805e 0xc940ad87ef0046 0x31406983891a66)))))) (q (q (q (q (q (w 0x9c6ee802b004e 0x8e1928ca8800f 0x23042d680e71261 0x16405880970a96) (w 0x12c49180268097 0x35c0608007005e 0x8c064404b819e 0x9c017802b0096)) (q (w 0x14ec0444007800e 0x1d400589311122 0x9c00387d48047 0x61c43840078056) (w 0x3f43088794804f 0xe1c05b402f8016 0x33468a8d1701fa 0xc94017404b9bba))) (q (q (w 0x35c0588097019a 0x31dc003802b0096 0x239c5d9402f8b2e 0x18ec2d085a50ae6) (w 0x1a43ca827d0dd2 0x3a400580fd0c22 0x37a025c15d01de 0xbc064804b0012)) (q (w 0xbe63b80070056 0x674308877b04ad 0x4443f1404b997e 0x32f4638800b1006) (w 0x12e025807d012e 0x81c76884470051 0x1c025802a8053 0x15a025cc77005e)))) (q (q (q (w 0x20343e7806982fe 0x1844014407d8fee 0x223400f4029864a 0xa400583251186) (w 0x12c01780070056 0x345c06c401f8976 0xac00f8049119a 0x1c017804b18ee)) (q (w 0x168c02d8784803f 0x2254463856f02ba 0x31c400f84210836 0x1e025802f000e) (w 0x2445981171199 0x31dc017804b000e 0x8142c480b8800f 0x7e03a8073008e))) (q (q (w 0xb2014c2710471 0x252015c061000e 0xb6003818b051a 0xbe00383430fb1) (w 0x11e16080e505c1 0x3312025c13b10e5 0x5d43a68339003a 0x76364800506da)) (q (w 0xa8202dc0e90511 0x16c039c0050072 0x56c1b5819280b7 0x4443840899626) (w 0x11e00380468117 0x34bc690820d1c11 0x143c38a13095a 0x1060038040812b))))) (q (q (q (q (w 0x21dc4028c451189 0x231403487e48137 0x8ba034c8df10ee 0x2961438ddd0fde) (w 0x29e003854b0295 0x24459836d0131 0x26452c82e28133 0x6cc4588a3f0d5e)) (q (w 0x62c0ba800b0bee 0xca04cc007051a 0x2d4c69181c31756 0x2dcc12185d1003a) (w 0x272401c8393050a 0x1c04c817506da 0x7447282a2803b 0x760ba800b0012))) (q (q (w 0x2c004857f1165 0x198c01580148067 0x196a015cc0f08ba 0xc0439c81cb083e) (w 0x27241c9876f0426 0x1f0c0ba836d0072 0x26647282888073 0xcc5be80d50072)) (q (w 0x2c00e81750012 0x239409a88e8803b 0x21fc041800b0012 0x2400280330afe) (w 0x76003801d0016 0x219c4a586590041 0x1d1c5084033800e 0x55403680328073)))) (q (q (q (w 0x62c2fb81770526 0xe2019c007051a 0x20a01cc0070bee 0xc4c01c4083800e) (w 0x2c600382e08073 0xd1a05cc00705bd 0x1c16d40bd800e 0x31e00380ea818b)) (q (w 0x1722067c00701d9 0x1c2fb40d3800e 0x1be003806e81ab 0x1af206bc0070d71) (w 0x1c3a140d9800e 0x36003800c81bb 0x256206fc0071235 0x1c03340e5800e))) (q (q (w 0x39e003825880cf 0x18a075c0071051 0x1c4334063800e 0x146003805081db) (w 0xa4a077c0070315 0x1c0af40f1800e 0x3de00381ae81eb 0x272001c0070005)) (q (w 0x1c029409d800e 0x1e003807a80a7 0x233446380050541 0x1ee005801d0012) (w 0x7403d808310e5 0x14c401c86ee8107 0xa3407880331002 0x39fc00588a701de)))))))) (q (q (q (q (q (q (q (w 0x232c364807b10e6 0x2c00488cd0106 0x3540154033803a 0x1b140a680630b7a) (w 0xae00e8033118a 0x2334015891f1169 0x7400588a70012 0x9ac24680508057)) (q (w 0xa34077802d01b6 0x137403980ba805b 0xa82019c02b005a 0xe60028af10c56) (w 0x18e019805186da 0x18c26e80e915d9 0x182019c033000a 0x91c3a980d704f2))) (q (q (w 0x1cc05d802f805e 0x1861c481e109ba 0x146015803300a2 0xac01980cb00c1) (w 0x23dc0a0403380a2 0x14600580090d12 0xdb402880390469 0xac00580090d12)) (q (w 0x9fc10840338066 0x3c40bb804502ae 0x34b43eb8bf28073 0x1a443fb8d31003e) (w 0x21e42e082e91b3e 0x2d14016887d0d92 0x137405f800b10de 0x7c0e88720803f)))) (q (q (q (w 0xb443e8af10cae 0x21dc1bf84dd017e 0xe1c24d8039017e 0xa3407784dd000a) (w 0x11b40148720803f 0xa6364870f15e2 0xcc00f402d86fe 0x784017401f8056)) (q (w 0x39fc46e402f90fa 0x74051802f006a 0x3a3a00ec38709ba 0x367c40288f102fa) (w 0x2c73f88ab10ee 0x1dac56a402f870e 0x183c6b98c710caa 0xbc05f80b70396))) (q (q (w 0xcc0158387003a 0x2c004801f09ba 0x7142c18d5e803b 0x4a46a68b450392) (w 0x7e1bf87211222 0x243448115004d 0xac019801d0016 0x7607680b88017)) (q (w 0x8d2013c0091181 0x367c02c402b8142 0xce2bf804a805f 0x31201cc0f10371) (w 0x8601080cf01ee 0x72025c0c101e9 0xe200ec0d3018e 0x744008d7b00ba))))) (q (q (q (q (w 0xc2439082b30386 0x3ac010401d81e2 0x15fc00e88a68043 0x2c006801d8066) (w 0x158c41088c480a3 0x229c1bf89111b32 0xe200ec01d00a2 0x39ea01cc06d03b2)) (q (w 0x1e400a80f70916 0x1d468680df02aa 0x3c4072807102ee 0x182c01440518016) (w 0x1a3c47a8965061e 0x15ec2c182e90576 0xdfc6a682711222 0x12c39240298e42))) (q (q (w 0x160c2bd80291196 0x24446cf82b30d22 0x2224461837f05d2 0x3c400e800b118e) (w 0x32019c0330afe 0x366400f404b8016 0x12c444801f86fe 0x23dc027801d0066)) (q (w 0xce01d887c803b 0x2352025c0d90379 0x252027c00b00d6 0x24c2030cb7d17e6) (w 0x13424d8075007e 0x2344144403f8016 0x2c00e803510ea 0x16241358066809b)))) (q (q (q (w 0x4e042803f0026 0x136005804d11a9 0x2bb2031c0110039 0x2c02688d1111a) (w 0x1d47108d4c80cf 0x21d473f837f02ee 0x2c00e849b00ce 0x10e4556802c80cf)) (q (w 0x10c14e8015078a 0x22a4446849b153e 0x7403388cf00c6 0x23dc00588b7009a) (w 0x10e1228964805b 0x13624d80750089 0x18e05e80910139 0x158c026803f001d))) (q (q (w 0x48400f89110caa 0x24c0578005003a 0x4403985970e0a 0x9cc455401f803a) (w 0x19542b1804d0a1a 0x44437812111e2 0x18ac014403f803a 0x7c01f80050242)) (q (w 0x10d200fc02d00e6 0x1a3c15d830f0086 0x18ac2c1857b04e2 0x48447887210612) (w 0xa6364802d000a 0x3ca01fc08b10dd 0x195419f85970022 0xd40bb80631436)))))) (q (q (q (q (q (w 0x182400e8705007e 0x5dc04640358016 0x126c00980551692 0x132009c00b0c12) (w 0x4c00e80550302 0x182c30880350976 0x1cc016801d003e 0x3b40d2807e8027)) (q (w 0x7e0bb80f102fa 0x2ae42da8abd05e1 0x1cc438403582fa 0x1bc010403f8026) (w 0x22e407886630072 0x18243058611008a 0x61c016849b0052 0x165c01f83890152))) (q (q (w 0x4e47b8013003a 0x76005804b0161 0x13c00588d115d9 0x2c00288d7002e) (w 0x38400740298026 0x3e1c4805b0076 0x4c00780090131 0x182c0438088801f)) (q (w 0x3e02d8029001e 0x2922014c0130131 0x225c27381c307c2 0xa44016c03d0ac6) (w 0x16c014800f05ee 0x1c40788030801f 0x406980f1008e 0x25c009800f10fe)))) (q (q (q (w 0x14447440018026 0x12ec007887f0056 0x174440681350026 0x400988a111ca) (w 0x7c6cf880c8053 0x4009800f10fe 0x60098029119a 0x3c43c80490065)) (q (w 0x2c2a00fc013012e 0x8404e806d000e 0x5dc078807500a6 0x5c066801f000f) (w 0x4c00780970002 0x39c03889be803f 0x16342c385a7002a 0x21cc011807500ae))) (q (q (w 0xec00f8007001e 0x3c0008017019a 0x22003c013012e 0x600080070976) (w 0x26a40f086b10039 0x34c62280c7014e 0x6c3ae40078002 0x5d43f78b0100c2)) (q (w 0x3e0058001001a 0x239401d804911d1 0x2c0008013001a 0x145c5198d7e802b) (w 0x3fc6428d6e803b 0x22844728167003f 0x93a010c0130002 0x664199879300ee))))) (q (q (q (q (w 0x940bf80ad0c7a 0x1843f6876b00ba 0x54c6388d7b09b6 0x1c406802110fe) (w 0x235c4728611016a 0x400888c10936 0x54466800b0026 0x3c6f940158026)) (q (w 0x273c1f081c30396 0xaf42568d211a5e 0x320c5be8bf301ba 0x2c000800d02ea) (w 0x1c0c652808e801f 0x86470815d0ade 0x186c011c20f01a1 0xa60058001001a))) (q (q (w 0x84014802d0045 0x3401d80050aca 0x860058001023e 0x2dbc00c88e11add) (w 0x5d4641800f16fa 0x184400e400f8002 0x21e43fb80611b56 0x34525803310ea)) (q (w 0x1c0a00cc00b0002 0x2df42b7805f0166 0x30c396878b0002 0x5a426d8c4716fa) (w 0x2c000800d1016 0x1a0c0718804803b 0x184424f82af005a 0x239c40187cf0052)))) (q (q (q (w 0x3401d8019003a 0xa940058001000a 0xec002800f003a 0x400a8021001a) (w 0x104443400f8016 0x298c4698d2f05da 0x4ec0d8809b0396 0x5c45a8005023e)) (q (w 0x2c00088c30c22 0x4112801e8033 0x72c055838a803b 0x200400e81b1118a) (w 0x231c45a86110032 0x5c002800f1186 0x3e0058001002a 0x4dc3ff8b130175))) (q (q (w 0x3fa00bc0130022 0x1404f880b024a 0x1846ef40198002 0x440381930fde) (w 0x2a0c5c280a4803b 0x6400d801d0656 0x44002803b16fa 0x1c02b8151002e)) (q (w 0x5e00780150002 0x1bca001c0030065 0xccc3c9824f0256 0x1844012863d0332) (w 0x2c000887510f2 0x72c56180248033 0x5fc03487e30fce 0x15c2cb80190102))))))) (q (q (q (w 0x2c0c009800b0002 0x2fcc032807d0186 0x1c00280ff0206 0xec001805702a2) (w 0x4c00085970022 0x4400a8017019a 0x4c04b8013001e 0x4c00680c88007)) (q (w 0xa002c0010016 0x26443f40078976 0x3600380090026 0x2c003800911ad) (w 0xd4017400b8026 0x21c01380050936 0x4c001800b0c1a 0x3e0008007001a))) (q (w 0x17401a8d7b00b1 0x9c00280370936 0x237c30880870c36 0x34009800f0016) (w 0x240008003000e 0xe 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h100 h108 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1020,(R u100 Z1847 100),Z2643⟩,⟨⟨Z288,Z4081,Z288,Z288⟩,(R u85 Z1169 85),Z2009,(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u37 Z2290 37),Z3209⟩,⟨(R (R Z824 u76 76) u79 79),Z1583,(R u15 Z2401 15),Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),(R u37 Z1880 37),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z378 u136 136),Z4101,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1219,(R u120 Z2057 120),(R u121 Z2936 121)⟩,⟨Z677,Z1511,Z2340,Z3318⟩,⟨Z901,Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u37 Z1909 37),(R Z2777 u56 56)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R u121 Z1271 121),Z2126,(R u121 Z3036 121)⟩,⟨Z722,Z1532,Z2361,Z3415⟩,⟨Z934,(R u101 (R u65 Z1703 65) 101),Z2541,Z3823⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4043,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1128,(R u37 Z1959 37),(R u120 Z2838 120)⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,Z1338,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3155⟩,⟨(R u15 Z786 15),Z1553,Z2380,Z3524⟩,⟨Z989,Z1765,Z2592,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3956,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1029,(R (R u100 Z1865 100) u108 108),Z2647⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R u100 Z2042 100),(R u57 Z2924 57)⟩,⟨(R u15 Z621 15),(R u85 Z1481 85),(R u101 Z2310 101),Z3231⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,Z2413,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,(R u120 Z1224 120),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z687,Z1515,Z2344,Z3323⟩,⟨Z908,(R Z1654 u128 128),Z2470,Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,Z1293,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1538,Z2367,Z3447⟩,⟨(R u27 Z944 27),Z1730,Z2553,Z3866⟩⟩,⟨⟨⟨Z173,Z4049,Z173,Z173⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R u120 Z2842 120)⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2214,Z3178⟩,⟨(R u12 Z790 12),(R u27 Z1558 27),(R u15 Z2386 15),Z3550⟩,⟨Z995,(R Z1787 u36 36),Z2604,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R (R u100 Z1869 100) u108 108),(R u60 Z2662 60)⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,(R Z1204 u56 56),(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨Z651,Z1496,(R u101 Z2322 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2425,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨(R Z693 u142 142),Z1519,Z2348,Z3351⟩,⟨Z924,(R Z1658 u128 128),(R Z2485 u128 128),Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z2797⟩,⟨⟨(R u12 Z472 12),Z4142,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2164 u108 108),(R u57 Z3118 57)⟩,⟨Z777,Z1542,Z2371,Z3495⟩,⟨(R u27 Z956 27),(R u100 Z1749 100),(R (R Z2565 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4069,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1142 21),(R Z1983 u167 167),Z2858⟩,⟨(R Z507 u76 76),(R (R Z1442 u91 91) u124 124),(R Z2219 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u12 Z794 12),Z1562,Z2390,Z3601⟩,⟨Z1008,(R u100 Z1798 100),(R (R Z2616 u59 59) u179 179),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u37 Z1875 37),Z2677⟩,⟨⟨Z360,Z4093,Z360,Z360⟩,(R u120 Z1215 120),Z2052,(R u121 Z2932 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1504,Z2332,(R Z3261 u128 128)⟩,⟨Z896,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z1905,Z2753⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨Z704,Z1525,Z2354,Z3380⟩,⟨Z930,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u101 Z1940 101),Z2824⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,Z1331,Z2168,(R u121 Z3138 121)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1546,Z2375,Z3517⟩,⟨Z972,(R u100 Z1754 100),Z2588,Z3904⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u120 Z2901 120)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1447,Z2276,(R Z3205 u128 128)⟩,⟨Z817,(R u15 Z1569 15),(R u15 Z2395 15),Z3632⟩,⟨(R (R Z1015 u28 28) u148 148),Z1808,Z2632,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1022,(R u100 Z1848 100),Z2644⟩,⟨⟨Z293,Z4082,Z293,Z293⟩,(R u85 Z1170 85),Z2011,(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u21 Z1461 21),(R Z2299 u173 173),(R Z3210 u128 128)⟩,⟨(R (R Z825 u76 76) u79 79),Z1588,(R u15 Z2402 15),Z3642⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,(R u21 Z1052 21),(R u37 Z1882 37),(R u120 Z2686 120)⟩,⟨⟨Z384,Z4102,Z384,Z384⟩,(R u120 Z1221 120),Z2064,(R u121 Z2937 121)⟩,⟨Z681,Z1512,Z2341,Z3319⟩,⟨Z903,Z1643,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨(R u12 Z460 12),Z4133,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u121 Z1280 121),Z2135,(R u121 Z3037 121)⟩,⟨Z723,Z1533,Z2362,Z3417⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),Z2547,Z3824⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4044,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1129,(R u37 Z1960 37),(R u120 Z2839 120)⟩,⟨⟨Z492,Z4159,Z492,Z492⟩,Z1339,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3158⟩,⟨(R u15 Z787 15),(R u27 Z1554 27),Z2382,Z3525⟩,⟨Z990,Z1782,Z2593,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3959,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1030,(R (R u100 Z1866 100) u108 108),(R u60 Z2649 60)⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,Z1193,(R u120 (R u100 Z2043 100) 120),(R u57 Z2925 57)⟩,⟨(R u15 Z622 15),(R u85 Z1487 85),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1614,Z2414,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,(R u120 Z1226 120),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨Z689,Z1516,Z2345,Z3325⟩,⟨Z920,(R Z1655 u128 128),(R (R Z2482 u108 108) u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u143 143),Z1539,Z2368,Z3488⟩,⟨(R u27 Z945 27),Z1732,Z2560,Z3868⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4065,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),(R u37 Z1971 37),Z2849⟩,⟨Z504,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2215,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z791,(R u27 (R u15 Z1559 15) 27),Z2387,Z3551⟩,⟨Z996,(R Z1788 u36 36),Z2610,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R (R u100 Z1870 100) u108 108),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z336,Z4090,Z336,Z336⟩,(R Z1205 u56 56),(R u100 Z2048 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z654,Z1500,Z2325,(R Z3258 u128 128)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4123,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1235,(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨(R Z695 u142 142),Z1520,Z2349,Z3352⟩,⟨Z926,Z1659,(R (R Z2486 u108 108) u128 128),Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2804⟩,⟨⟨(R u12 Z473 12),Z4143,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2165 u108 108),Z3129⟩,⟨(R u15 (R u12 Z778 12) 15),Z1543,Z2372,Z3496⟩,⟨Z959,(R u100 Z1750 100),(R (R Z2566 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4070,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u120 Z2886 120)⟩,⟨(R Z509 u76 76),(R (R (R Z1443 u76 76) u91 91) u124 124),(R Z2220 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z795 12),(R u15 Z1563 15),(R u15 Z2391 15),Z3602⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1799 100),(R Z2617 u179 179),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u37 Z1876 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z366,Z4094,Z366,Z366⟩,Z1216,(R u120 (R u100 Z2054 100) 120),(R u121 Z2933 121)⟩,⟨(R Z669 u69 69),Z1506,Z2333,(R Z3262 u128 128)⟩,⟨Z897,Z1635,Z2439,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R u37 Z1906 37),Z2770⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2117,(R u121 Z2980 121)⟩,⟨Z709,Z1527,Z2356,Z3384⟩,⟨Z931,(R u37 (R u1 Z1678 1) 37),Z2511,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,Z1335,(R Z2169 u108 108),(R u121 Z3143 121)⟩,⟨(R u15 (R u12 Z783 12) 15),Z1547,Z2376,Z3519⟩,⟨Z981,Z1755,Z2589,Z3905⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4074,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u12 Z576 12),(R u21 Z1449 21),(R u37 Z2278 37),(R Z3206 u128 128)⟩,⟨Z818,(R u27 (R u15 Z1570 15) 27),(R u15 Z2398 15),Z3633⟩,⟨Z1016,Z1809,Z2640,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3954,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1026,(R u100 Z1851 100),Z2645⟩,⟨⟨(R Z295 u69 69),Z4083,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1182,Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u21 Z1462 21),(R u101 Z2304 101),Z3211⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1600 u79 79) u91 91),Z2409,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u37 (R Z1888 u5 5) 37),(R u100 Z2689 100)⟩,⟨⟨Z396,Z4114,Z396,Z396⟩,Z1222,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨Z683,Z1513,Z2342,Z3321⟩,⟨Z904,Z1644,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u21 Z1079 21),(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨(R u12 Z462 12),Z4134,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1282 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u15 Z734 15),Z1536,Z2365,Z3418⟩,⟨(R u27 Z941 27),Z1712,Z2548,Z3825⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4045,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u120 Z2840 120)⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,Z1340,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3166⟩,⟨(R u12 Z788 12),(R u15 Z1556 15),Z2383,Z3545⟩,⟨Z992,Z1783,Z2594,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,(R u100 Z1867 100),Z2651⟩,⟨⟨(R Z323 u5 5),Z4087,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1196,(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨(R Z643 u5 5),(R u85 Z1490 85),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1620,Z2416,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,(R u120 Z1227 120),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z690,Z1517,Z2346,Z3327⟩,⟨Z922,(R Z1656 u128 128),(R Z2483 u108 108),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨(R u12 Z470 12),Z4140,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2160,(R u57 Z3112 57)⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),Z1540,Z2369,Z3491⟩,⟨Z946,(R Z1734 u36 36),(R (R Z2562 u58 58) u178 178),Z3872⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4066,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1140 21),(R u37 Z1972 37),Z2850⟩,⟨Z505,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R Z2217 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z792,(R u27 Z1560 27),Z2388,Z3598⟩,⟨Z1001,(R u100 Z1796 100),Z2613,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u37 Z1873 37),(R u120 Z2674 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4091,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2049 100) 120),(R u121 Z2930 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1501,Z2329,(R Z3259 u128 128)⟩,⟨Z883,(R (R Z1630 u64 64) u160 160),(R Z2434 u79 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨Z702,Z1521,Z2351,Z3359⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),(R (R Z2487 u108 108) u128 128),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z2806⟩,⟨⟨(R u12 Z474 12),Z4146,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1325,(R Z2166 u108 108),(R u121 Z3132 121)⟩,⟨(R u15 Z780 15),Z1544,Z2373,Z3500⟩,⟨Z968,(R u100 Z1752 100),(R (R Z2567 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4071,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z2221 u108 108),Z3194⟩,⟨(R u12 Z796 12),(R u27 (R u15 Z1565 15) 27),(R u15 Z2392 15),Z3604⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1800 100),(R (R Z2618 u59 59) u179 179),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1048 21),(R u37 Z1878 37),(R u120 Z2680 120)⟩,⟨⟨Z372,Z4099,Z372,Z372⟩,(R u120 Z1217 120),(R u100 Z2055 100),(R u121 Z2934 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1507,Z2335,Z3263⟩,⟨Z898,Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2771⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2122,(R u121 Z2981 121)⟩,⟨Z720,Z1529,Z2358,Z3385⟩,⟨Z932,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3820⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u85 Z1111 85),Z1957,(R Z2830 u56 56)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,Z1336,Z2170,(R u121 Z3144 121)⟩,⟨(R u15 (R u12 Z784 12) 15),Z1550,Z2377,Z3521⟩,⟨(R Z983 u91 91),Z1758,Z2590,Z3907⟩⟩,⟨⟨⟨Z284,Z4077,Z284,Z284⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u28 28) u140 140),(R u21 Z1452 21),(R u37 Z2284 37),(R Z3207 u128 128)⟩,⟨Z819,(R u27 Z1571 27),Z2399,Z3635⟩,⟨Z1017,Z1817,Z2641,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u100 Z1857 100),Z2646⟩,⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R (R Z2034 u36 36) u56 56),(R u57 Z2923 57)⟩,⟨Z618,(R u85 Z1475 85),(R u101 Z2307 101),Z3227⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1605 u79 79) u91 91),Z2411,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u101 Z1889 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨Z684,Z1514,Z2343,Z3322⟩,⟨Z906,Z1653,Z2465,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨(R u12 Z463 12),Z4135,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u15 Z740 15),Z1537,Z2366,Z3446⟩,⟨Z943,Z1729,Z2551,Z3854⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4048,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u120 Z2841 120)⟩,⟨⟨Z502,Z4161,Z502,Z502⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3168⟩,⟨(R u12 Z789 12),Z1557,Z2385,Z3546⟩,⟨Z993,Z1785,Z2600,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R (R u100 Z1868 100) u108 108),(R u60 Z2656 60)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1199,Z2046,(R u57 Z2927 57)⟩,⟨Z650,(R u85 Z1493 85),(R u101 Z2320 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1627 u28 28) u160 160),Z2420,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨(R Z692 u142 142),Z1518,Z2347,Z3328⟩,⟨Z923,(R Z1657 u128 128),(R (R Z2484 u108 108) u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1102 u150 150),(R u101 Z1935 101),Z2796⟩,⟨⟨(R u12 Z471 12),Z4141,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2161,(R u57 Z3117 57)⟩,⟨(R (R u15 (R Z749 u11 11) 15) u143 143),Z1541,Z2370,Z3493⟩,⟨(R u27 Z954 27),(R Z1735 u36 36),(R (R Z2563 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4068,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1141 21),(R u37 Z1974 37),Z2851⟩,⟨(R Z506 u76 76),Z1431,(R Z2218 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z793,(R u15 Z1561 15),(R u15 Z2389 15),Z3599⟩,⟨Z1002,(R u100 Z1797 100),(R (R Z2615 u59 59) u179 179),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u37 Z1874 37),(R u100 Z2676 100)⟩,⟨⟨Z359,Z4092,Z359,Z359⟩,Z1213,(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1503,Z2330,(R Z3260 u128 128)⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u121 Z2978 121)⟩,⟨Z703,Z1524,Z2353,Z3375⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),Z2488,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),Z2823⟩,⟨⟨(R u12 Z475 12),Z4147,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1328,(R Z2167 u108 108),(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),Z1545,Z2374,Z3505⟩,⟨Z969,(R u100 Z1753 100),Z2579,Z3903⟩⟩,⟨⟨⟨Z247,Z4072,Z247,Z247⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2222,Z3204⟩,⟨Z797,(R u27 Z1566 27),Z2394,Z3613⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1801 100),(R (R Z2619 u59 59) u179 179),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u100 Z2683 100)⟩,⟨⟨(R Z376 u136 136),Z4100,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z2935 121)⟩,⟨Z671,Z1510,Z2339,Z3317⟩,⟨Z899,Z1638,(R (R Z2457 u44 44) u176 176),Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2124,(R u121 Z2982 121)⟩,⟨Z721,Z1530,Z2359,Z3413⟩,⟨Z933,(R u101 (R u65 Z1698 65) 101),Z2537,Z3821⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4042,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1112 85),Z1958,(R u120 Z2837 120)⟩,⟨⟨Z484,Z4153,Z484,Z484⟩,Z1337,Z2181,(R u121 Z3150 121)⟩,⟨(R u15 Z785 15),Z1551,Z2379,Z3522⟩,⟨(R Z988 u91 91),Z1763,Z2591,Z3908⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u120 Z2908 120)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R u21 Z1455 21),(R u37 Z2287 37),(R Z3208 u128 128)⟩,⟨Z823,(R u27 (R u15 Z1572 15) 27),(R u15 Z2400 15),Z3639⟩,⟨Z1018,(R u100 Z1845 100),Z2642,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
