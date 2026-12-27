import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2691525 : Store4 := (node (node (node (node (node (lf 155653) (lf 516155) (lf 1126035161941164210) (lf 155653)) (node (lf 15944596496403) (lf 6376005711) (lf 3514795) (lf 15944596496403)) (node (lf 10478164998020038557708) (lf 9224371956933029675162) (lf 3252619) (lf 10478164998020038557708)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 1884262) (lf 16040452263))) (node (node (lf 1105927) (lf 13758931077) (lf 8389615675) (lf 1105927)) (node (lf 117108257235091) (lf 6510223377) (lf 3309867) (lf 117108257235091)) (node (lf 55528894275589) (lf 123709890977949) (lf 3408255) (lf 55528894275589)) (node (lf 12148170899) (lf 1108016365720846502) (lf 125359358771296) (lf 12148170899))) (node (node (lf 22541666164741) (lf 127008023109831) (lf 1153060609606910172) (lf 22541666164741)) (node (lf 1237015) (lf 14698569875) (lf 3227973) (lf 1237015)) (node (lf 1384489) (lf 69825498701915) (lf 136349643374616) (lf 1384489)) (node (lf 846777897163456660) (lf 139104127590573) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 113809185431687) (lf 1794255) (lf 141304359002337) (lf 113809185431687)) (node (lf 101715094462601) (lf 1540282755446358038) (lf 3490135) (lf 101715094462601)) (node (lf 7315267629) (lf 140202833862871) (lf 123156577386536) (lf 7315267629)) (node (lf 8389107757) (lf 7449747505) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 9798992004) (lf 1040447) (lf 17114783975) (lf 9798992004)) (node (lf 46732801122323) (lf 7449862223) (lf 3293449) (lf 46732801122323)) (node (lf 8117414155484147122316) (lf 68725718605909) (lf 3449251) (lf 8117414155484147122316)) (node (lf 401455) (lf 15436906723) (lf 117661971955796) (lf 401455))) (node (node (lf 4764917767) (lf 125908377247941) (lf 16980599003) (lf 4764917767)) (node (lf 86321931657349) (lf 15101206673) (lf 3424565) (lf 86321931657349)) (node (lf 125906229469349) (lf 123709890928845) (lf 85771570872336) (lf 125906229469349)) (node (lf 1387141674136125476) (lf 843877) (lf 136354743648356) (lf 1387141674136125476))) (node (node (lf 11342520455) (lf 13356277897) (lf 2089087) (lf 11342520455)) (node (lf 5838675991) (lf 1531270608053633044) (lf 3162443) (lf 5838675991)) (node (lf 792726454291169416) (lf 6510338135) (lf 98966515908636) (lf 792726454291169416)) (node (lf 136901614182553) (lf 138554371571884) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 6493974569610265067656) (lf 6241755205) (lf 141304291885280) (lf 6493974569610265067656)) (node (lf 828746454143238280) (lf 1108007568553951430) (lf 3318163) (lf 828746454143238280)) (node (lf 11879686285) (lf 1144036915530088654) (lf 139649252048936) (lf 11879686285)) (node (lf 139100906021045) (lf 1007699) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 4630814725) (lf 175926021685296) (lf 3080313) (lf 4630814725)) (node (lf 29138736029701) (lf 14966972615) (lf 3490073) (lf 29138736029701)) (node (lf 1288081174635429902) (lf 68725987057741) (lf 3375485) (lf 1288081174635429902)) (node (lf 401425) (lf 129757741859012) (lf 138552693194836) (lf 401425))) (node (node (lf 10134610055) (lf 56630687948871) (lf 2072701) (lf 10134610055)) (node (lf 117108257235077) (lf 6107603027) (lf 3375425) (lf 117108257235077)) (node (lf 810742502202318980) (lf 139103322218653) (lf 117657408552976) (lf 810742502202318980)) (node (lf 101716973740181) (lf 827433) (lf 138553901154406) (lf 101716973740181))) (node (node (lf 10268778629) (lf 114362498449544) (lf 1720444884026638398) (lf 10268778629)) (node (lf 118207768879239) (lf 121510330671253) (lf 3342667) (lf 118207768879239)) (node (lf 385069) (lf 69825364451415) (lf 123155772080156) (lf 385069)) (node (lf 12685107355) (lf 8523735087) (lf 12685107355) (lf 12685107355))) (node (node (lf 5570224147) (lf 14832771277) (lf 3187075) (lf 5570224147)) (node (lf 6107144219) (lf 1108007568553853078) (lf 3490145) (lf 6107144219)) (node (lf 15906349229) (lf 193520556818524) (lf 126455917625396) (lf 15906349229)) (node (lf 139100905971869) (lf 2023651) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 13221601413) (lf 55531042021381) (lf 17181909176) (lf 13221601413)) (node (lf 46732801187861) (lf 8781650092566125265038) (lf 3359007) (lf 46732801187861)) (node (lf 123705863905425) (lf 105181121531399715726917660) (lf 3506557) (lf 123705863905425)) (node (lf 1466419) (lf 1892455) (lf 126458199326806) (lf 1466419))) (node (node (lf 13356032135) (lf 13893165191) (lf 1711436585126035516) (lf 13356032135)) (node (lf 117110136348821) (lf 14698586323) (lf 3506497) (lf 117110136348821)) (node (lf 127004935774343) (lf 139103053652125) (lf 116558433779736) (lf 127004935774343)) (node (lf 846777897163571364) (lf 8389501005) (lf 139654889193596) (lf 846777897163571364))) (node (node (lf 11342651529) (lf 745551) (lf 9445881521099734106302) (lf 11342651529)) (node (lf 153933305790484) (lf 990909030104334484) (lf 3490133) (lf 153933305790484)) (node (lf 1532079) (lf 8523604055) (lf 138548935098396) (lf 1532079)) (node (lf 8389107771) (lf 139654017630382) (lf 8389107771) (lf 8389107771))) (node (node (lf 14161191059) (lf 13758931085) (lf 3326211) (lf 14161191059)) (node (lf 102265051635858) (lf 14967087323) (lf 3285391) (lf 102265051635858)) (node (lf 11879702695) (lf 141302345474209) (lf 1736788) (lf 11879702695)) (node (lf 1135011022429913244) (lf 2056371) (lf 1135011022429913244) (lf 1135011022429913244))))) (node (node (node (node (lf 141838207991812) (lf 8523341883) (lf 17114800375) (lf 141838207991812)) (node (lf 29138736029715) (lf 7449747535) (lf 3547567) (lf 29138736029715)) (node (lf 88521223397525) (lf 1810525) (lf 3375481) (lf 88521223397525)) (node (lf 16040583343) (lf 1153045214564843680) (lf 2031736) (lf 16040583343))) (node (node (lf 1543577607) (lf 15369674949) (lf 8523833435) (lf 1543577607)) (node (lf 99516339626131) (lf 15101206735) (lf 3326251) (lf 99516339626131)) (node (lf 10773348923201055662084) (lf 139103053766869) (lf 3441023) (lf 10773348923201055662084)) (node (lf 12550824083) (lf 1071983720075411622) (lf 126458870415456) (lf 12550824083))) (node (node (lf 9740061023700435124228) (lf 127008023044231) (lf 1153060609606910140) (lf 9740061023700435124228)) (node (lf 1677910035) (lf 1744981) (lf 3227975) (lf 1677910035)) (node (lf 101716168335525) (lf 6510338139) (lf 138548666662936) (lf 101716168335525)) (node (lf 101716973658265) (lf 130307497500845) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 113261375774854) (lf 14631420108) (lf 141304358969569) (lf 113261375774854)) (node (lf 101715631349909) (lf 1540278906820018198) (lf 3178845) (lf 101715631349909)) (node (lf 4094009381) (lf 140202833862863) (lf 125355600674856) (lf 4094009381)) (node (lf 8389107741) (lf 892977) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1409359877) (lf 17047216314) (lf 17114783959) (lf 1409359877)) (node (lf 15944596496389) (lf 14027448519) (lf 3375385) (lf 15944596496389)) (node (lf 8117414157133615890572) (lf 53332555767885) (lf 3506553) (lf 8117414157133615890572)) (node (lf 401453) (lf 1876069) (lf 123159530176596) (lf 401453))) (node (node (lf 10134560903) (lf 125908377182341) (lf 17114816731) (lf 10134560903)) (node (lf 99516339658901) (lf 1008921229322190992) (lf 3506485) (lf 99516339658901)) (node (lf 125905424130181) (lf 139103322218709) (lf 92368640737296) (lf 125905424130181)) (node (lf 1387141674136125460) (lf 991335) (lf 138553766936676) (lf 1387141674136125460))) (node (node (lf 84122371432581) (lf 14027382921) (lf 1720444884832075870) (lf 84122371432581)) (node (lf 47830433718279) (lf 12544200348022960848916) (lf 3244363) (lf 47830433718279)) (node (lf 828755251310133384) (lf 69825498701903) (lf 1277980) (lf 828755251310133384)) (node (lf 101716906541208) (lf 1957999) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 7674566190327676371080) (lf 5167947789) (lf 141304291852512) (lf 7674566190327676371080)) (node (lf 828750302635278472) (lf 999917328870719638) (lf 3375457) (lf 828750302635278472)) (node (lf 15906250925) (lf 1843297) (lf 1474612) (lf 15906250925)) (node (lf 139100906021021) (lf 1007667) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 10000343173) (lf 21475344432) (lf 17181909238) (lf 10000343173)) (node (lf 46730922074117) (lf 16040714439) (lf 3522841) (lf 46730922074117)) (node (lf 88521223381137) (lf 68725987057693) (lf 3391869) (lf 88521223381137)) (node (lf 97318524493969) (lf 129757741858980) (lf 139652204838996) (lf 97318524493969))) (node (node (lf 13355835527) (lf 1468229558850871302) (lf 1711436586065690716) (lf 13355835527)) (node (lf 117110136316053) (lf 5704933395) (lf 3408193) (lf 117110136316053)) (node (lf 1026915284316102788) (lf 139103053717709) (lf 126453501706256) (lf 1026915284316102788)) (node (lf 99517816152213) (lf 991273) (lf 139653412798566) (lf 99517816152213))) (node (node (lf 11342520453) (lf 13289160840) (lf 141304358985951) (lf 11342520453)) (node (lf 83573018345606) (lf 120960574963908) (lf 3375445) (lf 83573018345606)) (node (lf 163831125229612) (lf 6376087639) (lf 125354795368476) (lf 163831125229612)) (node (lf 9224227824150620029082) (lf 140203773452495) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 10134659219) (lf 15906513101) (lf 3227907) (lf 10134659219)) (node (lf 10404369013426366930962) (lf 1794139) (lf 3514795) (lf 10404369013426366930962)) (node (lf 15906218125) (lf 1585320401457348688) (lf 136351522422836) (lf 15906218125)) (node (lf 139100905906333) (lf 2023635) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 11074183301) (lf 1459221259950268420) (lf 2056315) (lf 11074183301)) (node (lf 46732801122309) (lf 1712209) (lf 3178789) (lf 46732801122309)) (node (lf 88521156264080) (lf 105181121517887267174711324) (lf 3539325) (lf 88521156264080)) (node (lf 3959857203) (lf 127008828350631) (lf 136353804124246) (lf 3959857203))) (node (node (lf 1122313) (lf 15503909063) (lf 141304224768237) (lf 1122313)) (node (lf 117110136283269) (lf 14295916691) (lf 3522881) (lf 117110136283269)) (node (lf 127005338427527) (lf 9298167940976811278492) (lf 117657945423896) (lf 127005338427527)) (node (lf 846777897163571348) (lf 8389500973) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 1155085) (lf 181425459019852) (lf 9445881521099733975230) (lf 1155085)) (node (lf 1261021641035644936) (lf 120960574849172) (lf 3539285) (lf 1261021641035644936)) (node (lf 12483674284) (lf 123710025195735) (lf 139648446742556) (lf 12483674284)) (node (lf 4094074925) (lf 131407076245678) (lf 4094074925) (lf 4094074925))) (node (node (lf 10403111059) (lf 15906611405) (lf 3350935) (lf 10403111059)) (node (lf 1286173) (lf 16846135515) (lf 3457393) (lf 1286173)) (node (lf 16040468655) (lf 1153045214564942032) (lf 1753174) (lf 16040468655)) (node (lf 1135011022429847708) (lf 1859795) (lf 1135011022429847708) (lf 1135011022429847708))))) (node (node (node (node (lf 1106053) (lf 516143) (lf 16712130791) (lf 1106053)) (node (lf 46730922074131) (lf 6375989319) (lf 3383707) (lf 46730922074131)) (node (lf 103914654638235) (lf 53332555817045) (lf 3408249) (lf 103914654638235)) (node (lf 1450033) (lf 1153045214430625952) (lf 2064508) (lf 1450033))) (node (node (lf 4764803079) (lf 14295801989) (lf 8523833403) (lf 4764803079)) (node (lf 117108525670547) (lf 15101206733) (lf 3375413) (lf 117108525670547)) (node (lf 125905692598437) (lf 121510733455517) (lf 3506559) (lf 125905692598437)) (node (lf 102266662445202) (lf 1108012517094375590) (lf 136354475212896) (lf 102266662445202))) (node (node (lf 92919001325703) (lf 1035945575865442438) (lf 1153060609606779068) (lf 92919001325703)) (node (lf 47830433718291) (lf 1531274456545771588) (lf 3293511) (lf 47830433718291)) (node (lf 101716168335497) (lf 53332690001999) (lf 139648178307096) (lf 101716168335497)) (node (lf 136901614280873) (lf 139104127393965) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 44533509398537) (lf 6241787981) (lf 141304224751841) (lf 44533509398537)) (node (lf 720660063086346376) (lf 1540282755446259734) (lf 3277149) (lf 720660063086346376)) (node (lf 7315365933) (lf 140202699612375) (lf 126455112319016) (lf 7315365933)) (node (lf 68723570810909) (lf 663601) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 2483101701) (lf 17047216302) (lf 16577781975) (lf 2483101701)) (node (lf 29139004497941) (lf 14966989007) (lf 3408153) (lf 29139004497941)) (node (lf 6375858203) (lf 68725987057749) (lf 3539321) (lf 6375858203)) (node (lf 3288670225) (lf 6778560549) (lf 126458065109076) (lf 3288670225))) (node (node (lf 11208302727) (lf 1026937276964839556) (lf 16846119099) (lf 11208302727)) (node (lf 117108525703317) (lf 1728595) (lf 3522869) (lf 117108525703317)) (node (lf 125906229502117) (lf 123709890928797) (lf 1179664) (lf 125906229502117)) (node (lf 1387137825643986964) (lf 843817) (lf 139653278580836) (lf 1387137825643986964))) (node (node (lf 9731907717) (lf 13960265924) (lf 1720444884832075838) (lf 9731907717)) (node (lf 5838659591) (lf 1531274456545656852) (lf 3260747) (lf 5838659591)) (node (lf 828759099802173576) (lf 6510338127) (lf 116558702215196) (lf 828759099802173576)) (node (lf 4228358203) (lf 8523735143) (lf 4228358203) (lf 4228358203))) (node (node (lf 7674638247921714299016) (lf 7315628109) (lf 141304157634784) (lf 7674638247921714299016)) (node (lf 828750302635262088) (lf 1108007568553951382) (lf 3408225) (lf 828750302635262088)) (node (lf 12684992677) (lf 53332690051153) (lf 116560312827956) (lf 12684992677)) (node (lf 103915996946589) (lf 679987) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 11074084997) (lf 21475328048) (lf 140754200477880) (lf 11074084997)) (node (lf 46732801155093) (lf 13893165199) (lf 3326235) (lf 46732801155093)) (node (lf 123705863938201) (lf 68725718556749) (lf 3416479) (lf 123705863938201)) (node (lf 97318390276241) (lf 125909249589412) (lf 123159664394326) (lf 97318390276241))) (node (node (lf 11208417415) (lf 14430101703) (lf 1711436586065690684) (lf 11208417415)) (node (lf 99516339626117) (lf 6107619411) (lf 3440961) (lf 99516339626117)) (node (lf 96218610196615) (lf 121510330736797) (lf 92369177608216) (lf 96218610196615)) (node (lf 103916265447589) (lf 1941613) (lf 138555109113976) (lf 103916265447589))) (node (node (lf 10268844169) (lf 13960265864) (lf 141304358887647) (lf 10268844169)) (node (lf 1253401) (lf 120960574963860) (lf 3391829) (lf 1253401)) (node (lf 1433773) (lf 69825364418639) (lf 126454307012636) (lf 1433773)) (node (lf 1548349) (lf 140203773452463) (lf 1548349) (lf 1548349))) (node (node (lf 10403094675) (lf 14832738501) (lf 3252619) (lf 10403094675)) (node (lf 102814874558611) (lf 6376104027) (lf 3539297) (lf 102814874558611)) (node (lf 4228259887) (lf 193520556818512) (lf 138550545711156) (lf 4228259887)) (node (lf 851282596235411612) (lf 2023603) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 13221666949) (lf 14295867589) (lf 8523849851) (lf 13221666949)) (node (lf 86321931657363) (lf 6510223439) (lf 3162411) (lf 86321931657363)) (node (lf 1351717) (lf 123709890978005) (lf 3359103) (lf 1351717)) (node (lf 3557187603) (lf 131407143297191) (lf 138552827412566) (lf 3557187603))) (node (node (lf 13745036271623) (lf 14430036103) (lf 141304224768221) (lf 13745036271623)) (node (lf 6641530511650192507012) (lf 14698602707) (lf 3547567) (lf 6641530511650192507012)) (node (lf 95668787273862) (lf 1826911) (lf 125354526933016) (lf 95668787273862)) (node (lf 828761849185206420) (lf 13429788191944442740780) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 918828891648401540) (lf 1695949) (lf 9408965512754617893054) (lf 918828891648401540)) (node (lf 153933305790472) (lf 1761367) (lf 3359063) (lf 153933305790472)) (node (lf 3288703013) (lf 140202833862875) (lf 1376296) (lf 3288703013)) (node (lf 4094074909) (lf 139654017433774) (lf 4094074909) (lf 4094074909))) (node (node (lf 12013723795) (lf 15906480269) (lf 3416479) (lf 12013723795)) (node (lf 51129237069845) (lf 14832853147) (lf 3482023) (lf 51129237069845)) (node (lf 12819226791) (lf 1013431976714698912) (lf 1835104) (lf 12819226791)) (node (lf 1135011022027194524) (lf 1859763) (lf 1135011022027194524) (lf 1135011022027194524))))) (node (node (node (node (lf 1204359) (lf 8523341871) (lf 16712130775) (lf 1204359)) (node (lf 29139004465171) (lf 7449731143) (lf 3178761) (lf 29139004465171)) (node (lf 8117288054694580748428) (lf 68725987057755) (lf 3424633) (lf 8117288054694580748428)) (node (lf 3288719377) (lf 15504023779) (lf 2080894) (lf 3288719377))) (node (node (lf 1543626759) (lf 15369543813) (lf 17114833147) (lf 1543626759)) (node (lf 117110136283283) (lf 14027432081) (lf 3391797) (lf 117110136283283)) (node (lf 99517145063557) (lf 139103053766813) (lf 3539327) (lf 99517145063557)) (node (lf 1482805) (lf 1108016365720617126) (lf 126459138850916) (lf 1482805))) (node (node (lf 10268778631) (lf 14027382981) (lf 1139548160517701820) (lf 10268778631)) (node (lf 1677910023) (lf 1531274456545771540) (lf 3342663) (lf 1677910023)) (node (lf 101716168319113) (lf 69825498701911) (lf 92369446043676) (lf 101716168319113)) (node (lf 136901614280857) (lf 130307430383788) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 114910844690577) (lf 7315529805) (lf 141304291885304) (lf 114910844690577)) (node (lf 828750302635278484) (lf 135804653068439) (lf 3293533) (lf 828750302635278484)) (node (lf 11879686309) (lf 140202699579599) (lf 138549740404776) (lf 11879686309)) (node (lf 103916399665309) (lf 1657385143260282928) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 4630585349) (lf 21475344444) (lf 2039929) (lf 4630585349)) (node (lf 46731190542357) (lf 16040730831) (lf 3424537) (lf 46731190542357)) (node (lf 1288081174635429910) (lf 53332555767837) (lf 3187075) (lf 1288081174635429910)) (node (lf 401449) (lf 130307497435301) (lf 136353669906516) (lf 401449))) (node (node (lf 13355786375) (lf 1630279) (lf 1144052860663316666) (lf 13355786375)) (node (lf 99516071190661) (lf 5839167571) (lf 3350935) (lf 99516071190661)) (node (lf 125906229436549) (lf 123709890863261) (lf 116557896908816) (lf 125906229436549)) (node (lf 1387141674136010772) (lf 991333) (lf 136354877866086) (lf 1387141674136010772))) (node (node (lf 92919001325701) (lf 114362498449544) (lf 1720444884831944766) (lf 92919001325701)) (node (lf 118207768879251) (lf 121510330785989) (lf 3293515) (lf 118207768879251)) (node (lf 828759099802157192) (lf 8523620447) (lf 117658213859356) (lf 828759099802157192)) (node (lf 12819341499) (lf 8523735119) (lf 12819341499) (lf 12819341499))) (node (node (lf 7674638256168252850312) (lf 14027432133) (lf 3162371) (lf 7674638256168252850312)) (node (lf 3959660571) (lf 1108003719927611542) (lf 3440993) (lf 3959660571)) (node (lf 15906218149) (lf 1585320401457348688) (lf 125356405981236) (lf 15906218149)) (node (lf 139100905971885) (lf 2056439) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 16712122552) (lf 13221568645)) (node (lf 29139004465157) (lf 16040845519) (lf 3490077) (lf 29139004465157)) (node (lf 123705863938193) (lf 68725718556701) (lf 3441021) (lf 123705863938193)) (node (lf 97318457409680) (lf 129757741613220) (lf 125358687682646) (lf 97318457409680))) (node (node (lf 13355901063) (lf 15503843527) (lf 1711436586065559612) (lf 13355901063)) (node (lf 117108525670533) (lf 14430150867) (lf 3473729) (lf 117108525670533)) (node (lf 127005338443943) (lf 139103053717661) (lf 1245208) (lf 127005338443943)) (node (lf 101716973625493) (lf 8389501029) (lf 139654620758136) (lf 101716973625493))) (node (node (lf 11342585993) (lf 13960249480) (lf 9445881521099734106334) (lf 11342585993)) (node (lf 1261021641035644936) (lf 117112082825364) (lf 3424597) (lf 1261021641035644936)) (node (lf 1532077) (lf 6376054863) (lf 136349911810076) (lf 1532077)) (node (lf 4094124085) (lf 139654017630414) (lf 4094124085) (lf 4094124085))) (node (node (lf 12013707411) (lf 15906480325) (lf 3293443) (lf 12013707411)) (node (lf 120407060603027) (lf 6241869907) (lf 3309933) (lf 120407060603027)) (node (lf 7449485359) (lf 193520556802128) (lf 139650057355316) (lf 7449485359)) (node (lf 1135011022429913260) (lf 2056403) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 13221798021) (lf 15369609413) (lf 8389615707) (lf 13221798021)) (node (lf 99516071190675) (lf 6510223437) (lf 3244331) (lf 99516071190675)) (node (lf 55528894341157) (lf 139103322218715) (lf 3383707) (lf 55528894341157)) (node (lf 12550840499) (lf 1108016365720846534) (lf 139652339056726) (lf 12550840499))) (node (node (lf 22541666164743) (lf 15503777927) (lf 141304224653533) (lf 22541666164743)) (node (lf 7822230220957683957892) (lf 14430134419) (lf 3178821) (lf 7822230220957683957892)) (node (lf 126455515504774) (lf 53332690034775) (lf 126454038577176) (lf 126455515504774)) (node (lf 846776247694688404) (lf 139104127590605) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 918828892453707908) (lf 1794253) (lf 141304359002361) (lf 918828892453707908)) (node (lf 153933305774088) (lf 1540282755446358086) (lf 3424599) (lf 153933305774088)) (node (lf 4094042157) (lf 123710025162959) (lf 116559507521576) (lf 4094042157)) (node (lf 8389107765) (lf 909421) (lf 8389107765) (lf 8389107765))) (node (node (lf 1220629) (lf 5436465223) (lf 3449251) (lf 1220629)) (node (lf 10478164998020038606868) (lf 16846151899) (lf 3539313) (lf 10478164998020038606868)) (node (lf 11745419407) (lf 1153045214564941984) (lf 1867876) (lf 11745419407)) (node (lf 1564735) (lf 1728691) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba2ddc3ab0b01 0x702277c48f0a12 0x113a05ac0b5024e 0xabc17045bd883a) (w 0x17061f4844e8b7f 0x170e02380510011 0xb9202ec27900b9 0x2540d542798692)) (q (w 0x102c1b382e88b8b 0x172628f84dc8b8f 0x13b42e5c5150a25 0x173e1e6844c8b9b) (w 0x98c02f806100d9 0x40c03a80f880c3 0x17462e4848a8207 0x222e9c3ed05c1))) (q (q (w 0xb5400e85d5814a 0xfdc16a45d785a6 0x109c22045d98882 0x177615782c68bb7) (w 0x14442efc51f0a39 0xd6421b844f0a23 0xfcc17845e1883a 0xd7c11a82eb85d6)) (q (w 0x2ec11282d685e3 0x179604681aa8bc7 0x9e22f3c3ed03ba 0x117c2ed42798192) (w 0x17a60e284168bb7 0x10622f5c0b305a9 0x17ae2f5858f038e 0x11942f6c1c90831)))) (q (q (q (w 0x137428f84d28bdf 0x17ce28a84b28be3 0x13aa2fac4270889 0x17e628e85f78a3e) (w 0x118c20c45fb86ea 0x101422f84128bfb 0x180628484a88bff 0x13b426ac51509a9)) (q (w 0x17de2fb84dc8c07 0x13c2302c23b0749 0x182625c860789e6 0xdca305c5f3094d) (w 0x8ec177460d89da 0x184628484d68c1f 0xb4a309c3e90895 0x8f41754615843a))) (q (q (w 0x186628f84b08c2f 0xb6a30dc4610be9 0x120424b461d843a 0x1044240850a8c3f) (w 0x13a426744f189e2 0x18860a9825b0942 0x22311c1a10375 0x8f40044625814e)) (q (w 0x54c23d84a28c4f 0x18a620384168947 0x18ae25385150a09 0xb52316c2b705a9) (w 0xcd4131462f866e 0x70c2ae4631864a 0x9bc12a46338ad6 0x1454253463584a6))))) (q (q (q (q (w 0x18de27984aa8a2b 0x87419a80a505b5 0x14f61d7853c8c73 0x84c30cc6190a39) (w 0x18f627984d88c77 0x18fe201845f0829 0x141a20ac1c50829 0x1412320c4b50a12)) (q (w 0xabc20882c909aa 0x185e1ad86168c87 0xc02322c423089d 0xfb416446478852) (w 0x128625081528c93 0xc02325c1390299 0x40207bc2c101ee 0x180428b464d8626))) (q (q (w 0x79421b81ab0c03 0x175a327c08d0626 0x142428b45d78c62 0x189605d86248ca3) (w 0x6fa329c313086d 0x9c40fd8257002a 0x2410e82db0666 0xffc15c82bb04c6)) (q (w 0x195617d8400802b 0x87400482630342 0x5416b82d5044a 0x2dc16d40158c4a) (w 0x98c0048335043a 0x195e2eb82b90576 0x98c30ec3350c39 0x9c416d46598572)))) (q (q (q (w 0x98c2e1821d04ae 0x11a232dc2b90576 0xbe419182fb08ba 0xb5c16a821d04c6) (w 0x284004465b8cb6 0x10ba32dc65b0162 0x10be0ac82ff08a6 0x14dc229c1c70ad5)) (q (w 0x17ce2f985128cbb 0x64410a465f841e 0x198e05480ec8cc3 0xe7401c82370cb5) (w 0x199611183948cb7 0x1002333c2b904c5 0x2e432c442d885a 0x5540ac80150bae))) (q (q (w 0x5620b81c5027a 0x137a2ebc34706e1 0x196629184df8a12 0x115a334c2090425) (w 0x1404239466b884e 0x19be001849f0cdb 0xe441ca816f0791 0x5ac0b7814e8ce3)) (q (w 0x7bc0ad46738792 0x19b426541e983d2 0x10da336c25b0006 0x140426546758b9a) (w 0x19e61a382de8cef 0x56a33dc3bf0721 0x18a0f5c1eb03e6 0x11ec23c406382fe)))))) (q (q (q (q (q (w 0x7ce276837082ff 0xdc223cc4f309c1 0x1386186847b89d6 0x138424284dd05bd) (w 0x13861a4822f055e 0x24051c0a30c45 0x121423d4623816a 0x10a4200447b89ba)) (q (w 0x19fe20284128cfb 0x83a340c5cd06ed 0x10da341c3710c12 0x182c10746858cbe) (w 0x19d41b8460b8356 0x11ee23d82788ceb 0x10d2343c18f0425 0xeec21a46898be6))) (q (q (w 0x124e24184928d17 0xb1a346c23b0af5 0x145c26c843707d2 0x12a4255847f0902) (w 0x11d423980028953 0x11fc26b82c688e7 0x10dc0d5851707da 0x17c433c44758952)) (q (w 0x11d223fc2af058e 0x56a26bc09503be 0x120c25645f1826e 0x12b633781528907) (w 0x19be08e82170729 0x12a61f584a90355 0x135e26b81df012a 0x135a347c1a30801)))) (q (q (q (w 0x127c0a94691861a 0x132e265825a893f 0x79e0f681e702b5 0x13ea2f9c5f30871) (w 0x2540d644fb89fa 0x1a4e1e0839289fb 0xa34ac3eb089d 0x188a34bc47108de)) (q (w 0x32406c4623838a 0x12fc1d8821a8d33 0x314001846f08e2 0x364164803f0082) (w 0xabc24584d301be 0x11ea34dc30b012a 0x8bc186847b8692 0x1a7e1b584688d3b))) (q (q (w 0x7ce23e833d03e5 0x8ec2c2869d0af5 0x11fc2bd469d8a6e 0x167a23fc095045e) (w 0x117c117847f08f6 0x1a8622f858688ff 0x121c34d82a10085 0x3c001846f08e2)) (q (w 0xb241ba80c50196 0x134c27580d901be 0x19e426e84850916 0x8bc15786a1068e) (w 0x123a237c47f012a 0x36425a84718a12 0x11be237857a88ff 0x161c2ae82090d0d))))) (q (q (q (q (w 0x9e426e84850962 0x8bc2a581f10c46 0x117c237856b0072 0x11be29b823b0d3a) (w 0x8bc237830f08f5 0x11be11d857b0a6e 0x19e223dc42708b1 0x11bc209448f855e)) (q (w 0x134e2bc846f880a 0x98a284c3470d19 0x1004214843d0c2a 0x188e14d8256887b) (w 0xdd221ec6670879 0x12cc276821507c2 0x179c22584a708fa 0x137428e867907d2))) (q (q (w 0x87412b451d83ba 0xdd40cc829b087a 0x121425284eb0356 0x15ac0ee808d0a3a) (w 0x195c2bd822f0a96 0xe4202823b046e 0x83a0ccc5090736 0x5140cc443d8412)) (q (w 0x134c20284170396 0x19fc35085370cfe 0x101411b80148333 0x66400ac39b0072) (w 0x8ac1ca419989a6 0x11bc00a85788737 0x11f42898432802b 0x11be0ef84348867)))) (q (q (q (w 0x1a7a242c0390cad 0x10da284c1990892 0x144c28ec1ab07d6 0x83a2f3c47d094e) (w 0x11f40ff86578966 0x6ac20d84a708ba 0x7fe04681df0c9e 0xa6c02d806d0a59)) (q (w 0x193401d8065030a 0x125c06f821506ee 0x120424684b309da 0xc4c289851908fa) (w 0x7fc0f984a680b7 0xc4c04681df0356 0x10dc031805a80cb 0x234189806507d6))) (q (q (w 0x12142a5405b83be 0x16142c3823700b6 0x14dc1ce8039080a 0x16e28484d30332) (w 0x36424886370355 0xb942fb837480c7 0x5402d856a80cb 0x147200ac4050826)) (q (w 0x19a202dc5190956 0x123c26e851f0962 0x15740c7868d0af2 0xdac32d8587045e) (w 0x117c01c813d02fa 0x101420984170392 0x105a036c585002a 0x82422741858392))))))) (q (q (q (q (q (q (w 0x1364279805a8333 0x15ec270806c83e7 0x7de0e881f680db 0x7240ffc05901d9) (w 0x106e0be865a873b 0x4f222ec405082d 0x11740e485790836 0x541b58039080a)) (q (w 0x7f200ac23b00da 0x104a036c1f902ae 0x85200ac405002a 0x118c2be41f988fe) (w 0x7f600a867f0b0e 0x152a0ccc3590331 0xc5c2ee441b811e 0xfe40b381b888fb))) (q (q (w 0x112a0b3c16b0886 0xc5c163416b879a 0x3bc078862087f3 0x10141c383a481df) (w 0x110e1af82e881e3 0x11fe15e835b05d1 0xf72240c2bf05dd 0x14433144858526)) (q (w 0x125e1db8434891f 0x129e21b86510a0d 0xe92255c5c90a05 0x2cc16b44d3805e) (w 0x13761fe81b889b3 0xa270c4090749 0xd84175417f82fe 0xe1c20683a48a0f)))) (q (q (q (w 0x144e10485e08a13 0x11420fdc15903f5 0xf3410885198c32 0x18de11f82548bc3) (w 0x144e0f183170a25 0x84425dc4bd0975 0x196417042118a4e 0x12f620e83590332)) (q (w 0x4ca326c41d086d 0x2641fc41338446 0x193e1d685ae87f3 0x84a328c41d0331) (w 0x152a32dc4110c82 0x1302331c58503c6 0x130610d825b0cee 0x194632882090c75))) (q (q (w 0x104a00cc01900b9 0x124325405d880e 0x59e0f781668c97 0x54a001c4770005) (w 0x132412d4153893a 0x11de266825a83df 0x96a24ec4cf04b5 0x147c24c425b89a2)) (q (w 0x124627984908933 0x7ba0a9c50f02a5 0x140426141ef8a1e 0x11de27c84768987) (w 0x1312244c4e90911 0x13a427344c589d2 0xe27480028993 0x125224ec4e90939))))) (q (q (q (q (w 0x140304495895e 0x12be112800880c3 0x26418b81f307f1 0x7740ef855883e7) (w 0x6740cd84ac87f3 0x13361118256895b 0xc5c10a85e70965 0x1112267c09903ba)) (q (w 0xfdc268c3c702e2 0xb5416d84e784ee 0x6f2274c32b0bb2 0x8242c344f38342) (w 0x140609381bc89f3 0x15fa287c3af0add 0xebc2d5451f875e 0x77c0f185488ab3))) (q (q (w 0x134626884408adf 0x19b22d5c6410821 0x6aa158c2b30562 0xace28a84d50c92) (w 0x116a23ac4a908e9 0xd0432244a9884e 0xa7414f825a8c83 0x22e04580de8c8b)) (q (w 0x8521a1c34306e1 0xec42d4466d831e 0xd041b846778766 0xc141a14687860a) (w 0x21406180d88d1b 0x177c2e082c68d37 0xdc427684eb09aa 0x1a7e1b282628d3b)))) (q (q (q (w 0x18522e3c2350b8d 0x12ec33446a38666 0x1a961a7837509ea 0x372353c29f06ed) (w 0x125a354c03f018e 0x108421b4497883a 0x5d40bb84508843 0x103411d82e882ef)) (q (w 0x1ab60af84388d57 0x37a210c1d90841 0x1432357c0410126 0x20418d46b18926) (w 0x11dc23984e5010a 0x109422740818996 0x8ec1cf46b38406 0x1ade00f80088d6b))) (q (q (w 0x7660ec8201041d 0x1c60428071058d 0x183a356c1610d59 0x81410946b9856e) (w 0xb5c13a833a8d77 0x1afe25d820e8d7b 0x1b0623884b5041d 0x1aaa28cc5190425)) (q (w 0x8ec12a46ab856e 0x197e32f864c8d87 0x1aa434d86af08e5 0x1abe20e86748d53) (w 0x1a1618981e30d09 0x1272344c689041d 0xdc21a0c34b0682 0xc4c1b846098c12)))))) (q (q (q (q (q (w 0x1b1e18685848d8b 0x15fa364c23504c5 0x11541d346cb8762 0x169a22ac23b0d56) (w 0xadc2f146cd8762 0x88611082568d9f 0x17cc10a42a7854e 0x94a2f9c1e10776)) (q (w 0x4f2368c635045a 0x1b4e1d2839f0302 0x952026c04d054d 0x5c12642a7851a) (w 0x8b4126401784aa 0x1b5e05382d68dab 0x180e1b88603058d 0x93a36cc18307b5))) (q (q (w 0xafc00446db8056 0xdc42fc844a8dbb 0x1b7e116824e8bf3 0x1462370c41d0895) (w 0xf72371c34f0412 0x61c35d46e5851e 0x1aee2788370830f 0xba2373c34d06e9)) (q (w 0x7f41d046e986ca 0x7f62018449073e 0x8321c1c2a30705 0x3b2105c20b02b2) (w 0xb6a028c051015e 0xb4269420d8656 0x17362e6837289a7 0xb82375c3e905c1)))) (q (q (q (w 0x1bb61b885f78bee 0x3b2377c3af0ac5 0xd24376404b8096 0xd3c1e684508de3) (w 0xac07646f38412 0x89409946f581ce 0x1bde14d82508267 0x86e34b84bf0435)) (q (w 0xa8425fc6810871 0xe7c00a83a08d03 0x1be61a48374802b 0xe4237dc3870725) (w 0xadc17746fd870e 0x4ce09982da8dff 0x1c0620283870029 0xb4a381c2b705a5))) (q (q (w 0x1ab410a47058446 0x12ac20846ad83c2 0x1c1e1c384008957 0x1c26169801d05a9) (w 0x1ada385c4d50589 0x6ee0e081bb0342 0x1ade05b822505b5 0xe7a255c4ab05c5)) (q (w 0x1c3620483d3046e 0xa8c1be470f870e 0x103435a471186be 0x1c2c28246b5870e) (w 0x88c16b470b8822 0x1c560b781308e27 0x183a38bc05901d1 0x8ec129460f881a))))) (q (q (q (q (w 0x1c6e19b84468e33 0x199236ac0170da9 0x88c1cb471d870e 0x1c8620184128e3f) (w 0xa44177472388be 0x101c176472585da 0x1ca623284128e4f 0x1cae16a827505ad)) (q (w 0x18d235ec6bd05a9 0x118c209472d8476 0xca416d472f8806 0xba401b82ec8e63) (w 0x1cd613b83c68e67 0x1cde20382b70e65 0xe7c09d829707b9 0xaf4131413b874a))) (q (q (w 0x18d417782eb051a 0xb401a840704aa 0x141c09d82ea805b 0x101c12183a5006a) (w 0x115c36c845a8277 0x1b66111839088af 0x18ba39cc2b70d45 0xfc4332473b815a)) (q (w 0x1cfe11f82528e7b 0x8fc1c3813909c1 0x1d06285841089c3 0x2cc3a1c22305b5) (w 0xbc430b82628167 0x1d1615d82d48c2f 0xf222d5c5ab0429 0xaec389474782e6)))) (q (q (q (w 0x1d2e1c383948e93 0x952323c35b0c8d 0x784345474d80b2 0x1d3e0b883c88d17) (w 0xf9a3a8c1df0871 0xafc30744fb89f6 0x1b4c01683a48ea7 0x1142016c23b080e)) (q (w 0xe1c01645fb8bf6 0x1b4e111824c805b 0xbac023828d049d 0xd241b8475581a2) (w 0x1d6609c814a8eaf 0xbb23adc2230e05 0xfec1c8475d857a 0xe5438a83908ebf))) (q (q (w 0x2843a4471587f6 0x1d8e02380ea8ec3 0x1d961c3812b0729 0x6f23b3c05904ad) (w 0x1b723b4c129013e 0x103417582ed0486 0x1dae0bd83dc8dbb 0x1db6094819f0371)) (q (w 0x8b2255c2af0955 0x1ae2168c01d05a2 0x7c09846b9881a 0x22404d817e803f) (w 0xc7c15e86468edf 0x1dc615282628c8f 0x73c0ad47738546 0x1dd6222844102e2)))))))) (q (q (q (q (q (q (q (w 0x6c603b81b10349 0x1ba2256c4ad0355 0x194a374c40b057a 0x1852329c41d03ca) (w 0x9fc11946158652 0xc4c0f186748eef 0x1b0636080d88ceb 0x37a05dc0bb0a01)) (q (w 0x1d02280c4110d62 0x1422358c0d90922 0xd3c34e45098476 0x184e30982e08d3b) (w 0x1c4a3a0c4650831 0xfec3324779856e 0x177618685dc8ef7 0xe923bec22305b1))) (q (q (w 0x1e0609c877f847e 0xe423c1c27304ad 0xc2c353478584e6 0x39602c80e48f0f) (w 0xc6a3c4c28d0709 0x8bc129478b84ca 0x1e3e1b0837e8f1b 0x1d1a3a9c0cf0ea5)) (q (w 0x9d4168427d84fa 0xb4615b872684eb 0x1da200ac4050029 0x103422a47278386) (w 0x7ce0f281f288ab 0xe9a2f9c18b0be5 0x1c9a1d1c3a307e2 0x7436843a78342)))) (q (q (q (w 0x1cc240472784a6 0xc14185825a8903 0x1da609081ac8e8f 0x174606c85d10b7d) (w 0xb123c8c62505a9 0x5fc10d825b0612 0x12e057804a8f27 0x33e067809f01cd)) (q (w 0x39e1a783490b3d 0x10423c4c78906fd 0xe417544a7894e 0xbc1754795806a) (w 0x8ec23f47978056 0xd44225447f881a 0xd4c17044238846 0x131c119444b8192))) (q (q (w 0x17160cd85c48f33 0x1e6e26883c10881 0x37216cc3fb05b1 0x9941b8479d8192) (w 0x10142c0426586ea 0x182a3d0c4170f3f 0x1e8e104834f0d2a 0x5fa3d2c47709c9)) (q (w 0x21c0878111004e 0x442043c09701fa 0x1dbc079810f004e 0x138c043878b0112) (w 0xa0c12d81ef092a 0x12641b8837504ca 0x9e25c86070962 0x21e2cb871d0b31))))) (q (q (q (q (w 0x10943d18027041d 0x11442de8641089e 0x53a013c34f0412 0x1afc293409780b2) (w 0x121a013c209004e 0x1142079c0430d2e 0x10142d940fd86aa 0x5c4085410f8806)) (q (w 0x3242e8411182e6 0x5540ac81f482e3 0x4e412183a482e7 0x26428e41ef881a) (w 0x90e2e58515062e 0x109613d827306f9 0x113e11280b105b5 0x89416d8013049d))) (q (q (w 0xd6406482e0892b 0x132c26182328933 0x3ac03980ec8987 0x138e20e85ce81db) (w 0x116228ec3bb0c41 0x5fc3cc45278812 0xe4c00f83908b9f 0x7403a8008803f)) (q (w 0x1d601b8244803b 0x1a5e0eb81db0945 0x6e20f0c1e10c41 0x77c2d546bf87ea) (w 0x1e660c586208f17 0x138a304c6090429 0xc1c32247a38422 0x5fa3d3c37106ea)))) (q (q (q (w 0x5aa3d4c0c50196 0x85c32147ab883a 0xe0615483808f5b 0x80e10382030941) (w 0x1bda141c2830c41 0x26c23946f7842e 0x3f610180fc8f5f 0x11de23b84e50631)) (q (w 0x372272c77705bd 0x129a3d8c0cb007e 0x1d1a3d9c309083e 0x3c10d47b58f52) (w 0x1ee613f83748f6f 0x47e0ed811f035d 0x1eee1008205093d 0xb1c16482690435))) (q (q (w 0x1efe1e081308f7b 0x15ac3e0c0950a6d 0x1f161f581a88f87 0x1f1e0eb81db0941) (w 0x10da3e4c11503fd 0x1e3417147cb8f8a 0x70c0ff478d8182 0x1f3e094874a8f9b)) (q (w 0x1f4623081eb0be9 0x14da3e9c2a10a59 0x9cc128441b8836 0x1f5600887bc84a3) (w 0x46608a81190a51 0x156a294c15d0429 0x9fc12d47d7861e 0xdd434382650f52)))))) (q (q (q (q (q (w 0x5fa3ecc3470126 0x11323edc0850126 0x45407247dd87a2 0x6ac0b181228fbf) (w 0x2ac3e44123835a 0x16fc3ec82de8f93 0x1f6615784790c0e 0x11da25ec0c90979)) (q (w 0x117c2fa447784d2 0x1f8609286928beb 0x56a37bc22f0ded 0x7a43b684dd0d26) (w 0x13760a5814f02f2 0x702349c12900b2 0x95a3b6c0ab03ce 0xe409f422d845a))) (q (q (w 0x52c0de81790e4e 0x10141fa8059012e 0xa2c1164097830a 0x13fa116c6d104ba) (w 0x4a426e44ff8976 0x1b9412e86de89bb 0x8fc1d1817b0ed6 0x192e02481390c96)) (q (w 0x1056201845f0829 0xd1414e823100c9 0xe4c10f874e80cb 0xfc435f83950463) (w 0x147236fc129082e 0xcbc13143b98772 0x8bc16f43218642 0x95c1458244865f)))) (q (q (q (w 0x89c1cb424584a6 0x174c0d5451d8256 0x1d3e1f883948e4f 0x4fa3b5c34902e1) (w 0x13941b7417982f2 0x6540c9815a86df 0xb1c10c87b48327 0x3f20cac2af0592)) (q (w 0x11dc18c83cf0992 0xc661e8851881fb 0x17821e7c3310fa1 0xd640b844778322) (w 0xacc3ea81ae82e3 0x161a264c51509aa 0x19fc2c044e58e42 0x116414b84a88bc3))) (q (q (w 0xaa42964297884e 0x12a624181ae88b3 0x1882040c29d0101 0xe521e8c29d07a2) (w 0xe52390c3910f7e 0x131a3dac227025e 0xabc163836f0ede 0x131e1d986ee86df)) (q (w 0x15a22a3c3b30a8d 0xebc2d046ef8766 0x1dbe1ea83a08b43 0x1d923dfc3b30ac9) (w 0x6743de4765844e 0x1f461d585a68f7b 0x10240ad85f10edd 0x19ee10f867a8edf))))) (q (q (q (q (w 0x111a3eac6190d29 0x168a193c429064e 0xeb42d347e3875a 0x1f9e1e686e28fcb) (w 0x1f921edc3db08f5 0x1b2c2ae447b8762 0x104c1d6810e8d97 0xce4220410f8d42)) (q (w 0x1a842724339877e 0x43c39185688d43 0x15741d685e0821f 0x1f961d685808bc3) (w 0x160438083cb0dc5 0x16023f4c18f075a 0x1c061e583cd0e02 0x11942be87e90ab9))) (q (q (w 0x43e365810f0bc2 0xf6a2f0c27309a1 0x73c0fa4297852e 0xf6e2f08440839f) (w 0x160a220c1890f8d 0x1f5430545e1821e 0x1f260e187c88fab 0x1a4a15ac2b50895)) (q (w 0x1d0436f444b8386 0x386070878c8d27 0x28a158c2b10f25 0x943db46df83e2) (w 0x1a4e0e286928f1b 0x19fa121c1e50485 0x71c22e479388ca 0x15f43b58536838f)))) (q (q (q (w 0x18fc2c3476b8392 0x1194272463f8ed6 0x14da272c10f0c7e 0x1be231fc1c902e2) (w 0x181c16486790dee 0x148c29284d509be 0x1642c086f30a42 0x18fc157853708ba)) (q (w 0x18fc3a0857d02e2 0x192a087c4e5021e 0x2d4004804909ba 0x15fa05ac1f10dbe) (w 0x13763d081718752 0x151226fc1c90a6d 0x43c2c144e58e5e 0x148e0238254821f))) (q (q (w 0x83a1b1c3630705 0x17dc1ba43838faa 0x17de15782dd01ce 0x7f231fc18f0dc5) (w 0x152a0fec38707a6 0x43a1e9c56b0132 0x1f4c2fb464b8f86 0x117c2be83d30226)) (q (w 0x3a4060839d0bda 0x1fc2f081c900b2 0x192c2f7864b021e 0x4a40b843d38bc2) (w 0x7c405a81c10b02 0x43c03f82c30836 0x17841e98415038a 0x8b403a86d0816b))))))) (q (q (q (q (q (q (w 0x112c0748097024e 0xb740e281c700b2 0x43c03f85e10586 0x1d62c180b507a6) (w 0x25e0c581890945 0x1ee205ac3b30ac1 0xd1c33c850b0c0e 0xabc20885030b92)) (q (w 0xc2c18284c2821f 0xabc170802906de 0xabc1a38679021e 0x140c2e4850509aa) (w 0x43e208850b0c0e 0x774321866f035d 0x104428684830132 0x71e1d9855c8133))) (q (q (w 0x1d2116c23f0011 0x9fc0ca436f838e 0x37c33c83750f1a 0x124c26a85c90c0e) (w 0x140c28580c50616 0x1744301850d0a0a 0xd1c15784110c86 0x6561d787d0818b)) (q (w 0x1d213fc3af0aa5 0xeac2b843d38a3e 0x128e1d585a2882b 0x98c00482c10d1d) (w 0x1024386876f09c2 0x1d9433d8587084e 0xe1c3f08399021e 0x15f403a83d306de)))) (q (q (q (w 0x43e03a85bb0ad6 0xa410184c50465 0xd442df82df0d2a 0x186c2c380fd04b2) (w 0x6bc0d681d503b6 0xc0c134874b023a 0x10c432182c7042e 0x120c087836b055e)) (q (w 0x172428284d50a1a 0xe6420885030bbe 0x1d41e983870132 0xb8207ec7c10053) (w 0x161c3ef80c106b2 0x43c15780fd0a96 0xdbc20885030b92 0x1fc1e983870132))) (q (q (w 0xf3a014c0750052 0xa42a5876f02b2 0xe1c3f0810f0132 0x15ac03a83d306de) (w 0x1f3a014c0750b76 0xf4c01480750f5a 0x17c43bf409986de 0xfd40cf81a10012)) (q (w 0x106c0f881bf0eca 0x1fc1c387e10252 0xdbc1e980290132 0xa41e9836f0896) (w 0x9a014c0750b76 0x8241c1407583ba 0x80c18c84a08133 0x1ddc17b82de81fb))))) (q (q (q (q (w 0xb82087c4c5093a 0x127408782f70196 0x1c8400d820c821f 0x7c61c382230cca) (w 0x836191833304c5 0x8ce05282bb0c5d 0x3241ba84ef01b1 0x6c16d42598692)) (q (w 0x1ac200dc22b0736 0x1104109422b8192 0xbde10182df841e 0x6660cc83590dd5) (w 0x6ac0e6816301f9 0x17040d683e1021e 0x9941ba8371050e 0x184c17085d305ca))) (q (q (w 0x14542e485df09ea 0x364246848b0926 0x117c2c383470192 0x160c2b5857d0cfe) (w 0x1e4c2c140fd8732 0x62c10140fd81fa 0x854107810f02c7 0x143428184bb0b92)) (q (w 0xdd4132829d0822 0xe641a384f10bae 0xe1c095839a821f 0xcac198854c8317) (w 0x83c0b18214835b 0x58c0a887c682c7 0x8ac07e416385ee 0xaa412b40fd8a6e)))) (q (q (q (w 0x76c29481ae839b 0xcac3a184e88457 0xb6c27385d8850f 0x16aa17bc3370c5e) (w 0x8a413143198322 0x177c064819886a3 0x942e741998b92 0x8cc25782da86df)) (q (w 0x152c0b180030042 0x23403f81990962 0x8607e80830122 0x23401083370a95) (w 0x86014857901fa 0x15aa0ccc0290af1 0x118414340218042 0x161a143c55b0aa2))) (q (q (w 0x1d0c17b43838042 0x1fc1c18461066e 0x1f1c2d542f781fa 0xc0798191030e) (w 0xe208850d0976 0xb8c1e7c2ad0c5d 0x17240a08003004a 0x1eea1e9c4110a06)) (q (w 0x196c23983e183b6 0x15840c7803f0b56 0x20c04880dd07a6 0x1694208850d0926) (w 0x234010828705ee 0xa1e06480fd00fe 0x14bc19e81170701 0xf6012803d05ca)))))) (q (q (q (q (q (w 0x63c2d583e10cb5 0x1e7401e84730006 0x172428684930192 0x6b42c784110a06) (w 0x164c2a6858b08c2 0x2340108029050e 0xf607e80830122 0x1e7413c80250005)) (q (w 0x45e04685468007 0x172428684930005 0x45c0a084110a06 0x2342ab80830122) (w 0xb8c1a2836e8007 0xe6406e83cf05c2 0x140c2e4850d0926 0x24403f80c90822))) (q (q (w 0x3f401e80030106 0x9404040038b06 0x1d5c06e837504ca 0x3241a48279056a) (w 0x142c24985c90c0e 0x163c208850d0a06 0x24401484310006 0xe0a001c03d01fa)) (q (w 0x199a001c0030bfe 0xe1c3be867b0e1a 0x15b407e807f0a1e 0x15cc01085770052) (w 0x1c3c287403d8006 0xf4191833304c6 0x842bb80290ada 0x15da01ec0030ae6)))) (q (q (q (w 0xc01e80210bfe 0x8614e849c8007 0x14aa01ec0030a6d 0x98a040c18f0322) (w 0xb5206ec26f051e 0xae416940fd8142 0x1fc1e741178646 0x14542e48726835b)) (q (w 0x9be06c848d0916 0x98a13cc1dd0a95 0xfdc1694287877e 0x9be064826e85ef) (w 0x2f2199c2a306f5 0xa941bd436f80e6 0xe0e35184d08703 0x154156832f049d))) (q (q (w 0xbdc22242ad8d46 0x142c30383710606 0xbde1a382230822 0xcbe127823904c5) (w 0x15415681170012 0xa6c1118761089e 0x1561b883750606 0x2042e486070692)) (q (w 0x10442d585030a16 0x1592156c1d5098e 0xe821dfc03d0756 0x10241ea852702fa) (w 0x7a41d587bf070e 0x15a41568427077e 0x181c02a417d898e 0x140c28580810b92))))) (q (q (q (q (w 0x7541a384110b56 0xeac08787be80ab 0xecc0be80550a6a 0x83202ac1d5098e) (w 0x1efc22283870e1a 0x131c37783ab084e 0x131c02a82f700aa 0x1e9418d4055816a)) (q (w 0x43e02087a88103 0x1c82020c0410115 0x22e11180b3089e 0x113c38280b30e29) (w 0x142c30383710606 0x2ce26384110446 0x199c20081b30ef9 0x19ec1c8870d087e))) (q (q (w 0xe1c204871d007a 0x11ac3df8223084e 0x15420780b30756 0x2ce1a484c706d6) (w 0x19ea0bec2230ecd 0x20c0bf41b387f6 0xf429f40838122 0x88c11682528123)) (q (w 0x5fe0c580590ec2 0x8fc00482bb01f9 0xc0c02c844f04aa 0x2cc1ba83710536) (w 0xd24208850b0c0e 0x2461d580910b02 0x24406a80030b75 0x147c11187ce8007)))) (q (q (q (w 0xe05980030b76 0xa2c13181b30d45 0x1640be811704a6 0xeac2aa40918446) (w 0x5fc094803c8167 0xeac3df40fd8e3a 0x6ce3bd870482ff 0x124116c77304ad)) (q (w 0x45c15d812b0012 0x65411187050366 0x5fc1d585a30656 0xfcc3c0412b8006) (w 0x10fc02a41b387f6 0xe4401e81f10116 0x4ac07e83870446 0xc05a40558a3e))) (q (q (w 0xe28f812b01fa 0x243b9823f0499 0xcac0998117014e 0xf0402a812f0006) (w 0x1c74111839101fa 0xe095851f070e 0x1a2202ac36105d1 0x1142045c20903be)) (q (w 0x63c2ae40b58412 0xd341b940fd842a 0x4ce1da846e8257 0x2c4050813b0011) (w 0x1604181862d070e 0x1e8c32f857b0af2 0x15fc27c8651099e 0x118c2c3818f0762))))))))) (q (q (q (q (q (q (q (q (w 0x15742a585850afa 0x4ee22983f90392 0xfac0d4811d0e3d 0x172c21c8437076a) (w 0x15fc25985790a2a 0x63c1d880fd099e 0x15742a585850626 0x114c0e4813b07f2)) (q (w 0xe7c01c813c81fb 0xfc433841a98742 0x74408280f883e3 0xf6a03dc44500f6) (w 0xae418f84290e0a 0xf9a17bc58f055b 0x101c2bd431b89fe 0xebc2cb434d8826))) (q (q (w 0x11140ea8318877f 0x3a21e0c31f0852 0xe5408181f5036a 0x11141ed879b03a2) (w 0xbac1f882470496 0xaf4323807b05da 0x4541bd842904be 0x15ea03dc31f06fe)) (q (w 0xdfa03dc07b0052 0x3a61bd82a90236 0xdec15483ab0a65 0xaa41e0853108fe) (w 0x40e014831f06f6 0x191c22281050235 0x10a4154834d0b36 0xa418f837b06fe)))) (q (q (q (w 0x7d203dc07b0206 0x1114154811b0bd6 0x10a418f825f0f36 0x112c1d9855e8207) (w 0x414081811b03ea 0xab41bf830103a2 0x1e6c1ed807b0552 0xc7c222837b04be)) (q (w 0xc6429741038852 0xfcc20982f703aa 0xab421484450206 0x1ec18f837b0552) (w 0xfb40ce84c880f7 0xd7c11a82e88207 0x67600b8008820b 0x15ea02ac40b00a9))) (q (q (w 0x77c01341998332 0x7d60c787a2836b 0x4741f58133072d 0x4ce0ef81af0356) (w 0x1eba123c56f0c99 0x1cbc24240898112 0x92e20280f10742 0xf72156c40d0c09)) (q (w 0xbde1d2839f0302 0x1cca18fc3eb094d 0xd6c399434d86be 0xf061f482e2872f) (w 0x9341e7c7850ce1 0x2c605882d687a7 0x1e241c2835d0ee1 0x9ba1bfc46306fe))))) (q (q (q (q (w 0x8dc36a4385812a 0x120c2e587ca87b7 0x16e21f0c4f509da 0xdda1f3c029061a) (w 0xea42d643f58622 0x5541ee43f78eb6 0xbe414883508837 0x103415b86dd05de)) (q (w 0x103412084428523 0x5940b085aa8483 0x59615d86d682c3 0x41e08381f70215) (w 0x4ca085c35b0eb9 0x143428284830b96 0x2c611280b08267 0xdf20fbc32505a9))) (q (q (w 0xa9433942ef865a 0xa96113851d04ae 0x110615d80a705a9 0x1c401f826b0435) (w 0x10406f8101059a 0x124430f863d01b2 0xeb42d8403f811e 0x1c63dd82128083)) (q (w 0x23e12e82610675 0xaaa080c3470d5d 0xa3c1ed421b851a 0x9ae1cf82f704ba) (w 0xb362fd83e50a31 0x19c217bc2290e61 0xfc430a839f8446 0x63432843db87e6)))) (q (q (q (w 0xf961388256831b 0x16f2002c0050179 0xbfc20042118422 0xbb6039807705da) (w 0xbec148807d0801 0xadc17682d505ae 0xba203ec387081a 0x2d2148c407056e)) (q (w 0x1b2412640b5869e 0xe9217fc7390446 0x103411d83870302 0x105a0c0c3d707ba) (w 0x221ebc40708a6 0xb4639b82d100e6 0xc02002c0070009 0x115a00ec2d3003a))) (q (q (w 0x8140f043dd8856 0x7860ec8213042a 0x116c3ba81830cd5 0xb443164183884e) (w 0x1f82168c2b70e12 0x7242a14443870e 0x9243a5444b8ace 0xe1c0a28147074a)) (q (w 0x9b424e43a5880a 0x10d421b83550406 0x146c21186e1089a 0x107425284830bbe) (w 0x30c06384728407 0x81410081528187 0xd56160865484db 0x22160c2c10859)))))) (q (q (q (q (q (w 0x4bc004439b8736 0xaf433e412f8736 0x10b631d844c8737 0x10d629c80290a75) (w 0x1bf21a8c3510721 0x134c11f821f04a2 0x1882128c387080a 0x83c21c817504ce)) (q (w 0x99e3568421042a 0xe5a1c0c3290701 0xe1c12542bd857a 0xe5e27285408497) (w 0x9aa152c0530549 0xeac2d8426b880a 0x36c3c684aa8843 0xb1c134850d0926))) (q (q (w 0xabc208850509aa 0xa1426040db8c86 0x12ac06d85bf0002 0x620885030b92) (w 0x36e20887ad0265 0x44613e8111020d 0x1bea00cc019020d 0x642dd851f024a)) (q (w 0x1d3418182a90222 0x12ac10b822f058a 0x7fc07280c101c2 0x172428284d5055e) (w 0x1f2401484110a06 0x36c2104019838e 0x94c11f8415032a 0x2a43218009042e)))) (q (q (q (w 0x1f2400c807f013a 0x660e380590052 0x11f420a807f0f99 0xabc059842103e6) (w 0xa4208850509aa 0x38204ec019038e 0xb140ff80e5042e 0xabc23e831700fe)) (q (w 0x140c2e4850509aa 0x22054c1c70822 0x4a41d387b50eb2 0x1642a480e18386) (w 0x3842ba40e5870e 0x16401480e50152 0x2741c38019038e 0x1614121854a813b))) (q (q (w 0xa42088505013a 0x2a413f409d8032 0xa400c809d0ab2 0x30431987168033) (w 0x85c129822f05c6 0x11f418b807f058a 0x141426a82af0486 0x50420885030b92)) (q (w 0xc6204ec1c700b2 0x9fc072811907f2 0x1612054c1150166 0xa400c80a9013a) (w 0xa42c24019838e 0x2743e080da813b 0x32c00040a98032 0x190c134838d0206))))) (q (q (q (q (w 0x135c3d981af0356 0x2a429e81df012a 0x1044282850d0906 0x1e72000c019013a) (w 0x21418a82b1004a 0xabc32182c50126 0x141426a850d0926 0x140c2e485bf050a)) (q (w 0x15aa042c4ab0822 0xe2c04282170f9e 0x147c00081c7013a 0x14da000c0c90b76) (w 0x7ea000c0010032 0x101c2f4401982aa 0x107c17a8436810b 0x32e30c843c8153))) (q (q (w 0x36e1a383cd0bf1 0x19c2070c1e50bc9 0x3961c382db04f6 0x132a081c0a50e89) (w 0xc2c641078d52 0x7ac38d41118052 0x4ce15b86148233 0x70e15c831d0e09)) (q (w 0x105c20c840308d1 0x2ec1ff85e283d7 0x7ce06887628177 0x43e06c810f01bd) (w 0xcfc12d864507e9 0x1c20fdc7a7068a 0xdc00440718d52 0x7fe075848f01da)))) (q (q (q (w 0x882117c05304ad 0x81c0a9422180a6 0x81e1e1835082a7 0xbbc1be8303048d) (w 0x91e13383768487 0xa0a130c26107b9 0x1acc132837502be 0x10f405a81770c82)) (q (w 0x142c25d85df0c0e 0x82432d850d0a06 0xaf41a6826282bf 0xa243ee862082ef) (w 0x15aa134c5bd089a 0xd9c34f427f8d22 0x104c20385988507 0xd9407b8626850b))) (q (q (w 0x7cc00440f78856 0x14602880cf03e7 0x3840f28313063d 0xa62067c4110c56) (w 0x22070c23506be 0x4442cc40138026 0xa2620e808a8223 0x4941c983b50b0e)) (q (w 0x15ac1c387e10b0a 0x15e214cc45d038a 0x1cbc2be86910cca 0x4943f085850532) (w 0x7142b584df070e 0x8a41e4429988ba 0x8a61c3874b0726 0x1b641c787830791))))))) (q (q (q (q (q (q (w 0x1a442bc8229028e 0x1cbc391857d0b0a 0x7142b584df070e 0x15ea0a3c29908ba) (w 0x146c168868b0406 0x6bc3838483085e 0xae416a807f0362 0x5641e5811d063a)) (q (w 0xe1c20283a1090a 0x19fc234814301e2 0x11740e2856b03be 0x51c2c38585083a) (w 0x11bc30081ae8363 0xd4417b83b500fe 0x77c20e81b104c6 0x15ac33f858508d2))) (q (q (w 0x4740a38587038a 0x50c1d080f10526 0x6c61c3840508ba 0x2403e828706a1) (w 0x6c401e857b03de 0x50c07883a10526 0x7140e48387080a 0x100203ec18b08ba)) (q (w 0xadc316800900ee 0x10fc01e857b03de 0x1f41c982290876 0x19fc1c384050316) (w 0xa6422e81c50392 0xafc15382e880ef 0x241d2823b0302 0xe1c0f7845d080a)))) (q (q (q (w 0x6642be80150eca 0xe4c13b83c908ca 0xa6433f83870e96 0x66203ec077028e) (w 0x1f40a18077055a 0x10f2078c38708ba 0x77c0d785150966 0x1f408e80f10b0a)) (q (w 0x161c03b85790f86 0x7142b581c9028e 0x4c4114407788ba 0xc341a4860880fb) (w 0x15ac0ef857b0af2 0x3c62ae818f0b0a 0xe7a08ec20704c5 0x4761c3811d04be))) (q (q (w 0x1f41e4827b0035 0x7f4078811d003e 0xe1c03b867f08d2 0x148c09e401b8afa) (w 0x6a412584850dca 0x19fc2318387080a 0x97c1b4842480fb 0x55400f83c904ba)) (q (w 0x72c09d811500fa 0xe1c00d836b08c6 0x6e03b845d0cfe 0x19fc23186510b0d) (w 0x1dc2ae818f0b0a 0xfc25c401f8af6 0xfe331854b0cda 0x4240ad80f50011))))) (q (q (q (q (w 0x9f4096827b04a2 0x85c37e874b0ce2 0xabc2ee82c500fe 0x79c1c387b5061a) (w 0x7ec3ed810e80fb 0x135424984ed0f62 0xf5401f807d09b6 0x15f42348015061a)) (q (w 0xe1c1c58579003e 0x161403b855d0cfe 0x6c0d3865d0af6 0x39437e401f88ba) (w 0x117438e8223036e 0x1dc016801b003e 0x1dc31f855c8037 0x19fc232857d0e02))) (q (q (w 0x6e00d87230b0e 0x85200fc27f09bd 0x75c2e2402d8636 0x1de1608262807f) (w 0x58a03ec3e106e1 0x71400f40e58682 0x7e2be858508ba 0x1e1c343802106e9)) (q (w 0x124c25c84f502c6 0x30419e80d90922 0x9ac1fd860f05d2 0x8ec26f87c30ad6) (w 0x11740c28587010a 0x101400f87230332 0x7e161857d0036 0x8616a807f04b1)))) (q (q (q (w 0x1fc046862f0a95 0x95402b852c81e3 0x2d207ac29b0542 0x2409c83a30796) (w 0xc0c31687090902 0x124c2ef84f506e6 0x1aac19e82b70916 0x1cd205ac23b01ea)) (q (w 0x4e419383a30836 0x1204013800903aa 0x98c191862d06de 0x1c6412a8225051a) (w 0x3c405a80d70076 0xadc39c86ab0182 0x161c2bd86b90476 0x14dc00d8723007a))) (q (q (w 0x15ac2be8405030a 0x7c2bc845d038a 0x1ba439682628077 0x8ec15b85c7028a) (w 0x2d633f845d08aa 0x40c00481b30041 0xc0c189854b0d6e 0x9ba010c0f5097e)) (q (w 0x188c25f40c1867a 0x30400e830304ea 0x1ea2060c42b00fe 0x120c06c81af0242) (w 0x146c322808d0926 0xc943a884bf0a96 0xbcc06082d50606 0x3060ef857f076e)))))) (q (q (q (q (q (w 0x98c10e83e505a5 0xc0c34040c18182 0x92402b82d30a5a 0x77c2bf83b70182) (w 0x14b40c8802c8183 0x88402683cb0536 0xae4004801504c6 0x8dc06083fb0576)) (q (w 0x2d42bd8021047e 0x161423483b703be 0x14dc0e2856b0076 0x15e40c2845d0cfe) (w 0x15fc202857d003e 0xedc04540158036 0x15ac00d857f083a 0x543c98585038a))) (q (q (w 0x863978586803f 0xe643d08015003e 0x161a00ac01b0d96 0x69c0e5401b80ea) (w 0xb619b862c803f 0x95201dc6750a95 0x13612983a301ba 0x18da045c2b903ed)) (q (w 0x117c0c140b589a6 0x5e3b980168183 0x35e11f84d304a5 0xd601580350099) (w 0x1bc035816900bd 0x1ae0eb860a809b 0x1da037c6e904c5 0xea42cb40778346)))) (q (q (q (w 0xd8c19040dd8b32 0x1602078c46306fe 0x7142b540f582e2 0x88c3af87048213) (w 0xed418183170af2 0x14842e5846f086e 0x9e42c3841d02d6 0x1a4c2b585810a96)) (q (w 0x144424b411d802a 0x12ec21e41218f56 0x161c06587aa8277 0x1cbc19e80150b02) (w 0x7fc3a640cb8b0a 0x1a4c26e414380b2 0x32c0ef856b038a 0x1c141c140cb8b0a))) (q (q (w 0xa42bc832b028b 0xfcc20381478af6 0x32c232841307de 0x5a600a80f48197) (w 0x5a41ed84df082d 0xccc131416b8862 0x1194195807b0702 0x32c0b5807b8b0a)) (q (w 0x104c203843482d7 0x14b20c1c4650bda 0xaa4104835908ee 0xe7407680bf0286) (w 0x47205fc0590392 0x15ec05f811506b2 0xea42bf82a50c52 0x7242c281a703be))))) (q (q (q (q (w 0x15ac3498170817f 0x160205fc72f017e 0x14dc05f811d802a 0x1cbc2c3816b0306) (w 0x71405384f2817f 0x5ae19681028287 0x82421e861909c5 0x542c0818383be)) (q (w 0x6620c2c5850042 0x6142328413080e 0x37415784bc830b 0x1a4c04287410b0a) (w 0x540c2856b038a 0x2162bc8021017e 0x77c121813b0a35 0xca418e82630546))) (q (q (w 0x21401080cb0ad6 0x4fc0cb814c81bb 0x92400c816d009a 0x2416b81bb0286) (w 0x3740e280bb0c4a 0xa8c1968431002a 0xc7413182950472 0x1e7a00cc0850652)) (q (w 0xde420983db02e2 0x6604284310032 0x3d2026c6610a59 0x2205dc0150da6) (w 0x6415d82cf045e 0x98c15180bb0472 0x660428329063a 0x3d205dc3a90b01)))) (q (q (q (w 0x12400482bb0e0a 0x70c11640dd80a6 0x3740b4813b8446 0x1ec0428019002a) (w 0x36a00cc0cb010a 0xa1203dc41d061a 0x542d8858d0052 0x32e19b86b6810b)) (q (w 0x36e20382b70209 0x54201835d04c1 0x4fe1a486ba81bb 0x57a0a1c2350ea9) (w 0x2a4133415f869e 0x5b61d4856282d3 0x98a05cc0b90ad5 0x2ac2b541858e4a))) (q (q (w 0x62e0ef84748157 0x1eea0cbc1a10ad5 0x1a0c304807d02ba 0x1bc4066808903be) (w 0x1f6186818b055e 0x77434283eb0c15 0x336046822a8113 0x854237815d0f89)) (q (w 0x15aa0aec1db02c2 0x69c0d2416183da 0x68e0dc856a8343 0x15aa0d2c1bd0ad5) (w 0x7042b541a9837e 0x2f60d380bc8363 0x15aa04fc09f0ad5 0x2bc2b540a7814e)))))))) (q (q (q (q (q (q (q (w 0x49e093856a815f 0x15aa0cfc19f0ad5 0x4b42b541298252 0x4c60d38130825b) (w 0x15aa036c1a700d9 0x59c2b541b389b2 0x6de0f4856a82cf 0x15aa0dcc5e30ad5)) (q (w 0x1b3c2b541bb8c4a 0x6fe3c8856a837b 0x15aa025c04b0ad5 0x69c0b941c18d7e) (w 0x7163b6856a82e7 0x73a051c0a30ad5 0x69c01e41cb834e 0x73e0d3836e807b))) (q (q (w 0x15aa0f3c4410ad5 0x4bc2b5416582ca 0x160d38004825f 0x1da2028c0510ad5) (w 0x13f20d3c2190c92 0x3c00682c907da 0x163c00a858c801f 0x7a4014859883d3)) (q (w 0x11ec0b6856483db 0x84200cc0150032 0x1c4a0b6c2090322 0xbc0dd812f07f6) (w 0xbe0b2824d04ae 0x103417483fb0e19 0x1734329412f8476 0xadc2e341ef8626)))) (q (q (q (w 0xaec002801283ef 0x16382813b0e86 0x6520fec6b70ba9 0xd6c16885af0eb6) (w 0x1e5c12a420388fe 0x125416a80730012 0xbc4151835f046a 0x80c1314207856e)) (q (w 0x80e15b8615040e 0x98a103c6db0dfd 0x1c240e782f1003a 0x7609982b707de) (w 0x5dc069810b0309 0x111c23380e881a7 0x3e40ab81d10e6a 0x5ec030811a81d3))) (q (q (w 0x1c4407083d902aa 0x3a418082630ee6 0x185c173802b0062 0x102c38482d30012) (w 0xadc06983ef080e 0x4cc10183990eb6 0xd6c00e875c8063 0x79c03982f104c6)) (q (w 0x1e0188133000e 0x28400480d10c2d 0x65200ec133089e 0x80c20385830732) (w 0x1c05280d30eb6 0xb5409982b7003a 0x6542d74007856e 0x6541d485a8803b))))) (q (q (q (q (w 0x9040398779003a 0xadc13180db05e2 0xc60038329063a 0xea42d4822307a5) (w 0x93c3cb801280c3 0x4e15b82230e26 0x74009819500c1 0x90408283f10026)) (q (w 0x1dcc36480db06be 0xc7419582b704c6 0x1e01880070652 0x1662009c1810d69) (w 0x762cd8015075a 0x1c4a018c15f0821 0x170c2664061815a 0x9c419d40738ec2))) (q (q (w 0x79418985e68143 0x9cc1458262815b 0xfec111839104a6 0x1cc3b085c30572) (w 0xca43b9832e80e7 0x11c38282230386 0x1cc05887610012 0x83417c80a081a7)) (q (w 0x8f40a182eb049e 0x532068c04701a2 0x17a06dc0eb00ce 0x64c0a48069024a) (w 0x36c071820b03a6 0xff4236806d04c2 0x19c417c82fd05f6 0xe401982ab03e2)))) (q (q (q (w 0x23c13880a1006e 0x5fc048817d04a6 0x1cfc38981b3081e 0x1d8400480d3008e) (w 0x1cc03087050162 0x39c0f740338446 0x16942ab85b50b6e 0x183201bc41304c2)) (q (w 0x155c2da80ad0692 0x1fc01b80fd0b4a 0x11b401b405f8af6 0x7c417c805f082e) (w 0x6cc145820d04c6 0x11c39f83030e26 0x1d8400480d301a2 0xcc11180610162))) (q (q (w 0x1cc38282710536 0x1d84004804704a6 0x95c11180730162 0x88c3b08009008e) (w 0x1d22019c0730162 0x177c3094037814a 0x29c00440478b92 0xba02fc779037a)) (q (w 0xbe11181c30ee6 0x7ec08787b10105 0x1494211808080c3 0x1bb4275847904ca) (w 0xd1c1e6804705c2 0xf34023406580ca 0x4b40d44047868e 0x1b63b9837a80d3)))))) (q (q (q (q (q (w 0x272039c4030181 0x77c0b440818a26 0x101c39440838502 0x24604d81a6811f) (w 0x2161d680850ced 0x109c14b81730889 0x29636385788137 0xa62c980290b3d)) (q (w 0x10441f484330a09 0x42bd40b18e16 0x3062be80018af2 0x18a02ac23b00a9) (w 0x12ec1234063812a 0x181c28285cb0a1a 0x53c2ae40d18a16 0x386094855c81b7))) (q (q (w 0x27e04f81970349 0x15fa022c0450ab9 0xec42ae40e38066 0x52c2ae40bf817e) (w 0x3a63a9800881cf 0x12b2075c63504c5 0x120c10780cd02ea 0x16ac28680230976)) (q (w 0x77420885010d62 0x1dc00440cd811a 0x138433d870d0ede 0x71c20483870886) (w 0x71c3b285bb0a3e 0x66203bc5bb0a3e 0x1b9a07cc57b0006 0x76c34b86210c8a)))) (q (q (q (w 0x37623180dc81fb 0x4ba085c11103d9 0x1e4176410f86ce 0x46e1a387d880f3) (w 0x1572007c093001d 0x49620c80938392 0x157202bc0570ab9 0x13c2ae405980b2)) (q (w 0x126024855c809f 0x1572093c1270ab9 0x4dc2ae4129826a 0x4be09c855c825b) (w 0x1572029c0530ab9 0x50409e41098212 0x4c60a081308267 0x19200fc141003d))) (q (q (w 0xc1c1a14065813a 0xe540b78130826b 0x24c20b41318722 0x94a09cc407026f) (w 0x2a4068413d80b2 0xddc14085050b96 0x1ef2054c50b0c0e 0x3425440d187da)) (q (w 0x104406685010a1a 0x4aa006c08d03ba 0xc08540cd853a 0x67201ec2dd007a) (w 0xe1c0c0828f016a 0x2d611d840d0d6a 0x42e0de81650011 0x98a095c6310d6d))))) (q (q (q (q (w 0x22e05c861d0116 0x4ac374832501ed 0x1ba407540f783ee 0x168c11d80eb821e) (w 0x5061d983ab00b2 0x50e02980490011 0x4da077c0ef01fd 0x28412741498806)) (q (w 0x98c39c821d05a6 0x52e0fb82b70dd2 0x1af411d838906a9 0x6ec02f820d032e) (w 0x52c11e81bf0c4e 0x7dc15b840b0372 0x874124806e8297 0xac37f414d83ee))) (q (q (w 0x534085802b847a 0x105a085c40b0296 0x1d4c05a414b8212 0x2bc09381b0829b) (w 0x49e1fd8130815f 0xb411980b70011 0x36c0bc80e6805b 0xc541028798816f)) (q (w 0xd4c0cd86c103f2 0x18c04a818b06ae 0x18e0ef80c9070a 0x49e111812705a5) (w 0x7ca04bc09704b5 0x1b9a076c48f01da 0x25c10a4131853a 0xb7c102820101fa)))) (q (q (q (w 0x12ec3c38131093a 0x142c303868d0a1a 0x3cc0c3849e81fb 0x30e34d80c70186) (w 0xe60738039016d 0x8ec09e822701d1 0x3aa063c509025e 0x15f2074c23b00b2)) (q (w 0x22075c41101fa 0x141c00b82bf006a 0x5e23f823b00aa 0x1562dd80eb0002) (w 0x2c203bc0770b09 0xe4c1ca83b5042e 0x147c058c38701c2 0x1dc218857d014a))) (q (q (w 0x68a02ac0550b76 0x3e42c24077833e 0x15400b85ba814b 0x5c0008054802f) (w 0x41a000c3b30af2 0x5e3c381310d1a 0x1a9a02ac16100d1 0xf5409940698622)) (q (w 0x1ad4284838701ae 0x2ca06bc40b043e 0x654067875b0c62 0xc4c05440b38842) (w 0x142c30381e30d8a 0x435585ba8153 0x189c31c86c8819f 0x3ae0fb812b01ee))))))) (q (q (q (q (q (q (w 0x63c034813103c1 0x3340774069826a 0x16c10284ed0c3e 0xc4c0ef80890bce) (w 0x16ec0748536819b 0x7f40e740e98766 0xd4029827105aa 0x8ec35c8253049a)) (q (w 0x2cc01ac21d056e 0xd9413180010e72 0x3a406a80cf06ce 0x81c00440538766) (w 0x59405c80a10c4e 0x1ce410e872b05a6 0xadc2058053037a 0xd9413183610002))) (q (q (w 0xd2029c0cf06ce 0xd9413184a30282 0x33c1b0805306ce 0x42a01ac3b30002) (w 0xd841b380350116 0x164a01ac001019e 0x1d42a640538fae 0x1ae0cd806a80eb)) (q (w 0x1302045c6a10b05 0x4dc29b40118022 0x6bc08f80108143 0x1a5c32b85150566) (w 0xc2c18287470c42 0xef427d401180d6 0x25c27b84b702a2 0xdb41a080e50022)))) (q (q (q (w 0xc1403582cd0696 0xea41e682090616 0x24c2c385810f82 0x542188723082e) (w 0x16ca008c583080e 0xf1c08c409787ee 0xe6c0d0815702b2 0x95414682630852)) (q (w 0x1ce43ad823d0712 0xb4401681030056 0x160c00a84070af2 0x72a008c3030022) (w 0x117c141809b078a 0x542ed80730bea 0xc3c2a5402b880e 0xac03a8052805b))) (q (q (w 0x442c1802d0606 0x98c1c480788057 0x1c9439c875b005b 0x14e15b81cf017a) (w 0xadc31687090272 0x160c00a84070056 0x11a2008c3030022 0x101c209821d0506)) (q (w 0xc0c16887030057 0xc342bc407586d6 0x1614008858300ea 0x6d42c340118022) (w 0xb44381821d0506 0x160c18683030af2 0x1e61d6801080eb 0x1cc22f83390505))))) (q (q (q (q (w 0x1d6c3664073884e 0x1cc042409b802a 0x1ce00a85b108be 0x1b8c0ed81d707a1) (w 0x1cc2d980270d4a 0xc14181809b031e 0x5418785550616 0x44181809b03d2)) (q (w 0x4603c858300ea 0xadc316870900a5 0x15f2013c407002a 0x14e00884070e52) (w 0x25c19e81df0131 0x18b403f802b06c2 0x161400a82d10e06 0x3741b0806c80e7))) (q (q (w 0x60c2c9806d88c6 0x1cc03ac1e90b16 0x118c3c740738b0a 0xc0c029807280f3) (w 0x442be40738022 0x21600a87e280ff 0x77c04bc20903e9 0x7e00f86288133)) (q (w 0x12c41dd85df04d1 0x19a4144806b80d6 0x14fc04a818f0412 0x26e20e80150132) (w 0x26c1d6872f0b65 0x161418a8309002a 0x26e03f807300a6 0x26600a80990b01)))) (q (q (q (w 0x45404c80790b0d 0x14c2c283030136 0x1ac21e407980fe 0x14fc04a82090512) (w 0x77c00a841d0306 0x1ac036858680d7 0x24c02c80ec80d7 0x1fc03c806b022a)) (q (w 0x14c2c28309062a 0x162a029c30300e6 0x9e2c28027011e 0x1c943ad821d0059) (w 0x18b438481cf017a 0x101c00a82b70e06 0xb403a8026805b 0x101c3948584804f))) (q (q (w 0x60c2aa402d8afa 0xc5c2ad8317002a 0xc0c2be806d005a 0x14c0088303004e) (w 0x9e1d6811c8023 0x160c008802d8272 0x5e30380168023 0x14e04a82090d39)) (q (w 0x13d41b8808306ed 0x124424985cb0972 0x11a402e406b891a 0x1b24146829080bb) (w 0x1d6c08b820d05fe 0x5c415b86a30446 0x15e2036c0150b02 0x22c2be806d00a6)))))) (q (q (q (q (q (w 0x160c20380110142 0x732029c58300ba 0x85c296805780ae 0x2540d583ed0596) (w 0x146c24184bb0cc2 0x77c32685170c22 0x161c2bc87290b0a 0x4402980070a6e)) (q (w 0xb4a029c583080e 0x3ac31882910056 0xadc0fb87230e5e 0x17639185848057) (w 0x334086829f06e5 0x16c276861f01fe 0x152c0468089015a 0x1742f981df0056))) (q (q (w 0x15f402e86910af2 0x14c00885370e5e 0x5402040118b06 0x1061d6858c8057) (w 0x462c1801f0021 0x4200fc7e70b0d 0x1eaa008c583005a 0xabc1ac84990cb2)) (q (w 0x14e03e809c805b 0x122a02dc0110af5 0x512023c0d9008e 0x1b620983ef07e6) (w 0x105a02ec05d0b05 0x1ce20187230896 0x169a00dc05d0035 0x1761d6853f0066)))) (q (q (q (w 0xc4c0f281010b0d 0x234035869880eb 0x100c050406b8626 0x17203cc06b0b06) (w 0xec42678041002a 0x1ac03c8015031e 0x160c02d801b00ea 0x11c430380608037)) (q (w 0x10633684b50972 0x6e2be801b0a95 0x1ca41f783f3028d 0x16142c184650022) (w 0x12cc026405d8036 0x88c18180570bce 0x16040b880d5000a 0x14da002c1e5011a))) (q (q (w 0x1405f857f01a6 0x1742c1801b002a 0x161c0408578800b 0x160c002805b0e5e) (w 0x9c2c140058036 0x1cea002c54b000a 0x6b4032401b87e6 0x161c06480fb008e)) (q (w 0x442bd857d0e46 0xfec1e740478b06 0x136111825705a6 0x1408e80470b09) (w 0x6c05040478b06 0x11c2c180050a6e 0x49403984688037 0x160c023801b0a86))))) (q (q (q (q (w 0x32c09386cc8037 0x141d68337002a 0x160a023c01b0b06 0x1adc093402b8056) (w 0x6c023802a80af 0x2740cc85908037 0x6e00d80110af6 0x1614232833100d9)) (q (w 0x15e42c180050036 0x6e008857b013a 0x94c12282390c61 0x88c01b8143009a) (w 0x4407a802b802a 0x10c40028583002a 0x4400e40378036 0x740ef8040803b))) (q (q (w 0xdc04280370036 0xd242be401d8b06 0x161a020c0110af6 0x15fc09085370292) (w 0xac02081df023a 0x6c21880050b06 0x14da015c011003a 0x7401583b101c6)) (q (w 0xdc02b8018803b 0x1400e832d0b06 0x14a00ec5790033 0x15f42bd801d0692) (w 0x18c2bc40118022 0x5b422c8254803b 0x24c02c835903fe 0xae0ef8537022a)))) (q (q (w 0xe5c08a80f10b0d 0x160c02d801d0056 0x6c0088019000a 0x16c2002c583004e) (w 0x3400240118222 0x660188004801b 0x6e2bd80350b0d 0x7623f87730d85)) (q (w 0x84a003c0070af9 0x48c0c8849b02a6 0x8c007804301a2 0x58c06c80df0912) (w 0x141426a84930976 0x1434241803f012a 0x15e4007c0050822 0x1e00283af000e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17114497145),(1,139102516093015),(2,983093),(3,64984448709655744605388825),(6,3557007385),(7,38387084504414326544990233),(8,1035945570361876582),(9,1144041314314805454),(10,2040039),(11,15828567476470477561881),(12,8523620405),(13,8456708182),(14,127008694263944),(15,139644889735216),(16,16711950462),(19,2039849),(20,1144053407936053374),(22,4686036001306335420441),(23,125909182619700),(24,8523817057),(25,15369674905),(26,17114521721),(28,8486398591398317195304),(29,702630269534609502),(30,9334737114967692730421),(31,1387155418434150425),(34,84121834545192),(36,9195020328),(37,6789122479187865673780),(39,84121834528808),(40,968375085693083700),(42,8449410521610939695156),(44,10268778536),(47,1031442526463115316),(52,1585442999084261417),(55,1148536116305559750),(56,96724396128683970884083737),(59,846779546632224820),(61,4686036001307006525525),(64,69824827531293),(67,7896165820435117408342),(72,12545173134338767101957),(75,572025879065493545),(78,8322211925),(79,828752501658509364),(81,846777895552704564),(82,14362312825),(83,117107988783156),(84,207266331238429),(85,86321931657268),(87,6936804518167793008680),(88,571997513765249629089186611240),(90,1144041314314805394),(91,8486331026406911295528),(92,117108525670452),(93,1884261),(96,117661972242528),(97,53174799116552995110263682714432512004),(98,38387859321727312323616788),(99,1040457422433624104),(107,9408879935014305374249),(109,828759099466383400),(112,125905154768936),(115,828753601908244520),(130,1108009217821393103),(132,136901613223976),(135,140203236450511),(141,129661980063560699528552469),(148,96218475716648),(150,127005338427432),(157,125909182619784),(159,66526963794007),(161,9799016488),(165,136905706864680),(166,1144041314314805401),(174,114859760166774358537576493),(179,9445872477611964604468),(181,123709353599123),(198,572025877991596049),(204,16980295892),(219,139100905914420),(224,1112492474402897972),(226,6789185535630768283700),(236,21475860539),(245,138555177042104),(269,1008928926104912016),(280,9298190461722317791396),(310,26105864236),(324,69827377856565),(346,188022595969049),(364,1022438075987951764),(476,4612176960270029504558),(479,125358687854678),(480,1540298698364862486),(491,136903627317300),(499,9371513496330056687701),(528,138553901154425),(534,572024230267830320),(542,21475876924),(567,1711436586065690677),(577,3547445),(584,3514649),(585,3547417),(605,3547457),(618,3416405),(631,2892057),(655,1867897),(720,125359358943328),(733,1884281),(740,3383639),(741,3416445),(761,8389361709),(766,140204444491960),(788,16711868600),(793,101715093651496),(794,13758939272),(807,136354877866025),(814,136901613223960),(816,21475328017),(818,125909249728676),(844,153937466564628),(890,828750302635262087),(910,127008962683044),(911,129757741752484),(913,17114833145),(919,17114800353),(926,135805055705252),(935,135805055565988),(956,125908511531156),(965,68727597342768),(970,122060220457095),(974,153937466564616),(1010,1884201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2691525,get4 s2691525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2691525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x25406c80c301bd 0x1a011c091007e 0x1e002801b0032 0x5ac0a1813b077d) (w 0x3e1c5800e8057 0x162400780230b2d 0x124c24184d50056 0x1434282854f0976)) (q (w 0x16540028411001a 0x1400d80070032 0x1c01e8584800f 0x76c21e4007800a) (w 0x1c208850d0976 0x1416e801b000a 0x12003c005014a 0x1e003800d8766))) (q (q (w 0x3e16e80190035 0xa200cc3ab0009 0x6400340238002 0x6600d8004800f) (w 0xf041ab83b908dd 0x121c021802505ca 0x574107818904da 0x32415a800b0f16)) (q (w 0x124c3ce81d90d32 0x172c28185c90906 0x143425d86610a0a 0x1c0ef80050822) (w 0xf7c1f1842c8017 0x1c20e82890412 0x14dc006800b0032 0x2d415f8104800f)))) (q (q (q (w 0x72005c40d0026 0x1c2d0859700b2 0x1a009c005075e 0x1604009857b018e) (w 0xcc28f80048027 0x3040024007800e 0x4e00982dd000e 0x164c2cf83e7027d)) (q (w 0x1c1cc80130002 0xe640098031000a 0xe64009800f000a 0x3400285bb000a) (w 0x29c05a8420800b 0x142ce80350ef2 0xeac38e8010800f 0x1400382dd01c2))) (q (q (w 0x12412940078766 0x14111805f047a 0xe2c1d58086801b 0x1c001800d01c2) (w 0x52a001c3b3000a 0xc2c14007800a 0x3620180068007 0x384084873d082d)) (q (w 0x9c0018005001f 0x1401740038006 0xb6419a83c88023 0xc21880b900aa) (w 0x152a009c00507fa 0x1c7c33280130152 0x1407080030446 0x441d9857d0822))))) (q (q (q (q (w 0x1400780038b06 0xe00180150fca 0x3e004804f016d 0x150400080310a89) (w 0x1400186330023 0x66033821a8027 0x4a40db807702b5 0x11406d80e702ce)) (q (w 0x4b40db401d800a 0x3c02780af01ce 0x1404f801d0012 0x95431a8018803b) (w 0x36c07380390f2a 0x31c02c8051001e 0xdac00280e1013e 0xc008857b0026))) (q (q (w 0x46018801a801f 0x43c06b823b00dd 0x53432740138b5e 0xeb400940198892) (w 0x150400780190b6e 0xea007c0110b36 0x1612009c347083a 0x1431980e1003a)) (q (w 0x71409680e68033 0x6400980590b76 0x4e002863301c2 0x16141d580b10b65) (w 0x4c011859307ce 0x14001800105ba 0x3c1b5846b0766 0x160c29b80030002)))) (q (q (q (w 0x104408d850a801f 0x42bc8587018a 0x160c001800f0022 0x462488016801f) (w 0x44c37a804b0011 0x7aa004c0050156 0xdac00183d70332 0x1429b800f0cba)) (q (w 0x5e04e857a8027 0x5c03d800d0b0d 0x160408486290af6 0x3c0018579002a) (w 0x1c8c00f400d800a 0x1604006818f0b0a 0x1c2007c00f002a 0x4425c806909de))) (q (q (w 0x3c18685f3031e 0x4c0018579001a 0x3e002865c801b 0x28a008c0050381) (w 0x140844013800a 0x1600280e08033 0xfc400882310e9d 0x7600c86288023)) (q (w 0x1400c8011000d 0x400585ba800b 0x342be801d0b06 0x160a000c3ad0006) (w 0x15f42c3801b0e5e 0x1602003c2dd001a 0x15f4224800b0002 0x12000c007001a)))))) (q (q (w 0x406085830332 0x22002c00d0006 0x152c29681d50026 0x161c040818d012e) (w 0x15ec29b800f0bfa 0x542c08579002e 0xc00080c10b06 0x16006857d000a)) (q (w 0x5c002802d0041 0x542c085790af6 0xc00080c10b06 0x62bf800d0afa) (w 0x2ea001c583075e 0x8003002a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h91 h100 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u56 := (R (R (R Z4061 u27 27) u91 91) u120 120)
  have good : Claims4 f s2691525 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u32 (R u15 Z1556 15) 32),(R (R u121 Z2945 121) u122 122),(R u1 Z5 1)⟩,⟨Z460,(R u37 Z1960 37),Z3337,Z460⟩,⟨(R Z697 u16 16),Z2325,Z3854,(R Z697 u16 16)⟩,⟨(R u85 Z1168 85),Z2485,(R (R Z4058 u27 27) u91 91),(R u85 Z1168 85)⟩⟩,⟨⟨Z88,(R u100 Z1751 100),(R u57 Z3112 57),Z88⟩,⟨Z489,(R u56 Z2031 56),Z3524,Z489⟩,⟨Z903,Z2359,Z3882,Z903⟩,⟨(R u121 Z1271 121),(R Z2642 u116 116),Z4133,(R u121 Z1271 121)⟩⟩,⟨⟨Z155,Z1808,(R Z3205 u122 122),Z155⟩,⟨Z512,(R u121 Z2109 121),Z3635,Z512⟩,⟨Z989,Z2385,Z3937,Z989⟩,⟨(R Z1340 u122 122),Z2797,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z333,(R u101 Z1895 101),Z3293,Z333⟩,⟨Z599,(R (R Z2193 u44 44) u59 59),Z3722,Z599⟩,⟨(R u21 Z1080 21),Z2414,Z4025,(R u21 Z1080 21)⟩,⟨(R u32 Z1515 32),(R u56 Z2869 56),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 (R u15 Z1563 15) 32),(R u121 Z3036 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z469,(R u37 Z1972 37),Z3357,Z469⟩,⟨Z722,Z2335,Z3861,Z722⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4114,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z103 1),Z1755,(R u121 Z3137 121),(R u1 Z103 1)⟩,⟨Z496,(R u100 Z2055 100),Z3566,Z496⟩,⟨Z924,Z2366,Z3896,Z924⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 (R u52 Z2648 52) 56),Z4145,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1848 100),Z3211,(R u100 Z177 100)⟩,⟨(R u15 Z519 15),(R (R Z2141 u44 44) u58 58),Z3661,(R u15 Z519 15)⟩,⟨(R Z1038 u116 116),(R u15 Z2389 15),Z3944,(R Z1038 u116 116)⟩,⟨Z1440,(R (R Z2803 u117 117) u120 120),Z1440,Z1440⟩⟩,⟨⟨Z400,(R u37 Z1910 37),(R (R Z3314 u96 96) u120 120),Z400⟩,⟨(R Z615 u108 108),(R Z2217 u108 108),Z3756,(R Z615 u108 108)⟩,⟨(R u85 Z1105 85),(R Z2434 u79 79),Z4033,(R u85 Z1105 85)⟩,⟨Z1533,(R u57 Z2924 57),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z45 1)⟩,⟨Z473,(R u101 Z1995 101),Z3437,Z473⟩,⟨(R (R u15 Z748 15) u16 16),Z2343,Z3873,(R (R u15 Z748 15) u16 16)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2588 u116 116) u122 122),Z4122,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z125 65),Z1782,Z3158,(R u65 Z125 65)⟩,⟨Z500,(R u57 Z2070 57),Z3614,Z500⟩,⟨(R Z930 u81 81),Z2371,Z3908,(R Z930 u81 81)⟩,⟨Z1317,(R u56 (R u52 Z2660 52) 56),Z4152,Z1317⟩⟩,⟨⟨(R u100 Z182 100),(R (R u100 Z1867 100) u116 116),(R (R Z3236 u59 59) u64 64),(R u100 Z182 100)⟩,⟨Z547,Z2161,Z3670,Z547⟩,⟨(R u21 Z1044 21),Z2394,Z3952,(R u21 Z1044 21)⟩,⟨(R u85 Z1481 85),(R u56 Z2815 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1933 101),Z3318,(R u1 Z421 1)⟩,⟨(R u15 Z622 15),(R Z2221 u108 108),Z3762,(R u15 Z622 15)⟩,⟨(R u85 Z1111 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4043,(R u85 Z1111 85)⟩,⟨Z1545,(R u121 Z2936 121),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1732,(R (R (R Z3104 u108 108) u116 116) u122 122),(R u65 Z68 65)⟩,⟨Z478,Z2009,Z3460,Z478⟩,⟨Z821,Z2353,Z3878,Z821⟩,⟨Z1235,Z2594,Z4126,Z1235⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1798 100),(R (R Z3184 u58 58) u64 64),(R u65 Z130 65)⟩,⟨Z504,(R u121 Z2096 121),Z3618,Z504⟩,⟨Z972,Z2375,Z3929,Z972⟩,⟨(R Z1336 u122 122),(R u56 Z2767 56),Z4167,(R Z1336 u122 122)⟩⟩,⟨⟨(R u100 Z187 100),(R u37 Z1879 37),Z3259,(R u100 Z187 100)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z2168 u122 122),Z3713,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),(R u15 Z2401 15),Z3959,(R u85 Z1066 85)⟩,⟨(R u32 Z1504 32),(R (R Z2854 u117 117) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1938 101),Z3327,(R u65 Z441 65)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z2304 101),Z3823,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1156 85),Z2477,(R (R Z4054 u27 27) u91 91),(R u85 Z1156 85)⟩,⟨(R Z1549 u96 96),(R u121 Z2941 121),(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1557 32),(R u121 Z3026 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z462,(R u37 Z1961 37),Z3339,Z462⟩,⟨Z698,Z2329,Z3858,Z698⟩,⟨(R u85 Z1170 85),(R Z2486 u108 108),(R (R Z4062 u27 27) u91 91),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1752 100),(R u57 Z3117 57),(R u1 Z90 1)⟩,⟨Z491,(R u100 Z2042 100),Z3525,Z491⟩,⟨(R Z906 u17 17),Z2361,Z3883,(R Z906 u17 17)⟩,⟨(R u121 Z1280 121),(R Z2643 u116 116),Z4134,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z164 u36 36),Z1811,(R Z3206 u122 122),(R Z164 u36 36)⟩,⟨(R u15 Z513 15),Z2117,Z3645,(R u15 Z513 15)⟩,⟨Z1017,(R u15 Z2386 15),Z3938,Z1017⟩,⟨Z1434,Z2798,Z1434,Z1434⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3296,(R (R Z352 u69 69) u79 79)⟩,⟨Z603,(R (R Z2194 u44 44) u59 59),Z3742,Z603⟩,⟨(R u21 Z1081 21),Z2416,Z4026,(R u21 Z1081 21)⟩,⟨(R u32 Z1516 32),(R u56 (R u52 Z2872 52) 56),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1602 u79 79) u91 91) u96 96),(R u121 Z3037 121),(R u1 Z37 1)⟩,⟨Z470,(R u101 Z1985 101),Z3432,Z470⟩,⟨Z723,Z2340,Z3863,Z723⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2541,Z4115,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z116 65),Z1758,(R u121 Z3143 121),(R u65 Z116 65)⟩,⟨Z497,(R Z2061 u120 120),Z3569,Z497⟩,⟨Z925,Z2367,Z3900,Z925⟩,⟨(R (R Z1311 u28 28) u58 58),(R u56 (R u52 Z2652 52) 56),Z4146,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R u100 Z1851 100),(R (R Z3232 u59 59) u64 64),Z178⟩,⟨Z521,(R Z2142 u58 58),Z3665,Z521⟩,⟨(R Z1039 u116 116),Z2390,(R (R Z3945 u27 27) u91 91),(R Z1039 u116 116)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2806,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z401,(R u37 Z1912 37),(R (R Z3315 u96 96) u120 120),Z401⟩,⟨(R Z616 u108 108),(R Z2218 u108 108),Z3758,(R Z616 u108 108)⟩,⟨(R u85 Z1106 85),Z2435,(R (R Z4034 u27 27) u91 91),(R u85 Z1106 85)⟩,⟨Z1536,(R u57 Z2925 57),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z3099 u108 108) u116 116) u122 122),(R u65 Z63 65)⟩,⟨Z474,(R u101 Z1996 101),Z3439,Z474⟩,⟨Z814,Z2345,Z3874,Z814⟩,⟨Z1214,(R (R Z2589 u116 116) u122 122),Z4123,Z1214⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1788 u33 33) u36 36),(R (R Z3179 u58 58) u64 64),(R u65 Z127 65)⟩,⟨Z501,(R u57 Z2074 57),Z3615,Z501⟩,⟨(R Z932 u81 81),Z2372,Z3911,(R Z932 u81 81)⟩,⟨Z1322,(R u56 (R u52 Z2665 52) 56),Z4153,Z1322⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R u100 Z1868 100) u108 108) u116 116),Z3240,(R u100 Z183 100)⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z2164 u108 108) u122 122),Z3707,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u15 Z2395 15),Z3953,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1496,Z2849,Z1496,Z1496⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1934 101),Z3321,(R u65 Z434 65)⟩,⟨(R Z643 u5 5),Z2276,Z3763,(R Z643 u5 5)⟩,⟨(R u85 Z1112 85),(R (R Z2459 u16 16) u64 64),Z4047,(R u85 Z1112 85)⟩,⟨Z1546,(R u121 Z2937 121),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1735 u33 33) u36 36),Z3105,(R u65 Z69 65)⟩,⟨Z479,Z2011,Z3488,Z479⟩,⟨(R (R Z824 u79 79) u96 96),Z2354,Z3879,(R (R Z824 u79 79) u96 96)⟩,⟨(R u57 Z1242 57),Z2636,Z4130,(R u57 Z1242 57)⟩⟩,⟨⟨Z141,(R u100 Z1799 100),Z3186,Z141⟩,⟨Z505,(R u121 Z2100 121),Z3619,Z505⟩,⟨Z981,Z2379,Z3930,Z981⟩,⟨(R Z1337 u122 122),(R u56 Z2768 56),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z247,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3260,Z247⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2169 u108 108) u122 122),Z3715,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,Z3960,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1511 32),(R (R Z2855 u117 117) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1939 101),Z3328,(R u65 Z443 65)⟩,⟨Z671,(R u101 Z2310 101),Z3829,Z671⟩,⟨(R u85 Z1159 85),(R Z2482 u108 108),(R (R Z4055 u27 27) u91 91),(R u85 Z1159 85)⟩,⟨(R Z1550 u96 96),(R u121 Z2942 121),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 (R u15 Z1561 15) 32),(R u121 Z3027 121),(R u65 Z19 65)⟩,⟨Z463,(R u37 Z1969 37),Z3341,Z463⟩,⟨Z700,Z2330,Z3859,Z700⟩,⟨Z1182,(R Z2487 u108 108),(R (R Z4063 u27 27) u91 91),Z1182⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1753 100),(R u57 Z3118 57),(R u1 Z92 1)⟩,⟨Z492,(R u100 Z2048 100),Z3563,Z492⟩,⟨Z922,Z2362,Z3885,Z922⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2644 u116 116),Z4138,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z175,(R Z1817 u97 97),(R Z3207 u122 122),Z175⟩,⟨Z516,(R (R Z2138 u44 44) u58 58),Z3649,Z516⟩,⟨Z1023,Z2387,Z3939,Z1023⟩,⟨Z1435,Z2799,Z1435,Z1435⟩⟩,⟨⟨Z372,(R u37 Z1907 37),Z3302,Z372⟩,⟨(R Z613 u108 108),(R (R Z2195 u44 44) u59 59),Z3746,(R Z613 u108 108)⟩,⟨(R u21 Z1085 21),Z2420,Z4027,(R u21 Z1085 21)⟩,⟨Z1519,(R u56 (R u52 Z2878 52) 56),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1604 u79 79) u91 91) u96 96),(R u121 Z3039 121),(R u1 Z38 1)⟩,⟨Z471,(R u101 Z1986 101),Z3433,Z471⟩,⟨(R u15 Z740 15),Z2341,Z3864,(R u15 Z740 15)⟩,⟨(R u32 Z1199 32),(R u52 Z2557 52),Z4117,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1763 u97 97),(R u121 Z3150 121),(R u65 Z117 65)⟩,⟨Z498,Z2064,Z3570,Z498⟩,⟨Z927,Z2368,(R (R Z3902 u27 27) u91 91),Z927⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 (R u52 Z2654 52) 56),Z4147,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3233 u59 59) u64 64),(R u100 Z180 100)⟩,⟨(R u15 Z530 15),(R (R Z2143 u44 44) u58 58),Z3666,(R u15 Z530 15)⟩,⟨(R Z1040 u116 116),(R u15 Z2391 15),Z3950,(R Z1040 u116 116)⟩,⟨(R u21 Z1449 21),(R u56 Z2811 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z402,(R u37 Z1913 37),(R (R Z3316 u96 96) u120 120),Z402⟩,⟨(R Z617 u108 108),(R Z2219 u108 108),Z3759,(R Z617 u108 108)⟩,⟨(R u85 Z1107 85),Z2437,Z4039,(R u85 Z1107 85)⟩,⟨Z1543,(R u57 Z2928 57),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z3100 u116 116) u122 122),(R u65 Z64 65)⟩,⟨Z475,(R u101 Z1997 101),Z3449,Z475⟩,⟨Z816,Z2346,Z3875,Z816⟩,⟨Z1220,(R (R Z2591 u116 116) u122 122),Z4124,Z1220⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1796 100),(R (R Z3180 u58 58) u64 64),(R u65 Z128 65)⟩,⟨Z502,(R u57 Z2076 57),Z3616,Z502⟩,⟨Z968,Z2373,Z3922,Z968⟩,⟨Z1325,Z2753,Z4165,Z1325⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3245,(R u100 Z185 100)⟩,⟨Z565,(R (R Z2166 u108 108) u122 122),Z3708,Z565⟩,⟨(R u85 Z1060 85),Z2399,Z3954,(R u85 Z1060 85)⟩,⟨Z1500,Z2850,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1936 101),Z3322,(R u65 Z437 65)⟩,⟨Z650,(R u37 Z2278 37),Z3764,Z650⟩,⟨(R u21 Z1131 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4048,(R u21 Z1131 21)⟩,⟨(R Z1547 u96 96),(R u121 Z2938 121),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z1749 100),(R u57 Z3106 57),(R u65 Z70 65)⟩,⟨Z486,(R u56 Z2019 56),Z3517,Z486⟩,⟨Z883,Z2356,Z3880,Z883⟩,⟨(R u57 Z1245 57),Z2639,Z4131,(R u57 Z1245 57)⟩⟩,⟨⟨Z146,(R u100 Z1800 100),Z3187,Z146⟩,⟨Z506,(R u121 Z2102 121),Z3620,Z506⟩,⟨(R (R Z983 u81 81) u91 91),Z2382,Z3932,(R (R Z983 u81 81) u91 91)⟩,⟨(R Z1338 u122 122),(R Z2778 u53 53),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1889 101),Z3263,(R Z296 u69 69)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2170,Z3716,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1077 21),Z2411,(R (R Z4018 u27 27) u91 91),(R u21 Z1077 21)⟩,⟨(R u32 Z1512 32),(R (R Z2856 u117 117) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1941 101),Z3331,(R u65 Z446 65)⟩,⟨Z678,(R u101 Z2311 101),Z3830,Z678⟩,⟨(R u85 Z1166 85),(R Z2483 u108 108),(R (R Z4056 u27 27) u91 91),(R u85 Z1166 85)⟩,⟨(R Z1552 u96 96),(R u121 Z2943 121),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1562 32),(R u121 Z3028 121),(R u65 Z25 65)⟩,⟨Z465,(R u37 Z1970 37),Z3351,Z465⟩,⟨Z719,Z2332,Z3860,Z719⟩,⟨(R u32 Z1190 32),(R u121 Z2516 121),(R (R Z4064 u27 27) u91 91),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z99 1),(R u100 Z1754 100),(R u121 Z3132 121),(R u1 Z99 1)⟩,⟨Z495,(R u100 Z2050 100),Z3564,Z495⟩,⟨Z923,Z2365,Z3886,Z923⟩,⟨Z1288,(R Z2645 u116 116),Z4141,Z1288⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1845 100),(R Z3209 u122 122),(R u100 Z176 100)⟩,⟨(R u15 Z517 15),(R (R Z2140 u44 44) u58 58),Z3651,(R u15 Z517 15)⟩,⟨Z1029,Z2388,Z3943,Z1029⟩,⟨Z1436,(R (R Z2802 u117 117) u120 120),Z1436,Z1436⟩⟩,⟨⟨Z399,(R u37 Z1908 37),(R (R Z3312 u96 96) u120 120),Z399⟩,⟨(R Z614 u108 108),Z2215,Z3747,(R Z614 u108 108)⟩,⟨(R u85 Z1103 85),Z2425,Z4032,(R u85 Z1103 85)⟩,⟨Z1532,(R (R u56 Z2883 56) u64 64),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3052,(R u1 Z39 1)⟩,⟨Z472,(R u101 Z1987 101),Z3434,Z472⟩,⟨(R (R u15 Z747 15) u16 16),Z2342,Z3866,(R (R u15 Z747 15) u16 16)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2586,Z4121,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z118 65),Z1765,(R Z3155 u117 117),(R u65 Z118 65)⟩,⟨Z499,(R u57 Z2067 57),Z3613,Z499⟩,⟨Z929,Z2370,Z3907,Z929⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 (R u52 Z2658 52) 56),Z4151,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z181,(R (R u100 Z1866 100) u108 108),(R (R Z3234 u59 59) u64 64),Z181⟩,⟨Z542,Z2148,Z3668,Z542⟩,⟨(R Z1041 u116 116),(R u15 Z2392 15),Z3951,(R Z1041 u116 116)⟩,⟨(R u85 Z1475 85),(R u56 Z2814 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z404,(R u101 Z1932 101),Z3317,Z404⟩,⟨(R u15 Z621 15),(R Z2220 u108 108),Z3760,(R u15 Z621 15)⟩,⟨(R u85 Z1109 85),(R (R Z2456 u44 44) u64 64),Z4042,(R u85 Z1109 85)⟩,⟨Z1544,(R u121 Z2935 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,(R (R (R Z3102 u108 108) u116 116) u122 122),(R u65 Z65 65)⟩,⟨Z476,(R u101 Z1998 101),Z3456,Z476⟩,⟨Z818,Z2348,Z3876,Z818⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2593 u116 116) u122 122),Z4125,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z1797 100),(R (R Z3181 u58 58) u64 64),(R u65 Z129 65)⟩,⟨Z503,(R u121 Z2093 121),Z3617,Z503⟩,⟨Z969,Z2374,(R (R Z3924 u27 27) u91 91),Z969⟩,⟨Z1328,(R u56 Z2764 56),Z4166,Z1328⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3258,(R u100 Z186 100)⟩,⟨(R (R Z586 u16 16) u28 28),(R (R Z2167 u108 108) u122 122),Z3710,(R (R Z586 u16 16) u28 28)⟩,⟨(R u85 Z1062 85),(R u15 Z2400 15),Z3958,(R u85 Z1062 85)⟩,⟨(R u32 Z1501 32),(R (R Z2853 u117 117) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1937 101),Z3325,(R u65 Z440 65)⟩,⟨Z651,(R u37 Z2281 37),Z3816,Z651⟩,⟨(R u21 Z1133 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4049,(R u21 Z1133 21)⟩,⟨(R Z1548 u96 96),(R u121 Z2940 121),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u100 Z1750 100),(R u57 Z3111 57),(R u65 Z71 65)⟩,⟨Z488,(R u56 Z2025 56),Z3521,Z488⟩,⟨Z901,Z2358,Z3881,Z901⟩,⟨(R u121 Z1268 121),(R Z2641 u116 116),Z4132,(R u121 Z1268 121)⟩⟩,⟨⟨Z149,(R u100 Z1801 100),Z3198,Z149⟩,⟨Z510,(R u121 Z2106 121),Z3632,Z510⟩,⟨(R (R Z988 u81 81) u91 91),Z2383,Z3933,(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1339 u122 122),Z2796,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1891 101),Z3291,(R Z298 u69 69)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z2191 u44 44) u59 59),Z3719,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1078 21),Z2413,Z4023,(R u21 Z1078 21)⟩,⟨(R u32 Z1513 32),(R u56 (R u52 Z2860 52) 56),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z459,(R u37 Z1959 37),Z3333,Z459⟩,⟨(R Z694 u16 16),(R u101 Z2316 101),Z3832,(R Z694 u16 16)⟩,⟨(R u85 Z1167 85),(R Z2484 u108 108),(R (R Z4057 u27 27) u91 91),(R u85 Z1167 85)⟩,⟨Z1553,(R u121 Z2944 121),Z1553,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
