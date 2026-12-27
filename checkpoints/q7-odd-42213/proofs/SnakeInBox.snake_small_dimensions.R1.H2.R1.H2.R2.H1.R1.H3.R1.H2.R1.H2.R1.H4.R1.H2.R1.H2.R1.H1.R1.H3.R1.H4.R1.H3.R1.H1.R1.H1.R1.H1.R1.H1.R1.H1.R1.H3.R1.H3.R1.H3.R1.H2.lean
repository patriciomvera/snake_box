import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274616862) (lf 155653) (lf 155653)) (lf 30239321546759) (lf 13289160840) (lf 15906513073)) (node (node (lf 10268844169) (lf 13087719478) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 15101206673) (lf 17249018081)) (node (lf 117110136283283) (lf 105015777091751) (lf 68725987057741) (lf 3522871)) (node (lf 10404224882845128286226) (lf 516155) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1679437) (lf 1859795)) (node (node (lf 113809185431687) (lf 15301640259) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 1744981) (lf 3383707)) (node (lf 17044108140551) (lf 136901614182553) (lf 123709890928797) (lf 3342663)) (node (lf 121508719763613) (lf 21475344432) (lf 13208364209366475784230) (lf 9663922192))) (node (node (node (lf 1543626759) (lf 1335403) (lf 1543626759) (lf 1543626759)) (lf 828759099802173604) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 10403094675) (lf 16644735060) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 52232641372183) (lf 3244315)) (node (lf 100615582834835) (lf 16845889723) (lf 6510338127) (lf 3424599)) (node (lf 123156108116112) (lf 14295867589) (lf 1007723) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 15771959336) (lf 22541666164743) (lf 22541666164743)) (lf 1532067) (lf 14966972559) (lf 141304224522429)) (node (node (lf 46731190542357) (lf 15301697636) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 14832853147) (lf 3260715)) (node (lf 153933305790472) (lf 68723570810909) (lf 122610177982670) (lf 3424615)) (node (lf 55528894341157) (lf 14430101703) (lf 9298226494919463764140) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 1597470) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 745549) (lf 130857723101360)) (node (node (lf 24740957921293) (lf 125356540198966) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 5839167571) (lf 3195139)) (node (lf 99516071190661) (lf 828762948696850582) (lf 68725718556701) (lf 3375425)) (node (lf 120407060603027) (lf 4228243487) (lf 1876069) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1597475) (lf 11074084997) (lf 11074084997)) (lf 3288670247) (lf 6241755205) (lf 2097401)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 3288703017) (lf 1531270608053633044) (lf 3293455)) (node (lf 47830433718279) (lf 1116994424628641944) (lf 139103053717709) (lf 3260747)) (node (lf 8117414157133615939732) (lf 581699) (lf 130857387704518) (lf 9664225296))) (node (node (node (lf 79187223900077411688054791) (lf 16912449571) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 828759099802157192) (lf 7449747535) (lf 2072701)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 1540282755446259734) (lf 3522845)) (node (lf 118209782161559) (lf 1548349) (lf 6376087583) (lf 3391835)) (node (lf 319523) (lf 14295801989) (lf 2056427) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 53331750395921) (lf 1153060609606779068)) (node (node (lf 29139004465157) (lf 15435915366) (lf 29139004465157) (lf 29139004465157)) (lf 101716973625493) (lf 14698569883) (lf 3211569)) (node (lf 101715094462601) (lf 139100906021021) (lf 193520556818524) (lf 3178861)) (node (lf 125905692598437) (lf 14430036103) (lf 7449731119) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 15301640222) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 1695949) (lf 1007699)) (node (node (lf 112710479093893) (lf 16644489270) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 5839151123) (lf 3293443)) (node (lf 117108525670533) (lf 101717107974297) (lf 123709890978005) (lf 3522881)) (node (lf 1286173) (lf 4228309023) (lf 129757741859012) (lf 3359103))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 14027432133) (lf 17181909176)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 121510330785941) (lf 3211543)) (node (lf 47832446984211) (lf 4094124083) (lf 9298167940976811278492) (lf 3293521)) (node (lf 10551960982613777399830) (lf 1630403) (lf 1071983720075411622) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 11274838056) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 7449862223) (lf 1711436586065559612)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 118211594469526) (lf 3178789)) (node (lf 963853893275631750) (lf 68723570860085) (lf 6375989279) (lf 3318163)) (node (lf 1368227) (lf 125907840311429) (lf 13429720636300764741676) (lf 125354526933016))) (node (node (node (lf 10268778631) (lf 123157382692916) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 15101206735) (lf 210014909087806)) (node (node (lf 83417800140907063963435012) (lf 2031723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846776247694688404) (lf 53332555817045) (lf 3391797)) (node (lf 720660063086346376) (lf 139100905906333) (lf 141302345490653) (lf 3309935)) (node (lf 125906229502117) (lf 127008023044231) (lf 16040714415) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 2031646) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 16040468655) (lf 14698602707) (lf 3449251)) (node (lf 1237015) (lf 136901614297241) (lf 121510733455517) (lf 3260741)) (node (lf 51131384569877) (lf 175926021685296) (lf 1892455) (lf 3506559))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (lf 101716705222821) (lf 15906480325) (lf 8389615675)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 117112082825364) (lf 3424537)) (node (lf 47832446984199) (lf 12819341499) (lf 53332690034719) (lf 3490133)) (node (lf 123705863938201) (lf 55531042086981) (lf 1925227) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 16040730831) (lf 141304224768189)) (node (node (lf 46731190509587) (lf 15772418144) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 6376087635) (lf 3522857)) (node (lf 1253401) (lf 4094009373) (lf 1008928926708973774) (lf 3490145)) (node (lf 29140078370853) (lf 56630687948871) (lf 16980484301) (lf 16644243480))) (node (node (node (lf 92919001325701) (lf 15772057652) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 14027432081) (lf 1720442135247568958)) (node (node (lf 99516071190675) (lf 16913465468) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711958) (lf 68725718605853) (lf 3359031)) (node (lf 828750302635262088) (lf 1135011022027194524) (lf 1153045214564942032) (lf 3506547)) (node (lf 8412526037914533249156) (lf 14027382921) (lf 17248936145) (lf 16644276252))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 13960265864) (lf 17248690353)) (node (node (lf 11342585993) (lf 116560447045686) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 1712273) (lf 141304157634784)) (node (lf 86321931657349) (lf 101717107859607) (lf 53332555702301) (lf 3359035)) (node (lf 10404369013426501156891) (lf 4228309039) (lf 6913040483) (lf 3219847))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 5436448837) (lf 1859763)) (node (node (lf 95667176464518) (lf 15302418532) (lf 95667176464518) (lf 95667176464518)) (lf 1450033) (lf 51132995510293) (lf 3178761)) (node (lf 30238650343447) (lf 833265998702641304) (lf 139103322218701) (lf 3162443)) (node (lf 121508719730829) (lf 21475328048) (lf 131407143526599) (lf 9663963152))) (node (node (node (lf 2617368583) (lf 1925283) (lf 2617368583) (lf 2617368583)) (lf 792726454291169416) (lf 1695823) (lf 16980598971)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 1540282755446358086) (lf 3277083)) (node (lf 118207768879251) (lf 12550824091) (lf 6510338079) (lf 3490135)) (node (lf 123156108083344) (lf 15369609413) (lf 1941739) (lf 98966247473176))) (node (node (node (lf 13745036271621) (lf 16644374568) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 139104127525053)) (node (node (lf 29138736029701) (lf 15772450916) (lf 29138736029701) (lf 29138736029701)) (lf 101716973740197) (lf 14967070931) (lf 3309867)) (node (lf 153933305774088) (lf 95509714816837451367415836) (lf 1843297) (lf 3211625)) (node (lf 55528894275589) (lf 15503843527) (lf 1957999) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 14227767326) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 647235) (lf 1153052362329948336)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 6107603027) (lf 3227907)) (node (lf 117108257235077) (lf 855785096552431766) (lf 68725718491165) (lf 3408193)) (node (lf 120409073885339) (lf 516143) (lf 6778560549) (lf 3441021))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 3288670245) (lf 7315497029) (lf 17181909176)) (node (node (lf 97317584773257) (lf 1597547) (lf 97317584773257) (lf 97317584773257)) (lf 3288702993) (lf 12544200348022960848916) (lf 3391763)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 121510330736797) (lf 3293515)) (node (lf 8117414157133615939724) (lf 680003) (lf 130857387704486) (lf 116557896908816))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 5436465167) (lf 68726792364093)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 12617996332616565440534) (lf 3359007)) (node (lf 118209782145171) (lf 4094124085) (lf 6376054863) (lf 3178845)) (node (lf 417827) (lf 15369543813) (lf 1941613) (lf 116558433779736))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 1513254010252525584) (lf 1139548160517701820)) (node (node (lf 46731190509573) (lf 15772467302) (lf 46731190509573) (lf 46731190509573)) (lf 846777897163571364) (lf 16846119067) (lf 3326257)) (node (lf 101715094446217) (lf 103915996946589) (lf 1585320401457348688) (lf 3309933)) (node (lf 99517145063557) (lf 15503777927) (lf 13503516619794991923246) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 15435874334) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1679555) (lf 1007667)) (node (node (lf 918820095555379332) (lf 138550679928886) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468943) (lf 14430150867) (lf 3326211)) (node (lf 117110136348821) (lf 136901614297269) (lf 139103322218715) (lf 3547567)) (node (lf 33537051025429) (lf 4228243487) (lf 129757741858980) (lf 3383707))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 92919941079177) (lf 14832771277) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 121510330671253) (lf 3277079)) (node (lf 30238650327047) (lf 4094124059) (lf 1826911) (lf 3375445)) (node (lf 10551960982613777399822) (lf 1728707) (lf 6913040425) (lf 9664552976))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 7449731087) (lf 14020088513050138345532)) (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 122060220711062) (lf 3211559)) (node (lf 963870386017198226) (lf 4094074925) (lf 105784551419033653416149022) (lf 3375457)) (node (lf 1466531) (lf 125908377182341) (lf 16980484325) (lf 126454038577176))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 14027448465) (lf 210014908956734)) (node (node (lf 83418980732527781374738436) (lf 2031851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 68725987057755) (lf 3424565)) (node (lf 828750302635278484) (lf 851282596235411612) (lf 123710025113761) (lf 3342703)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 131407143362735) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 16912449566) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1794243) (lf 2056419)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 12819226791) (lf 14430134419) (lf 3514795)) (node (lf 17044108140563) (lf 101716973658265) (lf 139103053766813) (lf 3342661)) (node (lf 10478164998020038557708) (lf 175926021685296) (lf 6912794663) (lf 3539327))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 13758931085) (lf 1007707)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 797232803100295312) (lf 990909030104334484) (lf 3490073)) (node (lf 84022336846697872777953286) (lf 12685107355) (lf 53332690001999) (lf 3539285)) (node (lf 123705863938193) (lf 55531042021381) (lf 893035) (lf 10200793112))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 14966972615) (lf 139105067180253)) (node (node (lf 46732801122323) (lf 16644833376) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3162411)) (node (lf 1261021641035644936) (lf 8389107757) (lf 123160269373654) (lf 3514795)) (node (lf 55528357437477) (lf 47834057990151) (lf 16980484269) (lf 138548666662936))) (node (node (node (lf 10268778629) (lf 16644472884) (lf 10268778629) (lf 10268778629)) (lf 15906349229) (lf 15101206733) (lf 17249050873)) (node (lf 117108257235091) (lf 1396146124410372118) (lf 53332555767885) (lf 3408183)) (node (lf 1269787) (lf 1564735) (lf 1013431976714698912) (lf 3539315)) (node (lf 8412526040113556504708) (lf 13960265924) (lf 16040730801) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 12214255646) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 13960249480) (lf 140753462198480)) (node (node (lf 11342651529) (lf 117659958689846) (lf 11342651529) (lf 11342651529)) (lf 4228259887) (lf 15101206673) (lf 3162371)) (node (lf 99516339658901) (lf 855785096552530086) (lf 68725987057693) (lf 3277117)) (node (lf 10404369013426366930962) (lf 4228309023) (lf 15504023779) (lf 3375485))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 6241787981) (lf 1728691)) (node (node (lf 113261375774854) (lf 15435874371) (lf 113261375774854) (lf 113261375774854)) (lf 3288719401) (lf 1531274456545771588) (lf 3211535)) (node (lf 47830836387863) (lf 1116994424628740264) (lf 123709890863261) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1597507) (lf 127008828350631) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 2031651) (lf 2617434119) (lf 2617434119)) (lf 828755251310133384) (lf 5436465223) (lf 16846119099)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 1540282755446358038) (lf 3293467)) (node (lf 100615582834823) (lf 16845856923) (lf 6376087639) (lf 3539287)) (node (lf 1335331) (lf 13758931077) (lf 1958123) (lf 100065759117336))) (node (node (node (lf 22541129293829) (lf 138549740404776) (lf 22541129293829) (lf 22541129293829)) (lf 1417261) (lf 1712209) (lf 1153060609606910172)) (node (node (lf 46730922074117) (lf 16644866148) (lf 46730922074117) (lf 46730922074117)) (lf 101716973740181) (lf 16846151899) (lf 3326251)) (node (lf 101715094462613) (lf 103916399665309) (lf 1585320401457348688) (lf 3309929)) (node (lf 88255274378863047984037892) (lf 13893165191) (lf 7449927759) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 14362001438) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 745551) (lf 140753461969072)) (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 5704933395) (lf 3252619)) (node (lf 117110136316053) (lf 855784546461073558) (lf 105181121531399715726917660) (lf 3440961)) (node (lf 119859250954395) (lf 516127) (lf 59930162274341) (lf 3506557))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 3288670217) (lf 5167947789) (lf 17181909176)) (node (node (lf 7674638247921714299016) (lf 2031683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 1531274456545656852) (lf 3178773)) (node (lf 30238650327059) (lf 1531963) (lf 139103053717661) (lf 3342667)) (node (lf 8117414155484147122316) (lf 811075) (lf 127008761233574) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 6375989319) (lf 1711436586065690716)) (node (node (lf 7748434236364146507923) (lf 15772336214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 122060220809414) (lf 3490079)) (node (lf 118209782145159) (lf 4094124061) (lf 52232641437727) (lf 3277149)) (node (lf 811043) (lf 125908377247941) (lf 68726792429645) (lf 117657945423896))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 15101206735) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 16644882534) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3227955)) (node (lf 101715631349897) (lf 139100905971885) (lf 193520556818512) (lf 3211631)) (node (lf 125906229469349) (lf 127008023109831) (lf 16040911055) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 876574) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 1794253) (lf 811091)) (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 14698586323) (lf 3350935)) (node (lf 117110136283269) (lf 101717107875993) (lf 123709890977949) (lf 3178821)) (node (lf 51129237069845) (lf 12819316910) (lf 125909249589412) (lf 3408255))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 15906513101) (lf 1024123)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 120960574963908) (lf 3375385)) (node (lf 47830836371463) (lf 4228341811) (lf 53332690034775) (lf 3391829)) (node (lf 10551960982613777367054) (lf 1859779) (lf 24160026724) (lf 16644177936))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 14027448519) (lf 1711436585126035516)) (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 1794139) (lf 3309863)) (node (lf 963870386017198214) (lf 4094074909) (lf 123710025195735) (lf 3408225)) (node (lf 1859747) (lf 8412670172895966150788) (lf 15906676941) (lf 10201423896))) (node (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 15101206733) (lf 1720442135247568958)) (node (node (lf 83418980840616371454885892) (lf 16912449643) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1499191) (lf 53332555816989) (lf 3506485)) (node (lf 828746454143238280) (lf 1135011022429913244) (lf 141302345490593) (lf 3359091)) (node (lf 6641602578041397330052) (lf 14027382981) (lf 1076488969238724782) (lf 10469859356)))) (node (node (node (node (lf 2483101701) (lf 11274616867) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 1925339) (lf 2056403)) (node (node (lf 9961593105863934074886) (lf 15033172035) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11745419407) (lf 14698569875) (lf 3547567)) (node (lf 30238247673875) (lf 136901614280873) (lf 123709890928845) (lf 3211591)) (node (lf 88521223348365) (lf 21475344444) (lf 61029808365639) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 15906611405) (lf 1007675)) (node (node (lf 82814444134824463330082835) (lf 14227955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 120960574849172) (lf 3522841)) (node (lf 84023517438318590189256710) (lf 16845873339) (lf 6510338135) (lf 3359063)) (node (lf 123705863905425) (lf 11953868503918561476612) (lf 909419) (lf 10200834072))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 16040714439) (lf 141304224653533)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125460) (lf 14967087323) (lf 3195179)) (node (lf 153933305790484) (lf 8389107741) (lf 123160269373646) (lf 3539297)) (node (lf 29139809902597) (lf 56630687883271) (lf 139104127590605) (lf 10469228572))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 123709085556881) (lf 141304224751841)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 68725987057749) (lf 3424567)) (node (lf 32437673631771) (lf 4228341815) (lf 1153045214564941984) (lf 3252619)) (node (lf 1368103) (lf 114362498449544) (lf 17248919761) (lf 286750))))) (node (node (node (node (node (lf 1204357) (lf 548894) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 647245) (lf 140753462198448)) (node (node (lf 6198790635083801870468) (lf 123157516910646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719375) (lf 1728595) (lf 3187075)) (node (lf 117108525703317) (lf 855785096552530070) (lf 68725718556749) (lf 3350935)) (node (lf 102814874558611) (lf 516151) (lf 8634112179769926238370) (lf 3391869))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 7315529805) (lf 137454121795762)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 1531274456545771540) (lf 3244303)) (node (lf 30238247673863) (lf 1116994424628740248) (lf 139103322218653) (lf 3244363)) (node (lf 8117288054694580748428) (lf 565315) (lf 131407143297191) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 2031779) (lf 4764917767) (lf 4764917767)) (lf 828759099802173576) (lf 6376005711) (lf 1135045110511911098)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 1540278906820018198) (lf 3326235)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 52232909938719) (lf 3359067)) (node (lf 303139) (lf 15369674949) (lf 1925347) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 53331750412305) (lf 1153060609606910140)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 14967070875) (lf 3178801)) (node (lf 101715631349911) (lf 139100906021045) (lf 1585320401457348688) (lf 3342697)) (node (lf 99517413531813) (lf 15503909063) (lf 7449927727) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 15033171998) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 12175328519692063703106) (lf 140753327751344)) (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 6107619411) (lf 3260675)) (node (lf 99516339626117) (lf 101717107974313) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 119859250946194) (lf 4228341791) (lf 13134568224772871192612) (lf 3539325))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 7315628109) (lf 2039992)) (node (node (lf 7674638256168252850316) (lf 2031811) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 121510330785989) (lf 3277077)) (node (lf 47830836371475) (lf 4228358203) (lf 139103053652125) (lf 3178833)) (node (lf 8117414157133615890572) (lf 1614019) (lf 130857387475110) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 7449731143) (lf 1711436586065690684)) (node (node (lf 1220629) (lf 16644751446) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 122060220809366) (lf 3522847)) (node (lf 819738705199775878) (lf 8389107771) (lf 6376054815) (lf 3211615)) (node (lf 1351843) (lf 117111747289221) (lf 68726792429613) (lf 123155503644696))) (node (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 1712335) (lf 210014909087838)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 828761849185206420) (lf 1810525) (lf 3375413)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 193520556802128) (lf 3285391)) (node (lf 125905424130181) (lf 118211393151111) (lf 16040911023) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 1925150) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1695939) (lf 679987)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 14295916691) (lf 3416479)) (node (lf 6641530511650192507012) (lf 136901614297257) (lf 139103053766869) (lf 3227973)) (node (lf 51131384569883) (lf 4228358193) (lf 129757741613220) (lf 3441023))) (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 14832738501) (lf 8389615707)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 120960574963860) (lf 3408153)) (node (lf 47832447049751) (lf 94905178124558541550665754) (lf 6510338139) (lf 3424597)) (node (lf 88521223381137) (lf 1613893) (lf 24160026664) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14966989007) (lf 141304224768237)) (node (node (lf 29139004465171) (lf 15033262176) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 6376104027) (lf 3424553)) (node (lf 963870385950048390) (lf 8389107765) (lf 123710025162959) (lf 3440993)) (node (lf 1351717) (lf 1630279) (lf 15906676909) (lf 15771828248))) (node (node (node (lf 9731907717) (lf 12080472116) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 1712333) (lf 210014103650366)) (node (node (lf 86321931657363) (lf 16913358972) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973036711974) (lf 68725718605909) (lf 3522869)) (node (lf 828750302635278472) (lf 1135011022429847708) (lf 141302345474257) (lf 3391859)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 17248936173) (lf 15771861020)))) (node (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 96216999387271) (lf 15033983072) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 8043744303020015894674) (lf 3358983)) (node (lf 47830433718291) (lf 136901614280857) (lf 139103322218709) (lf 3227975)) (node (lf 103914654638221) (lf 175926021685296) (lf 61029808136231) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 101716705222793) (lf 15906480269) (lf 8255135803)) (node (node (lf 10134659219) (lf 15772319828) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1761367) (lf 3162395)) (node (lf 84023517546408279781031942) (lf 12819325083) (lf 53332690001951) (lf 3408215)) (node (lf 88521156264080) (lf 11953940561512599404548) (lf 876643) (lf 10939990040))) (node (node (node (lf 22541129293831) (lf 11275165736) (lf 22541129293831) (lf 22541129293831)) (lf 1925295) (lf 16040845519) (lf 141304224653501)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 16846135515) (lf 3244331)) (node (lf 1261021641035644936) (lf 68723570810925) (lf 123160269340878) (lf 3391845)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 139104127590573) (lf 10469269532))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488437388) (lf 1843409) (lf 17249050849)) (node (lf 117108525670547) (lf 101717107957927) (lf 53332555767837) (lf 3506487)) (node (lf 50029859676187) (lf 4228341791) (lf 1153045214564843680) (lf 3449251)) (node (lf 30239724216359) (lf 114362498449544) (lf 17248919729) (lf 1335326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x130a47dc3850739 0x1fe247ec3d90a76 0xd241aa866b0a5a 0x1ae43bf875691ff) (w 0x13f40ae85691203 0xb2c183490381ce 0x43c0f582f2920b 0x242631a8672920f)) (q (w 0x1224262490b8722 0x193430884a4921b 0x24463088672921f 0x244e038807b002d) (w 0x13223afc7890ebd 0x245635a86a10e7a 0x246629f891782c2 0x132248dc43b0129))) (q (q (w 0x39c16e491d8a7e 0x1cf2490c2bf123f 0x1e4c37c49238f26 0xbe4493c6b5124b) (w 0x24a607382bf02ba 0x1e1a495c5431215 0x24be3aa892d8f12 0x24ce2b489318c9a)) (q (w 0x6b249ac5cd0a02 0xa21dc43b086e 0x16aa49bc06100ce 0x4ac0ae49398c46) (w 0x25c05080ac9277 0xcec0c740a1883e 0x1ad20d3c1a7035e 0x24fe262893d9246)))) (q (q (q (w 0x2506339861305f1 0x1a6434d87970dfe 0x13124a1c7410e86 0x3fc00b49458c2e) (w 0x251e25a84b70066 0xbe24a4c61d096d 0x253609b894b857e 0x1e424a7c489094d)) (q (w 0x254e3c289518f26 0x18d42a786510ce6 0x153c4a184c492ab 0x134a4abc489026e) (w 0x12e24acc55707c2 0x257608a895b8792 0x185c1aa80df05b9 0x2476092891c92bf))) (q (q (w 0x258646185d31171 0x12da4b1c31d0c5d 0xc7c3184965821a 0x25a6190863092cf) (w 0x25ae39e87930e65 0x1c924b6c7890e15 0x1e4c3a947258f06 0x15b44b8c79112df)) (q (w 0x130c4b584a892e7 0x1a843ba861892eb 0xc6c18f88628eeb 0x25e63bf86f292ef) (w 0x1624bdc31d0c61 0x2494377405987d2 0x25fe3c4873492fb 0x174c2c849818eaa))))) (q (q (q (q (w 0x25be4b7873c9307 0x1d624c2c3e70b59 0x262638789878eb6 0xe644c5c96d0de1) (w 0x1e644c3856a931b 0x26463aa856a931f 0x1cda4c9c3e709a1 0x184433749958efe)) (q (w 0x12b44c08566932f 0x26661e084b48acf 0x25dc426832110f5 0x26761f484d29337) (w 0x1c224cfc3870ce5 0x1ac409d49a18f26 0x268e49287088277 0xb824d2c3a105ee))) (q (q (w 0x269e1cc870d12f2 0x26a63f2810d0fd5 0x12f2358c6b10279 0x11fc2c049ab8782) (w 0x21ec08688c0935b 0x26c62e9866c935f 0x103c37187510e55 0xb3c17649b384a2)) (q (w 0x5a4dbc101136b 0xfa400b49b98202 0x94434a86e49377 0x26f648884aa8dcb) (w 0x130a4dfc493096d 0xdbc33449c19222 0x414083886c9387 0x14b425b49a99352)))) (q (q (q (w 0x1464295841e938b 0x10042188402938f 0x272e3c486f09393 0x22be42388af002d) (w 0x273618a83211121 0x14bc4e7c5d90cd9 0x1ce43ad86f493a3 0x275625482df13a7)) (q (w 0x3fc25e49d7857e 0xbb24ecc3c10a56 0x277608989db86de 0xe844efc9a10f21) (w 0x278e3ad873893c3 0x9124ddc3b11375 0x26724f2c1cf03a2 0x6e40b849e78aaa))) (q (q (w 0x27ae31d867293d3 0xc224f6c5d30c09 0x148c2bc49ef8c4a 0x27ce30b84a893e3) (w 0x236a371c6e304a1 0x17d24fac8590642 0x10dc20f49f788ba 0x62427649f989ba)) (q (w 0x244426244ed893a 0x51c0a1801693f7 0x1ffc404801693fb 0x20340a381431013) (w 0x74c184882693ff 0xb2c4ed4a0183a2 0x280e4d1839c93b7 0x281635086f905f5)))))) (q (q (q (q (q (w 0xb744bcc9790f15 0x37c28283610ca2 0x251e4e38946940f 0x26e24e3c9790ca1) (w 0xe1c1ce49b9822a 0x1bc434b870b1413 0x2214505c2bf05ba 0x14143284a0d8426)) (q (w 0x19ec4688635141f 0xb8437986990f16 0x2836506885703be 0x12f424a843d083d) (w 0x9e40fa80310972 0xf1c2c885950462 0x37c1aa8a0d118e 0x18bc46681d110de))) (q (q (w 0xa41784a0d8c52 0x14a42198377080a 0x107c00b83c1097a 0x28463128495092e) (w 0xb3c509c4df0c4d 0xf241e08017083e 0x26e450884b9096e 0x284608884bc9373)) (q (w 0x107c00b852b0782 0x28564a38495092e 0x107c4d5c52b1355 0x10cc25e4a17892a) (w 0x107c48983c1080a 0x1822489c495092e 0xfd420f85170bc2 0x12e425b83c1078e)))) (q (q (q (w 0x5a489c3b11226 0x244c50cc10b01f6 0x2040b849138762 0x287631a86509437) (w 0x251c1e784df0a61 0xb5c31384b9096e 0xf3e0b2814313fa 0x286425c89f9096d)) (q (w 0x27f62c988b893f3 0x133a50cc9250f09 0xbda4fcc49313f2 0x18d41c386511432) (w 0x1f2c18f886c9433 0x1f0c18987c4943f 0xc6418f88669443 0xe1c17b4a219442))) (q (q (w 0xe1c50182f69447 0x25b64b68786944b 0xd5c50c4a27873a 0x28ae08181789453) (w 0x15c0e883e31225 0xf1c2ca49138b4e 0x75c0ef87d1145b 0x5c21c8a10945f)) (q (w 0x125424b866b083e 0x1ee432189470a5a 0xd241ab83550fb6 0x19143134a118fae) (w 0x28ce23b84049463 0x44c50b4a358782 0x94c12e89b9128e 0x271c16d49b98436))))) (q (q (q (q (w 0xc8a50bc3610a0a 0x28d251bc2f50446 0x28de51b87c1046e 0x285a51cc3551449) (w 0x19ec3ed8a2f0c6a 0x28ee29e84c2945f 0x19443c286a10e7a 0x1f6c2828a2f0c26)) (q (w 0xc5c3e083550cf6 0x18bc3e18a370f8a 0xc4c4dc4a3d8c52 0x26e631781d1063a) (w 0x1f0451786171479 0x18a451b87c5062e 0x28be1eb87c30c5e 0x1bcc261861705b9))) (q (q (w 0x1e2c35086990e7a 0x33c29e86510f0a 0x1f6c25b83610a0a 0x1254319864109be) (w 0x1f6c1b08a18946f 0x1f0c25b84ef0a2e 0x28f624a8627057a 0x30c16b8a111449)) (q (w 0xaf417f87c5147a 0x107c24a8a370c4e 0x1ee44dc87c3145e 0xf8c3e6862f142a) (w 0x7441eb83b107ce 0x1f5c2d2805703fa 0xcc05f80169423 0x139425a84b7099e)))) (q (q (q (w 0x1db2517c49309be 0x28de2f5840f0e4a 0x1d0c4e04a3d8716 0x1bfc34c869b0f2e) (w 0xe1c29e82f70dfa 0x1d063bf87409383 0x29062618a3f8f2e 0x27043098617133e)) (q (w 0xe341d049c18a7a 0x29163bf86fc9487 0x19cc17b8a478f2e 0x292e09b87ba9493) (w 0x1b7c526c77d0d15 0xdb41314a4f8006 0x1b5e3bf86d694a3 0x1c9a528c36714a1))) (q (q (w 0x29362078003149a 0x1942498c9310ac9 0x1942529c6970f0e 0xafc16d4a55925e) (w 0x29663be872694af 0x269252dc2cb05dd 0x17742c949a5870e 0x297e15f82f694bb)) (q (w 0x29861b4837104c5 0x15b4531c9710ce5 0x1a4a532c38d0a86 0xb3c06646938d2a) (w 0x299e07e80168d2b 0x263a534c2d10c4d 0x1d0a4c7c92b0a86 0x29b637f8a6b8eb6))))))) (q (q (q (q (q (q (w 0x13f4537c7530ad1 0x1a8439e84c294e3 0x29ce2448a7194e2 0x98a4dac0fd1369) (w 0x43c4ed4a7585a2 0x1cf43508a6e94ef 0x29c253cc4c314df 0x122433d87db0a7a)) (q (w 0x1f2c1eb83e70f9a 0x2dc0c04a119422 0x29ee1c38a5e94e3 0x129a53ec3871491) (w 0x18a253fc4ff01da 0xe445244a119422 0xb7a540c6350a86 0x1e143284a8383ae))) (q (q (w 0x15a44c4839c950b 0x2a264c08568950f 0x1942545c35705b9 0x262c1ce4a8d944e) (w 0x21ba547c2dd1317 0x29542b44a9187ce 0x1834139860494ab 0x2a56537891c9527)) (q (w 0x2a4e3028a930bc1 0x2a5e14a82350435 0xe8c54cc96d0c9d 0xd5c5124a9b86ae) (w 0x29b417d4a9d857e 0x4ac15f84c9153f 0x49448c4aa18a7a 0x75c0ef89fc9233)))) (q (q (q (w 0x1c2c34b86f105b6 0xd5c54d83a30b96 0x1af634e86bc93fb 0xafc5124aa382c6) (w 0x2a9e4ca878a954b 0x172c1db864d095a 0x129a554c5930b2a 0x1ce4555c6510c22)) (q (w 0x1bd434c869b0f16 0x1a2c00146f38de6 0x1cdc25347398d1a 0xb743c586170d32) (w 0x58a556c6f30ca2 0x2ab2557c6970d6e 0x14f453c4ab186ae 0x2ad629e8a729567))) (q (q (w 0x2ade326861305f5 0x28c255cc06902c1 0x39c5584abb8932 0x2af637287729563) (w 0x119455fc5cb0c11 0x2b0e2b7864d1583 0x1a5c34c87550f16 0x1cde27e87350e6e)) (q (w 0x13f43a987851585 0x2b16215864c9587 0x1c2456182a30741 0x85c53a83069587) (w 0x33c2564a7583a2 0x2b2616582ea958f 0x1c0236cc69d0db1 0xb3c00b47018d3a))))) (q (q (q (q (w 0x98a565c2ed120e 0x1a7437b4acd841e 0x1bde52782508d3b 0x296a527c5cb0c99) (w 0x1bcc16e4acf8626 0x39c568c6130de7 0x13f4558cab106ae 0x13f45588a1095a7)) (q (w 0x2b5e36f825095ab 0x193456ccaa7094d 0x1c9e393840e95b7 0xdae1b5836504c5) (w 0x1952565c31d1596 0x18443284add92da 0x1a5c39a8787094a 0x2b8602d816295bf))) (q (q (w 0x2b8e37887890d6d 0x288a572c27505d9 0x39c16f4ae792fa 0x48c1c8892895d3) (w 0x236046827e95d7 0x2b22576c08b035d 0x1c341d04aef8626 0x2bce480856e95e3)) (q (w 0x164a57ac3131209 0xedc2544af78bbe 0x2bee09182fc95f3 0x288c57ec6130ce5) (w 0x249e493816095ff 0x25fc35b4b0185fa 0x1a1c34280029607 0x1a1e1c88afa8d0b)))) (q (q (q (w 0x1bfc17e83851035 0x4ac26387430d36 0x12240fe83d71126 0xbb40188a668d37) (w 0xb2c189836b15de 0x299e189862e8e87 0xf9c4688a110d36 0x2c1649186ee8d37)) (q (w 0x206a583c3d71475 0x1a8435a815d024a 0x39c2448b070e7a 0xf9c468869b10fa) (w 0x13fc2b4469b9422 0x2a7e54f84c6960f 0x200a584c1190991 0x14fc54a4b0b8a7e))) (q (q (w 0x129c581815c952b 0x2c361eb8ab49607 0x2c3e0e381cb15d1 0xe1c51189251585) (w 0x2b544b1886e9587 0x2c461f3869b161a 0x184c30b8737094d 0x18d4561473789fa)) (q (w 0x2c4410d82950e6e 0x15c0fe81d1110a 0xf9c34d8b0d0b4e 0xdec1ae839c8e6f) (w 0x1c2c0ae811915ea 0xd743284ac38d6e 0x1cd43c384a70c22 0x1d0c3f68ac30d2e)))))) (q (q (q (q (q (w 0x7441d88737042e 0x21bc46684fd00ae 0xf9c34d8b0d15aa 0x85c3a147359422) (w 0x2b2c10d473783a2 0x1e1c50e474383a2 0x15bc5608ab69587 0x1a8434c86f90eae)) (q (w 0x49c0b086b50d72 0x1a3434589370006 0xd6c1a782510dbe 0x226427e87871586) (w 0x58255bc8cb1066 0x24dc0018ac3824e 0x94436f868d0d16 0x1c2c504835b069e))) (q (q (w 0x215c55b86970d6e 0x1d0c1408295041e 0x3843f68737110a 0x1cd406780d501ca) (w 0x232c4668ad510de 0xec458688991066 0x28442d3805703fa 0x1ae234dc69b07ce)) (q (w 0x1d0e38687358efe 0x8ba55bc38505f9 0x19ec34d4acb83ae 0x13fc5448a7e8d37) (w 0x2a5e0e88a969513 0x18a256ac4891475 0xe0455e469b8d36 0x19bc33982910bd6)))) (q (q (q (w 0x58c57182de957b 0x26864d0873c961b 0x1a8439e891d1009 0x2c461f388b4923b) (w 0x19ec3144b139382 0xec41f189b8962b 0x86a4dcc5a500ae 0x185c17d4b1794ce)) (q (w 0xf4c2ca4b19898e 0x1be439e8b189637 0x26e612f89b89633 0x2c5a58ec74302c1) (w 0x15c0e889631372 0x141454a880a9373 0x2c5e1c38a8c952b 0x28441eb8a951621))) (q (q (w 0x2c5434d89b91186 0x2c5e31a8b16952b 0x220c0fe83d71625 0x22fc54a87eb0e6e) (w 0x26e434d83b100ae 0x1fae1ab864e8e6f 0x24dc35c80e302c5 0x1d5c34586990006)) (q (w 0x112436f856d0d1a 0x27f41548abd04a2 0x242433783810716 0x22f444a882f0b32) (w 0xa8c560468b8c6a 0x1e141d1856d0c9e 0x1a2a346c7090ea6 0x132430b84910252))))) (q (q (q (q (w 0x1a8439e87910986 0xd5c31a853d0d1a 0x2a84441821310aa 0x16942d381fd07ae) (w 0x230c39b886d1422 0x1a6c5888b150d36 0x46429984ce8d17 0x1adc3aa815d0ad2)) (q (w 0x141432887870d2e 0xd5c4a387e701be 0x1a662498893111e 0x23dc1aa89470ff5) (w 0x1a6415f8a9d144a 0x15c0fe81d10762 0x28e43fd46998926 0x18d447b8893128e))) (q (q (w 0xfb424986990c26 0x15c0fe81d10762 0x1a663458b151422 0x1a6e4688aa11125) (w 0x15c0e883b11429 0x1a6454e869a8d73 0xf5c0fe8a11162a 0xd5c48e868c8dbf)) (q (w 0x18d436f88850a7a 0x7f41eb86990d36 0x1a6658a8a110b4e 0x1a6e16e86130ca1) (w 0x1b7e34b86f10f0e 0x1afa48ec70b0739 0xa8c55f46bf8f02 0x251e29f881a926f)))) (q (q (q (w 0x26e6264896f0ad9 0x141450386171565 0xf4c25e49fd8c6a 0x246648c881a940f) (w 0x1cf4378895f1475 0x1ad435b86a10d2e 0x1c2c11683a28e7b 0x77c17086f10d2e)) (q (w 0x120c20283c711ce 0x58c02d80690f6e 0x1fec06f83550e7a 0xf5c46883e30d72) (w 0x219447b8a110d16 0xf9c58a86990426 0x1e1c02d8aae8e7b 0x10cc0678651080a))) (q (q (w 0xf0425a84b909de 0x15b23c3c6330c3a 0x1bc422486970eaa 0x1e441708abd0cde) (w 0x1a343f886a103be 0x14f413280cf078e 0x137c13184b7096a 0x1f8c3c3841f0c8a)) (q (w 0x1ae43f687df0fea 0x17241ab81d10762 0x16641f186330c3a 0x85c109868b0b4e) (w 0xf9c39e8a110d32 0x125c16986268d2f 0x33c551875c8d43 0x14f42b446f18ad2)))))))) (q (q (q (q (q (q (q (w 0x1e4c28287878ea6 0x4ac35c8b190fca 0x219c437887d10f2 0x28441eb81fd0d32) (w 0xf9c1f18737162a 0x18d432946998d16 0x1e9424186090b96 0x1e341d182a3055a)) (q (w 0x15a43ac875b0e1e 0x1f94282835d0a7a 0x21bc43c884d0d72 0xf9c1f187370b4e) (w 0x1a2c3178699062e 0x1d6630982dc8ca7 0x1a6e3c686f50d35 0xec41eb89fd1419))) (q (q (w 0x28441f387370b4a 0x1e46329868b07c6 0x13bc25e80271465 0x12541e4841f1566) (w 0x1a843138017090e 0x1ae43c886970fda 0x16941d883d703a2 0xf8c34c82ff07ce)) (q (w 0x194c345862f00ae 0x12f408887f68ca7 0xf2455984ef0a0a 0x1a843138017090e) (w 0x74432985c9119a 0x15c2d283b107ae 0x18bc34c82ff07ce 0x1cf443e46538d16)))) (q (q (q (w 0x194e58a87370ca6 0x288418f89c11521 0x194c0ac83d703fa 0xc64317468b8c5e) (w 0x29f234cc6530d2f 0xe444ab46a1857e 0x15b422485ea8d73 0x1db440d85430cee)) (q (w 0xd2c12886dd0f06 0x21241d08a250552 0x1c241c382bf11ea 0x1e5c37c87930ea6) (w 0x7f453d86fd0efe 0xc8410d88650502 0x224c02b81d10c5e 0x1bf6190862e8df3))) (q (q (w 0x1a2c32985990df1 0x1bca345c699162a 0x297a379c36101da 0x262c16d46f9870a) (w 0x132239ec3570e6f 0xe34339476d94de 0x1fd61b08a548f23 0x257e40282bf1451)) (q (w 0x1a2c27e81fd0d32 0x1a86350880493fb 0x1a2c34c863503fa 0x283624984ce8d33) (w 0x27e2508c8bf119a 0x74440683b107da 0x2844405865300ae 0x27f434c85330a7a))))) (q (q (q (q (w 0x27e6277864c8d33 0x18d40fe853d0d41 0x1a8454e88848d43 0x124c1e746a183fa) (w 0x86c12e86a107da 0x74431783190642 0x158c2d280570762 0xb6434586490ca6)) (q (w 0xc644af43cf8d32 0xd0c31345a583fa 0x16943174343868a 0x194c1e7880b09fa) (w 0x1a321a2c8170d16 0xd5c1c6867312a2 0x1a2c2d385430c6a 0x1c943a74345868a))) (q (q (w 0x2140bc43cf881e 0x1a3615683a28b4b 0x202a34cca6d098d 0xc7c31746a1826e) (w 0x1d3e43c89128e4b 0x1d3c4368b0b14e5 0x2a5c437821b04a6 0x74418c831f0642)) (q (w 0x1a2c329805707ae 0xd1631783e7068a 0xde213ac27506ed 0x267a1bac37504ae) (w 0x194e29e83798c6a 0xbf2345c97d05b9 0x18aa3a7c3a11346 0x1a0431449138626)))) (q (q (q (w 0x27f61e1859092bf 0x12e2508c385101d 0x14243794a158926 0x1e462a787908de7) (w 0x28a630684350c0d 0xe1c091892715f5 0x187c13782ea924f 0x129a139c2730cce)) (q (w 0x5fc4d94a398a12 0x95c1ca417d82fa 0x16142d6417f84a6 0x1c002815094df) (w 0x12642aa84cc82a3 0x52c24d84d094e7 0x2a460a588ae94fb 0x25ae486896b094d))) (q (q (w 0x2a562848ad90ca1 0x2a8602a80570611 0x2a8e2f285e71365 0x5da557c5850b55) (w 0xa41774abf809a 0x242a560c10902f2 0x185c2654ad98a9e 0x28060a48a009617)) (q (w 0x2c4623885570afd 0x2c4e2aa85150af9 0x16c258cc07b1455 0x5ca58fc5e307ae) (w 0x18c2590c177004e 0xce413a4b238d02 0x243213ac2ef05da 0x174c3334b25947e)))))) (q (q (q (q (q (w 0x153c5928ad8964f 0x13c2d64b25826e 0x2cae08684b89653 0xbba596c62305d5) (w 0x1a4c0014b2f8c46 0x2cc62aa84d28d27 0x2552599c3390729 0x7cc1774955871a)) (q (w 0x241414d8308966b 0x277c33b429b8596 0x190c14d8262966f 0x241414d8b329673) (w 0x2cf61f584029677 0x55a572cae505dd 0x25520abc007000a 0x1c4259fc35d0a12))) (q (q (w 0x28fc26247118e26 0x18d451fc54f0f22 0xb2c59d82ec9683 0x12e41e381f69677) (w 0x11fc2014b4385de 0x5540068152968b 0x556029830482a7 0x28023b0c77f0ec1)) (q (w 0x147c25b477f85ea 0x27f62ea89fc9403 0x25aa5a3c5850b51 0xac25c496b8912) (w 0x1b3e38986ce9693 0x2d125a5c6350ce1 0x18d43c84b4d87d6 0x103c52c8716969f)))) (q (q (q (w 0xe344f04717877e 0x4dc4494a59969e 0x153c4844b519036 0xb413b81f696a7) (w 0x246e017891a805b 0x872016c1cf0059 0x74c16b421d83a2 0x191e2e4864685af)) (q (w 0xfca2fac5c50be9 0xed42c343f38762 0x127e1d9849e8b0f 0x86a1eac3af07a9) (w 0x744110421b83a2 0x87e0e8821e8443 0x7da2f0c5c30bc1 0x73c0fa41f7839e))) (q (q (w 0x7e60e781f883eb 0x27da0fdc1cf03f5 0x16ec2e849f78b8a 0x8260e482088ba3) (w 0xefa164c1cb0591 0xea41ef43bf874e 0xef61d383bc87bf 0x7922f5c5bd0bd5)) (q (w 0xc5c31741e5838e 0x2ade09b8ab696ab 0x28ba139c36d04e5 0x14143fa4a2f8836) (w 0x2a8e2de8aa28feb 0xa050c0110141 0x1a2400146918d22 0xe34780028d13))))) (q (q (q (q (w 0x2f2024c69f0091 0x1b6c12840bd8d56 0x1a7e36e82508d1f 0xb22128c6e104a1) (w 0x1c0c19b42c98dda 0x1aae391840e866f 0x103a36dc729081d 0x1cb420746dd8e56)) (q (w 0x1b863a384da881f 0x186226dc74909b5 0x1dec30c46ed8eee 0x18663bc86188e07) (w 0x122365c7930d95 0x1e4c19b40498f26 0x1b863c986e0866f 0x136a05ec7890179))) (q (q (w 0x1e2437644db8f12 0x1aee3ad86ba8ddb 0x1b22366c75b0d99 0x1e0434746c98e26) (w 0x1aae3c086aa8d1f 0x1a7a344c7830d11 0x1df438f469f8f06 0xb263be82c88e27)) (q (w 0xa38cc76f0e31 0x1dbc12840038ede 0x1b6e3b786da84a3 0x1b12354c7510d51) (w 0x1d4439846c58ea2 0x1a463a886908e3f 0x1b1a36ec7510db9 0x1c1c37546c78e0e)))) (q (q (q (w 0x105e20b80168dd7 0x5a1d9c3b3002d 0x20a400b43af875e 0x1c8e45580168e0f) (w 0x5a1d2c3a5002d 0xed400b43b18762 0x104e2098016876b 0x5a20dc41b002d)) (q (w 0x228c00b472990a6 0x1cb644b80168e57 0x5a398c8b3002d 0x220400b47479136) (w 0x1d4645380168e93 0x5a3adc7c9002d 0x21ac00b476f913e 0x5e3f480168eef))) (q (q (w 0x107a00ac015083d 0x2c20f4779905a 0x46008841e8017 0x161a20fc8430ef1) (w 0x714383458783aa 0x1c1e4208722838b 0xed21d2c82b0749 0x207c39443b583aa)) (q (w 0x1ca641e872a8e47 0x1cc2395c8310e59 0x20d43a3472d9096 0x1d1e41387488e63) (w 0x1d6a3a4c83f0ea1 0x20e43b747518f7e 0x1dbe41187768eb7 0xc2a00bc7e1002d))))))) (q (q (q (q (q (q (w 0x14050477794ea 0x1de60388b4c8143 0x12f424b83c90765 0x1fea3bdc51f096e) (w 0x1bda3bec35506ae 0x7743c0c2c30582 0x10123c1c2e105ba 0x1e4e23f8789878e)) (q (w 0xbbc572802903ed 0x4400a88ae8f93 0x10123f0c8f30016 0xeba3f4c47f0796) (w 0x22ba40fc1450282 0xbe2414c1450282 0x16b2416c385026e 0x1c0417c48318426))) (q (q (w 0xbba429c79b1083 0x20b2435c1ed059e 0x7ac1774881857e 0xd743f248978596) (w 0x11c42bc489b86ae 0x228e24b83ae913f 0xe1415f868b1299 0x229e4a1890c8d17)) (q (w 0x22ae17c81231031 0x267a459c5e30ce1 0xc41754a758c7a 0x12342458a4c969b) (w 0x25fc4f982dc96af 0x2b445564b599396 0xc413c81f6955b 0x19a430f82eb05da)))) (q (q (q (w 0x47439c4ad18cda 0x27ae29b89ea96b7 0x58a5aec61d09a1 0x14e42b44b5f81ba) (w 0x4fc00186b28a73 0x3540938692827f 0x2d860b1816101ca 0x2d8e08e80d502b9)) (q (w 0x2d8403380610d25 0x25c42b44b6196c6 0x13c429b89eb16c7 0x2d9e16382f896cb) (w 0x14dc2b44b69823a 0x14e25b6c4f116d7 0x46c0ae453989e2 0x24442534b6f81aa))) (q (q (w 0x1d543a9897f12a2 0x190c3344b718ad2 0x2dd61c6881896e7 0x1c125bbc5431031) (w 0x1aba128c36304a2 0x13d45b543638006 0xe442a186768d5f 0x14cc08c89408e0b)) (q (w 0x1f825b5c4cd09a2 0x44c25b4b79886e 0x26625bec52d16f7 0x2dd41d04b7f8a52) (w 0x1a425c1c7111703 0x1dc0594b8581a2 0xe3c33940b38116 0x1840908160871f))))) (q (q (q (q (w 0x49e0938b5a970f 0xbe25adc3e70fe5 0x114c0be4b898246 0x1e5c0da81b10e0a) (w 0xe4437f8a450d9a 0x254435a417d8a86 0x89c309815b0ce6 0x33c0be868705f2)) (q (w 0x48c2778503096e 0x6c20bec5430722 0x2502522c79b0d9e 0x1d4c380894192a2) (w 0x13f42b74b8b8eba 0x170432788f4971b 0x17043264b8f8b76 0x2e4e31c86509723))) (q (q (w 0x2a425cac05b02b5 0xa243384a91829a 0x1aac3974b97850a 0xf9c2664b9988d6) (w 0xef4349871a9737 0x2b5a1dec3a70046 0x1cb2164c3350592 0x103a19ac14d0296)) (q (w 0x16ec5c846eb8dd6 0x2e462c186ec8e37 0x2e4a5cec2690ca9 0xd8c07a4b93869e) (w 0x19c072816281eb 0x12602486b486c7 0x1a225cfc1850365 0x2e865c381610236)))) (q (q (q (w 0x1026206840908d5 0x1d3406a80d10a1d 0x103639386db0e72 0x2e8e178861f0cd1) (w 0x2e962e085bd0cdd 0x2e9e1c0863d0ce5 0x2ea614282870369 0x16a25d5c1850361)) (q (w 0xccc0d94bad87ce 0x1ce456b837f073a 0x120c1ff4333970e 0x15b4224866e975f) (w 0xe041ce4bb18a82 0x2ed62498b7a9767 0xeba5dbc44b0ad9 0x2ed43ee4bb9806a))) (q (q (w 0x26fc4414bbb9016 0xd3c1bf839c977b 0x2e7e1438b9e86ff 0x129a561c0611585) (w 0x2e7205dc0d50176 0x124c4c94b9d84d6 0x220c0898bbc977f 0x1aec0ae4bbd8fce)) (q (w 0x124c08984ba9783 0x2f165da87aa9787 0x19ca5dcc1cf1771 0xe241d04bc78a82) (w 0x2f2e00a83b09793 0x2f362118427121d 0x2f3e36e876b0ba1 0x100a5e8c7730bd5)))))) (q (q (q (q (q (w 0x2dbc37b4bd388ca 0x1af41bf8363170e 0x2f5615482a50e22 0x2e4c5e684471365) (w 0x1e3c2b785690a72 0xa945ea873b0eba 0x1bda223c4fd0552 0x2e1c5b7838906b6)) (q (w 0xe841d1837f06c6 0x15a43ae87110d7a 0xd3c5d9437f89fa 0xa9415486e28713) (w 0x17bc10b85aa8a73 0x2c00887308def 0xe225d9c8cd002a 0x25443394bcd8e22))) (q (q (w 0xd2450e4bd58e12 0x2e041cb890897af 0x1d743a9871112a2 0x18d45bb856914aa) (w 0x23045da87f8872f 0x2f6627784fd0a0a 0xab430784830f69 0x19342e58b810546)) (q (w 0x1c4449686350d06 0x2ddc2b4875d0eaa 0x233c5ec86490ac6 0x2f6e54884ce97b3) (w 0xb3c0808ae51685 0x5342684b4392ba 0xf845bc4bdd87d2 0x29f425b84b909ce)))) (q (q (q (w 0x22bc0a58101019a 0x25741658bdb17ba 0x1c441ce4b798926 0x2f865ea839c97bf) (w 0x18f42878be3869a 0x1aac4d9874b0702 0x2f9e3cd867297cb 0x2d825d3cba71365)) (q (w 0x103c5f2879b0d7a 0x2f9615482a5174e 0x277438082bd1155 0x27ac46087f90f36) (w 0x21145f284f109ea 0xe1c47c88ad11e2 0xbc40228aca9157 0x58c1b180cf081a))) (q (q (w 0x103639a86d702c2 0x19d23a1c74302c5 0xe7422982510c7a 0x1c441c68b6f0666) (w 0x25443ae86cf0d7a 0x206415482a50ea6 0x22b4478884505b2 0x1d743888b8113bb)) (q (w 0x2b2e0338b791182 0x1e6c38886cf0665 0x1ce456b863d0cea 0xa94030806716de) (w 0x19da33ac38d0552 0x19d435a8be592a2 0x23c44228819071a 0x2cdc1d04675915a))))) (q (q (q (q (w 0x11242258675166f 0x13fc5ba8acb0ada 0x2e9a33acb791182 0x25441d082a50552) (w 0x15b43ae87530e22 0x13ec5ba86751732 0x22b4478884509e2 0x19d60348b791182)) (q (w 0x5741c6848d027d 0x1d7435e8b71094e 0x4fe2b4875512fe 0x1236297851b0fc1) (w 0xaa404e83331031 0x1ce435388f1054a 0x2b2c5c08845115a 0x1b3c09f80d501c2))) (q (q (w 0x15a43ae87110d7a 0x19c03080690cea 0x2f645bb88ad108a 0x233c4488b791182) (w 0x19d635e8362827f 0xcca353c75d13ba 0x1af4367836316de 0xe3433b879b0e22)) (q (w 0x15b4224844b1032 0x211415282a90d4e 0x8ba353c8ad11e2 0xc3412881fd03b6) (w 0xdec1c0838b0232 0x1b641d083a302c2 0x19aa0edc7110d7a 0x2dd459b46d98c86)))) (q (q (q (w 0x76c3ae856d0892 0x211416c84ff0d4e 0x2de446082cb11e2 0x38435381da93bb) (w 0x15a43ae86bd02c6 0x23c442282d913ba 0x27765bc88c10596 0xaa45cc8973174d)) (q (w 0x2e02565c2ad054a 0xdbc565840d0e1a 0x13c427d84ff0ff2 0x23e445688f1108a) (w 0x1a9404e440d8596 0x20645c38ba10666 0x76c15682a50552 0x58c1b180bb01c2))) (q (q (w 0x1af4367897f02c2 0x15a43ae87550e22 0x230409f89dd081a 0x22441658b7716f2) (w 0x22b4478884505b2 0x2ee4678bd911ca 0x1c340d881970739 0x57435a87350d96)) (q (w 0x12dc06788190246 0x2daa09fc49309de 0x1d743a9870112a2 0x1fe41f4813f0ad2) (w 0x2d0c4ae8b7d115e 0xe1c42382230926 0x13ec35388aa827f 0x23e409f88c109fe))))))))) (q (q (q (q (q (q (q (q (w 0x15b4224840e83b7 0x1c3c39a898716c2 0x76c1d08b370e1a 0x22b4478884509f6) (w 0x23e409f88c116ca 0x18f412841db870e 0xe744cf82a50552 0x38438889510742)) (q (w 0x15a45b8875d0ea6 0x2ddc09f88c103b6 0x2ec17a83870652 0x23e4478884505b2) (w 0x56411188cf17b2 0xa94154817c8177 0x5f64928940827f 0x17aa0edc3a10e12))) (q (q (w 0x27433c86a90ee2 0x10c10181ff0c26 0x25440da868705f2 0x58435a86cb124a) (w 0x2e6a021c3910246 0x178c337409d8926 0x16a414f82628667 0x176c30d86430b5a)) (q (w 0x100a206c66d0cd2 0x11dc3f0467987ce 0x291c49546a588de 0x137425b46a78d0e) (w 0x17b40ad855d019e 0x7f43cd85af0d7a 0x1aa62b186a71256 0x150c1bfc44706fd)))) (q (q (q (w 0x1dc65138a1c888f 0x1a1a455c6430ccd 0x1c4438083a1044e 0x25065b18908844f) (w 0x16ba4eec5431035 0x111c4734a278bde 0x228441d88e10cf6 0x2b2e3a183a09077)) (q (w 0x209433d84471125 0x1ce25a1c88d10fe 0x2d865c38b6f06c6 0x150c5b1c63514a9) (w 0x1bc627786f096d7 0x2a36282835d1519 0x2da254cca990739 0x2edc0da4b79948e))) (q (q (w 0x1ad439a86cb0eae 0x2dc23abc12302c2 0x2bc25c0c4ff01c2 0x5840218735055a) (w 0x1d4a021c1230eae 0x254457f475797ca 0x18d45464aff924a 0x2e863cd8676970f)) (q (w 0x15a25dbc5e30ced 0x8a41d049899312 0x2f9627e856897b3 0x2fa60e981cf05d5) (w 0x2fae0b189010ad9 0x5a5f6c4fd1125 0x2f2a5f7c113022a 0x17825e5c3e107d2))))) (q (q (q (q (w 0x2ac30482f104f2 0x24dc32641a18342 0x1e54388892d0742 0x15744cf845f0f36) (w 0x14645e584cd0a66 0x2eec25c84ef086e 0x1284249895d0226 0x18d43ee87ff102e)) (q (w 0x157426647ff870e 0x104420a849b126f 0x1b403b83d51012 0x204c1f3867907f6) (w 0x120c40d87ff0b66 0x1ffe40885630cf6 0x2fc631a83871519 0x20143ff867b1036))) (q (q (w 0x6923d0c3130f42 0x2ba3ffc2f1005a 0x1ffc1b581a30566 0x2be16780c70342) (w 0x117c230806d0e8e 0x133426884030aba 0x44c28c852b1796 0x1f9c4478bbd104e)) (q (w 0x120c249895d0942 0x11ac38f86e28343 0xb142e685cf0896 0x6d438d864d0ad6) (w 0x1b3c496898705f2 0x1e6c3ca87990e02 0x1a9c48581c903fe 0xe4409185430c6a)))) (q (q (q (w 0x1b4057872c8347 0x100c2ae845f08c2 0x23dc5e584cd09a2 0x13bc28c81a31096) (w 0x44c25c89bf0782 0x124c4ae82230ac6 0x1aa404e40af8906 0x1e6c3f98b5b044e)) (q (w 0x1fec353890b0406 0xe4409184930a86 0x237c11386a888d7 0x2f2c101879b099a) (w 0xf0428c86a71216 0x26fc41e88e311ce 0x11ac08980af0972 0x158c0d081230722))) (q (q (w 0x124c4ae85430446 0x2f1427781a2815f 0x1ec43d3879f0f6e 0x111a057c4a1015e) (w 0x224c43f888d104a 0x1c445ec41a19106 0x150c353890b0f36 0x16cc47744478722)) (q (w 0x111c021805b0cf2 0x22e2354c3910a86 0x1ecc1bf471f9076 0x1e8c3d587b70f52) (w 0x68438f86a90906 0xc4c33d8543015e 0xeba057c0bb0f42 0x12e41bfc0150022)))))) (q (q (q (q (q (w 0x209c08985190a56 0x12843f3888f177a 0x14641bf46a98926 0x44c25c89bf0782) (w 0x257442587fb11ee 0x249417c437f8926 0xe345c347a38e12 0x14140d147a99126)) (q (w 0x6c40c9815a8347 0xe4409186cf044e 0x11242d985ea844f 0x4fc372856b0ee6) (w 0x68c47a88491162 0xa941ac834d0ea6 0x89c3cd87050742 0x5f435a870911f6))) (q (q (w 0x4fe2a181230722 0x23ec09f835d11cd 0x48c2a1817d0e12 0x124c33d87a90722) (w 0x230a09fc7a10626 0x6841c881a31702 0x4fc33d871f0a86 0x2ec18987a1015e)) (q (w 0x4fe249895c815f 0xe8a0d0cadd0745 0x1b420141a392da 0x10022f5c3e9044f) (w 0x2fba382c9c907aa 0x146420f47738202 0x1cb23d0c0170762 0xe1c0be47b197e2)))) (q (q (q (w 0x16a414f821a82fb 0x1cd4578429f8b5a 0x1b424184028fff 0x100c02580869077) (w 0x1aa41f0846f09a2 0x4fc249822302b2 0x1aa433d87a88d53 0x1aa45a188828d53)) (q (w 0x29c05d8313100a 0x16cc40946a9815e 0x11bc2ae47a99022 0x25b6266840309ba) (w 0x1fcc47585190029 0x16cc353881095e3 0x1e841bf8af10406 0xf044b683e707c2))) (q (q (w 0x1dcc04384b9137e 0x29c111856302b2 0x11aa1bfc13f0926 0x25b44df8bbb0226) (w 0xdfc1f484d10096 0xdfe24984a10ac6 0x28bc235c5870c4d 0x25b429883e7083a)) (q (w 0x40425c89bf0782 0x21c3d88013059e 0x64409f84930ac6 0x1074272846a8ee7) (w 0x26fc2ae85af05ca 0x100c4b6846f0bf2 0x1334268804b00a6 0x19ec1bf877307d2))))) (q (q (q (q (w 0x29c111856302b2 0x171c2c3437f8926 0x11ae0438704883b 0x161e201802b07f5) (w 0x134c24c855d08de 0x11ac003814f09a2 0xe142a1804288d7 0x1c7c40840439026)) (q (w 0x1a42d980428e3f 0xf541fd404387ce 0x1574208846f0ee7 0x12c26884d30932) (w 0x10c23580050e0a 0x88c2b181590e3e 0xc4c354837f014e 0x76a021c0af0176))) (q (q (w 0x80c3a740a7870e 0x76e08084b8815f 0x15a41bfc981094d 0x1aa65a682ec88d7) (w 0x18a405d80430c5d 0x137c32340438176 0xfa40a684d28e3f 0x1ec624d83b28f43)) (q (w 0x20462b489710cdd 0xbb24b6c6350cdd 0x22124c0c11306d6 0x28be05d804314ce) (w 0x2bc62a1838d166d 0x20325a1c5b31191 0x23440218a2f088e 0x2ee05d8b150086)))) (q (q (q (w 0x2f22223c9711211 0xe1417c4971854e 0xe140da4a2f8246 0x81417b4b4d8246) (w 0x81c17d4b5b8706 0x1b8c56b8691024e 0x2eee15583a2824f 0xd043234bc586b6)) (q (w 0x2f661e381f69793 0x1e525f7c4690ad5 0x19f43164bf38dda 0x2fde22d83f297eb) (w 0x5e25fcc3e714f9 0x19925fdc07b0212 0x174c3324bfd8cfe 0x30063cc867697ff))) (q (q (w 0x165a594c04d1651 0x24bc2b54c038baa 0x301630884c4925f 0x25be2b4896f0989) (w 0x1fd2603c149099d 0x294c3ca47f58c6a 0x10b40cd4a538c6a 0x18b633d862c885b)) (q (w 0x27be0a489ef09a1 0x25ba604c0710765 0x13bc4b74c0b8a7e 0x5cc0258178981b) (w 0x2f661e48bd8981f 0xffa608cb2f0b29 0x1c541df4c1388ca 0x125425d47158d0a))))))) (q (q (q (q (q (q (w 0x175c0f88592982b 0x16a41a285aa982f 0x306e2c285929833 0x164260ec9230989) (w 0x124c2684c1f8b0a 0x308e5ec84bc9843 0x556165815515e9 0x29943a986111839)) (q (w 0x14c10f4a658ada 0x298e5318568983b 0xfea612c5851831 0x124c25a4c2787ce) (w 0x30ae1e384b49853 0x6c2616c47f0c1d 0x43c59a4197832e 0x30c60a68c20985f))) (q (q (w 0x2e761ad8b9d0745 0x136626b84d9094d 0x189a619c12b098d 0xafc16e4c358b0a) (w 0x2f065e086f4986f 0x30e625a8033096d 0x28aa61dc509162d 0xb3c5dc4a2b80f2)) (q (w 0xe8261ec2f305da 0xe1c4a14c3f870a 0xea46194c418a7a 0x14f45834c438756) (w 0x311623f8578960f 0x311e08883c90979 0x31261ae85090ee1 0xe72625c3e30b51)))) (q (q (q (w 0x1dd45424c4d86ae 0xeb41d582bf06ae 0x24604881a6950b 0x12e20d3c5851759) (w 0x3b416e4c4f878e 0x314e13c81f498a3 0x19aa62ac3e70801 0x161c3b94c578a5a)) (q (w 0x30b423f85d90ee7 0x2106420874498b3 0x165a62dc5851459 0x116c2684c5d878e) (w 0x2e2c2b44c5f899e 0x18a2630c3850246 0xafc5c44c638cfa 0x12dc21b84b89713))) (q (q (w 0x319e3d1839c98cb 0x2722634c2ad0741 0x2fcc1bc4c6b87ce 0xd7458b4bf38c6a) (w 0x31be1c3867098db 0x133a5c4c3911711 0x134a02ac4cd00aa 0x124c02a43ef87de)) (q (w 0x26760a3899c98e3 0x1bfa501c3851405 0xe140d88c738d9a 0x31de2d988a098eb) (w 0x28be0918c75145d 0x134c22b84990021 0x14c20189c909a2 0x174c2c94c75809a))))) (q (q (q (q (w 0x31ee02984d098f3 0x31f615f838705f1 0xe9c1d580e70951 0x199c173859298ff) (w 0x270610189c09903 0x2dfa641c0cf05b9 0x41c4e24c858926 0x1012644c493190f)) (q (w 0x18743344c8b88de 0x13a427084b6991b 0x324623a857a991f 0x324e23a83c307f9) (w 0x33264ac3c70979 0x50c07c82cf0936 0x25644f38010992f 0x326624b84b693cf))) (q (q (w 0xfba455c5d31155 0x326e2ab83ef828e 0x279a3f4c07b0fd1 0x1c40a383e91926) (w 0x324e24b8c4e93cf 0x165264ec3490351 0x18d45424c9f8b0a 0x328e1f385ae9943)) (q (w 0xa7a652c95f1159 0xd5c32a4ca787ce 0x32a61ab82da8cab 0x16145378c75053d) (w 0x22a418e88510086 0x22641f38ca5113a 0x2e863808ba08087 0x16b2655c49b1325)))) (q (q (q (w 0x31d61f3829f18ea 0xbe24b9c9730ced 0x161463a4cad8232 0x80c3538806995f) (w 0x19ec42888a51162 0x18a43e3831d0086 0x227443f87250c5e 0x2a12021c4bf194a)) (q (w 0x19ec458863509fa 0x329444e887f0c52 0x26fa452c04310d2 0x1c0c277869d1906) (w 0x22c431a83571942 0x229444a86290cf6 0xeac0218869057e 0x2fca021c87f075a))) (q (q (w 0x22741d683ab0a7a 0x226443f82bf194a 0x2143e443ad8086 0x310c39287c68f93) (w 0x14f41bc87970e82 0x329444e83ad10d2 0x10e43f80431132 0x10e0218b151161)) (q (w 0x26c21d6c107137d 0x10c456487f86de 0x22961e383fa8087 0x165a542c3e108de) (w 0x115c1fe4bf383ae 0x310e0a384d300e2 0x26fa641c53f0ad1 0xf1c6144ca1821a)))))) (q (q (q (q (q (w 0x32c624c84ce994b 0x1642659c6210b21 0x1884629c59518a6 0x32de23f8404996b) (w 0x324a65cc3550739 0x1c40bb4c9381f6 0x16140f785949977 0x32fe34b8042997b)) (q (w 0x330623f80850809 0xc2265fccbf1159 0x4341774cc38426 0xac0198174998b) (w 0x13402789ee998f 0x332e20a855c9993 0xeac1d4853f0985 0x6660cc839c999b))) (q (q (w 0x333e0f680f905dd 0x5d2668c08502ed 0x62406647c98f92 0xc3c1764189893a) (w 0x161c21c83d499a7 0x251417d4cd587f6 0x2c00a872a99af 0x1caa66cc8bf0022)) (q (w 0x1ec266dc0f90212 0x1ec626984cf07e2 0x33760f682cd05d5 0x29842f782b10c0d) (w 0xac41234cdf8cda 0x13c1f94ce1841e 0x338e1fd840508ba 0x339621784d7081d)))) (q (q (q (w 0x24ce27e86351265 0x912673c03503e9 0x18c2674c249052a 0x18d44084ceb862e) (w 0x298436c4ced89fa 0x3bc34946d984c6 0x13f456f4cef81b6 0x4400a875095bf)) (q (w 0x1a52678c7d70016 0xbe2679c4970202 0x248c492812b128a 0x30c17282d699eb) (w 0xb963c082dc85af 0x1e0631a8361141d 0xf7a507c51d1331 0x72c6544cf7888a))) (q (q (w 0x29ac4864ca9838e 0x25364a681370dfe 0x20841ab898b1951 0x2a0441283191676) (w 0x1ff40e581c9071a 0x33e633d88489317 0x20da4c5c0cf1316 0x33e24c5c98b0d02)) (q (w 0xbf437d89cb1952 0x72418c8825070a 0x33e608c87fd0c5e 0x262c67c87251041) (w 0x14141ae8a549317 0x1a41568aca99f3 0x2c40ce80ac9597 0x33ee2a18568833b))))) (q (q (q (q (w 0x101267ec9511221 0x85c5574cff8906 0x34061f38a6e955f 0x2dc2681ca671089) (w 0x6f40584d058a86 0x265c2624d07890a 0x34260348162932f 0xbba685c5d31835)) (q (w 0x4ac17d4d0d8c4a 0x34460f88af69a1f 0x313a194c2230651 0x18845164d138926) (w 0x345e31488449a2b 0x211268cc4650ad9 0x1ff268bcd170cf6 0x340c41281c90d4e))) (q (q (w 0x257c41b8d171092 0x1ff6317831f0f7a 0x340e31a853d0cdd 0x253a609c05b1825) (w 0x1ff4422494f89fa 0x289e1078a268ffb 0x1ff441089cb1951 0x1ff465488209a2f)) (q (w 0xe8c11681629a37 0x13bc24384b7019e 0x72c31a8a1d0eea 0xd5c35b870b039a) (w 0x32a434e878f0dde 0x20bc3fe88211a2e 0x20764228317103a 0x72440e8d0f1049)))) (q (q (q (w 0x207668b86fb0396 0x20943fe8a7b1041 0x343e0e48d170df6 0x1ef468783191089) (w 0x18bc422481d903a 0x1bbc68d481d903a 0x343c31a87749a1f 0x207424481cd0396)) (q (w 0x5be042816e839b 0x2c3c16f898b0f79 0x1ff441081c70396 0x73458a88488f7b) (w 0x20762968668839b 0x143a4c5c38d0739 0x7344224b0f884a 0x11143088a3a839b))) (q (q (w 0x1e3c3284d0f9762 0xd5c27e8d178c6a 0x1ef442488370d3a 0x2084314867b0d02) (w 0x2f740e247bd8ffa 0x13bc4df8c3901fe 0x20943c787df143a 0x18d4512869d142e)) (q (w 0x212441b83571952 0x72c0e4867b0d02 0x1ef44178493038e 0x1ff441081cd1066) (w 0x50c65541c58c52 0x183c22c85f4838f 0x124c4ad41c98c0e 0x176423d860e8397)))))))) (q (q (q (q (q (q (q (w 0x6f4242857e839b 0x1f7e2498a008f7b 0x1ff60dd84810165 0x1f1a0e2c1c51089) (w 0xc4c0aa47c7997e 0x208663f87c682ab 0x225a412c10d19b5 0x16ec672482f861e)) (q (w 0x20de18d8cce9067 0x3162422c53d14c9 0x10642af48498cfe 0xb3c41b455b8ab6) (w 0x100401987048abf 0x218c03988ae8067 0x13c427d840e906f 0x71406e8b84912f))) (q (q (w 0x21fe293887e81bb 0x1c52500c1e305bd 0x274c1704715838a 0x6b4003818e942f) (w 0x270a016c02d03ee 0x19b20c7c6410a36 0x248c66b4a658872 0x12042c04b85924a)) (q (w 0x57449e890c98b3 0x19445538a38927b 0x19b251cc6130c2e 0xef2553c5db06da) (w 0x7140b18161016a 0x31fe08f84c4877b 0x130c08f83d91499 0x1292526c1c5121a)))) (q (q (q (w 0x1a4c38a840f09ee 0x2b142524ca9838a 0x2b16496897f0a0e 0x71434286ad01e1) (w 0x50c07c817281e3 0x150c29e880c9957 0x4c409c80f0997f 0xb2c66940f18256)) (q (w 0xafc3d1839a999f 0x11409e47a3870e 0x134a09ec2f905ee 0x29ca669c04b009e) (w 0x1c841ef4a7387ce 0x247e160891e8e43 0x58266bc6210975 0x10942b44cdb824a))) (q (q (w 0x71455e4ce58ada 0x2a8e0e28aa2957b 0x1a123c1c1c50f05 0x7140014685838a) (w 0x1a260e286888007 0x1a4a5abc1c516ad 0x71439c4693838a 0x1a460e286908e73)) (q (w 0x1b92371c1c50dc5 0x71456b46e5838a 0x1a3e0e2868e95af 0x2e9a34fc1c50d3d) (w 0x7144d94ba7838a 0xb260e282c89367 0x94229cc1c50a71 0x7145b04251838a))))) (q (q (q (q (w 0x3d60e280f496c3 0xb92093c1c5024d 0x71467742e5838a 0x33be33d88c2838b) (w 0x22ba68dc67b19d5 0x100268ec0f70206 0x2bf45474d1f8792 0x103a690c38d0a86)) (q (w 0x1b541044d2399ca 0x1b6c3a646d58d22 0x1a4a693cb0f1a4b 0x35c0d881b30082) (w 0x6ca694c0e9032a 0x614020c1b10082 0x34a458780db038a 0x103c35586c70e96))) (q (q (w 0x15a42b68ce50892 0x261c38486cb0b7a 0x13742ae46ab8e1e 0x34ae34886e29a53) (w 0x34b65cc82ab1365 0x2254697c4ef137d 0x333441085691132 0x1aac491897f130e)) (q (w 0xe74384870b0e1e 0x19cc31e8d21019e 0xe3433b890913d6 0x24e418446ab8a86) (w 0x33360738a8e9133 0x2efc1f383030b5d 0x2f7c3cd4d218c5e 0x1aae1c686ab17bf)))) (q (q (q (w 0x1b6430f820b0611 0x9bc3044d318cd6 0x1a143514d3384f2 0x1b045cf406b80d6) (w 0x1a8e34887390dc6 0x11aa5cfc53d16e1 0x19da69ac53509e2 0x4ac49e4d378a7a)) (q (w 0x2c008875a9a73 0x103a69dc8d9002a 0x52c2674d3d8d26 0x174c3074d3f8936) (w 0x299621b8a649a83 0x9026a1c1df05bd 0x19926a2c2470052 0x7445664d478c3e))) (q (q (w 0xa6e188829a959b 0x4ea6a4c1491419 0x49449e413b8d12 0x94c12e83729a97) (w 0x353e1878ac89a9b 0x354629d85350e4d 0x2cd608483111669 0x12f2628c35518a1)) (q (w 0xff26a9c3c90216 0x4ac17c4d55804e 0x1c4c1ef4d57857e 0x52418443df8e4e) (w 0x5dc05f81788e27 0x356e1018a5e9ab3 0x2a8a57dc20315f5 0x357633889090a92)))))) (q (q (q (q (q (w 0x30761828c1d060d 0x1c826afc12b0991 0xf5c58447218d26 0x315c3fb4b09861a) (w 0x185c61947f791ee 0x306469d42fb85f6 0x164c67385909ac3 0x171c2e1825919cf)) (q (w 0x359624886ec9ac7 0x2afa6b3c0530435 0x12143024abf80a6 0x171460c88d90d02) (w 0xaec47985c70b86 0x3c26b4c25f04b2 0x29a011c4a50046 0x1322053c53d0256))) (q (q (w 0xec2078c53d1882 0x6dc0b8810301ee 0x16ac11a862e9ad7 0x35a42e385c511e6) (w 0x35b62498c389ad3 0xd5c3fb4d6f8a3e 0x170c2e4834906aa 0xd2c1a986e48fef)) (q (w 0x35ce34088d89ae3 0x24944e58a01024d 0xd2c1a9811d040a 0x24a44d287090e16) (w 0x22a42dc83a1199a 0xafc6b488eb0546 0x164c43c88e301ce 0x170c3178239063a)))) (q (q (q (w 0x48c40b411d8b8e 0xa8c43c87f70f46 0x47445f8963111e 0x23cc5aa888f070e) (w 0x49e190862c823b 0xdda0e2c1c51065 0x8e617582ef020a 0x23cc08e86fd0fad)) (q (w 0xe1c5aa888e823b 0x1e8e04084028b73 0x23ac3fbc5b311c5 0x20ea419c8611ad2) (w 0x233424d83b307d2 0x189c34088d9014e 0xb8c18f87d70c52 0x164c6b1862f006a))) (q (q (w 0x210c2e488330b22 0xaec15185c70b86 0x1fda12cc25f04b2 0x21846b488eb1ac6) (w 0x18bc12c888f0626 0x120c302411d823a 0x47608e88f284b3 0x31ea12fc6890d61)) (q (w 0x1aac40b42e380ae 0x171c2e185928b93 0x171408e86068d63 0x434176411d8b86) (w 0x251442986768b87 0x14f409583871882 0x1fde33d811c8c0f 0x2a722e4c3570b91))))) (q (q (q (q (w 0x218443c88338406 0xc64190831f111e 0x171460c88eb0c5e 0x35cc3fb88f70b8e) (w 0x167c5244843823a 0x14f462080f1128a 0x22a609583870c0e 0xc7444788610176)) (q (w 0x18bc42187d70626 0x23ac3fb88f70c6a 0x22fe2e385c51832 0x21e2466c4f31545) (w 0x23dc2c488bf0b92 0x1a9c40b45c98fee 0xc7444788610406 0x18bc42187d70626))) (q (q (w 0x306447587f711ee 0x1cda2e2c5c70b8a 0xc5c44785b9057e 0x171443c8d6306ae) (w 0x172447186b103ae 0x35cc31787f711ee 0x14f42b2411d823a 0x17160738b588b73)) (q (w 0x214a2e3c9890745 0xde44a185c9928a 0x1f5e1c3812b0d63 0x357a3fbc1df05b5) (w 0xb0416d48178a7a 0x214e16282f69087 0x21862a085e50cdd 0x1a423b4c68f0ed1)))) (q (q (q (w 0x12042bd487980ce 0x2b5c1008738911f 0x47c0948692917f 0x18e41a8864e91b3) (w 0xfc01e82fa8c73 0xe0437142fb8256 0x122456248e38716 0x23de0888a0691d7)) (q (w 0x20b2494c1fd05f9 0x262629f8137128a 0x26961cd822514bd 0x1aca503c10b02e9) (w 0x26ca09ec13d0006 0x1ce2359c97108ce 0x4744794c7b81de 0x130c227896c823b))) (q (q (w 0x1d3428648f38a96 0x33dc26146db8db6 0x4a4030816092db 0x33de2e7864e999b) (w 0x225a6afc3b90949 0x19fc43f4d6391b2 0x35a600f871490ff 0x57c226801f0e2d)) (q (w 0x10a448684d9098e 0x131e24484a70952 0x13660ef835505c1 0x15b26b9c0e71005) (w 0x7841704d75888a 0xd6c67b4d7786a6 0x35e633f89ac99ef 0xe626bdc47f07f5))))))) (q (q (q (q (q (q (w 0xc444ed4d7d8a72 0x47459c4d7f820a 0x360610c85ac9673 0x360e0ec835305c1) (w 0x103a1c7c63d071d 0x19dc339844f0c76 0x361e5cc856c9b0b 0x362631e832f0ce5)) (q (w 0x14343a68719077d 0xd5c47a43bf8852 0x6e44d6450d971e 0x141c27b87268e33) (w 0x362e2e985968e9b 0x1dd2421c3511085 0x1c5231fcad70c7e 0x1dd625384a90852))) (q (q (w 0x1c620c9c1930731 0x238c1ce4d8d8a4e 0x36461a9839a9b1f 0x364e0e981d10609) (w 0x16426cac1450e59 0x4c45b34d978c36 0x36662ef81f496cf 0x282131c11d04c5)) (q (w 0x4743bb40a1823a 0x298608e8a608eef 0x2a4a1b5c11d06d5 0x4745284a93823a) (w 0x2e08e800a94a3 0x52008c11d0021 0x4742064015823a 0x260608e8980881b)))) (q (q (q (w 0x279a5e5c11d1795 0x47463a49e7823a 0x337e08e8cde98eb 0x1b62657c11d195d) (w 0x47469846d9823a 0x47608e8acc9a63 0x2b363e380b50275 0x1b8a6cdc00b0edd)) (q (w 0x543a343838706 0x543964d9d8016 0x30460f68c109b3f 0x366e00a80111b35) (w 0x7a46d0c5d70b25 0x74c0e782ee9b47 0x219c07387c49b4b 0x35ce6b987ba9b4f))) (q (q (w 0x367a6d4c61305b5 0x1b8a6cfc00b0022 0x1f8a6d5c34b06a6 0x39c4384dad86ba) (w 0x36a43284daf8f9e 0x36c60428b449b53 0x5826d9c2b9048d 0x4940ae4db580ba)) (q (w 0xac415a82629b6f 0x353e0f68d4e9b73 0x304e0b18c130ad9 0x1f6a566c0ef1599) (w 0x136a6ddc81b024a 0x365444944db8c6e 0x36f601287749b2b 0x36fe1a981e105b5))))) (q (q (q (q (w 0x1e7e0dc81bd0f3d 0x3672133c2670745 0x188c4184dc18022 0x11142074cc39986) (w 0x15b45b68ce511b2 0x370e1d4853d01ca 0x1a4a104c28d0411 0xe6a6e2c0d501ca)) (q (w 0x174c6cb4b97972e 0x297c10486769b8f 0x1fe407087d88413 0x372e1db83fe9b93) (w 0x261c4868dc30985 0x2d026e1c48914d6 0x153c40c4b41824a 0x2c1c27f837e9b9b))) (q (q (w 0xd7454a437f8912 0xe546c94a958c6a 0xbb452882749b27 0x1d54641880284eb) (w 0x7a457b4dcf92fe 0x36ce0418db29ba3 0x1f826e9c5ef0b55 0x302c40c4dd58a2a)) (q (w 0xac410682469baf 0x376e33f8c589bb3 0x182a36dc3b90db5 0x31044864ddd8be2) (w 0x29ac2634ddf8a7a 0x1bec37f897f0d76 0x378609b8818898f 0x378427e84891bad)))) (q (q (q (w 0x378633f8bfe9baf 0x158257bcaf704c5 0x15e41ea845b082a 0x19fc6608db108fe) (w 0x378c29183d49bc7 0x2cb457b4de39982 0x92414a8a5119ba 0xdac1794af7848a)) (q (w 0x1ce46a84b2d820a 0x11541ea840499bb 0x2bda6a8c7050822 0xbe257bc1ed13ca) (w 0xe2c4844de58df6 0xb340f382629bcf 0xdac6f4c2ed05e6 0x37b627e8b029bd7))) (q (q (w 0x37be08780fd0e59 0x526f8c12b1bbd 0x200a6f9c5150a4a 0x37c443346b98d72) (w 0x57e17d815e9beb 0xbee1c389571031 0x1ffc0b04df79122 0x37e609288188fff)) (q (w 0x31e403c806f0769 0x157e0f6855f15ee 0x37520abc157198d 0xf0c2cb4dd58a4a) (w 0x4746e94dfb8baa 0x78c4eb411d84c6 0x2e5e1c58b969bfb 0xb846bb81e305ca)))))) (q (q (q (q (q (w 0x1c2c3ca873b0d3a 0x206a6ffc4a916b2 0xfca4abc38712ae 0x3806200840508aa) (w 0x165a701c5e30b5d 0x7bc1e582490bfe 0xf2c2cb4e0580fa 0x251416e4e0783de)) (q (w 0x2a8655083b09c13 0x3142705c0ed06fd 0x274e15f8a7f13a6 0x251e4a38d4b1035) (w 0x352a110c2950441 0xe144a64a7f8a7e 0x26ca706c53f129b 0x1742707c50709ee))) (q (q (w 0x1a2c40c47698ed2 0x28744a986529c23 0x25b64b685649c27 0xe7270ac4770c1d) (w 0x272c62847438e86 0x251e4a388dc9c2f 0x34f61ee83d91a79 0x2062701c3d71c05)) (q (w 0x385c37d4e0d9c1a 0x112c1498ba69c2f 0x1b3c3cc81b50cee 0x2434212874514d6) (w 0x14f424488451816 0x25d2605c38d16ca 0x22424bac3d7076e 0x236c70288291bbe)))) (q (q (q (w 0x1a946e54e058232 0x372e277851b094a 0x19ac698861b1ba1 0x1d544bf8dca9a63) (w 0x13bc2b48ab307ae 0x206435583491a62 0x14f404288470912 0x236c70587f90ba6)) (q (w 0x1dd401284a89a63 0x1dd64e5897f05be 0x13c40c186bf0da1 0x2f41a9834b03ca) (w 0xb7c25380010262 0x272c4bf877505ba 0x624489d3057e 0x314425486db094d))) (q (q (w 0xefa05ec9cb12fe 0xb7c25484a7004a 0x1bec4e5897f18a2 0x60e15f848905f2) (w 0x24320f2c3bb1bf9 0x81431f43bf9082 0xbdc6df896d0b06 0x1c0434e89230eaa)) (q (w 0xafc39d873312fe 0x19dc2cf82088c7f 0x826491895115aa 0x8222cfce0d1399) (w 0x1c043448a7b0da6 0x275c39d873303c6 0x4e41c384890952 0x129a104cddf0262))))) (q (q (q (q (w 0xeec6b1463f8c7e 0x1afe24484a9094e 0x1d545008d630ad1 0x1afc39d897f0d3a) (w 0xa9c59b46d181ce 0x1b6e6ba8ad48da7 0x15b402d83d717a5 0x248c3aa816315aa)) (q (w 0x1cec399897f0d7a 0xe1c05e8de49083 0xafc244854b0a8a 0x144c29187e0817b) (w 0x81c1ee8a9e92db 0x1aac1a98c0a93a7 0x6ca54fc81913af 0x2f4e0c287090d96))) (q (q (w 0x1b8c360809912e2 0xd2c5b286910e72 0x1aac1c6813506a6 0x22b40db87b51032) (w 0x3bc06d8e0b0ff2 0xe0e1be83829817 0x60e2a283870305 0x358e6f0861b18f1)) (q (w 0x5ba6dfc349035d 0x153c6a5416f9816 0x2d646de82e09817 0x19926a5c9cb12fe) (w 0x365e2ee83c31b2e 0x34e26dec4ef08d5 0x2f40c14d3981ce 0x30943ca8bb6817b)))) (q (q (q (w 0x60e3e387d10eea 0x1dd65138a610819 0x2012513cceb1115 0x25a43e24bb79816) (w 0x2ec41a4875892d3 0x1d4c3cc86690d7e 0x29ac320869d12fe 0x36743a2873f1246)) (q (w 0xf5c1f583e31476 0x174c2ec88890eea 0x11ac277893d19be 0x346c41384890a7a) (w 0x225c31f840e8eb3 0x1a4c39c83b90e3a 0x12240f282090d12 0x4c409c83870a7a))) (q (q (w 0x1ad40ae463f9bbe 0x1c7619087ba8d13 0x274a199c3331831 0x17cc67847758272) (w 0xe441df45f384c6 0x178c60c43bf8a9e 0x36762f685ae93a7 0x18326f0cb2310e1)) (q (w 0x17b43024de58bda 0x22ba6fec7e10d4a 0x40c07b803307d6 0x4dc1df4e0d82d6) (w 0x165270cc2bf077f 0x16526ccc5911b32 0x16b270dc3cb03e6 0x14fc544405380a6)))))))))) (q (q (q (q (q (w 0x279604289e49513 0x206265ec3cb1979 0x11fc6a04e1d9c32 0x387e57182e09a83) (w 0xb826cec3e31b39 0x1cfc34e8b590b16 0x82c1234e218e8a 0x37962378de49c47)) (q (w 0x1032712cd851475 0x190432d87e107c6 0x146c6fe440d908e 0x146c334465b8cda) (w 0x17b413187e10c86 0x37f64e888470bde 0x2046e58b830e75 0xf8c15182950576))) (q (q (w 0x1a943f0860d1b3a 0x37f420686690a36 0x274432d89d10bb6 0x10362448e0b0ff2) (w 0xa8c1eb8cd50c1d 0xd5471089a70986 0x1fe42a7838d01da 0x236c23f8d8d1032)) (q (w 0x21ec3ec81df081a 0x103624484a10c52 0x39c32dcc0b1031 0x1036206862910f6) (w 0x19b45c1c5db04c5 0x19a430d86430dee 0x372e31488e499ab 0x35d435f440d881a)))) (q (q (q (w 0x261c51d8ba51042 0x1bd4491895113c6 0x39c170893d0dde 0x35d629e848903be) (w 0x1bd435d8db71031 0x37f60ef80e705c2 0xd24713c6ab1031 0x2940408d069c53)) (q (w 0xa8c1568de50f6a 0x35341c680ed134e 0x36343bc88190ff2 0x1f6443d834911b6) (w 0x21ec0ef8dfd1c4e 0x10346e583490c52 0x1b8c2f48b36814b 0xeec348853911c6))) (q (q (w 0x4a408f86bf0952 0x24f41a9834b1082 0x23c424480e71aea 0x1b62206c53d115a) (w 0x28a35fc5f70bde 0xf8c23184170116 0x62c18687e10432 0x98c168833f030e)) (q (w 0x13b4457408b908e 0x1a443f083eb0032 0x85c3718d9d0b5e 0x17f42ec808b0502) (w 0x19ec45688f10cae 0x1b6430d86f68117 0x22c0d740a38cd6 0x268451d408b8352))))) (q (q (q (w 0x100c3da83d718d2 0x17f4045816d036e 0x4bc27786bf0146 0xd2c5cf8119026a) (w 0xe3435589d706a6 0x128470688190ab6 0x22b44788489097e 0x1f6470587f9108e)) (q (w 0x239433f88db081a 0x1ec04a416d8cf6 0x22c0d68175036e 0x8641318d1d067e) (w 0x28c2ec8899042e 0x4bc27787770d7e 0xd2c5cf8119026a 0xe3435589d706a6))) (q (q (w 0x12fc0b688190ab6 0x1fe442388ad11e2 0x236c20687d91c16 0x22e33d88e50cfe) (w 0x2bc4521829317a5 0xc29c86e30d86 0xd2c5b281350d22 0xe3435589d706a6)) (w 0x36c0778e0b0a7a 0x23c404580039032 0x19ec33f88db115a 0x117)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4649841502959057529392961247894549092823629830),(1,5030300054313604007723035649187861),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,462799306899207946952516221462738133770261),(22,37887460549781589250162963966414004372),(25,1026937276561793160),(32,10551960982613777399815),(33,1491011),(36,84929621543246900267909127),(41,1040455772025315463),(42,122060220809351),(44,7932847631706153353351),(53,19948751844240868136501252),(69,349852314715892614332545485560827410292777),(70,71333560125763489279221905),(72,544759511306622050728527675525),(78,127008492937429),(80,4422080338314117699579800034803847),(82,5192923326018584639732339423485993),(83,436896996302127129),(87,3800308532600855928854),(89,7674638256169058181253),(93,8412530502476195242009),(94,168797668211076184868447184059403411308564),(110,14942159953224739758086),(120,436896997308817430),(122,207993875794555023565875363844),(142,8523413677835724071074),(147,139104932405401),(157,163424406791147737239764647940),(158,421964425521710937570674693505602948218884),(159,118211795656837),(168,117657945956485),(169,117659959230615),(170,1121500773102297223),(171,7896093773841564901509),(175,6937351691901245574964989965533191),(183,185592441055179281335810677555088081432237890527748117),(190,227055459819542),(191,1564845),(193,1526538427309456427423538197828779466264425925781695381510),(196,8080475631340185878675),(199,1153060607526084765),(201,11806195456741235449877),(203,708130115659372115451963482134),(204,1441203012210237461),(206,62870636581021727692275848),(208,563009333223718960),(209,25568968752),(211,130857387729111),(226,2211017883516157902312198535028742),(227,127008022667411),(228,1153051262415405230),(229,118211795386501),(230,1153060607928934576),(237,959382182505652371),(242,30528513261087326856183813),(250,810742502202318980),(251,1026915284316102788),(252,1026919682362613892),(253,1026919682631049348),(260,137490195032269961346437697354624319946772),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981732978822),(275,114362498031751),(284,623978001639660807331530440857),(296,307041168527758110209454997532),(300,140753462198417),(303,212945635140021792123253735428),(305,102266259734690),(307,175925887344677),(313,9445872477612233072813),(314,472948712273240629038416101524),(333,824258249356419222),(335,8523413684433464918150),(356,262462330902642123870004674578),(363,837771247731761301),(369,118211594215559),(370,51177427936563469212387987540404125700),(381,136345281011767),(404,1116994424628510761),(409,115461603292201560465743966),(410,9298127387684947132540),(411,124826092160020613624643610),(417,124258908332187),(418,1121523314164293729),(433,1261054627659587589),(437,851279847053607069),(442,138551150149788),(444,210015110283319),(447,436896998315237396),(449,1819512527802261548),(452,21475860539),(455,210013029621791),(459,136347831246940),(466,80273342496835),(470,990910129816969369),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(478,84627906768339931943206918),(479,391859900516810783),(487,12950091770787864870978),(490,1026937276964839556),(495,262474119257666047147430658054),(503,999917328669024391),(505,1035945575865442438),(516,184724061036560),(519,15053020595190753755202),(521,923326993851793540),(523,932334193106534532),(525,986377388634980484),(526,15436906723),(527,119860593524899),(534,85837127740363342447091732),(541,7564052382712138514580),(547,194072191680574),(565,3579091739247865643028),(582,1139547059999326365),(591,981902380739747986),(611,6308091860250353609142682482032660),(620,11363649242107258052628),(621,126035128804232467466305562),(646,208924121587765),(668,1819512527466668073),(687,9335083926778918805657),(691,29319919527918515213860884),(707,13960265861),(719,614074178540394393938265022517),(722,828755250907390100),(732,1585320401323090000),(737,7859159753297432559769),(738,15384967400829514850329),(739,436900847075950640),(740,115767265224433358701256726),(744,1639370194458083372),(752,1135037413527748780),(757,118211459817607),(761,4848067889464883355353859535077400),(762,131407076245678),(771,495449291163623449),(780,1927607717301207090),(790,16980582584),(796,1711436585125765173),(799,144296507045533851884965587560105769238548),(803,138555311210682),(809,1720443783642538039),(810,1711436585126035509),(813,1116940542048149524),(826,1950105370647273477),(828,127008023117960),(834,1751936540138848260),(835,1396146123605008409),(836,226501073223700),(837,3210003715043230998548),(838,175925887311889),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,7748447747163028619411),(843,16711606425),(844,1400667318371532822),(845,15790975927630359339028),(846,3547445),(847,1769972931565568044),(848,954810955395948567),(849,214020291254243630300654520572190951052600703864324100),(850,16644784337),(851,4612122897830362996761),(852,846777897163571333),(853,53330340913183),(855,193520556793885),(856,4612109404625277739030),(857,435579043897361968613270922093486078681105),(860,810695767387201588),(861,3514649),(862,3547417),(866,3318043),(867,3350811),(868,3547421),(869,3383583),(870,3514655),(871,3547423),(872,1182076985717155296462739875082598158614863895),(873,495447640218394641),(874,252559716987521837668862312452),(875,3449129),(876,76473265944715673285705885),(877,106398090135934631448059983),(878,14942340130748496445506),(879,15385147558008749203476),(880,124826092304153396034289690),(881,1819512527466643500),(882,1842030525603495980),(885,11252991316006586122306),(886,1878068121400131634),(888,8154131970256722403336),(889,562996686222671901),(891,127008761110703),(892,1396146124611698719),(894,16711491737),(896,3547447),(897,1945622115810689074),(898,1026937276561686660),(899,80273342496875),(904,3547457),(905,7932928714643804045465),(906,30225949706249592599789572),(907,262473514794756239832709087236),(908,1153045214430208153),(909,208915598762076),(910,1121498023382466584),(911,138555311235258),(912,30830486412040401280090116),(913,756685010740740136),(914,16711590041),(915,14610298737421724516418),(916,1026900988382969956),(917,954843394345042004),(918,1134987379439861884),(920,963850593599782998),(922,3449113),(923,279256165802983460),(924,1787965337157812228),(926,562984041838952484),(928,3449175),(929,279256163923689480),(931,819735405523927094),(932,1035908187637710950),(934,119688268305299409180672066),(935,279253416688271382),(936,684627416702812184),(939,194071185047614),(940,1569464773669958683888935027985384852288689318296616640532),(941,1008886589873487968),(943,3416421),(944,3449191),(948,32947139744644019507281964),(950,3579091739247999762454),(951,810728206269186100),(952,68725651259452),(953,1026937277233332422),(954,3800421137435417001991),(956,127008693756039),(957,9335065928322052685958),(958,138548934582325),(959,968375087236669593),(960,1711436584387518493),(961,51177427936563469212387987541813526534),(963,226505905635415),(964,125908377272456),(968,210014908899359),(969,125909182619784),(975,1013398437112283152),(976,122060220588167),(977,114362498097297),(980,126459138351134),(984,8523395679379461947524),(990,1153045214564393105),(995,548888),(996,68915560935102387431063700),(1003,563001636306739225),(1007,1139534415213011092),(1008,136354073264332),(1012,125909182128261),(1013,1711436586065690677),(1018,563003286043926557),(1019,11363649245956354228265),(1022,1013406683718885509),(1023,279249566853939208),(1028,80273342496798),(1032,549499634189058140),(1035,12618009843414642122777),(1038,9445872513898264363165),(1039,7268841412844082880644),(1040,186922681524277),(1042,815235655193903188),(1044,1116993323170717828),(1046,1396163716932059167),(1047,824258248953725061),(1048,1040455772025577641),(1049,563006581961564201),(1051,1116972981131706408),(1053,13288743047),(1057,1387177408666705956),(1058,436896997979709462),(1060,9335079445721360416944),(1065,1396149973305188390),(1072,1720442134777831503),(1077,8449437547607555735699),(1084,122406174390860263425384454),(1087,1139536614907093149),(1088,1396163716932083743),(1095,1013431976714305681),(1099,123314344747336099095494722),(1100,8781690611767021191318),(1101,98966516506685),(1103,1153045214564942031),(1105,7859263343234412232836),(1106,125908377272518),(1107,3468379745758382317590),(1108,4501469478078902624281),(1109,1153060608197230779),(1111,136349240836228),(1113,210022760923198),(1119,17613609726801645310645872814238875652),(1126,2535576054278599099717986134999084),(1132,15089828501747556081668),(1137,222108462866476),(1141,15385147574503235821645),(1145,14094852772111974023247),(1147,1031445275242373253),(1149,175925887426591),(1150,12618036870511105556559),(1151,76473782579684614330622005),(1152,2892057),(1153,37782510954692559136563222),(1154,855785096552554646),(1155,6936804533563372576901),(1156,210015110283326),(1157,1720443783440949279),(1158,1540282755446382614),(1159,114860497212369227316109380),(1160,210013029818430),(1161,140754199961781),(1162,1265563178176659478),(1163,3468379737509561810952),(1164,76166901865148915283861512),(1165,108313439240333),(1166,27917795388),(1167,11363577188362718978073),(1168,11363577188362450542617),(1169,3383639),(1170,3383607),(1171,247718872306884616),(1172,1396207697866973206),(1173,1720443783642275871),(1174,3416445),(1175,1715924790651093072),(1176,37783433354953239219109968),(1177,563009333559541845),(1178,4612235513113774637133),(1179,8265123247952240427206),(1180,130857387319462),(1181,1261055728110739476),(1182,3468379745755899019284),(1183,1265563178176757782),(1184,563003286044246078),(1185,1544786353395785750),(1186,1540282755446104086),(1187,76170591335560848139821076),(1188,138003474981012),(1189,1396149973036736534),(1190,3468379745757912539167),(1191,12544348973408069525524),(1192,3383679),(1193,3137917),(1194,563000536795152415),(1195,1134975281657454647),(1196,123709488226454),(1197,117112082432133),(1198,117112082702469),(1199,2040033),(1200,1067469668241670228),(1201,16711590057),(1202,990909030104211609),(1203,140754199945369),(1204,9445854462113405648920),(1205,3468402264857574031380),(1206,1139547060267884750),(1207,3579091739247999860758),(1208,175925014814737),(1209,495449291633590334),(1210,60151327966379042438529044),(1211,101716973527080),(1212,3121461),(1213,140754199945385),(1214,2548021),(1215,3416405),(1216,64382089111547529435299997),(1217,139103590695108),(1218,127008761372838),(1219,3514721),(1220,12618969115633971027999),(1221,21475328031),(1222,169878707732528),(1223,4612122918174146879519),(1224,1873550777609060432),(1225,127008023134358),(1226,3449173),(1227,14094852763866106617878),(1228,120960574963917),(1229,101715093651496),(1230,122060220342407),(1231,210014908956727),(1232,2810177),(1233,2629943),(1234,792375319181330021054232731685),(1235,2287666510257906286612),(1236,689132662241525788),(1237,117111746961556),(1238,140752589652128),(1239,1116976830227316788),(1240,1153060608197492924),(1241,262470492037476332793191841836),(1242,846777897163399315),(1243,959370087072440467),(1244,3579091736498750930966),(1245,968383332164452484),(1246,945888952177100037259702812692),(1247,120960709206164),(1248,3800466176181476450345),(1249,9445872513898734067869),(1250,1139527817807241364),(1251,1391681012522254396),(1252,13758939272),(1253,3416373),(1254,101716168220726),(1255,1153060607593390268),(1256,1153060606586618013),(1257,1121523315975774305),(1258,25692699239112873404039188),(1259,262472607989742584117330173974),(1260,117111746961555),(1261,9334881264245931221140),(1262,138546787393631),(1263,3137857),(1264,25703202864),(1265,3514709),(1266,101166412488857),(1267,1031448024155627655),(1268,8301741982433502462088),(1269,210013231210558),(1270,1153060608801546448),(1271,7932991765588678590617),(1272,9445872500154973159629),(1273,1531270607113969684),(1274,1008908031625003048),(1275,131407076188334),(1276,1711489362825265260),(1277,14094852755069543628822),(1278,15369781453),(1279,689133764974657566),(1280,11363649242107861958661),(1281,170978085101599),(1282,1860016886029533206),(1283,7859141721854412128389),(1284,21475328055),(1285,32989040254996),(1286,122060220833942),(1287,123709354033357),(1288,123151745278007),(1289,1017935026519163058),(1290,118211795779732),(1291,1535760461839237140),(1292,4612100382582146220070),(1293,720660063086346385),(1294,208915598639164),(1295,9187433413538822389784),(1296,1121498015665127448),(1297,170427993702438),(1298,32989040230438),(1299,9445854488501685108790),(1300,140753461944496),(1301,6789163015433608175749),(1302,125909249728676),(1303,3468235611326772363289),(1304,1017933926403367090),(1305,13758922888),(1306,14295867528),(1307,274854729019115366590001463342),(1308,37782326446705681365180436),(1309,1540284404713799750),(1310,274854729019115366590001463359),(1311,549486988798189590),(1312,1724930340168548422),(1313,21475229727),(1314,14130629332913430413334),(1315,3137847),(1316,4501428926438655279142),(1317,684594975807307799),(1318,31240779577655527425639675988981227375052806209540),(1319,1711498158918287452),(1320,1139514621721690274),(1321,210564866080828),(1322,4612235510914550038588),(1323,1387141674270367780),(1324,68725315600415),(1325,828762948898160788),(1326,1139536614974398628),(1327,1396149973036736550),(1328,1139514621251829917),(1329,549492487162134590),(1330,1153060606586691772),(1331,16711606453),(1332,1126024165750956215),(1333,3514711),(1334,2810167),(1335,127008962560166),(1336,10404224882845128286229),(1337,127008694296791),(1338,210013029621815),(1339,9334881264245931221125),(1340,3579091739247999860806),(1341,170427993727014),(1342,118210789040275),(1343,3579060210198559006740),(1344,4612122897831168360479),(1345,1387199398496583700),(1346,125908511531215),(1347,436900847075967036),(1348,29319661241974634808860701),(1349,1387177408264028180),(1350,563017030140674077),(1351,279256165802983444),(1352,1117010917370028164),(1353,9445868003702574022860),(1354,562996688168656916),(1355,833265998501306502),(1356,563017030878871612),(1357,563017030878797872),(1358,68723168157734),(1359,614050299598828614224003375126),(1360,60150848751903525773131908),(1361,33551491928950896100589612),(1362,32989040255014),(1363,1153060607593193645),(1364,567044848352607465658708041748),(1365,114860497212360430753120276),(1366,4612100396326377136148),(1367,1071983720276615343),(1368,563000536660877337),(1369,436899747228958790),(1370,563003285574426694),(1371,1396163716931960863),(1372,1261030437330010129),(1373,1017933926738911410),(1374,115456917256188713218195500),(1375,828754151395762311),(1376,6789217068524942598277),(1377,1261038134985170951),(1378,15385147574503101579341),(1379,1531305793096949828),(1380,846777897297813668),(1381,279245718563225617),(1382,210466129132569437224426446854),(1383,1121496924677243028),(1384,633901773084911518939671339176),(1385,563003285439946777),(1386,1540284404713824326),(1387,1783483730447679532),(1388,1720443782971187231),(1389,37783433354950489835978772),(1390,1445724207111176252),(1391,15385147560759206117436),(1392,153940822007828),(1393,2531609),(1394,828761849185280148),(1395,169878237888550),(1396,11363577184513824161817),(1397,382836208453279769),(1398,66497856775238581375606917),(1399,1121499673590669476),(1400,60479649480735),(1401,154487894016080),(1402,1121500773102297238),(1403,9335083926778918805640),(1404,1531332180906229780),(1405,93695551328666361425813529),(1406,210013029646387),(1407,1860038327311720486),(1408,2287643984011888607240),(1409,3394583760612538630164),(1410,2810165),(1411,1585320400987529245),(1412,846811137941312940441556729943),(1413,12617996332615759978518),(1414,1955580071587468181512),(1415,105181121517887267174752284),(1416,1153045214095073440),(1417,9445746396066401747101),(1418,2072825),(1419,68725651243063),(1420,828750302903738501),(1421,1031448573777313925),(1422,176473294159880),(1423,1040455769877504071),(1424,828750302635278469),(1425,16711950520),(1426,562997787881824287),(1427,1153060609606852796),(1428,127008760733831),(1429,959382182505652377),(1430,55617266207344130883035289),(1431,1022418282630906004),(1432,1013430327111630998),(1433,12819341486),(1434,8449433044008532385925),(1435,60479448268848),(1436,626473526762809314453939830934),(1437,828762948898046100),(1438,127007552766087),(1439,562997787881627677),(1440,562997787680301081),(1441,1035945568818085929),(1442,15101116552),(1443,130857387729094),(1444,959382179284066437),(1445,210015110414398),(1446,10551960978765486694414),(1447,210015110225951),(1448,1135007169977704471),(1449,1720443782971244575),(1450,16711606441),(1451,262468981064678267941168398340),(1452,15384967400829514850324),(1453,1396172513025081391),(1454,138003139313814),(1455,1261023840260128773),(1456,119996218156275477900419097),(1457,563003286044246076),(1458,53332421550142),(1459,1396163717401862163),(1460,1396149973036507155),(1461,563003285909766175),(1462,193520556793941),(1463,1261054626988498963),(1464,3579091739247865479188),(1465,1153060607593251003),(1466,2031679),(1467,16643792991),(1468,1724912745834553363),(1469,990909030104211613),(1470,1139527817807437981),(1471,139102516822221),(1472,3579091735398031007769),(1473,1139541010336301218),(1474,15237433991081509568534),(1475,68725986803741),(1476,1396146124611641369),(1477,1589822349669490710),(1478,1585335794821406800),(1479,208924121587772),(1480,15385134053259932745778),(1481,208915598639163),(1482,1261083213888143380),(1483,1720550987703746607),(1484,32039854998555396720312336),(1485,127008492937426),(1486,1711543788650594349),(1487,3579082729299831668756),(1488,170981440864318),(1489,77380587498732848476881044),(1490,25636462686),(1491,7748142940296344128765738736795692),(1492,10551960975468025602070),(1493,47525620721578902731620967330032566290),(1494,130857387704535),(1495,108864805675144),(1496,1720568579890094159),(1497,981902380337037398),(1498,990910129817165981),(1499,6715006702730726285332),(1500,108312969494662),(1501,175925887344657),(1502,66498852998510943337365532),(1503,127008023158934),(1504,169876224393236),(1505,8117535783463230546077),(1506,175930249420817),(1507,1720442134375030846),(1508,138555311210687),(1509,8043748802220791185540),(1510,29059162171),(1511,269902968788186869195566759980),(1512,1837529677708247086),(1514,176479804309566),(1515,208919893876828),(1516,959375034069352613),(1517,9150584977888808198276),(1518,118211594346631),(1519,25703202876),(1520,67076518035516),(1521,549490835746938909),(1522,1585335794821480533),(1523,237502699651134),(1524,103366442524835),(1525,3579091732646768836616),(1526,9297978721614351212598),(1527,12986944728738600427537),(1528,68725986746397),(1529,129757741613093),(1530,139104932864184),(1531,1035950524204638342),(1532,127008022913171),(1533,828761847977156741),(1534,1139548160517742812),(1535,1153060609606852828),(1536,235302871089214),(1537,125907840303268),(1538,1540298698834763798),(1539,999917328870596761),(1540,7785255666367503343748),(1541,391859898905993236),(1542,8153897781426362400790),(1543,828750302635262087),(1544,8449491592453157101716),(1545,871594419770074149619782328340),(1546,990912328840544404),(1547,125909249466541),(1548,1121527164602957921),(1549,129757876101284),(1550,69520245219352135872135336),(1551,129757876101316),(1552,118211795796118),(1553,8117526753722108256404),(1554,1121527164602982497),(1555,127008023118020),(1556,120960709206212),(1557,125908847075538),(1558,140753327890608),(1559,8449437547608159789189),(1560,968391031162069127),(1561,12617964804669589348377),(1562,1126026915805282482),(1563,1387141674270367764),(1564,120960574963845),(1565,562996686692474909),(1566,7268863942938726662278),(1567,175925551824927),(1568,1544788004340949014),(1569,7933032305682778628231),(1570,140752589668572),(1571,120960574529669),(1572,68725181497373),(1573,130857387704527),(1574,175930249560117),(1575,125908377288852),(1576,1387155418031472669),(1577,8449626707038980866180),(1578,127008023019656),(1579,9335178530960543547549),(1580,1153045214430232721),(1581,127008962683044),(1582,129757741752484),(1583,118211594543254),(1584,3579091739245851959321),(1585,16980582625),(1586,117112082899092),(1587,279256165937201174),(1588,175926021529617),(1589,127008023093384),(1590,68725651202077),(1591,210014909087799),(1592,122060220833927),(1593,2547999),(1594,1040455773166420136),(1595,125351238328361),(1596,139103590695076),(1597,119989023840511190087385094),(1598,170427993726998),(1599,12617996332616565071891),(1600,633901773896640338319736512693),(1601,1585320401323089951),(1602,139102651064525),(1603,1139527817807241369),(1604,1139528917520195737),(1605,13893140616),(1606,1153060607593439420),(1607,120410818699412),(1608,1013431976714674336),(1609,125908376821907),(1610,125908847075476),(1611,968373436022988947),(1612,120960574455955),(1613,1013428127551135879),(1614,8117288054694580748349),(1615,127008962543780),(1616,990910129817165977),(1617,130857387614374),(1618,125908847091925),(1619,8523413693779313754246),(1620,3791296842547965798877896812522907600360095748),(1621,7932928713543084351635),(1622,1396198901773951026),(1623,1040457422433861800),(1624,122060489285782),(1625,129757741736132),(1626,8449559153044570308740),(1627,15101100168),(1628,175926021627933),(1629,828750302635278471),(1630,127008962322565),(1631,14362091615),(1632,123708212846745),(1633,8523287575947384266902),(1634,7859141737249454194841),(1635,887310291930628229),(1636,7932928714642126086279),(1637,123160269275341),(1638,1261055727171215367),(1639,846777347407683732),(1640,828755250907390102),(1641,122060220211335),(1642,77380587548290037033918626),(1643,1022438075987951764),(1644,981901280825409620),(1645,1261055726500126728),(1646,2150175607069896720337864199553028),(1647,633901773380108981306104496285),(1648,1040432680737775752),(1649,1076486769141743812),(1650,193520556818509),(1651,8707894651362471149736),(1652,828758550046343304),(1653,140754199961769),(1654,563010433071169621),(1655,1157562007659970644),(1656,981897982155882520),(1657,959366236768223379),(1658,15237433991081979469849),(1659,1711436586065633325),(1660,563017030140936221),(1661,193520556802079),(1662,227055460048958),(1663,13154525320),(1664,127008962699430),(1665,1720443784515035223),(1666,3579082728198776283156),(1668,1261030437329993745),(1669,139103724937380),(1670,950360688592978068),(1671,115465403821309382422569039),(1672,1139536614974202029),(1673,125908511531156),(1674,125908377297060),(1675,237502900961340),(1676,193528073035870),(1677,139104932520105),(1678,1116979029519540358),(1679,117111277027461),(1680,9187550532426694041783),(1681,1010265461440143036158426333250),(1682,12876304794493026664514),(1683,20605184100368234344513846969725632540),(1684,123160269398222),(1685,262463237744553761983627837444),(1686,2150158271677774314969489413120046),(1687,118211795386461),(1688,2821381865775804493071707914102971903033122869),(1689,130855843766437),(1690,3579078225700204462100),(1691,1720435537305329726),(1692,3468379745757912539161),(1693,1008926177124515936),(1694,2150190460839210870385628521054212),(1695,122060220588179),(1696,1153060608197533872),(1697,11363649242107862130708),(1698,828759099802173573),(1699,1153060608667254963),(1700,999917329071923353),(1701,69288037731723697135210547218877661190),(1702,103915929854108),(1703,1031427681043259561),(1704,1026937277165666436),(1705,120960574496901),(1706,936857587298771077),(1707,11437373172956055117849),(1708,828750302635253896),(1709,11437445230550093045801),(1710,63473172402018691619650015179443634207),(1711,12544240884268099321933),(1712,616566079173800146065191190732),(1713,1139536614907412644),(1714,15385134050510213890067),(1715,819750800968704151),(1716,30225949706249592599814150),(1717,492749102924242514252317917318),(1718,120960709206149),(1719,1139534415213011077),(1720,1842030525804879918),(1721,810731501514899477),(1723,1387164214124453908),(1724,139103322210464),(1725,15101116612),(1726,122113314174700370147098665),(1727,1139511323186667673),(1728,1040455772025577607),(1729,1387137825308483604),(1730,1010274528383776625181474701374),(1731,7139670653093636008755178466983952),(1732,210013029638203),(1733,139103590449316),(1734,1153060607928541337),(1735,1819630178432155692),(1736,1441185969176182829),(1737,837770698043015331),(1738,76167972019532010070442038),(1739,1153060608197492941),(1740,76473007717332334281031812),(1741,981897982156111924),(1742,15503843494),(1743,1135026966690889852),(1744,125909249400996),(1745,125909249401001),(1746,101167217795220),(1747,6715425574331791884309),(1748,114859316620739711664037924),(1749,1819512527668027438),(1750,756690507694317608),(1751,8264952076524132671509),(1752,123708347064473),(1753,101166412513425),(1754,1261021641035620359),(1755,1261055726500126740),(1756,102266461036706),(1757,1134990677303287831),(1758,8153897781426228183060),(1759,8117288054694178029629),(1760,981897982156128310),(1761,1062184593820167800035664404501),(1762,15089819494548301324294),(1763,139105067114692),(1764,1116978479696093205),(1766,16643776599),(1767,12581490159535329566772),(1768,1139536614974136489),(1769,127008761045158),(1770,1117016417478754461),(1771,9150148063845512028215),(1772,828758550046113927),(1773,1139534415548121233),(1774,9445795929614452129967),(1775,436896998315450390),(1776,1121497474365390900),(1777,626466576952119173011045818500),(1778,140752992198832),(1779,210015110283311),(1780,56826302738953897734586516),(1781,55617266207346879662104724),(1782,37782510914158511343714324),(1783,9297974251003831173244),(1784,436896998315450393),(1785,1013431426018943123),(1786,55012766057229161203138585),(1787,136351656370261),(1788,136345280520215),(1789,15369609380),(1791,166075409377095964866428367900143725477894),(1792,1035945575193837702),(1793,127004733988935),(1794,42706479969216372659065537452321726549),(1795,129757741392005),(1796,846844077627690166491336065044),(1797,436896998315434013),(1799,2535563671855448907461402672087084),(1800,9149976906716559089684),(1801,4612122918174616682551),(1802,140753327726768),(1803,1400666216913584157),(1804,391859900516835359),(1805,125909249466501),(1806,1116940542048395317),(1807,1265544484197007380),(1808,12654921344860387975188),(1809,6789226074625692475528),(1810,555404300388616859162277807122880202817598),(1811,136345951895605),(1812,136352126214197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c25483bb0d45 0x1e5438886cf12fe 0x19ac31987910f36 0xd2c09a812f09de) (w 0x1aac4eb8b65173e 0x23c42448819071a 0x994705853d115a 0x22b447880030bb6)) (q (w 0x239433f88db0116 0x2544712408b8cf6 0xb7c34986ef1246 0x4c415f848903ca) (w 0x25629e8387114e 0x21ec0458e1d1121 0x236c71480a50cf6 0x29433d867f10f6))) (q (q (w 0x28e2f68c4a8117 0x1f42052c0e708d5 0x16cc3e941358b66 0x62e2d988d482db) (w 0xe1c628897d1ab5 0x17c430241a9857e 0x7964ef8afc835f 0xe1c5128293873a)) (q (w 0x23942d988ec881b 0x183a045c08b162a 0x1a94673859304de 0x19b4333851b0c36) (w 0x1fe471484ed8ba6 0x164a2adc87b1c16 0xcaa32bcce704de 0xaec19c8c1d0f7a)))) (q (q (q (w 0x149c138845f06e6 0x16145ff8b270bea 0xa6432b861b0c46 0x236c6a0847f0c0a) (w 0x22c58a855b0ba6 0x1a940d787e08ab7 0x186c5ff852f0a36 0x13b41b88a6119ce)) (q (w 0x38421b8c8470ba6 0xdc43fc80ed06aa 0x21ec045855b1122 0x146c3354371962a) (w 0x36f446d44ed8c82 0x2544337451b8cfe 0x34cc25485e30e66 0x339c2c88593076e))) (q (q (w 0x146c335861b0c66 0x38a42e984ed0d4a 0x382c3fc853d0912 0xc43d867f11b6) (w 0x19fc46d88ad11e2 0x7f4701400390f6 0x2c5400183708a37 0x2c1447e40038116)) (q (w 0x39c24486d105ba 0xdc658a88628117 0xe0455140038006 0x98a2adc6730cde) (w 0x195e30d86430dee 0xcca35fc7911031 0x252199c61b0c66 0x11aa04ac4070b16))))) (q (q (q (q (w 0x29b426244078912 0x1b0e16089b28b17 0x1ad21b9c33906e5 0x23c22046d199ea) (w 0x17741e1852f08f2 0x1dde0ec82da8a5f 0x2a3a420c10315d9 0x13a424f41e583ca)) (q (w 0x196c3ec40cb8196 0x29a40658346893f 0x263416e40cb85a2 0x196e1658b3489d3) (w 0x36320e6c67f0399 0xc8466848a78cfe 0x29b633f8d4094d3 0x1c52576c3ab16ad))) (q (q (w 0x1f1c09d4715874e 0x1c861d487208277 0x2b3259ac3a91ad1 0x36946f54acd81ce) (w 0xc6e18d855e96af 0x28e22afcbe91bd1 0xe9c38b4a398a12 0xf7e1d483de874f)) (q (w 0x212238bc3a91a79 0x123c69a484994da 0x9d66d2827497a7 0x2af260ec3a91b09) (w 0x2bb46544abd974a 0x312e1b789b495db 0x14b41768625096d 0x2cd2654c36f0226)))) (q (q (q (w 0x2e9460e403f807e 0x29362448a4c966b 0xfea60ec12b1605 0x2012668c3b707ae) (w 0x19f44074a7f94fe 0x341e533800299eb 0x1c944438a7f0f89 0x174c6404a7f98c6)) (q (w 0x302c631880e9903 0x34d653f812b1bbe 0x1c943e78a4b1bbd 0x341c53f8d3518c6) (w 0x190c5c14a7f8006 0x2e0e53086690cda 0x341e23785f10c19 0x274469ac6411b81))) (q (q (w 0xeec6ff4d3d8cd2 0x38840458a4d0c26 0x122405284fb17a6 0x22e29e893d0252) (w 0x22245ff8d971a69 0x341c69e83490116 0x1d645138b830562 0x2943f384ef0cf6)) (q (w 0x10c244853d1c16 0x1f12045c88d104e 0x2961908317176e 0x302c4078d1b0115) (w 0x22c68d88668117 0x25a2045c0a517ea 0x29fc0458d1b0cf6 0x17042df87028117)))))) (q (q (q (q (q (w 0x34e46ab80bd0e02 0x10c1c38489057e 0x200c0958ddf05ea 0x822052c6491816) (w 0xbd4021863f012a 0x2566ef81390a7a 0x297c51d859b0fa5 0x437d873f0306)) (q (w 0x88c24487d5012a 0xefc17a8043070e 0x4c409c853d057e 0x1c72000c1271bbe) (w 0x18c204ac2bf077e 0xefc000809519ea 0x29fc04580a5057e 0x409387c28003))) (q (q (w 0x653f808b014a 0x4045c67b12f5 0xc5c3e2400194fe 0xe2c60040958642) (w 0x14f456a869f14d6 0x16ac1eb87630bc6 0x166410988310b6e 0x127a052c22311e2)) (q (w 0x186c33540bd8002 0x2942d188988307 0x1c5a052c2131986 0x1d042548a3b0776) (w 0x19dc3ca879712fe 0x4bc05288ed1546 0x23c445689d70232 0xd2c1a98bd3071a)))) (q (q (q (w 0x122423584fb0d56 0x206443d88db0a9e 0x2f44e680011122 0x25d466040a58006) (w 0x294097c4891b62 0x20642a78003017a 0x381469840a58002 0x2dc41a484ef1362)) (q (w 0xe342a788db0d56 0xc05e89cd1122 0x206470c80a511ca 0x4ba052c00110f6) (w 0x206400180bd0a9e 0x1fe2052c0a50002 0x40528d7f06fe 0x444888db017a))) (q (q (w 0x127e03884028413 0x42426188af07ae 0x1ccc3e4892301f2 0x12244b584a70232) (w 0x130c66884a88b37 0x1c24385892312fe 0xd243da82ad0732 0x13bc6bc8ad1037a)) (q (w 0x19fc05284890b36 0x4bc000886308fe 0xc4440c854f071a 0x22441658589017a) (w 0x2f610480a50002 0x2c9c131861b1a21 0x181414c8a511156 0x2f44728a6d0ba6))))) (q (q (q (q (w 0x294000884708fe 0x2ce2052c2090cfe 0xb2c59382eb03e2 0x29400082fa817b) (w 0x157c6ec88ae8003 0x2961b78907136a 0x4be23a846d0015 0x132a104ca050d69)) (q (w 0xab41eb83991342 0x6f401a87b507fa 0x1aa456082ef0692 0xb2c431807b0212) (w 0xa5410d44758622 0x25b22afcd9d1bca 0x1ef46ed80b108c2 0xab43da8081037a))) (q (q (w 0x2c623f867f0546 0xe722afc7790abd 0x55c6f141e583ca 0x1a43ff41579982) (w 0xaa46c482508b37 0x2dd41d0839d054a 0x3846e1870f0f32 0x432487d901ce)) (q (w 0x168e29e886311e2 0x1a441c6838f1af9 0x1c444a880470276 0x1d743a98ab312de) (w 0x36458384ff0692 0xb2c3fc82ed01d6 0x122417a83111afe 0x22b44788001019e)))) (q (q (q (w 0xc6fb81590a7a 0x2c5443188db0b46 0x168e02d83fe8277 0x7da31fc12b1495) (w 0x2b3c59d8ae502a2 0xb20a8c3130596 0x19b45d1864304f2 0x162c55b402d831e)) (q (w 0x2c020c7c54f026e 0x291c17e458b83fa 0x1c0e631813a8d53 0x270a38ec2970c19) (w 0x19fc1b78527005a 0xc09d8001019e 0x7dc08c8474805b 0xb2c1778ae50f92))) (q (q (w 0xd641cc44758622 0x1d1439c871115ae 0xb14262820103fe 0x22441df8137031e) (w 0x20642a7838d08ea 0x33c244847f0162 0x218c45688f10276 0x3640758dc90006)) (q (w 0x1c0c000802d0ff2 0x1c240c981b0805b 0x63e37f89250d9a 0x6d4265809b0e41) (w 0x6f436589230f6a 0x25b41cc89ad0e12 0x23b456b855f06b2 0x80c0ff82c50e72))))))) (q (q (q (q (q (q (w 0x63c55b882d0402 0x218c45688f10162 0xe4409b82f50a9e 0x63e0928a3e8163) (w 0x270c31981939032 0x3724073852710f6 0x4ec00084890fb2 0x294405e41b18e06)) (q (w 0x181441483110532 0x29b43f4847f1122 0x1fe42e988470162 0x1fe407580d910fe) (w 0x4ec000848910fe 0x1c0c40c81b1005a 0xe09d867f0006 0xe1c2f38ba116b5))) (q (q (w 0x2c60738df4805b 0x1f0c4a68d1b1b4d 0x36bc6b9853f0006 0x346c05840bd8002) (w 0x405e80031b5e 0x33ac35c8da68163 0x19f4001800101ce 0x38646b940bd8162)) (q (w 0x19f46758da70f86 0x2f400080b10006 0xc0458003024e 0xf2c03983ae8117) (w 0x2c6608886b15ee 0x1f6446d859f0005 0x22c000887b01ce 0x33c08c816e817b)))) (q (q (q (w 0x14f407387d911e2 0xc4568a9f11b6 0x443d88db11e2 0x224205ec0bd0116) (w 0x25dc18787d91be2 0x22c46d80030446 0x276c4484127817a 0x33c3ec8dc91be2)) (q (w 0x388a09dc08b0002 0x333c1b38a511b72 0x1a4c1dc8b3482df 0x25fc4a88139094a) (w 0x1d543a98ab312de 0x3ac06c8b0709fe 0x22441c380a50ff2 0x14f409d808502de))) (q (q (w 0x122409380b111ca 0x211c4568001019e 0x2f404588db0006 0xc17d89cc814b) (w 0x22c00080e70fb2 0x1fe43ec81b90b4a 0x33c43d80ed01ce 0x29404580030002)) (q (w 0xc1878df68163 0x206205ec0b10116 0xbb444882bd077e 0x4067836f13b6) (w 0x36605e80b10116 0x211c042816f02ad 0x33c25084bf0636 0x2f405880a50006))))) (q (q (q (q (w 0x404580d91b92 0x14f45d28dc28003 0x22e073815c8007 0x178c186837b0ced) (w 0x4642d685af0c46 0x254451d84c507ae 0x98a052c53d1246 0xed2058ca5116e6)) (q (w 0x2f600880150016 0x361a06ccb1511b5 0x261c5d88d0919ca 0x1bbc37a89510d76) (w 0x218c47281df05be 0x389a075c8f110f6 0x2dd40f2412786aa 0xd240abc5330277))) (q (q (w 0x21ec28f8cd5188a 0x211a0b7cc631182 0x2c543ec41b1962a 0x36dc092893e8403) (w 0xbec314881885f7 0x3aa18dc53d0402 0x18441d5848f0c52 0x80429e831b0c2e)) (q (w 0xc6c0b780d88637 0x20620b7c0010362 0x14f4100867b05f6 0xc6e0b7867f01b2) (w 0x185c308848f01d5 0x22b406c853d0636 0x8040b7867b0cfe 0x19bc5d88a3c81b3)))) (q (q (q (w 0x1e6c6728ba51222 0x3ae1d586110eba 0x18b20b7c1df1619 0x36606c88910646) (w 0xb7a100c93f02b9 0xb7e161811f1782 0x80218dcbb11579 0x572100c491023e)) (q (w 0x78c17243bf922a 0x308a172cd7705c2 0x366413c865d0062 0xf1c51686290b22) (w 0x16141e3898288eb 0x36458a80011182 0x3fc24b89c481b3 0x15b4480815c8997))) (q (q (w 0x12f22afc53f024a 0xf4c58d859f8062 0x1ae640e87b88b4b 0x1b363c8854f1809) (w 0x9046a2827903f5 0x131424780ea8e07 0x1af449180eb8a7a 0x2d546fc815d0d6a)) (q (w 0x1f823acc0d90b32 0x98a3b1c5170a52 0x2d5446d4297852e 0x22423acc0d90eb2) (w 0x33aa3acc759162a 0x2dfc3f0467d8cfa 0x262a3dec61d0c82 0x1f264238cd50692)))))) (q (q (q (q (q (w 0x1ad23ffc38d03c9 0x153c6db82fb19fa 0xbee33e8819071a 0x1d6417d8c631121) (w 0x7bc58d42fb81b2 0x24e458441ef8b0a 0x19bc1bd85e30b5e 0x14f405286111222)) (q (w 0xb92052c9511246 0x18745fe467d9b56 0x2923acc5d916fe 0x188c182481d8426) (w 0xf5c2f1837b0b62 0x131426489971222 0x1f622d8c92312a2 0x36417d87c516aa))) (q (q (w 0x2e1428d899681b3 0x3fc3b742fb902e 0x205e07f88ae8a37 0xb82418c93b01b1) (w 0x31f2133c35304ce 0x20c435a89250256 0x254417d483181b2 0xbee29e812b1246)) (q (w 0x1ad2435c70117cd 0x22660ae887f85f6 0x20c443d8c6310e2 0x1eea418c0d90256) (w 0x267a416c2bf105a 0x1f62480c6330a7a 0x2c1451d49079062 0x16bc36a83d71402)))) (q (q (q (w 0x2d9c09c81fd051a 0x10c2cc8c7d14f6 0x178c1c382bf05ea 0xd241aa86b8922b) (w 0x245437d89cb05ba 0x19dc2f18c250fa2 0x14f415f89011222 0x88c00087cb070e)) (q (w 0x1e6c380882c8d73 0xc8c31546b98d72 0x318c3e782f50d72 0x36441887c3120e) (w 0x1f9a06cc9070cf6 0x744109820f1706 0x271424a85608d73 0x158628f8c451b3a))) (q (q (w 0x107c0088015075d 0x2e0a1e6c3d3079a 0x85c2b043d3842e 0x12fc44888471706) (w 0x33c06f87f90a3e 0x446088db01b2 0x174c15887028ac3 0x14b466f8b830d72)) (q (w 0xc9e41387e7064e 0x1fe429687c91031 0x37c193881d0e12 0xf4a193c56101b2) (w 0x37e42d843d383a2 0x24e438e83048d73 0x1ae43a9856d08ca 0x14b41e98b830bde))))) (q (q (q (q (w 0xcac44888470ff2 0x14f406c80df064e 0xc9e00088c10ac2 0xcae193867f11b5) (w 0x16ac53085f70cd5 0x271430e86211ba6 0x84c42387f90a5a 0x230406f80cf1122)) (q (w 0x18439043d38002 0x265c35e844f02c2 0x248c4a880eb0992 0x102458740eb8a7a) (w 0x184342872f0e96 0x58455c85690ada 0x192407586b50ea6 0x37e4456853d0002))) (q (q (w 0x38c06f859910c6 0xc9c19583d301a6 0x206206cc87b01b2 0x1bfc53580eb8d9a) (w 0xc9e63e87010f36 0x2c5406c887b0256 0xea41d58a3a81b3 0x125420f83b08657)) (q (w 0xfac1e483c1092e 0x100c20284b707c6 0x2ca40e883b28757 0xfdc31084970b5a) (w 0xeac25b84bd0056 0x15a42b684ef08ca 0xf4e191862e8757 0x31f46208a4713f5)))) (q (q (q (w 0x14e2204c53d070e 0x15861d1839d0702 0x131225dc3c10975 0x15162a286b9891e) (w 0x1f1c34286ad01e5 0x2c5406c87d881e7 0x19dc58f84c28d0b 0x116400846ad9222)) (q (w 0x147c4d644318862 0xd5450444598cfe 0x1c0e3728bd08d9b 0x1fda38ec0370f05) (w 0x32cc6274721931a 0x12d2397c5d3078e 0x1e0e28b874b892a 0x1ad44e589231c11))) (q (q (w 0x26223e4c15d0d6e 0x182a40ec9251246 0x28ba416c5db04e2 0x350a05bc2c7016e) (w 0x37c3e448318dde 0x241e30b8a3a9203 0x58a48ac61b164d 0x2e1434449399c3e)) (q (w 0x24fe04f80ac8d13 0x45a4b4c46f0805 0x107c1d9496b817e 0xe143688db692eb) (w 0x2c655380b08da3 0x1ee24bbc2a50741 0x17244fd497b8226 0x17261c881371286)))))))) (q (q (q (q (q (q (q (w 0x260e40e87531905 0x16424bbc38b12ed 0x440058015076a 0x98a4c4c5d3079a) (w 0x2fa4411498d8566 0x143e692850e932f 0x15b24cfc06716bd 0x26864a889231a1e)) (q (w 0x11143cb87411475 0xaa41d149ad9762 0x11c1ef49b186b2 0x12f24e1c4c3098a) (w 0xe4c33b49cd820e 0x275e01080f28727 0x1a4e07180d30d25 0x28b24edc3c707fd))) (q (q (w 0x1d624fdc1cf03aa 0x13c1fd47598a3e 0x4dc0be4a05880a 0x34c1004a278a9e) (w 0x11bc23b800a945f 0x4a41ee84c8947b 0x292e2488c7e947f 0x1012447c1bb111d)) (q (w 0x2ca40b84a4d847a 0x98412e80b094ff 0x2b061aa8736953f 0x1b9a567c12b0811) (w 0x245a347c2af0d1e 0x1b9e094806107ba 0x3012078c12b01e1 0x14f409588a91882)))) (q (q (q (w 0x289e51387089153 0x1722568c387109d 0x5244c945c98a9e 0x2c061ab8a9895ef) (w 0x21da503c07b140d 0x150c40a47eb8fd6 0x223434b88f0960b 0x2c262f68b46960f)) (q (w 0x2c02586cc6311e1 0x244c43b8b01871a 0x2c3447a85c10b76 0x223440a88f10d02) (w 0x52c0a68706961b 0x2c6e53388f0961f 0x33fa58fc38d0ced 0x2a6c15687b300ee))) (q (q (w 0xf2c314867b11ea 0xc5c42f85b311c2 0x23a42e085bb0c5e 0x8a459b47b387ce) (w 0xc3418b837b10be 0x1d842d081fd0612 0x34fc2998ba50f2e 0x1ecc587870705a6)) (q (w 0xf5c1f383e911d2 0x30e22d0c5bf0b7a 0x1e5445e892d13f2 0x4642998ba51206) (w 0x2f7426884cd0e0e 0x168453e85c10b76 0x39c27e8ada8b7f 0x16fc2438493117a))))) (q (q (q (q (w 0x304a2dfc5c10b76 0x124c45e80e715f2 0x25fc3cd86bd090e 0x1d863cc89870f2a) (w 0x2c25c84571aa9 0x22f464283c90f06 0x133438381190116 0x1af43b08bdd09a2)) (q (w 0x16fc47a8ba50f36 0x23c42d08b0514fa 0x2c3446b8b1b10ee 0x22344658b070faa) (w 0x106c69f83f28b43 0x13c013841909ba 0x12d41fd84050a62 0x75431085fd189e))) (q (q (w 0x316c5168dfb0b2e 0x175429845bf878e 0x12f431084950b22 0x34ca3b0c3c7189e) (w 0x94c20884770bea 0x87c0bf830c8f67 0x2fc12985d7183e 0x45c0fa800d05a6)) (q (w 0x18bc19185bf0062 0x7d22dfc761078e 0x217e2c880310bae 0x137c5068c3507e5) (w 0x12d4298841909ba 0xec424b80bf0186 0xfec202807d009e 0x1d841e385fd0baa)))) (q (q (q (w 0x133a465c9fb0d02 0x11dc00a83f309ba 0x2fc200840508aa 0x12d408b823d001a) (w 0x18840f6862f0dfa 0x381c60f85910b2e 0x1a043b083c71196 0x23a63be82e09197)) (q (w 0x28844018ad910dd 0x1a744a888e910fa 0x32fc2b5875d0ea6 0xafc3be8a1891d3) (w 0x237444388710406 0x119447489f511aa 0xed4200840507d2 0x56418c80fb02d6))) (q (q (w 0x12d417484ef0b7e 0x18840eb80310c5e 0xf1c60f85910b2e 0x232c3408761019e) (w 0x206c3be86aa82d7 0x1a0449588708b7f 0xd7447d870912a2 0x5643b0ca211006)) (q (w 0x1d8443e48cb863e 0x1d8618f81590fca 0x3ca45fc1ff117d 0x1ce4393874d09f2) (w 0x1a043f740f38f8e 0x240e34088dc91d3 0x289419b81d9117d 0x6540cc87090e6e)))))) (q (q (q (q (q (w 0x2c5c07480d7057e 0x1a0446b8a8f0c6a 0x5643e388e91206 0x7663b082bf0efa) (w 0xc840ec868110b1 0x1a0444341d9870e 0x20120ecc31903b2 0x2c5a19bc77d0d56)) (q (w 0x1aac3ee48bf8a0a 0xc6419b85bf117e 0x7660ec87610efa 0x16ac2d480570435) (w 0x16fe2898c44866f 0x224415f8e1718f9 0x74c0ea86268ec3 0x21b4000886e8fbb))) (q (q (w 0x23a61f084cc917f 0x23a244fc557113d 0x161c1d948e98aae 0xf8447487a11a7e) (w 0x35ea236c55708da 0x5400583af1796 0x466c47a18022 0x188426649f59766)) (q (w 0x16fe2aa85be93f3 0x1572332cb5d0cc9 0x138e26984d109c6 0x28660a6814b075d) (w 0x6e0b0801b02b9 0xf45a68c73156d 0x5845f280f50072 0x1ad43a980b70036)))) (q (q (q (w 0x4ac29f881d0da2 0x2de04087a4807b 0x103a368c35f0eed 0xa9c5cc477789e6) (w 0x1cac5e18016903b 0x5e27784fd0a0a 0xd241ae89a905d9 0xd543554ad985b2)) (q (w 0xd5c355880a95b7 0x1aaa582c8c315f3 0xc643164b0786ae 0x7440ea85ac961b) (w 0x2c6e41a83e7161f 0xe1c15f81df0e79 0x1dfc54e8746966b 0x2400787250ede))) (q (q (w 0x1dfe58a884b0026 0x1dfc18c8aa50e8d 0x2c543b7884b06ae 0x3c00480130e4a) (w 0x74c12a82388eff 0x1dfa11cc261039e 0x31d43a387490406 0x4c19083190e46)) (q (w 0x18bc0ea800f0012 0x2a962d987288eff 0x11405a80210da9 0x295c16e82250506) (w 0x1c0434e839b18fa 0x2a74459879b0e22 0x18d44158387057e 0xc646c9422586ae))))) (q (q (q (q (w 0x3c00480130e8e 0x212a36ac26104b6 0x279433d8723166a 0x3c00480130c62) (w 0xc842d987229057 0x3c00480131056 0x8e400088249057 0x3c0e9831f05de)) (q (w 0x8e63bf8835039e 0x8e43b7882b0da9 0x1dfe0098009001e 0x16ac0d882251095) (w 0x1b5441f81d103aa 0x211c11c876f0efe 0x6c60098009001e 0x7442d585f70c51))) (q (q (w 0x8960ea81cf0b26 0x1c8c15f82031449 0x4c34b86fd0e8e 0x212c1ab800f0012) (w 0x7540e785930ba6 0x6c441e82250e92 0x3c42382390ede 0x1efc0d8c0130012)) (q (w 0x8e61e78552844b 0x4f21e7c5251921 0x4f615f80db01de 0x1e022a9c0db18f5) (w 0x22a43a346d592f2 0x1efe29084bc8eff 0x265c177811306ed 0x9840e781d304aa)))) (q (q (q (w 0x14845da43779046 0x1474288841e904b 0x35407286909057 0x20fe2ab8054907b) (w 0xe824bcc55500a9 0x12e24cbc5390706 0x42439849e58216 0x5143984a9d81f2)) (q (w 0xf8c3b94b358282 0x2d764968da896b7 0x2d7e3ae87550d3a 0xb7a5aec9cb16b9) (w 0xbb216fc0d303be 0x2c2232cc61f0cb2 0x16c2014b6787da 0x9bc13c81c896e7))) (q (q (w 0xd40fc41c984a6 0x30aa137c4bd192a 0xc40fc83c7196a 0xd42cf426f84de) (w 0x2dfe1e38cb48b3f 0x4ac52b8ae302c1 0x2dfe5bf8c4e95c7 0x2a029c053053d)) (q (w 0x6925c1c52b0a32 0xb820d2c0bf018e 0x76a5c2c0df06c2 0x11341ef41db892e) (w 0x4a46da82ae87bf 0x1b8c34f86910dd2 0x11361d1839d050a 0x35ea34fc5551961))))))) (q (q (q (q (q (q (w 0xf244f246e987ce 0x2e862fe840493cb 0x16525d1c519096d 0x2ed61e38c4f0c42) (w 0x12da3dfc1070f7d 0xec25dbc4970202 0x2a3a5e0c0310186 0x19c25e1c2bf01be)) (q (w 0x2544079837908a2 0x1c2401080d7008a 0x1cf45478c670a16 0xafc5128b17073a) (w 0xd741c38bc30c6a 0x1cf60678a0a8043 0x5e425b802b1145 0x6e429087bf181e))) (q (q (w 0x1efe34b88928057 0x14c2451c14309a1 0x2d8a5e1c4110832 0xf840054b638a7a) (w 0x10cc6cd4bcb9796 0x12da5e8c4dd08ae 0x128427785051352 0x226c529837897cf)) (q (w 0x2ada529c1591442 0x2c5443e4ab7948e 0x1054292809097d3 0x2ff61c687708123) (w 0x30162848c0186ba 0x2962605c1bd18b1 0x50c3b74a59855a 0x2e2c2b54c0f828e)))) (q (q (q (w 0x304e5c58d189823 0x30c2611c005022d 0x13f42034c3187e2 0x189c2758646880f) (w 0xb5406644eb8686 0x31ee272862698e7 0xfea63fc5d5183d 0x2f4604e83e717a2)) (q (w 0x1332648cd53181d 0x18a443d4cb38926 0x200a2bbc8710aee 0x111c2b549839306) (w 0x307a223c543071a 0x23f44d94cc38bae 0x15dc223880291fb 0x1194277887b17d2))) (q (q (w 0x15dc64884d08aef 0x17dc3344c918926 0x18845d6861d0cd6 0x19245f4887a99a3) (w 0x2c7e2a18b1e99ab 0x208c5e589691b35 0x33662a1856c92d3 0x332a604c07b1811)) (q (w 0xfc42684ccb8822 0xb4c0a5830899bf 0x1cc1f289da99d7 0x124c1f484d093b7) (w 0x1b8c00d869099eb 0xe245b4835b1752 0x1c04367839d0742 0x5f43cd87090d6a))))) (q (q (q (q (w 0x21dc434839106f2 0x219c01b8cd510fa 0x200c08c87c317ba 0x124c02a853319ea) (w 0x2ea4648849e9753 0x42c5a44ba987d2 0x303c08581ca9693 0x27a608389e88397)) (q (w 0x12844d48d29096d 0x644529862e981f 0x14cc4388be7181e 0x2fa4506895f18be) (w 0x72e24981cb10f6 0x178228dc1110a35 0x70c30481a504fa 0x1334041823f08be))) (q (q (w 0x2f2c4b4834918be 0x14643b78b171b36 0x12dc1e484ef0aee 0x1f9428d8c650972) (w 0x2d544338387151a 0x16cc317884d1752 0x1924249882310e6 0x1a044388be90c6a)) (q (w 0x69643a81cb0c52 0x14c44b584dd1961 0x5ac202843d004e 0xf1c5d4851b0aee) (w 0x19240e58d13194a 0xec20b5c68117d2 0x32cc6388a0d017e 0x18a40b581a4847f)))) (q (q (q (w 0x146c4b58bbe82d7 0x72c2498c391752 0x12cc5e841a582d6 0x200a0d2c16b034a) (w 0x366c28c889b16d6 0x13bc5f48cb307da 0xc0c35388668967 0x116c2f685af03fa)) (q (w 0x13744018d9b18be 0x69463284b70966 0x1a04438816b0c5e 0x1f0c2498be90c52) (w 0xa34371416b8396 0x5ae0b5887a834b 0x26fa0e5c00d1845 0x8fe2498c39047e))) (q (q (w 0x2efa22dc38718d1 0x242259c3c91432 0x2460dc80070206 0x146e43283210fb5) (w 0x8f42d683f7193d 0x26823b7c585046e 0x9c414b48238a7a 0x126c0a742718672)) (q (w 0x46c0908738852f 0x6ec2908c5890eb 0x129c21487149137 0xfac6c044298952) (w 0x268624e8a1292d3 0x1a52509c49d1461 0x28c616582ed0606 0x85c55782a10619)))))) (q (q (q (q (q (w 0x11744fe801494a7 0x12742c285ad155f 0xce418082ec96d7 0x28c00a4ba98596) (w 0x2f462ca85930872 0x1614065890505ce 0x32424d84970c3a 0x2dac2d540c9893a)) (q (w 0x161406280c91752 0x16b455785aa818b 0xb2c06286270c8a 0xba45e840c98b0a) (w 0x32451880bf120a 0xd0c19e86450682 0xb2c2c280c50c4e 0x85c60b8262818b))) (q (q (w 0x32606280130b0a 0xc2413182e91b41 0x4c16580bf14a6 0x32e2c280c9018a) (w 0x7c42c9827b05e1 0x9ec6e9826284f7 0x4c06280c90196 0x25a2062c2cb0b0a)) (q (w 0x73c68540c98b0a 0x386c1d840cb9096 0x16ac2d481d10432 0x22ba13dc0c50b0a) (w 0xebc2c885f71226 0x9ec06285850192 0x211a062c5851c36 0x73c2c985f71226)))) (q (q (q (w 0x3162c2827b018a 0xbc2064c3f11b01 0x19c213dc1f106da 0x153c59b434193c2) (w 0x2c745214343871a 0x1bcc0768a389227 0xf361e685908de7 0x27864608001119d)) (q (w 0x12e425a85190395 0x13dc26d4a31892a 0x188425c44db8916 0x17e404380271832) (w 0x28e61fd84010906 0x1002529c3c71985 0x1562557c3b1075e 0x1ce258ec411082a))) (q (q (w 0x193a5b5c99f199a 0x9ae1ad839b04d6 0x1f8250bca170951 0xbf25d4c5110a3a) (w 0x1a66244812b0d32 0x2cd214ec29d0435 0x73c5e04b358292 0x21060db88409783)) (q (w 0x228a4bcc49912f1 0xd8437948a38936 0x1c0e2de87028de7 0x2d6a3d0c41f0f41) (w 0xab42cd4b5b8822 0x1a2609586888b37 0x2072212c4251a4d 0x4f2127cd2d049e))))) (q (q (q (q (w 0x39c43e413d8f8e 0x172c5f9481d8fb6 0xedc251865516ba 0x1faa251c357125a) (w 0xf0c63f47eb8b76 0x16ac14a833697a3 0xb4c0c443378c12 0x224c2e4881a8313)) (q (w 0x168e1db85a28b57 0x2d9c53983c30f41 0x445c4be78dd2 0x277c4c54bf3918e) (w 0xcbc17c4c0f969e 0x22cc304432f8662 0x2a6438485cb12a2 0x2f7c6374331873a))) (q (q (w 0x3fc64c48b3870e 0x7b41fa833697bf 0x307c60d85850b52 0x30cc1ef84c4866f) (w 0x2d8439343df8256 0xe345ea898a9847 0x30ce11b840297ab 0x206a507c493141d)) (q (w 0x35441f94c5995d6 0x31fe481862898e3 0xe3440d4c918ac6 0xfec21b87729933) (w 0x327e1898b3a886f 0x2f2a658c521188d 0x144461543cf879e 0x1c444d24cc3892a)))) (q (q (q (w 0x1d7441149a58e02 0x1b6a66ac6b50d7a 0x1b6e29e87450eba 0x1ac57a8d4310f9) (w 0x12a400f88f90852 0x2ec469b861306f6 0x1ccc56a8a6b0f32 0x208c222844908ce)) (q (w 0x14f424488b10ada 0x219267ac6db0d3a 0x2bd45aa887d1a86 0x184c254803f11f2) (w 0x113c4b9866f06f6 0x248c4a88ad5088a 0x33d43aa875312fe 0x14f424486db0d3a))) (q (q (w 0x1b6e64888f8807f 0x2a263fd8a891035 0x33341b1811f0e29 0x25fc39a84a90116) (w 0x2bd6244870b0e1a 0x1cfc1b1871715a9 0x33541b1473f8d6e 0x360c214834b1366)) (q (w 0x1cfc4e5897f1a96 0x13ec0948af512ee 0x11ac5e9893d0402 0x21f440e853d0912) (w 0x1b6c46e88b111ea 0x262c40d44298fb6 0x370c176870f0692 0xb2c6dd893d019e))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c3ed84290626 0x14f443288f50b66 0x10a647c86db11ba 0x1cfe46c86750e75) (w 0x1f6c40e893d0952 0x22c42da86970ece 0x239c06288f90912 0x307c1db85b591de)) (q (w 0x14f4432862b0bee 0x1b6c46e88f9184a 0x224c21488ef11ce 0x1c5400c8c5290fb) (w 0x13ec09485b5076e 0x2074235893d0402 0x31443e83190fb6 0x23e424488e70b0a))) (q (q (w 0x10a4477853d10ca 0x6636d88dd1126 0x80466a803f02c5 0x14f449e81290232) (w 0x1d1201fc6db11ba 0x103c4e188d90cea 0x2f4c49e84fb007e 0x122445888f508d6)) (q (w 0xfe36d88dd0a7a 0xfc2dac6970fb5 0x1a5c47c403f91f2 0x19d40a8881c8ceb) (w 0x219425f803f019e 0x642c4842911f2 0x1fea00cc9571126 0x2374067810506fe)))) (q (q (q (w 0x20f429c403f8db6 0xdfe35e8b6082a3 0x2a22214c6910cf9 0x1b6c46e8489036e) (w 0x102408c8a688ceb 0x6447c86db11ba 0x6453488f88cfb 0x13fc51587fa8e2b)) (q (w 0x4640a08d9512de 0x14f433e88930e2a 0x1f6c36d88dd0912 0x23e400c82230a36) (w 0x1f6c34b8b508cfb 0x2646d5471591f2 0x326436e86ab036a 0x1d4c2b684671036))) (q (q (w 0x248c27884fb0d9e 0x1c54486896f0e8a 0x19f429e86750f6e 0x237424488b111ea) (w 0x251a04cc7db0db6 0x26604c80e70db6 0x646f880850fb5 0x224a33ac6db11ba)) (q (w 0x6447c867516aa 0x13fc6f787fa8ceb 0xc241bd8211173e 0xc7436d88dd120a) (w 0x2645f482cb0032 0x6aa33ec0cf11f2 0xdac19f891b0386 0x5fc1ca83ff1b66))))) (q (q (q (q (w 0x11940aa82111bb2 0x43c2b6872d1542 0x13fc49187fb0ea6 0x2fc4b7890d09de) (w 0x1224425867d0232 0xb2c33a831d0a7a 0x1b6c0ac88dd17d2 0x55600c88f90132)) (q (w 0xe3c1cf8449049d 0x1e64422838d163e 0x206c27884fb0e22 0x24344b7874514d6) (w 0x2cec66781190692 0x14f424488b102aa 0x2fa436d88dd063a 0x6447c809911ea))) (q (q (w 0x20bc0a08d9482ab 0x1f6c01f82f51676 0x645f4831d02aa 0x1f6a0aac8f90132) (w 0x5544498df1007e 0x237447c809917d2 0x31c4382403f8db6 0x33a467081ed03d6)) (q (w 0x5d20d5c31d1bb2 0x1fec27f896f0232 0x1f6c01f81ab16ae 0x19d40aa88931be2) (w 0x2645f4831d0a7a 0x1b6c46e88f90032 0x6625f84a10912 0x30d201fc3e70f45)))) (q (q (q (w 0x367c1688645092a 0x212c37b80a304c6 0x2665e88a530b0a 0x5560a381430e59) (w 0x23e20d5c62f11f1 0x34320d5c1ab063e 0x70e0868b490052 0x32ea1c7c5fb1759)) (q (w 0xb2c184439f828e 0x1840248ccc87ff 0x1260728dc511b2 0x124253873f1bd9) (w 0x14e41d0828b051e 0x122420786dd1366 0x23aa024c5350a76 0x108c5c687550c6a))) (q (q (w 0x642448dcf094a 0xa2e436886f117e 0x333441e89770dc5 0x21dc38886bd173a) (w 0x2e4c24484a710d2 0x21bc45f886d0032 0x1d7429e8be4851f 0x21bc45f8019051e)) (q (w 0x33745f2428f90da 0x1e3435e8987199a 0x354072828f0f1e 0x12244348877094e) (w 0x21b443788bf0032 0x37140ae428f8516 0x14ec29a84c1081e 0x33345f28b930092)))))) (q (q (q (q (q (w 0x1af43aa878d173a 0x1cec4bf89e30e22 0x22fc00c828b051e 0x21bc434887710da) (w 0xd6c2e781a08093 0x10fc2f041a18552 0x14f46f3427d84fa 0x89e1f582268517)) (q (w 0x12625084fd0091 0x13bc27e89cd10d9 0x13f40b5886c851f 0x108e29e87d682d7) (w 0x88c19188671bc2 0x319a21fcbe902b2 0xbe2162c34f058a 0xadc4c644c19616))) (q (q (w 0x14ee22e8a92856f 0x298a2fdc83d0dc5 0x5ac5f446758a86 0x19d20b5c95f10e2) (w 0x18d44018675871a 0x5ac5f4895f10e2 0x136c538846a82d7 0x238c55186c50916)) (q (w 0x33b43aa834f06b6 0x15a452a8cf914c6 0x2046b5446b8c6a 0x1c4422d448b87d2) (w 0x18d433a44db8f36 0x11e43a58d9a8cfb 0x10043d2857708aa 0x21b402d8069080a)))) (q (q (q (w 0x21c45f4816b0092 0x9bc68a447992be 0xa4516426f896a 0x219a36dc621196a) (w 0x21bc4af88710846 0x1c565aa8be902d6 0x113c38182c91721 0xd3c1c5811f0eaa)) (q (w 0x298c4b7856914f2 0x18d440881a116c6 0x23cc5d341a18a7a 0x248c4a8897719ee) (w 0x1d543a98711125a 0x1e6a227c6350eba 0x1cfe5d389b3179a 0x1f5e29e89ad0ad9))) (q (q (w 0xd6c15481a319ed 0x200e4ef89768347 0x1b74471873f1212 0x684279844f0fae) (w 0x10fc17a886910ee 0x18d40d1853d126a 0x6865f4895f10e2 0x10fe4bb89df0515)) (q (w 0x1c2438789871045 0x319428c8d9a905f 0x19c0b180cf096e 0x20bc1c48ad70e72) (w 0x1cfc2218cd5199a 0x121c2478491087e 0x33e43f281a30342 0x21dc31a853d126a))))) (q (q (q (q (w 0x124436886f10d2 0x21c40b58715109a 0x9ba0d0cbe912be 0x121c1e38c4f0de2) (w 0x21bc29e89231476 0x12443681a110e6 0x2fa40b58715109a 0x9ba248c95f10e2)) (q (w 0xf5c45283c70aee 0x21b40d088730922 0x2fa438a884d0092 0x12460b5895f10e2) (w 0x15a406784ef1929 0x124435a875302c6 0x21b40d088730a7a 0x2fa438a884d0092))) (q (q (w 0x5ac437895f10e2 0x12441e384788923 0x12443681a110e6 0x21c45f48715109a) (w 0x1302024c16b12be 0x100c0b883d70232 0x116c3d28483036e 0x1c043a087e51352)) (q (w 0x1e6c3cb8a8d0e22 0x18d429e8653070e 0x257c438869710ce 0x1243e1816b10de) (w 0x260a0d0cbe90942 0x2fa44af8871051e 0x1f0c0b5886f1442 0x136c329428f8092)))) (q (q (q (w 0x28844af8871016e 0x1f0c4cd816b10de 0x194a05bcbe90092 0x1224252873312a2) (w 0x2dc0d0886d09fa 0x257c438828f076e 0x266c0b5886f17d2 0x1f940248a210f86)) (q (w 0x232c31440b78c5e 0x1243e180b70c5e 0x33dc55e404997d2 0x5ae2a48c22816f) (w 0x7d2024c04910f5 0xf0c3f487b31982 0x33c57041a19bf6 0x11e62798a36851f))) (q (q (w 0x12461f389f91759 0x16143228da30239 0x107e20f8bca8983 0x2af226dc67f13d9) (w 0x2eca2bbc63b0a6e 0x1bc621a864588aa 0x3b415f835509d1 0x25e441f801089d3)) (q (w 0x1e962c28c168e2b 0x2cea3e1c67f13e1 0x251463347e58622 0x295a41fcc410a7a) (w 0x337a425c69d134a 0xc44662484d828e 0x23cc4e148678596 0x234400c88c290d3))))))) (q (q (q (q (q (q (w 0x446088895a90db 0xf1c627885f1459 0x101e29e840690bf 0xd4414880471a55) (w 0x36c0778a6306be 0x18d45b18ced12de 0x122429e84071566 0x1844531429189fa)) (q (w 0x1a221a8c53d12de 0x1b545c2435f8406 0x2e24523890a8d13 0xd8428489c68dab) (w 0x21c61f283fa90df 0x3592439cc3d1429 0xf9c2c342c38586 0x134025830a90ef))) (q (q (w 0x21f612985e090f7 0x52c50c83b107f5 0xebc1fd48bf829a 0x29f434f8bca9197) (w 0x261c67d48eb8296 0x24f613682e09237 0x12dc5db859f0765 0x251e0d587da928b)) (q (w 0x2332287cce50a1d 0x2c0440248cd8a02 0x7a42c985cb0c6a 0x1242c28dd11126) (w 0x22124abc62f063a 0x1bbc1f889511a06 0xaf416a82db0e8e 0x130424a8a6f0c4e)))) (q (q (q (w 0xf340f781d70462 0x17dc2f688830b26 0xd5c60c8ad30bc6 0x1a0408e8893110e) (w 0x25402489570cf6 0x18a44138585063a 0x2c1c40240958c5e 0x224c024888703df)) (q (w 0xf321f8c6290d02 0x220c17484b7092a 0x2044676859309de 0x30642f185f70bda) (w 0x1a0444386350a7a 0x18bc2c2888507e2 0x25465788930c52 0x241c16d4095962a))) (q (q (w 0x1e6c3cb869d0e82 0xd2c48f42db9a06 0x25dc6d58560879b 0x21b45fc83ae87e3) (w 0x32c2c2809912d2 0x17dc2c88593006a 0x2662c28c190c52 0x2032065ca130029)) (q (w 0x2c1c3dd44c1960e 0x241e34b87ca8ac3 0x31448fc5610091 0x15b42228bce92af) (w 0x24b44c38b8f0c9e 0x1e641d484f30a02 0x14f416d8b630f2a 0x22d24adc6351a06))))) (q (q (q (q (w 0x13943234969878e 0x126c61a84cf09cb 0x32450c8bb905a6 0x255c569895b12d2) (w 0x75c01a825704ca 0x16442c98ce7039e 0x2d5434b86290bee 0x1242c4809906ae)) (q (w 0x161460c85e3018a 0x17de5af85688133 0x26604a8b150131 0x2ee4169849b1869) (w 0x2a6a4abc5850192 0xf44005495b8c6a 0x25a6607880a87a3 0xd5c4bccc0f101d))) (q (q (w 0x263631a8b009307 0x255c50c84e50f61 0x175c2c88593006a 0x34ea272c58504ae) (w 0x98c2ea82d11576 0x3145b384e519ce 0x20e458a85850dee 0x25e446242d192be)) (q (w 0x31fc4af835705a2 0x2540628049162a 0x25604a8b550132 0x2daa04cc4891681) (w 0x11f42c042d19496 0x139616c832288fb 0x12237bc35b0dc9 0x33e407a495794ce)))) (q (q (q (w 0x6c0ae890d0c22 0x292c3ae86bd12de 0x6e2b487531246 0x264a07ac0bb0091) (w 0x161c3ad490d8c42 0x1a343d7883b0906 0xd5c17089cb0e16 0x2c541f38c7f14fa)) (q (w 0x1f3a4bcc1df01ce 0x309a4bcc9790d2e 0x18a42598d210bf2 0x221c41c8979116e) (w 0x240a4bcc09511a6 0x23143148b151306 0x2d5442c490392f2 0x221c4ab88871206))) (q (q (w 0x25e61ab8c0e9207 0x1f12481c95f1205 0x1f5a4c1c7250176 0x24d423c444f889e) (w 0x340c14588230ad2 0x1e144a886350a7a 0x1f9a145c78d130e 0x1f5e07f847999f2)) (q (w 0x208e23784771b81 0x8dc42789830645 0xf040b48dc11b3a 0x2544118c270cf2) (w 0x22145df862f1206 0x2a345de80489307 0x1374402838d160e 0x240c250809d1306)))))) (q (q (q (q (q (w 0x111a4c1c8850c6a 0x10543b9880508ca 0x111e44184fd07ce 0x111c4118b5b0ab9) (w 0x22144818563012a 0x8dc33c44479306 0x126402989851046 0x134c266862f0c42)) (q (w 0x14e44283e7088e 0x2ad46e083c11105 0x101420183d707c6 0x1e3447980b6888f) (w 0x1ccc4f1892312a2 0x18d427e8489094a 0x13414e40b78a7a 0x17b46ce8463046e))) (q (q (w 0x220c31783c11b82 0x16641fd83b7016e 0x208c22380951112 0x29e214ec90300a6) (w 0x12e425e848709de 0x1f5c1d844638a7a 0x2ad44418463004e 0xa741eb804f07ee)) (q (w 0x14f431a8827088e 0xa76411890300a6 0x1d4c491895110d1 0xee43b984650b72) (w 0x122455a80b707ae 0x2224446888309fa 0x17e42d740b78a7a 0xc8c03982150806)))) (q (q (q (w 0x44c08383b987d6 0x4445ef84b70836 0x18a431788270a32 0x2dc1fbc479092a) (w 0x14f414e84d5082a 0x240c04a85990c6a 0xfdc481429d80a6 0xfde31a829d0a66)) (q (w 0x86c231c87d0c11 0x13411b85b9952e 0x208c2f68d9d088e 0x18bc58e83f70ab2) (w 0x19244818563012a 0xfde14e8053097e 0x158c04a8b5b0ab1 0x14c25f88231206))) (q (q (w 0x2da14ec3f7053a 0xfdc14e84d5082a 0x240c04a859900a6 0x2de58a889280a7) (w 0x1b9444b405380a6 0x360c25389771762 0x25fc4a8870f0eba 0x1ad435d86bd1396)) (q (w 0x184c30b82c10d6e 0xa76073816f02c6 0xc6e3aa87950635 0x26cc07183db0d21) (w 0x210c17087eb0dc6 0x13cc18d89cb125a 0x29540d1843f126a 0x14f431a835705be))))) (q (q (q (q (w 0xb7e1d4804903be 0x1c0c30b840b089d 0xc6c4e588430fee 0xb6c0d189350b7a) (w 0x13cc21f81df05be 0x12431a835714aa 0xfb42d742db8a7a 0x1a5c02942df8bda)) (q (w 0xf6e56980f48753 0xfde5838ad30f75 0x2422205ca6700a5 0x111e626843f93be) (w 0x3334226444f8a7a 0x113607180d30d22 0x58c3e4803b05c9 0x1cfc4178cd5089a))) (q (q (w 0x113c1c5838111c6 0x33dc279831b1396 0x14f449a828b14aa 0x241c45e88951172) (w 0xa2e1ab8635116a 0x129c26280471599 0x13f45838489156a 0xb9634b87cc808f)) (q (w 0x2654172853d008d 0x19443c2878b1246 0xd5c14584fd15a6 0x240a023c86d0c6a) (w 0x1eda145c3a907ee 0x16c03486790906 0x22c42da8865053a 0x240c04a828b11ce)))) (q (q (q (w 0x12fc2d086290cf6 0x102c024805316aa 0x2542cc8047160a 0x18a433d80531206) (w 0x28e2023c40b0092 0xf9c6188b1b0966 0x1a5c3148903097e 0x1a6029862f062e)) (q (w 0x19ec48184c111a1 0x1a420580490c52 0xa3c2014069808e 0x1ad43a985f90756) (w 0x8641f580a50b5e 0x14f4023862900a6 0x10a210cc90300d2 0x25dc03388b111ea))) (q (q (w 0x14f4100804905b6 0x58c01d8db71002 0x21e41f8428b82ba 0xa2c45088e110b6) (w 0x58c100815d0076 0x1bbc3a983ab019e 0x166405287090d6a 0x124314867b012a)) (q (w 0x11c31783170816 0x240c034853d00a6 0x11945b981628077 0x1d4c1d5856d019e) (w 0x98a052c9030d6a 0xdd4049834704fe 0x332049c0ff0182 0x17f400a8093191e)))))))) (q (q (q (q (q (q (w 0x125c23784830c06 0x206c1ab8b628127 0x13bc3ae86bd19b6 0x125c02484b70756) (w 0xccc049840300b6 0x1a429e80a512a2 0xf0404a81f9075e 0x86418b8a390792)) (q (w 0xc0418182ff0d2e 0x74402982170c5e 0xd14314867b0816 0x33602389030076) (w 0x33942bb8381049d 0x1d74132839d0746 0x1af466a82630e1e 0xdd43be83470d76))) (q (q (w 0x3fc060816317d6 0x100c02d80cd019e 0xcac5d283330126 0xebc052892312a2) (w 0x28e41e483c103f2 0xd14180830305fe 0x86401d81d1042e 0x18a433d80950b32)) (q (w 0xc5c34b840b0092 0x14f402980470c5e 0x1f6a01dc0691206 0x12434b803b0ac2) (w 0x19ec02989030816 0x22fc4c9403b8c52 0x1aec0af83de808f 0x141c27b89251246)))) (q (q (q (w 0x248455886ef0dea 0xd5c244812b01ce 0x100a029c0010032 0xa7c02680698bf2) (w 0x161401d82f514de 0x25615f8a8a8127 0xfea052c76f00d1 0xbc2060c3c10866)) (q (w 0xc8a066c2cf0202 0x57e6a984bd022a 0xb120e8c5350d71 0x258c02441f986fa) (w 0x8662188402842f 0x146a13fc31d123d 0xc84111827f162a 0xa2e4af87ce84ff))) (q (q (w 0x9fe317832104fe 0x4f2147cb25101d 0x8c4a7413d808a 0x1e541ab897f1bbe) (w 0xbd402186531c26 0x31f2011c4fd0912 0x14cc08c8677148e 0x178c1c384cd09a2)) (q (w 0xbe409e82f6853b 0xa742d7413d857e 0x242a14ec03b07ce 0xe1c01d42c592a2) (w 0xa9439085d085b7 0x1b7451b876b0496 0x19c426b842f08a2 0x2874172c64f06f2))))) (q (q (q (q (w 0xafc425878f0f36 0x10c2cc87250092 0x235c16d828b05ea 0x18d401d827f10b2) (w 0xbe6392804885ef 0xa2e14582f706ae 0xa2e1458b1518fd 0x1e6c50e8b8f05c9)) (q (w 0x10c31a884b0f1e 0xb961ab82bf05ea 0x122145c95f0515 0x5a426842f790e6) (w 0x31d41f38c6b0c42 0x16e217fc03b05ea 0x11bc1f18d9d093e 0x25ec25b43018bda))) (q (q (w 0x1f3424984ef0a0a 0xc6e24a8ba28607 0x1f3401d85c90f75 0xcce1c382e48657) (w 0xcaa1a2cb291679 0xb94400432b8e4a 0xcac172c049160e 0x9fc01d8599070e)) (q (w 0x19f2195c6490516 0x1924199434789fa 0x16bc08c89288667 0xc0c3e5437589a2) (w 0x243463a430389fa 0x4641bec03b05ea 0xeae66584cc8753 0xf9c3b983df8c42)))) (q (q (q (w 0x31a43ce848318ea 0xa2c01d856305ea 0x1c943e0858905b6 0xfde250827f0656) (w 0x1c0c0ff83a905f9 0x18d43388bc719ee 0x1f0416d803b0b32 0x1c244a8892504fe)) (q (w 0xc0c385892d1726 0xa2c19584bf0e4a 0x359a1d4c3f70607 0x317c1718a9708c6) (w 0x33c42f682df08e6 0x1e740898c650636 0xc0c5468c690f72 0x1f2c31784930c6a))) (q (q (w 0xbd439287c10752 0xa2c324803b04fe 0xb942c482db0656 0x192401d827f0b32) (w 0xb9216fc2db0516 0xec13f85990e4a 0xb9616d828b0c92 0xbd41728caf0fa1)) (q (w 0xb7c195803b04fe 0xc8c2c28c8085bf 0xb7c3ed862b05ea 0x17ca172c03b04fe) (w 0x89417286410c86 0xc8c688828b184a 0x9fc01d82f50c56 0xb962c282df0fb6)))))) (q (q (q (q (q (w 0x297460f82e714c9 0x18ac19182e50bba 0x1f6c13f803b05ea 0x1f6c33d858505be) (w 0x27d2172c2df0fa2 0x11745e88d9f08ea 0x309465786290126 0x9fc01d82f50b0a)) (q (w 0x239a145c2df0516 0x1c941458303962a 0xc0a145c2e505be 0x125442f430385be) (w 0xea658a886c8657 0xa2c2c287250656 0xc0c13f82e505be 0xec17a8303195e))) (q (q (w 0x14b43f6428b84fe 0x26ac1808d9e85cb 0x2b043fd81070636 0x18bc2c482f505b6) (w 0x1240ef803b057e 0x219414587db0356 0xb6e16f827f162a 0x367c39b84dd1b7d)) (q (w 0x315422b8385005e 0x13342c3881b03b2 0x59c0b2816905fe 0xafc0ef862102aa) (w 0x18a41f3837d0c5e 0x6ac436804918ea 0x9fc17a87db10ca 0xb6c14582df0076)))) (q (q (q (w 0x108c01d402f962a 0x32c1314165805e 0x11743d28bd10bde 0xbd4398829f059e) (w 0x161470d88350076 0x59c1f5809282cf 0x59442b80bb184a 0x21b43148963005e)) (q (w 0x2d1a0b2c049162a 0x257c46240938126 0x4be097858682cf 0x22da0b4c0930ee5) (w 0x21b43148681051e 0xec0b28167162a 0x17e4380837482cb 0x332c1bc81690f36))) (q (q (w 0x203c1c28c7f0a66 0xbd463a8621099a 0x1d4a0b4c03b07ce 0x219442a8be502fa) (w 0x12fc58a802f0176 0x14cc1be8119195e 0xbd463a8621099a 0x6ae1f389630076)) (q (w 0x5940d5895f02d1 0x1243148963162a 0x31fc48c88d082cb 0xfac594840082d3) (w 0x11dc2fc8d608357 0xa2e005897484ff 0xbc41a48b1702d1 0xbc02d803b0052))))) (q (q (q (q (w 0x1cb4211873082d3 0x5a6017803b02d2 0xa3e63f8c6d0fdd 0x1014145852b02d2) (w 0xf5c1f18b1504fe 0x12c425781ab053e 0x188424a8493092e 0x258c01d82f50c4a)) (q (w 0x1cc20b4c4ef0c52 0x76c078c75b01e2 0xf5c078427f87ae 0xbc0ac815281e3) (w 0x1384679803b05ea 0x9fc1e080f1002a 0xec1f183e707d6 0x54e0b4895d005e))) (q (q (w 0xec28b8519051d 0x2c545e1427f89de 0x76c1e0827f002a 0x3346998bd885b7) (w 0x2c5c1a4846f0bda 0x76c63f89630076 0x5427782db0a5a 0xb6e0ed83c104fe)) (q (w 0x2c7c53a82690e05 0x1e6c3a7840d0502 0x16bc38081fd0436 0xe14221845f06ea) (w 0x14cc26e8801002a 0x215c1be809d0232 0xec17a85990176 0xf040068963005e)))) (w 0x6c1db078e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,129671387903038291399876629),(5,119860593524869),(6,41376907152657830492555810275137953878),(8,119860593524871),(10,119860593524883),(11,4361203391989789400602839052197981),(12,138546787311701),(13,20771155060631400615686471342157381638),(16,563008231229005853),(17,4612122915425703354396),(21,68009936495049693761577108),(22,463922442357063727),(23,16711999512),(25,1026937276561793160),(29,16711999542),(30,2535541387120651961329219939827737),(31,1040449725382467729),(32,10551960982613777399815),(33,1491011),(35,69823399128566813185818756),(36,1474612),(41,32040297747438610395078681),(42,122060220809351),(44,7932847631706153353351),(52,141303284809864),(53,19948751844240868136501252),(69,1261054628464893974),(70,71333560125763489279221905),(72,1013422626637553797),(73,9482747977202887344296),(74,1387177408398270484),(76,562997787881627673),(78,127008492937429),(80,4422080338314117699579800034803847),(81,15503999183),(82,77682302494364578933579945),(83,436896996302127129),(87,3800308532600855928854),(88,9445872497403442348194),(89,7674638256169058181253),(91,136901412487222),(93,8412530502476195242009),(94,124809201172684),(96,121510330736838),(98,127008962437301),(100,1040455773166428295),(101,8338856175002692501651),(102,959370086870974611),(108,9335092931777203462169),(110,14942159953224739758086),(117,1720563090787590166),(120,554661822473661486373789949977),(121,20771337599837721755763337266649415684),(122,8412152194057900466201),(136,117112082505861),(142,8523413677835724071074),(147,136345951838237),(151,123709689479301),(154,1026904284836732952),(157,1116944388661354516),(158,6287759928510736227634059071914005),(159,118211795656837),(168,2150145887743171646237996585492486),(169,75264155675700546799984821),(170,9298127371192272715900),(171,1117015307161346068),(175,66498779274587248883204229),(178,136904701542452),(179,136903559741526),(180,75264155675700546800083125),(181,46525130023124342644621633976250130457),(182,1035911483957256216),(183,30527332525343722908581896),(190,227055459819542),(191,1564845),(193,1139540463332327612),(196,8080498149338322731155),(197,1035951066376306729),(199,549486988798189593),(201,1116959783636320281),(203,708130115659372115451963482134),(204,1441203012210237461),(206,62870636581021727692275848),(208,8486533721929878503577),(209,563017030408970281),(210,14905469169393964777511),(211,130857387729111),(212,3800412115392620994589),(213,127008761217159),(215,1153051260939264175),(216,1335449),(225,7859141737247776252037),(226,2211017883516157902312198535028742),(227,127008022667411),(228,140752924811429),(229,810733705035423879),(230,139103322087600),(232,1540284404982276118),(236,9482761497894420971673),(237,117111143178387),(242,423372453860253716),(247,819723858168168501),(250,810742502202318980),(251,1026915284316102788),(252,68723436609558),(253,1026919682631049348),(256,423386195406520339),(260,1265541735216627734),(267,16711491636),(268,8818525560816805150855),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981732978822),(274,1335320),(275,127007552839815),(284,2150173131189928875084353894891550),(287,999920077985456290),(295,262470492148165809932799000625),(296,307041168527758110209454997532),(300,140753462198417),(303,212945635140021792123253735428),(305,102266259734690),(307,1441321209106374676),(309,14020966716627682312237),(311,8449599694788139319464),(312,105016045478050),(313,9445872477612233072813),(314,57732997103667068974366868),(317,9335083925129450070164),(318,138554371768461),(319,75264155675700547202752608),(325,8043730788922128744582),(327,76171514123162430244356151),(328,37782843009597786450051125),(329,51681207746611),(331,7933050311282242281606),(333,824258249356419222),(334,9187518998432873496629),(335,8523413684433464918150),(347,102266460979345),(353,15385134050510213914643),(354,1860055371889434655),(356,262462330902642123870004674578),(360,8052963448264860111174443603304473),(363,837771247731761301),(365,616563963295338879384267415648),(369,118211594215559),(370,9335047914476721061916),(379,64987621964039613358063668),(380,16711360564),(381,15238050989730165088281),(397,120410818715796),(403,1116940540035112982),(404,1116994424628510761),(407,1396149423549374486),(408,7674638236925255204924),(409,563006032205750313),(410,9298127387684947132540),(411,8781713155606768435381),(416,67077591777328),(417,60478978392095),(418,127008761315463),(419,68725986992159),(424,436899747228794902),(431,31133308234805965547053076),(433,1261054627659587589),(437,851279847053607069),(440,16979918888),(441,860291444757594268),(443,1135024216435089460),(444,210015110283319),(446,1121523315238043798),(447,130880867070920388507852825),(449,1819512527802261548),(452,21475860539),(455,1040455773166641329),(457,1720435537103675423),(459,136347831246940),(463,968375085693083783),(466,80273342496835),(467,32040223973969267557703684),(468,136903560691836),(469,1008924528125518022),(470,990910129816969369),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(476,77682007139267976990228615),(478,84627906768339931943206918),(479,3468379737509561810964),(486,1387155418434150425),(487,557140121105158535093331165341),(488,1031444175261311109),(489,1121496374854353048),(490,1026937276964839556),(493,68913383840948738905677849),(495,1022440275145498822),(503,999917328669024391),(504,1819630178432098345),(505,1035945575865442438),(511,828762948898177174),(515,563003285574426644),(516,436896996302168086),(518,51681073487910),(519,15053020595190753755202),(521,923326993851793540),(523,932334193106534532),(525,986377388634980484),(526,15436906723),(527,981902930092851399),(529,563003285574180889),(530,2515281262251981731508037960089628),(534,85837127740363342447091732),(536,1076480171736342663),(539,1026942225304125638),(541,7564052382712138514580),(543,176480005636158),(547,68725785477173),(556,139103322153120),(557,175925551767569),(565,20771337624602265603503178869681700894),(566,1013428127551381666),(572,55011880739633654970171446),(574,9445746396615486472337),(581,64987105338097116107686033),(582,1139547059999326365),(584,130857387671767),(591,114362498097287),(593,126038965866607537734197269),(601,8523364153084907806882),(605,990909030104408212),(608,963839046244286517),(611,6308091860250353609142682482032660),(613,139102516387987),(620,11363649242107258052628),(621,1139541562978214096),(625,1008924527857025174),(626,833265997897203765),(628,3136225745947647672349),(629,1135031365005623451),(630,1139540462795194525),(646,208924121587765),(647,479138177808791629520348145696749822427164),(653,9298280511169976664088),(663,1139536613564719249),(668,1819512527466668073),(669,77380550641284494938177735),(674,188022595969046),(681,14647097636781151133702),(685,945823066051981443245023969324),(687,3579060207449779937300),(688,684615869347045400),(691,29319919527918515213860884),(707,13960265861),(709,6161491774034134876168),(717,279245718563242001),(719,120960574595205),(720,7181353014),(721,114362497409033),(722,1031448574247477381),(725,138550679928919),(728,1022608294705032921024213737494),(735,1153060607929049303),(737,7859159753297432559769),(738,15384967400829514850329),(739,436900847075950640),(740,5838921759),(752,1135037413527748780),(757,118211459817607),(762,131407076245678),(763,37782510954696407897251876),(765,2150145887743171632728846970822662),(771,495449291163623449),(780,1927607717301207090),(790,16980582584),(796,1711436585125765173),(799,83568722632727),(802,8043744301370278731862),(803,138555311210682),(810,1711436585126035509),(811,9335183031809378451618),(812,9482766002593493065876),(813,1031424932129742981),(818,77380587570808036982833302),(826,67076719607839),(828,127008023117960),(830,68725987049503),(834,1139537711398584407),(835,1396146123605008409),(836,4612122896730717134873),(837,3210003715043230998548),(838,175925887311889),(839,32038674262801896899411984),(840,1823994134176776196),(841,15089733919008555704326),(842,7748447747163028619411),(843,16711606425),(844,26297272838396777641328665),(845,15790975927630359339028),(846,3547445),(847,123709756727446),(848,954810955395948567),(849,214020291254243630300654520572190951052600703864324100),(850,16644784337),(851,4612122897830362996761),(852,1724912745834659862),(853,53330340913183),(854,945889561695021247652740915262),(855,193520556793885),(856,4612109404625277739030),(857,435579043897361968613270922093486078681105),(861,3514649),(862,3547417),(863,210023364902999),(865,2150158270771006118239079124811820),(866,3318043),(867,3350811),(868,3547421),(869,3383583),(870,175925551865885),(871,3547423),(872,11363757328498919055401),(873,495447640218394641),(874,4612109387032487518233),(875,3449129),(876,76473265944715673285705885),(877,69218862436280206116585609),(878,14942340130748496445506),(879,15385147558008749203476),(880,124826092304153396034289690),(881,1819512527466643500),(882,1842030525603495980),(883,3800452665380647936007),(884,127008694264004),(885,11252991316006586122306),(886,1878068121400131634),(888,8744738593318865789014),(889,68725181423645),(891,15089999660526044921902),(892,1396146124611698719),(894,16711491737),(896,3547447),(897,4095636594410358423596),(898,1026937276561686660),(899,80273342496875),(904,3547457),(905,7932928714643804045465),(906,1013428127752880263),(907,262474421489161483201370275844),(908,1153045214430208153),(909,208915598762076),(910,51178016225478991900676069276831260692),(911,138555311235258),(912,30527664611779644701933609),(913,756685010740740136),(915,14610298737421724516418),(916,1026900988382969956),(917,954843394345042004),(918,1134987379439861884),(919,139103590588564),(920,963850593599782998),(922,3449113),(924,1787965337157812228),(926,81917643251765),(928,3449175),(929,279256163923689480),(931,819735405523927094),(932,1035908187637710950),(933,120960977641668),(934,119688268305299409180672066),(935,279253416688271382),(936,684627416702812184),(939,194071185047614),(940,139103322153165),(941,1008886589873487968),(943,3416421),(944,9150404762424920219670),(945,1139547059999383758),(948,32947139744644019507281964),(950,3579091739247999762454),(951,1040457420420489353),(952,68725651259452),(953,1026937277233332422),(954,3800421137435417001991),(955,1010196854899879905402200621122),(956,127008693756039),(957,9335065928322052685958),(958,138548934582325),(959,450654305036616297564489834521),(960,1711436584387518493),(961,139102919499972),(963,226505905635415),(964,125908377272456),(968,210014908899359),(969,125909182619784),(975,1013398437112283152),(976,1013429777355882700),(977,114362498097297),(978,127008962420909),(980,126459138351134),(984,8523395679379461947524),(985,126457595928741),(990,1139548711078764750),(991,1135044005563695158),(993,1139534415682732237),(995,548888),(996,28412966764657727445843988),(1006,16778936483),(1007,1139534415213011092),(1008,136354073264332),(1010,824258247879999636),(1012,125909182128261),(1018,563003286043926557),(1022,1013406683718885509),(1023,423371353878683668),(1025,25703079977),(1028,80273342496798),(1032,549499634189058140),(1035,9150544413602230616196),(1038,9297969744653746610197),(1039,7268841412844082880644),(1040,186922681524277),(1042,1013428127954018461),(1044,1116993323170717828),(1045,1013431426489106595),(1046,9445872507300859060397),(1047,176478126530639),(1048,15200572009439448866836),(1049,563006581961564201),(1051,1116972981131706408),(1053,13288743047),(1054,14942245541958624911366),(1055,3579060197556121690134),(1056,8117414155484079988869),(1058,436896997979709462),(1060,1139534415011561648),(1061,15975159623998408925225),(1062,1040449725516685447),(1065,1396149973305188390),(1072,1720442134777831503),(1075,959367338091905177),(1077,170982246170686),(1078,138552828133500),(1079,11400650854581838192669),(1080,114363102429319),(1082,14647012049144898576388),(1083,127008023117957),(1085,855785096552194183),(1087,10368110554270843461657),(1088,1396163716932083743),(1095,1013431976714281105),(1099,123314344747336099095494722),(1100,69819045142938540321194004),(1101,1153045213960446097),(1103,1153045214430683343),(1105,118210788794515),(1106,125908377272518),(1107,139103321694361),(1108,463924093772029977),(1109,1153060608197230779),(1111,136349240836228),(1113,67077591760951),(1125,7674737336459633672324),(1126,309518561313305554164122075180),(1132,15089828501747556081668),(1137,222108462866476),(1140,123709488251087),(1141,8302003219251651166355),(1145,14094852772111974023247),(1147,1031445275242373253),(1149,175925887426591),(1150,3813571725788089097428966604677465285943738412),(1151,76473782579684614330622005),(1152,28412966764657727714304022),(1154,855785096552554646),(1155,1121512867729408024),(1156,210015110283326),(1159,114860497212369227316109380),(1160,210013029818430),(1161,216189826221916168),(1162,1153060608197550268),(1163,3468379737509561810952),(1165,235851754471455),(1166,27917795388),(1169,3383639),(1170,3383607),(1171,247718872306884616),(1173,1720443783642275871),(1174,3416445),(1175,1715924790651093072),(1176,37783433354953239219109968),(1177,563009333559541845),(1178,4612235513113774637133),(1179,8265123247952240427206),(1180,2213847999418284015624),(1181,1261055728110739476),(1182,11363685274753373151252),(1183,62870636662084321626095751),(1184,563003286044246078),(1185,1544786353395785750),(1186,66498779207022258014027910),(1187,138550612819992),(1188,138003474981012),(1189,1396149973036736534),(1190,3468379745757912539167),(1192,3383679),(1193,3137917),(1194,563000536795152415),(1195,16711606324),(1196,123709488226454),(1197,68726724927536),(1198,117112082702469),(1199,2040033),(1200,1067469668241670228),(1201,16711590057),(1202,990909030104211609),(1203,140754199945369),(1204,954831846318440508),(1205,6641530511650326749316),(1206,1139547060267884750),(1207,3579091739247999860758),(1208,175925014814737),(1209,495449291633590334),(1211,21475221545),(1212,68725315641375),(1214,2548021),(1215,3416405),(1216,64382089111547529435299997),(1218,127008761372838),(1219,3514721),(1220,9335083945472764264652),(1221,21475328031),(1222,68726724927519),(1223,4612122918174146879519),(1224,1873550777609060432),(1225,127008023134358),(1226,3449173),(1227,122113314174698170788184105),(1228,120960574963917),(1229,101715093651496),(1230,122060220342407),(1231,1261030437598470149),(1232,1017935026518900883),(1233,2629943),(1235,2287666510257906286612),(1237,117111746961556),(1239,1116976830227316788),(1240,175924880678941),(1241,262470492037476332793191841836),(1242,846777897163399315),(1243,959370087072440467),(1244,3579091736498750930966),(1245,968383332164452484),(1246,945888952177100037259702812692),(1247,120960709206164),(1248,3800466176181476450345),(1250,1139527817807241364),(1252,13758939272),(1253,3416373),(1255,1153060607593390268),(1256,1153060606586618013),(1257,1121523315975774305),(1258,25692699239112873404039188),(1259,25388807397082652290990086),(1260,117111746961555),(1261,8449568166842706763911),(1262,138546787393631),(1264,139104865665236),(1265,3514709),(1266,117112082473093),(1267,1031448024155627655),(1268,8301994186211859808392),(1269,210013231210558),(1271,7932991765588678590617),(1273,1531270607113969684),(1275,131407076188334),(1277,15369674915),(1278,15369781453),(1279,689133764974657566),(1280,11363649242107861958661),(1281,170978085101599),(1282,13960249479),(1283,959367885968556165),(1284,21475328055),(1285,32989040254996),(1286,122060220833942),(1287,123709488275661),(1288,123151745278007),(1291,25692699239116721896062996),(1292,7932987261437885997188),(1293,720660063086346385),(1294,208915598639164),(1295,9187433413538822389784),(1297,170427993702438),(1298,32989040230438),(1299,176477455179807),(1300,140753461944496),(1302,125909249728676),(1303,423386197285609491),(1304,8080633278769633886343),(1305,13758922888),(1306,14295867528),(1310,14631444613),(1311,12618036868861837647879),(1312,1724930340168548422),(1313,21475229727),(1314,14130629332913430413334),(1316,4501428926438655279142),(1317,1540282755445891091),(1318,936856487049109669),(1319,1711498158918287452),(1320,1139514621721690274),(1322,4612235510914550038588),(1323,1387141674270367780),(1324,562997784928837649),(1325,828762948898160788),(1327,1396149973036736550),(1328,1139514621251829917),(1331,16711606453),(1333,3514711),(1334,139103590686896),(1337,127008694296791),(1338,210013029621815),(1339,9334881264245931221125),(1341,170427993727014),(1342,118210789040275),(1343,69823804731726214642958471),(1344,4612122897831168360479),(1345,1387199398496583700),(1346,125908511531215),(1347,436900847075967036),(1351,279256165802983444),(1352,1117010917370028164),(1353,9445868003702574022860),(1354,562996688168656916),(1356,563017030878871612),(1358,7896021699202881994838),(1359,1153060607593242805),(1360,60150848751903525773131908),(1361,33551491928950896100589612),(1362,8412372896833289904169),(1363,1153060607593193645),(1364,567044848352607465658708041748),(1365,114860497212360430753120276),(1366,4612100396326377136148),(1367,729663413110751364),(1368,563000536660877337),(1370,563003285574426694),(1371,1724926489730007071),(1372,1261030437330010129),(1375,828754151395762311),(1376,279252317310844957),(1377,1261038134985170951),(1378,15385147574503101579341),(1379,1531305793096949828),(1380,846777897297813668),(1381,279245718563225617),(1383,436896996302168089),(1384,100066832932904),(1385,563003285439946777),(1387,1783483730447679532),(1388,55617266225352479594938429),(1389,53329870970909),(1390,1445724207111176252),(1391,15385147560759206117436),(1393,26296350433634148675690504),(1394,828761849185280148),(1395,169878237888550),(1396,11363577184513824161817),(1397,382836208453279769),(1398,462804790350093481308189430282135533568004),(1399,1121499673590669476),(1400,60479649480735),(1401,154487894016080),(1403,1040449725516931225),(1404,954831846989529141),(1405,93695551328666361425813529),(1406,210013029646387),(1407,1860038327311720486),(1409,3394583760612538630164),(1411,68725986730015),(1412,127008962633926),(1414,139104932520089),(1415,15503769763),(1416,1153045214095073440),(1417,9445746396066401747101),(1418,2072825),(1419,68725651243063),(1420,828750302903738501),(1421,15503482966),(1423,210014103674911),(1424,828750302635278469),(1425,16711950520),(1427,1153060609606852796),(1429,959382182505652377),(1430,55617266207344130883035289),(1431,1022418282630906004),(1432,1013430327111630998),(1433,12819341486),(1434,824242854582845526),(1435,60479448268848),(1436,626473526762809314453939830934),(1437,828762948898046100),(1439,562997787881627677),(1440,562997787680301081),(1441,1035945568818085929),(1442,15101116552),(1443,130857387729094),(1445,210015110414398),(1446,10551960978765486694414),(1447,210015110225951),(1449,1720443782971244575),(1450,16711606441),(1452,15384967400829514850324),(1454,15385147558008749203492),(1456,119996218156275477900419097),(1457,563003285909987388),(1458,53332421550142),(1459,127008962699471),(1460,1396149973036507155),(1461,983009019209995691254937231378),(1462,193520556793941),(1463,1261054626988498963),(1464,3579091739247865479188),(1466,2031679),(1467,16643792991),(1468,1724912745834553363),(1469,990909030104211613),(1470,1139527817807437981),(1471,8449568151446926557316),(1472,3579091735398031007769),(1473,995412629462950021),(1474,11363757328497979400217),(1475,68725986803741),(1476,1396146124611641369),(1477,1589822349669490710),(1481,208915598639163),(1482,1261083213888143380),(1483,1720550987703746607),(1484,32039854998555396720312336),(1485,127008492937426),(1488,141303150575752),(1490,25636462686),(1491,7748142940296344128765738736795692),(1492,1117016417478811854),(1493,47525620721578902731620967330032566290),(1495,108864805675144),(1496,1720568579890094159),(1498,125908376912020),(1499,120960574726291),(1500,108312969494662),(1501,175925887344657),(1503,127008023158934),(1504,896314743211597958),(1505,1135030266232430748),(1506,175930249420817),(1508,138555311210687),(1509,981902929958592674),(1511,269902968788186869195566759980),(1512,15504023757),(1514,67076518019103),(1515,208919893876828),(1517,9150584977888808198276),(1518,118211594346631),(1519,120960574529683),(1520,67076518035516),(1521,549490835746938909),(1522,1585335794821480533),(1523,127008962781399),(1525,3579091732646768836616),(1526,9297978721614351212598),(1527,12986944728738600427537),(1528,68725986746397),(1529,1139536064413335652),(1530,139104932864184),(1531,1035950524204638342),(1533,828761847977156741),(1534,68725651243039),(1535,1153060609606852828),(1536,68725651005469),(1537,125907840303268),(1538,68725181243421),(1539,999917328870596761),(1540,950348592085876873),(1541,1153045214430175377),(1542,8153897781426362400790),(1543,68725315698719),(1544,29319919527915765226725398),(1545,7711175923655655219222),(1546,990912328840544404),(1548,1121527164602957921),(1549,129757876101284),(1550,27808503967456348474646548),(1551,129757876101316),(1552,118211795796118),(1556,120960709206212),(1557,125908847075538),(1558,140753327890608),(1559,8449437547608159789189),(1560,1040449725718257799),(1561,936857586560737447),(1562,1126026915805282482),(1563,1387141674270367764),(1564,120960574963845),(1565,562996686692474909),(1567,175925551824927),(1569,7933032305682778628231),(1570,140752589668572),(1571,120960574529669),(1572,68725181497373),(1573,1139511872942481555),(1574,175930249560117),(1575,125908377288852),(1576,1387155418031472669),(1577,8449626707038980866180),(1578,127008023019656),(1579,9335178530960543547549),(1580,9297717506236343558169),(1581,127008962683044),(1582,129757741752484),(1583,118211594543254),(1584,3579091739245851959321),(1585,16980582625),(1586,117112082899092),(1587,279256165937201174),(1588,175926021529617),(1589,127008023093384),(1591,210014909087799),(1593,7748474768760792842387),(1595,125351238328361),(1596,139103590695076),(1597,1017936126030790834),(1598,170427993726998),(1599,138555176222816),(1601,1585320401323089951),(1602,139102651064525),(1603,1139527817807241369),(1604,1139528917520195737),(1605,13893140616),(1606,1153060607593439420),(1609,125908376821907),(1611,968373436022988947),(1613,1013428127551135879),(1614,8117288054694580748349),(1615,1121496924677128340),(1616,990910129817165977),(1617,130857387614374),(1618,125908847091925),(1619,8523413693779313754246),(1620,1139527816062607517),(1621,7932928713543084351635),(1622,1396198901773951026),(1623,1040457422433861800),(1624,123709353599109),(1625,122060220833990),(1626,8449559153044570308740),(1627,15101100168),(1628,175926021627933),(1630,127008962322565),(1631,14362091615),(1633,125909182669013),(1635,887310291930628229),(1636,7932928714642126086279),(1637,15034212557),(1638,1261055727171215367),(1640,9335092953771664892092),(1641,122060220211335),(1642,154487893975119),(1643,1022438075987951764),(1644,193520556703775),(1649,1076486769141743812),(1650,193520556818509),(1653,968375087236694163),(1654,563010433071169621),(1655,1157562007659970644),(1657,959366236768223379),(1659,1711436586065633325),(1660,563017030140936221),(1664,127008962699430),(1666,3579082728198776283156),(1668,1261030437329993745),(1669,139103724937380),(1673,125908511531156),(1675,237502900961340),(1678,1116979029519540358),(1679,117111277027461),(1681,1010265461440143036158426333250),(1685,262463237744553761983627837444),(1687,118211795386461),(1689,130855843766437),(1697,11363649242107862130708),(1699,1153060608667254963),(1700,999917329071923353),(1702,103915929854108),(1703,1031427681043259561),(1705,120960574496901),(1708,828750302635253896),(1709,11437445230550093045801),(1710,63473172402018691619650015179443634207),(1711,12544240884268099321933),(1713,1139536614907412644),(1718,120960709206149),(1719,1139534415213011077),(1720,1842030525804879918),(1723,1387164214124453908),(1727,1139511323186667673),(1733,139103590449316),(1735,1819630178432155692),(1736,1441185969176182829),(1742,15503843494),(1745,125909249401001),(1750,756690507694317608),(1751,8264952076524132671509),(1755,1261055726500126740),(1761,1062184593820167800035664404501),(1763,139105067114692),(1766,16643776599),(1770,1117016417478754461),(1771,9150148063845512028215),(1774,9445795929614452129967),(1779,210015110283311),(1784,436896998315450393),(1785,1013431426018943123),(1787,136351656370261),(1788,136345280520215),(1789,15369609380),(1792,1035945575193837702),(1799,2535563671855448907461402672087084),(1801,4612122918174616682551),(1802,140753327726768),(1805,125909249466501),(1806,1116940542048395317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219210dc38706a1 0xbec3c342df9b5a 0xec16d800d05f7 0x54c0b484ef005e) (w 0x13bc17d802e801b 0x86462a42db8076 0xb8c02584dd0b5e 0x215c391837d013a)) (q (w 0x258c01780930176 0x5a416d895d0c52 0x5944af800d02a6 0x11bc00840938092) (w 0x203a16dc4330433 0x16bc46285e30686 0x12c02682ad06fa 0xb6c11384030f5e))) (q (q (w 0x24c3ad827f10b2 0x5a44ae8153001a 0x257c0b2804912c6 0x1ebc1c38aca801b) (w 0x216441d802f0076 0x12dc1d780cf07d6 0x2edc24a874b12ba 0x42049c9631072)) (q (w 0x188425a83c11b3a 0x8620a9c0930b5a 0x54c02684031392 0x18844ae40938126) (w 0xbd4049829f0eb6 0x24e5db89630076 0x24a0a9c3c902bd 0x54c5db875b07d6)))) (q (q (q (w 0xec17a89630c5e 0x4ac06788988127 0x16a20afc02f0076 0x12f431084950862) (w 0x57c05d4169896e 0x21fc49d415f805e 0x65a10cc02f0076 0x15ac47d879b0d9e)) (q (w 0x178c5c587090cee 0x20042d78ad102fa 0x27417181190a66 0x86442b849306fa) (w 0x44c62d815f0fc6 0x11940b480cf05d2 0x18bc4b1803b05ea 0xec303885682bf))) (q (q (w 0x181c05d4169805e 0x258c017803b02d2 0x1341be85af0bc6 0x57c45284030096) (w 0xa7a049c09312c6 0x54c5db8093076a 0xec17a89630c5e 0xf9c1f580f08127)) (q (w 0x345db81530126 0xbd4317816512be 0x1244b1802f0076 0x24e2e4880e801b) (w 0xea05dc35d0fd9 0x4ac10d4153851e 0x5960dd847c82bf 0x34aa0b4c12302c1))))) (q (q (q (q (w 0x25dc5b48ac306c6 0x1c4438086bd0712 0x65e1c382f50086 0x249425286171445) (w 0x86635b86b512fe 0x1fb210dc0110515 0x572113c8d117e2 0x1d5c2b441998332)) (q (w 0xa2e1a58a8e84ff 0x150c1c88b8b19b1 0x25f46a1428f8246 0x2940d3429f9712) (w 0xec17a83e7195e 0x307a052c6290c5e 0xc8c3b786291742 0x3416c803b05ea))) (q (q (w 0xb6e317802f02b2 0xbfe1fa85f9168d 0x474065c2d50195 0xd1420180f10026) (w 0x32f46d182db05fe 0x2f4405183230ede 0x16143178629014a 0x3416c815905ea)) (q (w 0x89a052c02f0076 0x13bc08ec15305f6 0xbc01d831b096e 0x14f41df42d5962a) (w 0x1fba16dc2270256 0x31fc17dc8d70042 0xb5406780ff05b6 0xec00683d707ce)))) (q (q (q (w 0xb5624e8b15005e 0x16a42d6823700d1 0xec17a832305aa 0x3416c802f02b2) (w 0xc6a034c62f0c52 0x1a41ea42d581fe 0x1e00a8007014a 0x12d425c82d71341)) (q (w 0x1274317803b05ea 0x231446b805280d3 0x181c45a4053916e 0x21b4017803b15a6) (w 0x22d216bc00d162a 0x8dc62a42ff95a6 0x274c16b4301930a 0xc8c18082d780a6))) (q (q (w 0x56401d82f50b32 0x1a400682d9005e 0x18bc00a80cb000e 0x16a42fc8772800f) (w 0x1a41f382d680d3 0xec31480a50b32 0x54a034c02f001a 0x44427785f91832)) (q (w 0xf242028495096a 0xfac078807d0016 0x1c3148b1507ce 0xb6401d82f50646) (w 0xbc0ac862f001a 0x347c55740cb80d2 0x2c3c2d68215046e 0x1c19180690196)))))) (q (q (q (q (q (w 0xbc0ac803b05ea 0x28c317800d05b2 0xec2cc82d6800f 0x2312034c00d005e) (w 0x21b4017800d05fe 0x108c02940cb962a 0xbc01d800d0b32 0x14e0658b1510da)) (q (w 0xec63f86d5101d 0x14cc58a800d005e 0x230c36a880a8197 0x2c54006802f0076) (w 0x2e5420041538a66 0x159c3ae83b70d7a 0x13f462c42d78aca 0x32c0a980e705ae))) (q (q (w 0x1dcc08c853308ca 0x14c1f38993099a 0x2c54017803b001a 0x2960038621014a) (w 0x16bc20182370645 0x56417a845f08ae 0xbc01d800d05b2 0x32e1f384cd0c5e)) (q (w 0x2fc1d782e30539 0x13744df8c291872 0x264c26680cb017a 0x18840ea800d07ce) (w 0xec17a83b88197 0xbc0ac86290c5e 0x4720a9c00d05b2 0xbc01d84ef0a32)))) (q (q (q (w 0x108c113411d962a 0x30e41d782d505f6 0xec006811d096a 0x2f40a98b15005e) (w 0x294065862103aa 0x11bc61940bd800e 0xbd419183e31b3a 0xb6401781590076)) (q (w 0x2f605e862f001a 0x2f463f8acf11a1 0xec00380a50196 0x1e58a800d005e) (w 0x14ac1eb83e705b5 0x319425a80cf0182 0x31fc017803b014b 0x2f600383c1162a))) (q (q (w 0x306446885e30c0d 0xec05e86210926 0x2f658a8c7f005e 0x31ac11b83df1309) (w 0x18bc05e886d07ce 0xbd41e98b15000e 0xb6401781590076 0x8dc63540bd801a)) (q (w 0x3fc16d40c1930a 0xf5c24b8c65019e 0x8dc03e85ad01e2 0x6ac58a802f0076) (w 0x18bc06080690782 0x1a41e08a33000e 0x1a631780070182 0xbc01d83c10149))))) (q (q (q (q (w 0x24da052c007162a 0x1884052805307ce 0x1a400384150822 0xd5c1c38c6680d3) (w 0x2f400680a5857e 0xbc03488c50256 0x30431740698076 0xeaa034c00700d2)) (q (w 0x1a4310800707ce 0x12d42778b168183 0xd5c06080530782 0x1c01d80690c42) (w 0xf4a003c00d017a 0x3416c803b05ea 0x257c0178159000e 0x3618e8048800f))) (q (q (w 0xa6412985e11859 0x11fc3b98a9313ee 0xee2908bde805f 0x11dc1e18a4d1bf5) (w 0x1a6292816480a7 0x191a05ec52d188d 0x124c47440c1867a 0x3c63808a5e8197)) (q (w 0x26aa08ec9670091 0x81c2fd4153820e 0xf846214165840a 0x756539812e8357) (w 0x122102c8250091 0xb7c1ab81138226 0x11ec3e142078c92 0x18d433a8800844f)))) (q (q (q (w 0x213a14ec4fd046f 0xb5608c812b193e 0x185c160828511f9 0x99c2798c4d0746) (w 0x1b7c491870f05ba 0x1adc35a86bb1396 0x41402442d786ae 0xb6e1ab8aac820b)) (q (w 0x10fa16fc29d10c9 0x20044c5838d0a86 0x219416f8855040e 0xb5c28086de840f) (w 0xa7442a42df8d6e 0x8dc432429d90ca 0x81c14e89bf09de 0xa761678048846f))) (q (q (w 0xb72167c2d702c5 0xe8c14282670d86 0x13cc52a42d7873a 0x266c31742fb8c6e) (w 0x1db41ee801a85ff 0x299c427401b8a7e 0xb5400d8505007a 0x214402482ff0f82)) (q (w 0x2004583800710ba 0x2194103823710ae 0xf60a38bbe8037 0x81e12182e9048d) (w 0x8de39d878f1555 0x142411b86c90335 0x79e0f380488337 0x12216ac31f0091))))))) (q (q (q (q (q (q (w 0xbbc02442eb85d6 0xbfe482804885df 0x122176c2ed0091 0x43402443018626) (w 0xbc61788048821b 0x45a179c2f30091 0x43c024411785b2 0x3f607e8048821f)) (q (w 0x12207cc0f90091 0x42402441018202 0x45608a80488213 0x122174c2e90091) (w 0xc3c02441eb83d6 0xc3e18880488607 0x122165c2cb0091 0xd9402442cd859a))) (q (q (w 0xc4e1b380488623 0x1220f6c1ed0091 0x7cc02441f183e2 0xc7616c832483e7) (w 0x7ea0fac2d903e9 0xb9c02441fb85b2 0xc7e1b7804885cf 0x122191c36d0091)) (q (w 0x2b24024432592ca 0xcf657780488657 0x1221a1ca770091 0x2cac024434586d6) (w 0x9ce139804886c7 0x1221b2cae50091 0x2cec024436794a2 0xdb6597804886d7)))) (q (q (q (w 0x1221b7cb7d0091 0x2604024437592ba 0xe265fd804886fb 0x1221d5cc970091) (w 0x1a5402443b9985e 0xf4e6798048877f 0x1221efc2d91969 0x296c024413f827e)) (q (w 0xfd6650804887d7 0x1221fbcaa70091 0xa6c024440b9956 0x105632d80488537) (w 0x122214c2d91a99 0x35fc024442f9672 0x10fe16c8dae8863 0x12213ac2750091))) (q (q (w 0x2cb4024444d9a9e 0x118e4da8048889f 0x122239cca90091 0x386c02444759896) (w 0x36616c80d888fb 0x1221b9c2d906e5 0x2c4024449d953e 0x129e56c80488163)) (q (w 0x314a00bc0170091 0xb6434244af85b2 0x12e616c896a8963 0x122262c5c30091) (w 0x196402444cd976e 0x76e0ed804889af 0x20722acc9b70091 0x9ec024456585b2))))) (q (q (q (q (w 0x159e16c8a3084f7 0x1220e5c2d90395 0xb640d040c5818a 0xcde19b80488343) (w 0x9ba1ffc3ff0091 0xb6436d426f85b2 0x70e0e180488aef 0x1222d4c8670091)) (q (w 0x2a7402445ad928e 0x16d63f280488b5f 0x122066c0cd0091 0xb645bf45b9928a) (w 0x170e3d2804885b3 0x1222e8cb7b0091 0x27cc5004049840e 0x185c57442078776))) (q (q (w 0x12a600f801d0952 0x177646080071175 0x5cc0bb80710b5d 0x242422882388b5f) (w 0x110211cc6350ce2 0x2c9a047c08f0786 0xc4417844519b8e 0x13840c645f3859a)) (q (w 0x17e61a786f6831b 0x17ee282892f0f01 0xbfa329cc47102d 0x1cd416842ff861e) (w 0xb46384870d1246 0xb441ce89b111c5 0x13d429e86dd0e4e 0x37410044f58a06)))) (q (q (q (w 0x238c56b8ccd0e72 0x26c44bb899f0702 0x13d44178cd5073a 0x33945d340dd8a7a) (w 0x33544a8875d0d5e 0x25dc4d886b50d7a 0x346068820089eb 0x23c416884f516d5)) (q (w 0x3aa168c0d1115a 0x3ae4a889230232 0x124c009899911d5 0x140e4af88ae89eb) (w 0x13d42498bdd1ada 0x1a7c20f84d089eb 0x53e4748715029e 0xfa44ac8b310021))) (q (q (w 0x13d4249814e883f 0x1a7c00a44f5941e 0x13d450780bf12b2 0xebc0a3841e817f) (w 0x354c07d8225096a 0x2fc507849302b2 0x357205fc493096e 0x32c00a441f8c6a)) (q (w 0x13d605f851d0a22 0x20ac00583b11195 0x13d423f80cb0022 0x2fe05f85110a3a) (w 0x32e28985231795 0x53a27ac2d51645 0x10ea0a7c625053a 0x339439340c7818e)))))) (q (q (q (q (q (w 0x144607187390877 0x1602000c0010031 0x5c200ccb1112da 0x94228ec071028e) (w 0x1c041ce8c7d065e 0x319a128c3870e22 0x2342197c2bf06aa 0xb961ab835505ca)) (q (w 0x1eb42418ce31a65 0xb844e5870b0d1a 0x196642b81d703ea 0xe8c34e822b05c1) (w 0x1b7c32a870b0f1e 0x165c2e5865d11a2 0x22d417284ef078e 0x8ac01886588457))) (q (q (w 0x18a442b8007019e 0x22d41e3826f05ca 0x140148e008cb3 0x1c32c82d9176a) (w 0x229232cc8b5078e 0x10f4008846f07ca 0x12540f985910e62 0x313c5da84bd0c42)) (q (w 0x10f645a83c703b6 0x234405d8add1411 0x172c25a84ef0cba 0x28b42cb86210c52) (w 0x18bc18082e9110a 0x22d41e3843d0226 0x188411584b48177 0x22d41e38629145a)))) (q (q (q (w 0x2d5461b88848457 0x8ac3c788570d3a 0x197446882e50caa 0x18a42e584b509de) (w 0xf1c51685970c42 0x10cc322422b916a 0x380420284010ace 0x18bc00386fd047a)) (q (w 0x22d41e382e58cb2 0x164221ec0cf0456 0x188420284010de2 0x9bc3a584b5047a) (w 0x18bc067822b087a 0x12f2115c8b5078e 0xf1c1158bb505ca 0x2d0a05dc0bb116a))) (q (q (w 0x1962115c857000e 0x221434b87cd15a6 0x231411588c71066 0x232433d868111a2) (w 0x8ae42b8629000e 0x1012137c1ed0b2d 0x257c46742e5947a 0x191637e88ce887b)) (q (w 0x80c22d8aff0e11 0x1c464864510ae 0xb543164659919e 0x1eb40db87ed15b6) (w 0x150c46783910cb2 0x221232cc43d118a 0x23444678659161a 0xbe421e88c50982))))) (q (q (q (q (w 0x2b7a32cc80d119e 0x13f416d83570946 0x191411588ce85b7 0xb5431688d08457) (w 0x1aa2251c8cf0456 0x22141c6892b0406 0xe2408c8b3513fe 0x1c46484a30b5e)) (q (w 0x191442b843d118a 0x233c11582d50cb2 0xe2614e82ec8457 0x313a251c10502f1) (w 0x30243c445af820e 0x14c2316cc9313f6 0x141436f46458866 0x115410d465986c2))) (q (q (w 0xf1c2c88401086a 0x27ec60484950c42 0x264221ac62d1926 0x23e440c86590a7e) (w 0xec222ac8db0ff2 0x14fe20283fb00e2 0xed42008085095d 0xd8c64989fb0762)) (q (w 0x12be21a89e5078e 0x16bc31481d90c5d 0x11bc21980110a2e 0x27ec64989e50a7e) (w 0x7661e384351856 0x76411580cf08a9 0x44200851707d2 0x16bc1b184af00e2)))) (q (q (q (w 0x10cc23284ef189e 0x14fc237847f1856 0xf1c649843513ca 0x262429841d993f6) (w 0x10d629e87f486c7 0x17f431488f90ff2 0x22441b08ae288ab 0xc243ec88f90ff2)) (q (w 0x75c11e82330c5e 0x16c0ec845518ba 0x128405d88ce8467 0xd8458b88868177) (w 0x236c46e87ef16aa 0x134c23f80bb0466 0x45c04384b90186 0x137428b8c4f004e))) (q (q (w 0x120c2378363092a 0x10041fd843308fe 0x30e27781d9078e 0xf1c642878306c5) (w 0x2ac3064233950a 0x15dc62744338afe 0x11561e3807d004e 0x17ea257c23b03e9)) (q (w 0x23e446d87f916ee 0x165c23285fd0c52 0xf1c0138031080a 0x133a013c0bf1a26) (w 0x344c0ec80270972 0x75c34440278926 0x8cc26e85311bf6 0x14c0fa44d3817e)))))))) (q (q (q (q (q (q (q (w 0x14e6fd862f0f66 0x23e43fc84d311b5 0x101401480530fb2 0x137429886451bf6) (w 0x2fc1f38233004e 0x9e06181d9078e 0xa62088bd107e5 0x18243c785cb0ca9)) (q (w 0x7d45c2823b0d3a 0xfe422a845d1a66 0x13bc1e38e0107e6 0x7643ec80270186) (w 0x14e47c81d70ff2 0x137c6278bc11869 0xf8c5d48363092a 0x9c061802900a6))) (q (q (w 0x34cc25786088053 0x1a94018845d1c02 0x1cbc2e9876301b2 0x30c1e380290f06) (w 0x9c46781d90fb2 0x18d43ca86be8053 0xd8406f84ef0dbe 0x233c0148d8b11f2)) (q (w 0x7641e387d90ff2 0x19ec3024029804e 0x11744af8bc30ba6 0x1c70083f307f2) (w 0xf1c06180270052 0x27f43c98530804f 0x1cbc16c862100e6 0x140e58567189e)))) (q (q (q (w 0x9e0ec83c7004e 0x188424b85a5022d 0xf1c01384b5097a 0x322c008402783b2) (w 0xf7c1d989fd00e6 0x23dc5ef8621092a 0x9c1e389fb096a 0xecc23789da8053)) (q (w 0x27ec24b821b07be 0x11bc4384031878e 0x18c445740538022 0x120c2fe8087047a) (w 0x10041fd8a2d0b22 0x313c07f83b1076a 0x14c0ec89fb0062 0x9c014852b0a32))) (q (q (w 0x11541724031878e 0x9c01485190062 0x11f420b4027878e 0xc6c310821b00a6) (w 0x27ec08989ab189e 0xa61e3802703b6 0xfec25a847f06c5 0xec420984170766)) (q (w 0xf1c01381db13f6 0x11dc50240298052 0x18841ba403180a6 0xc4014405388fa) (w 0xa60138053078e 0x218c448853d06bd 0x2ec3ec88ed11b6 0x16140678cc303b2))))) (q (q (q (q (w 0x313c2cb82e91542 0x14c20d80550c46 0x12d426e81db13f6 0xa424a83c7004e) (w 0x18d429e89308063 0x172c05d88f911b6 0x13bc3c18cc30062 0x106c02a8a0508ca)) (q (w 0x13740ed89fb00a6 0x12541e38027096a 0xba42cb40318052 0x156314862f0bfa) (w 0xc413786010091 0x281402a804f00ae 0x76c4fd80530836 0x9c0148495189e))) (q (q (w 0x2bcc6844031878e 0x1f6446d87b50093 0x1540188401106e 0x313c0678cc303b2) (w 0x119424a84b509de 0xa420d8a050906 0x9c0ed89fb00a6 0x1243ec4031878e)) (q (w 0x18c446d87b510c6 0x16440f682e90bfa 0x11942418031145a 0x12d406784ef140a) (w 0x330c24a841b189e 0x9c0ed80530052 0x9e0ec83c713f6 0xa624b84950435)))) (q (q (q (w 0xc62eb81f10b2d 0xd9a024c8a911dd 0x1f22029c661035e 0x144416e40559bf2) (w 0xe1409b832e8177 0x1a0431488628187 0x218c1b8801b10b2 0x366073813c8037)) (q (w 0x45e2a48551081d 0x209ec67f1889 0xd5450541af967e 0x8e01180008397) (w 0x2d72119cac705e1 0xd5c32a8adf0b1a 0x81a11dc92d09fa 0x38460e420781de))) (q (q (w 0x38600085090912 0x185c308886f18a1 0x8f634d89e30956 0x2782137c523139d) (w 0x15543f042d988b2 0xd7e2e4881885cb 0x16d21b1c5b30bb9 0x4342cf84bd103e)) (q (w 0x113400d43718b52 0xf1e5f68882870b 0xf7e4bf892d121d 0xf4600583d11805) (w 0x199a1f1c6171605 0x174c33d85930c36 0x38c033893887e7 0x8f6076823c87f3)))))) (q (q (q (q (q (w 0x104e2a8809b0365 0x19ca20bc6cf0f35 0x2c54467444d948a 0xff651e83fc88ab) (w 0x6a124c2490035 0x189417641ed83da 0x3e414e82ee88b3 0x125658d8aae88bb)) (q (w 0xe7e1cf840b115d 0xa6a1c4c0f90711 0x51c457429b8292 0x1164268440b8286) (w 0x13e0a38175009e 0x6a22cc9071181 0x764444406f80de 0xae083802a892f))) (q (q (w 0x1252122c2450035 0x328a24ac4bf038e 0xaa437244ab8bde 0x35c41ce83a30702) (w 0x1ef433444af92ee 0x21ac4a544b58ec6 0x13765aa801a89a7 0x9ba26fc47f09b5)) (q (w 0x2c54457426f8cfe 0x1c2c41e89968a23 0x2b0c1ad834f1552 0x2c5c31a821907be) (w 0x1784013872b09fa 0xe9438385cb0872 0x329c3a482030ea2 0x1cb400d83b505ea)))) (q (q (q (w 0x9545dc83b70a22 0x164c5524219875e 0x329c3a4801b0432 0x8665dc83b505ea) (w 0x211a12ac5f50c09 0x952298c3af12be 0x96e1d7800704b6 0xf6c10bc2170035)) (q (w 0x2b4c33e846b0a7a 0x96c33d872d09fa 0x1c1c00382250e92 0x14c43ad83af074a) (w 0x108420884770e56 0x96e45783d50872 0x1c7c1ab873d096d 0x2d543a3862f001a))) (q (q (w 0xebc24987dd04c2 0x2c5400d872d0c92 0x211c00387490b66 0x1cc412d8729075e) (w 0x98611283ae84b7 0x16cc00d8b550efd 0x14c43ad80070e92 0x22bc130825b0e52)) (q (w 0x96c4fd83ae84b7 0x1d1c10c873084c3 0xbbc1808003001a 0x33c07387950f1a) (w 0x172c55483df0c9a 0xedc112859302b2 0x13f431a83af03a6 0x1cb4298875b0e56))))) (q (q (q (q (w 0xed45dc825b18f2 0x22ba001c261115e 0x144439641d3800e 0x1d1c57588088433) (w 0x86e00a821a844b 0x212dcab50001 0x19ec2284261880e 0xebe5f28000874b)) (q (w 0x1da20e7c1cf0b71 0x2fc42443db8b76 0x101e1ab84a687bf 0x2f3a00bc003002d) (w 0xe1c41f44398b76 0x11ae29e8dc288a3 0x2e5a148c2910001 0x121421944778c6a))) (q (q (w 0x14e33180528867 0x8f2253c0e50951 0xc8400d423d86c2 0x6a254c6310643) (w 0x79c00d42b5856a 0xc5e18b801a83cf 0x6a15cc2b90035 0x8d400d42b18562)) (q (w 0x1fe03f801a846b 0x6a041c0830035 0x1e400d4085810a 0x1d603a801a80f3) (w 0x6a039c0730035 0xc5400d41eb83d6 0xc0e181801a862b 0x6a105c20b0035)))) (q (q (q (w 0x83c00d420d841a 0x85610a801a841f 0x6a109c2130035 0x1f400d41e983d2) (w 0x8c6118801a80fb 0x6a108c2110035 0x90400d400d801a 0x91e123801a8483)) (q (w 0x87200dc2430035 0x88c10f421d8446 0x7de11181f6843f 0xaea0fac22303e9) (w 0x88c04342438446 0xaee11184e4810f 0xb7a111c2230639 0x9e40fa42df86ae))) (q (q (w 0x18ba13cc5910b2a 0x214200431d8642 0x22bc118862e8803 0xc1d884008463) (w 0xc3c26241b18362 0x19d440443b18596 0xc8459144c58c6a 0x9e613c8aa48643)) (q (w 0xc3a481b1076a 0x384a0d8c8af000e 0x8e01184e586ba 0x6c645781b105f1) (w 0x14461da800304f1 0x74e28881d30e91 0x6c43a88ad30431 0x18c418b82248a23))))))) (q (q (q (q (q (q (w 0x1d44288875b0d02 0x74e45781d30362 0xd5c10c8bfd1011 0x14461ab8b16844b) (w 0x30a427782250431 0x74e0e9872b0006 0x1d1a112cbc51b1d 0x6c43a883170846)) (q (w 0x1cc410c85030eb6 0x1d2413c862f03a6 0x22bc1da8003000e 0x21c5fb843284f3) (w 0x342028ce307f6 0x6c40018b2308fe 0xe340800704f2 0xd241764087897e))) (q (q (w 0xc041308b63019e 0x86427e82790596 0x1d6c3bf80870eb6 0x1d240d88751010e) (w 0x108c10c4087800e 0x1d6a1fdc1b10ea2 0xe25f83fb0006 0x97419e821f0461)) (q (w 0x2f2432380c1060a 0xddc1d9841b0c4e 0xc3a382cb0602 0x19241da80870e56) (w 0x9e445780070432 0x1d6c00b84c48007 0x1cc413c821912be 0x239a001c8af0006)))) (q (q (q (w 0x18bc18b80270b66 0x12fc43688a91126 0x5e00388ef18fe 0x912043c085048d) (w 0x19e2060c315010a 0xc54389421988fe 0x8c61088002843f 0x98a12ec54318c1)) (q (w 0x195213cc2b50562 0x8444f742b589fa 0x5240ba8d1d07d2 0x100a19ec315010a) (w 0x155c1724377810a 0x27145ee865285cb 0x1a8a1dac4930a5a 0x2db404581210236))) (q (q (w 0x22441da88c1040e 0x25fc4c38a431712 0x1c0435e86cf0d3a 0x1e6c3ca87990e22) (w 0x23e41c688ad11e2 0x1aac1a9834b160e 0x230208dcadb0ff2 0xa103c8cf1bee)) (q (w 0xfee6ac8177028a 0xc241bd86230d59 0x84c2d881190616 0xa20dc9511246) (w 0x5dc0b98cc901ee 0x76c3ad41778292 0x31ec5e541db827e 0x1d6c610841d05a6))))) (q (q (q (q (w 0xf0450c84b3099e 0x124c5ee88390792 0x10ce5c18c468783 0x62a0c3c18718e5) (w 0x1cc001418b800e 0x272424d84b380fa 0x7ac2d444c589a2 0x5cc03f81c08a07)) (q (w 0xae4124407f82ea 0xfa40258c208a63 0xfa661c84b88097 0x28ca0edc3c103b5) (w 0xd7461d43c18786 0x12a633d84a88787 0x12e608481eb05e5 0x124c5ee802703b5))) (q (q (w 0x2b413b81fa83b7 0xae402880570036 0x14600284831076 0x2b612482210489) (w 0x2b1407780db01e5 0x25450e88f30eea 0x4244863506ae 0x16cc46981d9116e)) (q (w 0x272c4968a6b0f36 0x288c37d86ff0e02 0xb5415f815911ae 0x18bc18c88870406) (w 0x76600388d5063a 0x5060a281410005 0x214a0a2c1ed07d5 0x88615485390706)))) (q (q (q (w 0x9020ecc1d911b5 0x14c213bc30504e2 0x79c124407580ea 0x136106804d04c6) (w 0xc1629185130f41 0x385430282b10be9 0x20b4121860a8707 0x245463c42438bea)) (q (w 0x144e01a81f487d7 0x148e3f489e70005 0xa026c04d0481 0x2e00a80110016) (w 0x462ef81e90b25 0xffa00ac1e70655 0x5361818211029a 0x5618183230029))) (q (q (w 0xa0f4c1d91189 0xac4026824900f2 0x1174082844f0be6 0xa026c1ed1336) (w 0x260098009001e 0x21d4035897115ad 0x20842538b6f0242 0x3e0738267079a)) (q (w 0xc54009cb1907f5 0xf3a090c1b9010a 0x223c0dd84030a2a 0x6ee00484810106) (w 0x164c1db86230465 0x6e425142338b2e 0xc8e042899b04cf 0x15e12280570159)))))) (q (q (q (q (q (w 0x12520f4c1e90f9d 0xf9c04284010796 0xbaa10acd01042a 0x1a1c40742cd859a) (w 0x7c42ef808c879b 0x52417f408d863e 0xf3e21583da85ff 0x1944327850707b5)) (q (w 0xffe15f86d087f7 0xad456f8b93079d 0xad61ab892d09fa 0x212a01fc483007d) (w 0x13c17b43cf86ae 0x13e1fa810d0cc2 0x18e2200c5170015 0x6c2126c24d0872))) (q (q (w 0x434632410b8216 0x21451a41b18926 0x2e605c81848857 0x16820c2c1b50366) (w 0x113e2e085bd18de 0x225a0c1c18318f1 0x26ca251c541095e 0x1f621c9caa30726)) (q (w 0xa2a253c317062a 0x3c045428b8582 0x1c4435e869d12fe 0x15b45f5875d0eaa) (w 0xcf43ec400f81ce 0x2e40da408b89ba 0x9601283a68173 0xb459b84670d1d)))) (q (q (q (w 0xb061c3854112e6 0x1aec4e5870f05ad 0x268c06c42d78d6e 0x3661c386ab073a) (w 0x2cdc3cd828301e1 0xe1c2a085e90cee 0xa0e55182c081e3 0x1e6c14386cf0309)) (q (w 0x92c2f38393166e 0x92e30f866a830b 0x2d641708d770049 0x35c448e80259396) (w 0x13ec27888971366 0x178c65142878516 0x93c4768af10426 0x20642a1800f030a))) (q (q (w 0x13c40c888970d8e 0xa2c45688f109f6 0x2062007c08b01ce 0x186c00842c18236) (w 0x23942e9866b0db2 0x282a008c00914c2 0xa0c2db40d981b2 0x13c46b889b30ece)) (q (w 0xafc45688f109f6 0x12fc06c834b06a6 0x16dc5bb802c81b3 0x36407886dd0eca) (w 0x13ec2788891057e 0x1a3a06cc8ad11e2 0x79459b846706a6 0xa1c2a085e512e6))))) (q (q (q (q (w 0x35c43b340f18516 0x3c42a085b703ca 0x22b44788b75050e 0x3c606c808b01ce) (w 0x15042f482c10ced 0xa041c5800f0022 0x13bc06c808b01e2 0x17f425a400f962a)) (q (w 0xd24352846f09da 0x26ec4488a0b0806 0xed45ef80cf106e 0x13bc00489bf017a) (w 0x2062007c00f1182 0x2c5400740119712 0x22e09387f8801f 0x124c07d884d0005))) (q (q (w 0x2c54007808a81b3 0x8d42fa8a28801f 0x22e18683070416 0x23e4078cb071031) (w 0x224a140c00f046b 0x146c317428389ba 0x33c5058804850f 0xd5c4df862f062e)) (q (w 0x13bc583880b160e 0x6a160c4fd0502 0x5f430186ef1506 0x12c17181190806) (w 0x3fc4dd81d31842 0x224c15f81cb0ff6 0x18a426e8533019e 0x124c11f89bf1872)))) (q (q (q (w 0x3164141401b8012 0xa1c277801b1186 0x3e00782810582 0x3294025cb070f51) (w 0x13f40788af9000e 0x20c2078c4ef001e 0x224408c82bf02fa 0xed45df88e5019e)) (q (w 0x13bc2998027137e 0x1fe407888f9001e 0x276476809d11da 0x9c0e9c5b311c9) (w 0x276007809d0503 0x5644df83e9177d 0x23b2141c1910926 0x27414182818502))) (q (q (w 0x5ba04ec00f09de 0x244457e89d50b46 0xe3407381df0236 0x2f44276800a82df) (w 0x5bc4728b090ba6 0xd2456587b50906 0xf9c07386ab071a 0x1fe45bb88ed1032)) (q (w 0x23e404e88c109fe 0x2b5a0b7c00f01e2 0x2c7c152879b06fe 0xd4c1a58aa315e2) (w 0x13ec40c82838d56 0x5bc47888ad09e2 0x276007809d1182 0x12dc61c80d90501))))))))) (q (q (q (q (q (q (q (q (w 0x3c27788c10926 0x161a0b7c09d0fb2 0xc08c88911826 0x71c42684d115ee) (w 0xe341a48cd107ce 0x13bc40c86ab0a86 0x2743ec80f111f2 0x6dc50d428191da)) (q (w 0x102c24584e2850f 0x26cc3da84431082 0x2a8c57882a5055a 0x1aac1a483530696) (w 0x2445688f10ac6 0x1f6400784ef1032 0x1fe427d84f1013a 0x276140816f09fe))) (q (q (w 0x23ba0b7cadb1025 0x27400380f1162a 0x2a8c1548d908503 0x1e6c2518a750cee) (w 0x29ec49287010e12 0x872160c203070e 0x144c2c84295852a 0xb8e5ff861b18f2)) (q (w 0xc3600785b30501 0x2c54461802711cd 0xc3618680f1013a 0xb8e33d85d305c5) (w 0x13ec27882831035 0x2c543ed88f51162 0x1a5c16083c68507 0x1f1c27d84f10942)))) (q (q (q (w 0x2c5447a828302b2 0x3c404e8281061a 0x257c45b400f801e 0xd5c3ff880e813b) (w 0x26fc067895f0a66 0x31fc04e8009047e 0x3c600784ef162a 0x1c2c0128951083d)) (q (w 0x262c14585510e12 0xd5c407838d0ffe 0x235c63f850709ee 0x10fc00388d5113a) (w 0x8fe00780f1162a 0x18d42a8824d07f5 0x1e6c1ff837908ee 0x16cc4e5892d0e12))) (q (q (w 0x1be437d89250e02 0x203c34b88870406 0x1c46a889d06ae 0x141c27b823f063a) (w 0x3c40078b1518fe 0x2fc46040f192be 0x3c07888db047f 0xedc2e2870a849b)) (q (w 0x67c15684410732 0x1a41a480190f6a 0xe344e885d908f6 0x16fc44f88190fc2) (w 0x732034c67f0fb2 0x1f844e8836904f2 0x2433f85bf113e 0x934034c069033f))))) (q (q (q (q (w 0x3c4277800f11b6 0x2a8c24888ec8503 0x2d2c17085e304da 0x1c2438589511396) (w 0x26344c5828b0a66 0x22b440c813b071a 0x13dc1ab87d901ce 0xa0447c824d0a0e)) (q (w 0x11ec172413b81e2 0x93633f80190afa 0x2064299863517a9 0x93447c826d86ae) (w 0x356c19942818372 0x301c3848891124a 0x1ed41c6849918d2 0x11c423d84850fc2))) (q (q (w 0x23e440c82810af6 0x712140c1b9049a 0x2a645f080450aa2 0xafc5058a25014a) (w 0xe3424c8c071122 0x11c423d87e10c6a 0x23e41ab826d0af6 0x22b41d688c1049a)) (q (w 0x236c09d88190372 0x4ee07884ef001e 0x2c840ac84a702ed 0x5de0ac84a70292) (w 0x55a0e2c17f06e5 0x1fe43ec80df06aa 0x16fc44f800a82af 0x8fa113c67f044e)))) (q (q (q (w 0x1fe411388f90a12 0x3c46d813b02ae 0x95211fc4ef01e2 0x23043ef8d6f01b2) (w 0x9342b985570cfe 0x36611382e50bb2 0x75c0ef8d0b11c9 0x1ed41568243134e)) (q (w 0x182c15184e88487 0x22e04585f51122 0x169c274821f1121 0x22c30786050546) (w 0x22e2ec8d470cca 0x87e08c81490ec1 0x87c04580ed0485 0xe3421481c501b2))) (q (q (w 0x15cc40c85d904de 0x19fc2ab82e5037a 0x1fe41aa8227049a 0x8fc09d84ef0117) (w 0x3e00780f111b6 0x10433b845301e5 0x1c2436589510366 0x32e406b80e9032a)) (q (w 0x14cc40c838d03ca 0x8fc0ac835511e2 0x1fe400788f90a16 0x2242020c0f10276) (w 0x23c40208d490042 0x23e428488c1047e 0x3c409d87f9001e 0x860c48bca801f)))))) (q (q (q (q (q (w 0x102a020c5511365 0x139c3f040d980f2 0x2a074cc5f099e 0xff2078c52b0a32) (w 0x1f41e4841907c2 0xe34682413b8866 0x65612e88188313 0x276401041b3801e)) (q (w 0x2a4400184d101fe 0x4ec0d9889117ba 0x2409387f90926 0x39c0c488188043) (w 0x3c01080ff9182 0x236a010c8db0fb2 0x2242093c7f9024e 0x46c1da8afd053e))) (q (q (w 0x2c1c1c6854311f2 0x1f6401388e51032 0x86093802111b6 0x8406789c50469) (w 0x8646d8493024e 0x3fa08dc38d16e1 0x236c3ec800f0042 0x256434f800a8043)) (q (w 0x4ee004826281ff 0xd9a0c4c0090689 0x243bd41b38012 0x79600483b2838b) (w 0x2f2a11ac00906f9 0x243d8423f8012 0x95600486d88487 0x195a12ec009085d)))) (q (q (q (w 0x2405842638012 0x9b6004846c8163 0xada138c00904e1 0x2424542838012) (w 0x11e00480468517 0xaa065c0090195 0x24029402b8012 0xa7e00489ba80a7)) (q (w 0x13215bc00906e1 0x2413c404d8012 0x26004827684f3 0x1f41248bb9196d) (w 0x2ff440c407d8006 0x1fe41aa800f04ef 0x73411f83de8583 0x10da170c67f0b7e))) (q (q (w 0xae40df40cb8196 0x19fc23f801905c2 0xd5413b42b98042 0x3c3fc82b911f2) (w 0x7561f381d48573 0xae40108527033d 0x23e41ab8276833f 0x67e007819f04ef)) (q (w 0x6a42fa826d1121 0x2f9c26d88ed0532 0x67c05f88c114da 0x6a6010847f0ff2) (w 0x4f2008c0110fb1 0x2244136896d02ae 0x136437789250022 0x230407381a911ca))))) (q (q (q (q (w 0x67c3ec8021017e 0xb0447c40118ff2 0x149c03440118022 0x8400880bf1182) (w 0x19aa008c00f04ee 0x1bfa010c64109c2 0x1a61c88d5b1236 0x28a045c96d0115)) (q (w 0x52457b84e30c42 0x2564045415787ce 0x23043fc8011043e 0x8f2045c127017e) (w 0x3c0428cb7076e 0x2fc46087f90022 0x67e04588f9024e 0x136407f81a111c9))) (q (q (w 0x28743c7869d033e 0xd5410f808b11f2 0x1fe40768011001e 0x22e09380bf1182) (w 0x71c3bc8877115d 0x44093847f0116 0x3b62e984ec8117 0xa7c1bb87050d4a)) (q (w 0x322404280f70206 0x11bc1f0837681ef 0x4cc09687388207 0x1c2423486b2824f) (w 0xe1c5c5817d0ad6 0x3b4472412d8a86 0x25444f189bc81db 0x28041dd86ef0dea)))) (q (q (q (w 0x4cc093855301da 0x23c445684d5025a 0xd242a18387057e 0x23e4355834b06a6) (w 0x126c2674127960e 0x10144ce83c5115e 0x49c35287e10aba 0x224400782870f6a)) (q (w 0xd2407b8c891182 0x2c1c47c81030d56 0x214045833d1032 0x1aca07bc8db0022) (w 0x1e6c3da846913d6 0x944420856b0e12 0x4642058b8b02fa 0x23e456b848d01ee))) (q (q (w 0xb41a483530696 0xe1c2a186ab160e 0x64447888ad001e 0xcf440c8891057e) (w 0x4408188db0116 0x100c58c829e805b 0x20424181b71ab2 0x2494384845b0f6a)) (q (w 0xafc10182231446 0x3de008808b05ea 0x49e23783e10805 0x261c4f58bef0725) (w 0x1c2438785e512a2 0x150c1568c6915e2 0x49c2714133871a 0x4cc3da80810516))))))) (q (q (q (q (q (q (w 0x206435583530696 0x3c07b88910292 0x236c04588f1115a 0xb6476802d0022) (w 0x144207bc5270499 0x23e40bb8891001e 0x22c00881b901ee 0x88c58c40f7805a)) (q (w 0x37544ac81490816 0xb40dc80f70502 0x3042016c08b0022 0x32b427140f78a86) (w 0x7f43cd8d9d0e02 0xe441f38a811256 0x2c242378772824f 0x119443b41778822))) (q (q (w 0x138c08c840b01ee 0x49c47c8c8902ee 0x55c44882bf0722 0x20641f3808b001e) (w 0x22e46d8011005a 0x29cc3bc812f115d 0xb40e383e70116 0x5bc3f940118022)) (q (w 0x22e34b8882805b 0xe1c1ab83cf1a2d 0x49e26e87c481ef 0x221a097c1ef1125) (w 0x257c18b8c7f0a22 0x2720abc62f162a 0x2ff43dd409d9562 0x1df406f8a0a82df)))) (q (q (q (w 0x6c44980f10ff6 0x1eda00dc4dd162a 0x100c31d8083025a 0xf841a9834b09a6) (w 0x1aac1c6812308de 0x277440d88930036 0x13740218b1511ea 0x6c28881ee8037)) (q (w 0x46c40d401b89ba 0x20e461856513ba 0x20e0418ad315f1 0x6e0ab8b150036) (w 0x2f7c16989a10ab9 0xcd40018a0d18be 0x206c56d87fb0222 0x12c2498bdd0ac6))) (q (q (w 0x9c317841d0576 0x20c00d8b15000e 0x2ff4407401b962a 0x2c5463f8357017e) (w 0x3c00d8c7f013a 0x5ba00dc011162a 0x3c00d87db06ae 0x23ba00dc011162a)) (q (w 0x20e445804b8666 0x4bc41980691035 0x1c58a86970106 0x257c4434069863a) (w 0xa2c1e581548107 0x20424187a3080a 0x1b3447387b70ff6 0x249438485b308b6))))) (q (q (q (q (w 0x3dc477820314f6 0x20c18e8b15000e 0x4400d80690d2e 0x303c40c400f801e) (w 0x57200dc3570023 0xd54480406985be 0x3c6e688ce8107 0x1adc01288e2813b)) (q (w 0x9607381630e86 0x285a06fc35705ad 0x57446c801d003e 0x39c1ab802501be) (w 0x141c20786dd0912 0x37e4041401d9562 0x3c46787f9013a 0x248c2a2401f8fb2))) (q (q (w 0xd4435a8cd5084a 0x4942af838d1b6e 0x179c36940258002 0x1ce43488ad711c6) (w 0x9440c408380c6 0x7c0c888f1115a 0x9600788cf0fb2 0x1af4161808302b5)) (q (w 0x18cc3c8879b0f2a 0xd241a9834b0cd2 0x206401b81250ffe 0xec44d80030f6a) (w 0x9446d867f1962 0x23b401388e50b06 0x23e425889e10a5a 0x3c46788f1115a)))) (q (q (q (w 0x9600f809d0fb2 0x1c2c4ad89cb1279 0x1a4456b82250556 0xee1ab80630e72) (w 0x233a031c5d5011d 0x2743ec800f00aa 0x348a012c02506ae 0x248c3ae869303a2)) (q (w 0x1ad435e8cd507ba 0x238a02ac161122e 0x20a047c39d1776 0x1b3c0da405d80ba) (w 0x1ac51f80390e8a 0x1541a9834b00ba 0x2064092838d0d56 0x22b425888ed0b66))) (q (q (w 0x34c071809d11e2 0x39c460802711ca 0x1f6400788cf004a 0xe400d88f88073) (w 0x2eaa00dc00f119e 0x2f84365863b0c7a 0x23c092838d0e12 0x20643da83490d82)) (q (w 0x226c33487390d22 0x22b40e2867f006e 0x25240c888cf11e2 0x23e201cc8c10a42) (w 0x236c40c803912f2 0x27400788cf0036 0x34c07180cf003e 0x6e3ec802501ce)))))) (q (q (q (q (q (w 0x233a00fca410cdd 0x19da012c00f06be 0x18f44a88691034a 0x78c0f080d7008a) (w 0x10341978be10e12 0xd543668ac10396 0x42a01cc387057e 0x17f424f404581f6)) (q (w 0x79464688ff07ca 0x2f40a9861d0052 0x23042968c870996 0xa4447c87f90692) (w 0x20645838adb0d56 0x3c46788f1115a 0x77c15a40558036 0x17dc3aa82850552))) (q (q (w 0x13f41d78a870b8e 0x2035c00106ae 0x30c40c40839bae 0x3c44888cf0ff2) (w 0x27a408c8326811f 0x236c00d88cf1182 0x21470e800f00aa 0x6c00788cf011e)) (q (w 0x5fc0fd408f9122 0x11410880c10616 0x233c0d788c1004e 0x206409087f9001e) (w 0x23c18a8cc702ea 0x236c00d8085196e 0x6bc460404580aa 0x206402288290792)))) (q (q (q (w 0x2140908cb70ff2 0x6c00788cf011e 0x42022c05511b6 0x147c4f0408f86c2) (w 0x23e452c8818813b 0x30e52c88f88183 0xab41c682930e41 0x278401388e506aa)) (q (w 0x3c467854f008a 0x30c3da87f91032 0x3c46780451032 0x229c06040c38f6a) (w 0x11400d87b50186 0x3c467805511b6 0x233c04787f88183 0x3040de82d911f2))) (q (q (w 0x3c00d805511b6 0x33c38e8d1c811f 0xa94059882902e2 0x24b41cd826b0546) (w 0x1e6c3ca87110d3a 0x22441ab8b4f071a 0x18d40478819004a 0x2040de82d911f2)) (q (w 0x23c445680c10902 0x6c022800f119e 0xfe200dc05511b6 0x8ac3e6402583ba) (w 0x1566078812808b 0x15a2047cb1511a1 0x125c3e240b38a1e 0x29609580a48183))))) (q (q (q (q (w 0x2232045c08b0f95 0x252061c7d50d2e 0x25615f820315ce 0x3c00d84c1011d) (w 0x35e007801b02ce 0xea06fc6290035 0x294443403b8402 0x3c606b800115a6)) (q (w 0x3ee4498acf18fd 0x3ec00380a51115 0x6c06b80df0cf6 0x140401d82ce8217) (w 0xe041c5835716c6 0xa201dc53d088e 0x1a4c25b840f0886 0x1443d3803b019e))) (q (q (w 0x12cc0018a35006e 0x14040138c4717be 0x2d8c3f382fb09de 0x223444384350a7a) (w 0x3c402180a51106 0x19ec34080fb06ae 0x42c00d80d701be 0x93a01bc01b09ba)) (q (w 0x1c443cc83a310c2 0x26e4264874514d6 0x1a407180d30e2e 0x2d8c28082fb0c6a) (w 0x14f4223838106ae 0x1460078cbe8077 0x103c348882f07e1 0x23bc1ab805480d3)))) (q (q (q (w 0x35c00d8007162a 0x29658a801a80ab 0x4a428088d900d1 0x2d8c17d8025023e) (w 0xee29e83570076 0x6c01d80a5002d 0x5e06b8055006e 0x1432034c02718ed)) (q (w 0x2e9458a8795125a 0xdc29e8069002e 0x5e00d805501ae 0x16cc013895f11a5) (w 0x6c01b8055002e 0x171c27782e2802f 0x230c471853904ca 0x22ec45e88950076))) (q (q (w 0x1ac00b801b000e 0xe0406b80370a7a 0x184c31d80ba80d3 0x20bc5f089cb130e) (w 0xfc4034870b0e1e 0x225445e80250d22 0x1ac45d86e7145e 0x14f400b801b000e)) (q (w 0x7d2012c0d7006e 0xe941f983cb0392 0x230c67780250692 0x22ec45e88950076) (w 0x14f40358017000e 0x9600d80d7006e 0x230c01285b317e5 0x22ec45e88950076)))))))) (q (q (q (q (q (q (w 0x1c007853d00d6 0x5c06b80370036 0x21b41ab8968804b 0x35c00788b718c6) (w 0x5e01280170036 0x152c2f283d9003d 0x2ab427b801c803f 0x15400f80e706ae)) (q (w 0x5c24480010c6a 0x63c40a880701ae 0x5c00086350912 0x275c52b401781ae) (w 0x323200ec2bf05ba 0xd244e2867b0a5a 0x2c1c355810711de 0x1c3e98813005a))) (q (q (w 0x321a012c0170036 0x1f9c1a4852d191a 0x1a5c4028adb0d56 0x1f42016c01b0cf6) (w 0x2942d54037804e 0x5c007804505ea 0x1a5c25488928077 0x6c00b803b024e)) (q (w 0x1e6c34e801c8077 0x10241bc81310272 0x1f1c3ea80370072 0xd5c0078017008a) (w 0x14401d801b063a 0x2c1c34b8804806f 0x6c01d8037024e 0x1a842044037802e)))) (q (q (q (w 0x11400d80370116 0x1f6a01bc00f002e 0xe600d8017162a 0x2c9c334852d0fe1) (w 0x1c24366801d0692 0x1bec49286331396 0x288c1ee8a490262 0xafc4e083870812)) (q (w 0x80c0078017008a 0x16cc00d867b006e 0x16ac01b8051004a 0x5c007804505ea) (w 0x740168038803b 0x6c01c801d0f7e 0x6c003804a803b 0x1582012c6491066))) (q (q (w 0x1a5c445402d802e 0x1a5c0604039800e 0x9401680390b66 0xdc00b801b003a) (w 0x1eac2f18258803b 0x16cc22d867712c2 0x249438087090f36 0xe1c4198a2319de)) (q (w 0xafc00780450a7a 0x22ec00b808b0406 0xdc00e801b000e 0x5c4af81e8803b) (w 0x7600e800f0036 0x13bc52485330af1 0xafc1c380f70c6a 0xb64af801a804b))))) (q (q (q (q (w 0xde3aa8c830f75 0xb40f484fd05b6 0x11400e80010fa2 0xda016c00f002e) (w 0xb400084fd0476 0x3c00b8045003a 0xde007801703d2 0x25fc3a68d5f0e4d)) (q (w 0x151c2a686fb0aa6 0x1eec4a688810d16 0xc5c3e282bf0eea 0x12243e380371646) (w 0xd5c3ea80070fa6 0x11400e80010036 0x16cc016800f002e 0x5c00387d3005a))) (q (q (w 0x1f1c148402d8036 0x740078017008a 0xdc70980c2806f 0x41ab84fd0036) (w 0x3c00b8045003a 0x5c022802d03b2 0x141c0794037801e 0x3dc3ba80db01de)) (q (w 0xb419082bf012a 0x122400f80370036 0x11400e80010c6a 0x201200fc00f002e) (w 0x1f9c38c84ef12aa 0x41ab801f0de6 0x3c00b8045003a 0x1a04318831900aa)))) (q (q (q (w 0x7e00d802d006e 0x7c44682030049 0x154318847f0632 0x5c022801d0002) (w 0xdc1908681001e 0x89a007c01b005a 0x32400140178a3e 0x7629484008037)) (q (w 0x5742b480cf1a5d 0x962808776803f 0x18dc3708a4b0301 0xb64918535091e) (w 0x17d201bc50b0859 0xe5201cc26d0532 0x33ac0c383070416 0xa01dc2d30936))) (q (q (w 0x1252025c07b038e 0xf52025c04b03aa 0x332c22f81ab034e 0x51c01e824309c6) (w 0x12a01ec3e7000a 0x228c001404b8ef2 0x16d2028c84d07da 0xc7c62b40558292)) (q (w 0x1c444bb4069801e 0xd641a6875d0e06 0x2a1c13f85690886 0xbc2035c4ef003a) (w 0x44c18f836f0c4a 0x2524034407b801e 0x3c10b408b8a5a 0x3c0f68d62812b)))))) (q (q (q (q (q (w 0x3c089808a814b 0x3c18988aa8117 0x3062fc80248177 0x1a1a061ca811031) (w 0x109c21c40c99406 0x3c086805481a7 0x914138887a80ab 0x3c10883030482)) (q (w 0x3c05f81da81af 0x193421383da81b7 0x38e2a18bd481bf 0xd3c36381850bf1) (w 0x38c28084f3004a 0x18d42a1838d0cea 0x3c29085d081c7 0x3be33e880481cf))) (q (q (w 0x3c6007899b0fb1 0x2b441d81c1157d 0x8540428057048a 0x136007804d03da) (w 0x2b600180790159 0x3c43ec85630099 0xf4001404d808a 0x3c2c281c708fa)) (q (w 0xbc415e80c2807b 0x4cc40c40c3801e 0x7cc20582870f6a 0xd241a7835b0186) (w 0x230427e820311e2 0x2fc43fc8105004e 0x224427e8b17001e 0x9c01e88ed1182)))) (q (q (q (w 0xe5a061c5630086 0x30c2d640f189fa 0xa7a061c00f009a 0x102c07484d10756) (w 0x37ec6c586210796 0x2bf2074c00f18f2 0x24944a88a2316ee 0xa1c3da845b0e12)) (q (w 0x3a40f9840b070e 0x841df40f3801e 0x100c14f823f0936 0x174c04084830782) (w 0x150c12f4021801e 0xb1c57e805f00ca 0x254436b8a23045e 0x1c24386874f124a))) (q (q (w 0x843da845b055a 0x7cc17482e70816 0x23b410180e903ae 0x3c1c38563007a) (w 0x13402180c31122 0x17e14f84028043 0x9c032c0f11181 0x80c08280f28187)) (q (w 0x3c2b1803d11da 0x100c1c4829e81e7 0x103404084830692 0x3c2b185430382) (w 0xe7c10180f31032 0x3a401e81f311da 0x3c2b180c30b5a 0x233c02680211122))))) (q (q (q (q (w 0x13f401140218fb2 0x20c44840238002 0x8601080271182 0x34a01ec06d0339) (w 0x2ec42b4856f0a6e 0x174c18f8182809b 0x230427784fd11f2 0x20e00781ed004e)) (q (w 0x25fc4968a4f0465 0x20c0ca40c3801e 0x27c352803c8107 0x2b2c12a87b50566) (w 0xee406781f10006 0x92c1c384d705d6 0x11d4276866d0cd6 0x13f447c85d3063e))) (q (q (w 0x3c01388c109de 0x1e6c026864c807b 0xd6c0cb875d0f1e 0x652026c635162e) (w 0x22440418329007a 0x65201ec02102b2 0x20e01388c109fe 0x27e0ae83e30411)) (q (w 0x8401e80830ff1 0x2c542d640219122 0x18ba01ec021001e 0x20e0078027143e) (w 0x82069c0950041 0x37a074c00f05f2 0x1e54388892d12ee 0x1eec495898f0f36)))) (w 0xd6c1a7863509fa 0x20c27e8b170b12 0x8406980e90f8a 0x3d807a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,9798992004),(3,2040039),(4,57128534202866953104949288),(5,14631420108),(6,136901613223976),(7,53),(8,136347831164988),(9,6789226065828391362696),(10,1139511322648936488),(11,1139534415682789589),(12,77380587624853981290430624),(13,8523413693779380682884),(14,139103053717710),(15,871594420397340009319572381718),(16,136354811265121),(17,53332153114679),(18,123315045764145496264917058),(19,1876181),(20,117112150016204),(21,1013427026496037017),(22,562193327975783148558746427845834396893209),(23,77380550650302690517221580),(24,125907236134964),(25,1026937276561793160),(27,85838345225472207277498388),(28,8818579618856948916401),(29,532369834232631269741158359080),(30,125906295988248),(31,127008022667409),(32,2150170653798176430888464083681311),(33,1491011),(34,14362001432),(35,8523364151436378562692),(36,76170812696495230347042841),(37,127008694263961),(38,20771337617174625293972385281287200793),(39,77682818931132251730288692),(40,8523364151436311208068),(41,9335047911177784369204),(42,118211795673241),(43,69520577260744911948415016),(44,7932847631706153353351),(46,17614360265091988239724727857030766601),(47,968388278892953732),(49,8449599692039964041361),(50,136353669947489),(52,1139548160517644445),(53,5131996863600300222511045352431645),(55,84121834545192),(57,9195020328),(58,828752501121523752),(60,84121834528808),(61,139102516445341),(62,8301863592267556634664),(63,67706635002884023475404840),(66,10268778536),(67,828759099600740392),(69,139104060350621),(70,76473007492139706985095220),(71,136903559970902),(72,1013422626637553797),(73,123151745474615),(74,2039848),(76,562997787881627673),(78,1139547060267884758),(79,27808430045347873546223636),(80,4422080338314117699579800034803847),(81,15503999183),(82,1139536614907412520),(83,436896996302127129),(86,569508035374330716687237693480),(87,3800308532600855928854),(88,1153060607593136180),(89,58488547095799759462919609156178034716),(91,136901412487222),(92,47525620721578902731620967330032607246),(93,140754468774075),(94,139102516387973),(95,15101255893),(96,309517049934652084348292407342),(97,1032511210703894517567466471509),(98,127008962437172),(99,61964717119177838510112915),(100,270246216762384409),(101,76472970819354333479076048),(102,959370085729984564),(104,423386195674996755),(107,851280945893924904),(108,9150553418602596343848),(109,118211795673184),(110,2150175606465433765491256347303961),(112,391859900516638745),(113,309517050156031027631316262940),(115,123709354033309),(117,227065795371095),(118,9335169514413761994852),(119,819723858168479798),(120,136347831246933),(122,8412152194057900466201),(124,84122639949876),(126,86321663205428),(127,123709488201878),(128,117107988783156),(129,118211392774184),(130,86321931657268),(132,84122639835188),(134,117108257234996),(135,86321663090740),(137,117108525670452),(138,117107988668468),(139,15053020597939398524959),(142,140754199715892),(154,1026904284836732952),(157,12483674284),(158,139103322226908),(159,118211795263540),(160,100615582834820),(162,8449437548705657290792),(166,968374534258720808),(167,68010010372108977739857972),(168,2150145887743171646237996585492486),(175,436899747228737561),(178,17614360242809067532637432951517421589),(180,1261038134314082312),(181,46525130023124342644621633976250130457),(182,1035911483957256216),(187,127007821783238),(190,227055459819542),(191,1564845),(196,103915527053364),(197,1121519459296346153),(198,121508518396059),(201,1116959783636320281),(202,1116946040076296217),(203,1072093856864094855058625470489),(204,96724396164720463477678102),(205,4612068857383009550348),(209,563017030408970281),(215,47834460315677),(216,968391031631585332),(217,139100905914420),(221,8302034750494611742760),(225,7859141721853539688500),(226,1139534415078260870),(230,139103322087600),(231,8117526749872475127860),(233,136354743509033),(234,127008694263941),(243,95118829191208),(245,90718635196456),(246,125905154768936),(249,125905155432500),(251,1026915284114505769),(252,68723436609558),(258,1013428127953821748),(259,136353804878006),(261,100617059360808),(262,96218475716648),(263,127005338427432),(264,100616522227752),(265,127005875298344),(268,127008694263944),(269,119860929085644),(270,1035927981531652137),(272,122112945239815046927032358),(275,1139534415682830551),(277,14362550358),(280,824250550828695592),(282,7859141735599918260276),(283,15938549880221713530900),(284,63473172362402495258932434535149191198),(288,828759099600830504),(289,1040453574142902404),(290,828753601908244520),(291,828759099600601128),(292,828759099466383400),(298,9335115471767049961629),(301,53332153114694),(302,76473819184913245789143092),(304,53332153114644),(305,1139548709937668268),(307,8301863581822665949236),(309,14020966716627682312237),(310,123709488226487),(311,139103322087612),(313,9445872477611964604468),(314,57732997090154069860974644),(316,12483698728),(317,9335083923479846879284),(318,138554371768461),(319,495449291633688638),(321,12483698833),(323,707149264204234897),(327,436893148011290649),(330,1035927981732978729),(331,7933050311282242281606),(333,968374536943902772),(334,12013690932),(335,118210855846020),(344,11879702568),(347,990909028292042804),(354,1860055371889434655),(356,262462330902642123870004674578),(357,12282388532),(358,846779546632224820),(360,982999348172499781774869766169),(362,136901614051380),(368,139103322169520),(370,1117016417613045964),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,64987621964039613358063668),(380,16711360564),(383,968378385771470900),(384,136901614297140),(385,101717106917416),(386,1139534415615680718),(391,101717107744820),(392,103916399468596),(393,139100906020916),(397,120410818715796),(398,16711360552),(399,139100905775156),(401,1013396238089224232),(402,990909030103982132),(404,1116994424628510761),(405,846777897297674292),(408,7674638236925255204924),(411,8781713155606768435252),(416,67077591777328),(417,9334881264244320411700),(419,68725986992159),(424,436899747228794902),(431,16643711031),(433,116555011227689),(434,828760199582089268),(437,828762946817654836),(438,1022418281489924148),(442,117112082309172),(443,114362498097192),(444,210015110283319),(449,77379960354481335420166184),(450,1031427681042202664),(452,846777895284269108),(455,1040455773166641329),(459,136347831246940),(468,136903560691836),(469,968358592548855860),(471,1585320401457307733),(472,959370087005102132),(476,8449437545957482864692),(478,84627906768339931943206918),(481,68725181440029),(483,9298113876332685008950),(486,11437990184796702425113),(488,1031444175261040773),(489,959351393092788276),(490,1026937276964839556),(501,1153060608197230756),(503,999917328669024391),(506,990910129816936500),(507,1153060607593127988),(515,6789203543979815764029),(517,1117010915356762244),(519,15053020595190753755202),(521,10551893428619366842385),(522,1031424930250530868),(523,3137823),(525,124830114099735459160317992),(527,7748189984737403504464144032432159),(529,563003285574180889),(533,117111746928680),(536,1139511321576022068),(541,980554900497293909560847351874),(542,15101247574),(550,4501428926437044469782),(551,25636462678),(552,436896996637728790),(554,16980295766),(556,116560514154520),(557,175925551767569),(558,828752501658509364),(561,846777895552704564),(565,129661205300309603727384597),(569,1139527816062410804),(570,1139511871331786804),(572,55011880739633654970171446),(590,1153060607593242676),(597,127008022847654),(601,9799016488),(604,6936804518167793008680),(605,990909030104408212),(610,968386633115287592),(611,6308091860250353609142682482032660),(614,120960574447668),(623,139104194699489),(625,1008924527857025174),(626,4612122918174616641565),(629,1135031365005623451),(630,1139540462795194525),(634,136904298405940),(641,7859137218253643218984),(654,968361891083747463),(657,1031448024155627666),(663,1139536613564719249),(669,77380550641284494938177735),(674,188022595969046),(684,959370087072161844),(685,945823066051981443245023969324),(709,6161491774034134876168),(717,279245718563242001),(720,7181353014),(724,959367336950964276),(726,138546787024920),(730,824242854515867700),(735,1153060607929049303),(737,127008962355252),(739,436900847075950640),(750,14227914836),(757,118211459817607),(761,842263300809064500),(764,1842040974185308206),(771,495449291163623449),(780,1927607717301207090),(799,83568722632727),(828,127008023117960),(830,68725987049503),(835,1396146123605008409),(844,26297272838396777641328665),(850,16644784337),(851,4612122897830362996761),(856,4612109404625277739030),(861,3514649),(862,3547417),(866,3318043),(868,3547421),(878,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(884,127008694264004),(885,11252991316006586122306),(886,1878068121400131634),(896,3547447),(904,3547457),(909,208915598762076),(915,14610298737421724516418),(922,3449113),(924,1787965337157812228),(928,3449175),(940,139103322153165),(943,3416421),(952,68725651259452),(953,1026937277233332422),(975,1013398437112283152),(1022,1013406683718885509),(1025,25703079977),(1032,549499634189058140),(1044,1116993323170717828),(1047,176478126530639),(1051,1116972981131706408),(1058,436896997979709462),(1062,1040449725516685447),(1078,138552828133500),(1095,1013431976714281105),(1113,67077591760951),(1126,309518561313305554164122075180),(1137,222108462866476),(1156,210015110283326),(1161,216189826221916168),(1171,247718872306884616),(1174,3416445),(1177,563009333559541845),(1178,4612235513113774637133),(1183,62870636662084321626095751),(1184,563003286044246078),(1185,1544786353395785750),(1192,3383679),(1193,3137917),(1195,16711606324),(1196,123709488226454),(1199,2040033),(1207,3579091739247999860758),(1208,175925014814737),(1211,21475221545),(1215,3416405),(1219,3514721),(1221,21475328031),(1226,3449173),(1229,101715093651496),(1233,2629943),(1237,117111746961556),(1239,1116976830227316788),(1241,262470492037476332793191841836),(1256,1153060606586618013),(1264,139104865665236),(1269,210013231210558),(1283,959367885968556165),(1288,123151745278007),(1294,208915598639164),(1295,9187433413538822389784),(1299,176477455179807),(1313,21475229727),(1317,1540282755445891091),(1322,4612235510914550038588),(1324,562997784928837649),(1334,139103590686896),(1342,118210789040275),(1343,69823804731726214642958471),(1352,1117010917370028164),(1354,562996688168656916),(1356,563017030878871612),(1361,33551491928950896100589612),(1371,1724926489730007071),(1372,1261030437330010129),(1387,1783483730447679532),(1398,462804790350093481308189430282135533568004),(1400,60479649480735),(1405,93695551328666361425813529),(1417,9445746396066401747101),(1418,2072825),(1419,68725651243063),(1425,16711950520),(1433,12819341486),(1440,562997787680301081),(1442,15101116552),(1445,210015110414398),(1446,10551960978765486694414),(1449,1720443782971244575),(1456,119996218156275477900419097),(1457,563003285909987388),(1458,53332421550142),(1459,127008962699471),(1461,983009019209995691254937231378),(1466,2031679),(1467,16643792991),(1468,1724912745834553363),(1472,3579091735398031007769),(1475,68725986803741),(1477,1589822349669490710),(1484,32039854998555396720312336),(1485,127008492937426),(1495,108864805675144),(1506,175930249420817),(1515,208919893876828),(1517,9150584977888808198276),(1520,67076518035516),(1521,549490835746938909),(1522,1585335794821480533),(1523,127008962781399),(1530,139104932864184),(1536,68725651005469),(1538,68725181243421),(1541,1153045214430175377),(1542,8153897781426362400790),(1543,68725315698719),(1546,990912328840544404),(1549,129757876101284),(1560,1040449725718257799),(1564,120960574963845),(1567,175925551824927),(1570,140752589668572),(1572,68725181497373),(1585,16980582625),(1588,175926021529617),(1599,138555176222816),(1603,1139527817807241369),(1613,1013428127551135879),(1614,8117288054694580748349),(1625,122060220833990),(1638,1261055727171215367),(1641,122060220211335),(1643,1022438075987951764),(1650,193520556818509),(1654,563010433071169621),(1659,1711436586065633325),(1660,563017030140936221),(1666,3579082728198776283156),(1705,120960574496901),(1770,1117016417478754461),(1774,9445795929614452129967),(1779,210015110283311),(1784,436896998315450393),(1785,1013431426018943123),(1787,136351656370261),(1789,15369609380),(1799,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x48c493822d015d 0x23bc1c382031036 0x1c3178b15001a 0xf401080b7001e) (w 0x3c18882cc8107 0x80c353880a81a7 0x37e01385dd012a 0x13438d8953089d)) (q (w 0x37c04a84fd1be2 0xf1c077404d8b12 0x20c02680270c92 0x8601e80210086) (w 0x16741c582c90c31 0x33b406a846b06b6 0x9845b1825b1282 0x3c24486350a7a))) (q (q (w 0x136000808e807b 0x1b603680770005 0x3c0138a1f1645 0x8401388b71182) (w 0x20e00782ee80ef 0xbc2047c00f05d9 0x3c17940df801e 0x3be007811281d3)) (q (w 0x402079c00f01f1 0x3c08440f7801e 0x3ee007811481f3 0xb2a080c00f0539) (w 0x3c1884107801e 0x42e00783128213 0xc7a088c00f03e5 0x3c1924113801e)))) (q (q (q (w 0x46e00789ae822b 0xd0a08fc00f0655 0x3c0c44121801e 0x4a60078272824f) (w 0x6ca096c00f06c9 0x3c1b6412f801e 0x4ce00782c88263 0x3d209cc00f06e9)) (q (w 0x3c11a40f5801e 0x55600783aa82a7 0xf4a0abc00f0771 0x3c09f415d801e) (w 0x58e00783f4827f 0xbe20b3c00f07ed 0x3c20a416f801e 0x606007825c82e3))) (q (q (w 0xdaa0c1c00f0861 0x3c13a4185801e 0x6260078462830f 0x4720c7c00f08e9) (w 0x3c24e411d801e 0x2c600780b0833b 0x13320cfc00f0409 0x3c2ac41a1801e)) (q (w 0x69e007827a834b 0xcda062c00f0189 0x3c0e141a9801e 0x6ce00785a88357) (w 0xbda0dac00f12ad 0x3c2d641b7801e 0x70e00785b4837b 0x73a066c00f0199))))) (q (q (q (q (w 0x3c2e141c7801e 0x72e00784728393 0xc3a07ec00f01f9 0x3c18041cf801e) (w 0x76600782d483a3 0x432082c00f0209 0x3c087410d801e 0x53e007814e821f)) (q (w 0x13d20edc00f0be5 0x3c02941dd801e 0xc6007803080a7 0x7b2006c00f0019) (w 0x3c4cd41df801e 0x78e007838883c3 0xada0f2c00f03d5 0x3c18141e9801e))) (q (q (w 0x79e00781e683d7 0x11720f6c00f0535 0x3c1c241ef801e 0x516007814483e3) (w 0x12e20f9c00f0761 0x3c19141f5801e 0x7f6007826683f7 0x53200ac00f0029)) (q (w 0x3c281414d801e 0x236007808c8403 0x6c2027c00f009d 0x3c17f41b1801e) (w 0x3cc0d3813a801f 0x148c05d82990202 0x69e33f8a6d09be 0x41158b1511b6)))) (q (q (q (w 0x8160de802100ee 0x1f3c104c95f0fb1 0x8160108205042b 0x15c5a2831d11b5) (w 0x7840f780ad00de 0x15e0ef85990042 0x1b1404d80b90825 0x17e43718e0f022e)) (q (w 0x141c1ad834f12e2 0x15c10a406f89ee 0x5bc46d40578042 0xb14384409b8042) (w 0x1ed42bd8c690a66 0x6e41438df31032 0xe1c0a1895901e6 0x45e1e187f88173))) (q (q (w 0x77423f85230172 0x7be55b8b528173 0xe1c0f781dd1031 0x26c05c80450406) (w 0x85403b820500ae 0x1c46d40578042 0x26e02b802111aa 0x4ea05cc1a70379)) (q (w 0x69e0e481a90bde 0x2ec0d380b90fa5 0x42e9867f08aa 0x102c53f40b9837a) (w 0x17f42bd41a78006 0x306c1e882e51626 0x37540dc81110122 0x13aa048c95f16ce)))))) (q (q (q (q (q (w 0x69c08081550936 0x1fe40dc81050122 0x257c47685850786 0x7746fb40918c92) (w 0x1dc05c8091008a 0x1f6203bc09b00ae 0x15c03b87d3000e 0x262c4d18afa80af)) (q (w 0x8841cd4077870e 0x8e43cd87110e02 0x1b7420785f900ee 0xe1c10185e70bca) (w 0x1e6c38083cc8123 0x24204dc3871696 0x542048c50709ee 0x27c05781f900c2))) (q (q (w 0xe1c1018123124e 0x10c04d8091101e 0x12fc46b8027116e 0x1c46a80950406) (w 0x236c0108b1511ba 0x203a030c0570042 0x16c2c54091924e 0x9e41c382490482)) (q (w 0x4ac0ef800d01a6 0xedc5d787ae8137 0x2442528ab900b6 0x39406a8aed0a0e) (w 0xf641ee897f0d76 0x1bec37f84c707ae 0x80c50882fd0d32 0x162407087ef0136)))) (q (q (q (w 0x1c46a88d70086 0x8445b84890256 0x18402688c5004e 0x8401388b711b6) (w 0x11c4029404d80ae 0x19fc05283eb060a 0x1344af88f903be 0x107c20b806e80a7)) (q (w 0x1862838bc5073a 0x43c07e883700bd 0x9e41a4833080bf 0x53c02f81db01be) (w 0x77c0ac847f1bf6 0x9aa037c95f0c6a 0x2f5c0614091925a 0x1ba04dc635125a))) (q (q (w 0x13402b8053070e 0x257c01388c1022e 0x4ea029c053009a 0x137c53681290532) (w 0xca447c867f0176 0xa037c15912be 0x1ff4001409f821e 0xab40c487b50bd6)) (q (w 0x1dc05783490546 0xca440c83870246 0x45c23f815912be 0x14c03780271182) (w 0x14e02b804d12be 0x1ad4707855102f9 0x5a40fc81ff0552 0x15e09189271226))))) (q (q (q (q (w 0x1e543888091032d 0xe1c02b82390f36 0x15e27b85070c6a 0x257c0298be711d9) (w 0x257c1034053809a 0x1360268053004e 0x84443895f1121 0x345fa4021809a)) (q (w 0x13663f88f8801b 0x6e40fe80d902e5 0x22029c1e1020a 0x41c47c812f0416) (w 0x840f881eb03be 0x254460406f812a 0xe5c46d4077804e 0x1bc03b88db09fa))) (q (q (w 0x24601081eb0c5e 0xe3420f80890f69 0xc1c548881900ea 0xc409d832d0672) (w 0x265425683b7006e 0x8dc3c587950d92 0xd2450e809b0336 0x23b44568145019e)) (q (w 0x49c3fc8509018a 0x7ac0ef80090416 0x25401081f1020e 0xa004c07700de) (w 0x514083815701fa 0x1fe2018c02103d6 0x122406b8031152a 0x33c0f881df119e)))) (q (q (q (w 0x1bc01081eb028a 0x2444af80770012 0xc601388c08013 0xde33e850501c5) (w 0x1be01081b50061 0x33c27f8d051031 0x3c0c287f906f6 0x5c40e788290306)) (q (w 0x1d646d802100de 0x2c27785f104a9 0x178c297808d04fe 0xa8c15686090f6a) (w 0x150c1c685d30012 0x162408980ed0d4a 0x261c5b0843a80ef 0x1c3438785e50e6a))) (q (q (w 0x2d942a18a4315e2 0x2e043fc4089871a 0xe342a1808900ee 0xbd425f85a10012) (w 0x31447688ad00de 0x1f6446d88190042 0x29b203ac8f900ea 0x8406284df0072)) (q (w 0x1fe201cc07511f2 0x6141bd81051892 0x5c40e78829001e 0x1d6010803900de) (w 0x236c03780f10071 0x223c03182e480ef 0x13bc28487f900c7 0x3754031408988fe))))))) (q (q (q (q (q (q (w 0x2243b8835d0ff2 0x9b423f806f0072 0x18e03b8b750042 0x2064210816b1211) (w 0x179407f89510e6a 0xd0408c87090e1a 0x12fc2d0859b0742 0x18d4456806f05ea)) (q (w 0x23b403a87d90072 0xab403b8021018a 0x2dd400480630f6a 0x21b2004c021036a) (w 0xe6004802713c2 0x1fe41a48105011d 0x73c08381af181e 0x2402280310fb2))) (q (q (w 0x82018c0390042 0xc60188063836a 0x230404c8009119d 0x18c01880270072) (w 0x33c1a4808e804f 0x9c004880c8063 0x13f40188a548013 0x84083853d04c2)) (q (w 0x2062018c0010c6a 0x13f401e4039804e 0x1a04018880e80c7 0xe40e880270c56) (w 0x26004806f0042 0x87414a82530141 0x147403880590382 0xcec0fb80cc8043)))) (q (q (q (w 0x58c0aa818d04ae 0x118401040278012 0x9c001814707de 0x6c4086813f08de) (w 0x58c010c517003a 0x58c01081e0804f 0x40c00e40218b32 0x6f2013c02702c6)) (q (w 0x13bc2968031872e 0x1ac3fc403982c6 0x32cc29981e1071a 0x20640b1801d07da) (w 0xe4018802111da 0x863ec816309de 0x6f40b184ef072d 0x182c14181c08063))) (q (q (w 0x42c331817908ae 0x13c0db81ab1966 0x213402885ed07da 0xc4643801d004e) (w 0x1f64249810d02c6 0x230446d80450042 0x5f435a801e803b 0xe1c09185431716)) (q (w 0x233c46088911032 0xa00ec8db003a 0x20a00fc0f701f6 0x612010c0fb03ca) (w 0x84548800301ee 0x1f6407a81eb029a 0x7408388c100aa 0x612013c8cf0012))))) (q (q (q (q (w 0x8400180f70296 0x8608381eb029a 0x9c45b80db1189 0x78403f401d803a) (w 0x3e414f8032804f 0x24042817501e6 0x4c41c786788063 0x3e40f280ad0492)) (q (w 0xc40a381430816 0x5f2018c1e1010a 0x116c27187090232 0xf9c3da8b7702ee) (w 0xc42d988ed007e 0x1f6447288910942 0xc600e800911b6 0x582019c4171699))) (q (q (w 0x1ad42b683a10152 0xe1c0be8b8b0e12 0x26cc15383408073 0x112c0198676807f) (w 0xa3c01c8b990892 0x23c440c83870246 0x2d9402184fb16ee 0x236c0ca8891070e)) (q (w 0xc600e80311122 0x3a419f81e70275 0x7d400180f302aa 0x47c0bf81f68067) (w 0x7b40c2812f01f2 0x6f400481cf001e 0x63c0908002809f 0x534599803280a3)))) (q (q (q (w 0x1f640f6800f039e 0x52408281c28067 0x52402740558fb2 0xcc02a87f9170e) (w 0x3e3ec800f06f6 0x14440c834711f1 0x2e02019c14d03d6 0xcc3fc8b7516ee)) (q (w 0xc446d800f01ea 0x3e4678009003a 0xc07d81e501d1 0x4640c2401d834a) (w 0x83c2554031819e 0x13e07e809e8067 0x4d2028c095001d 0x14407a87d30012))) (q (q (w 0x764004800f000e 0x156007862f001e 0x234c028818b001d 0xa007c00900aa) (w 0x4540d0802907ca 0xa62158d5306ee 0x4dc277884508ca 0x4dc1a8800f1032)) (q (w 0x1f6400783871032 0x14600780011182 0x1a94201853b0015 0xc6c00480850856) (w 0x14142724055821a 0x192400780550ff2 0x1a0c01187d91182 0x8e00780510c92)))))) (q (q (q (q (q (w 0x33942a284490dd5 0x2e2c4a1856d055e 0x114401c82690512 0x23c40538607070e) (w 0x4ac17a80430a7a 0x9a011c00f0046 0x22440c182010282 0x43ec88c10236)) (q (w 0x9e011800f037a 0x82c15881e1010d 0xc2c0ae82308073 0x4ec0a981870676) (w 0x7cc09681410072 0x41c0f0810d0402 0x173c09986ec8073 0x25bc05a87550bce))) (q (q (w 0xebc67689331282 0x230424484fd04c2 0x18d429e85830072 0x224447287d911e2) (w 0x1e412240398012 0x84c184882903ca 0x784083803911da 0x3c01387d91122)) (q (w 0x17fc12340278046 0x2c400e866b00e6 0x197c00e4039825e 0x91c304860d00e6) (w 0xc2c01c82b10542 0x540c084bf13c2 0x4bc00e405183d6 0x760f5820b0422)))) (q (q (q (w 0xd4423284ef00a1 0x20641bd8125108a 0x278400e81eb0616 0xe2028c00f097e) (w 0x12ca01cc13b0c86 0xe415882470342 0x1d4c2b484ef0073 0x5429e805101d6)) (q (w 0x12fc4f0801d03d6 0x8c47c8891001e 0x1cc0e34015804e 0x7ac0838083048e) (w 0x2d8c27782b10416 0x3bc0a9808f0692 0x760f58107001e 0xf43a9841b11d9))) (q (q (w 0x7446084fd17ca 0x224467c81eb0ff2 0x9c00a863511e2 0x254007853d0046) (w 0x222c1e3803c802b 0x76324888d1106 0x238446f80631171 0xc44b740238012)) (q (w 0x14f424484fd04c2 0x1ec2ed81f6804f 0xc600480bd0116 0x303201ec35f001d) (w 0x281c6a984870232 0x6cc09681f70272 0xf44488107039e 0x5429e87d90236))))) (q (q (q (q (w 0xf6004800f0002 0x1c2435a81990ff1 0x5f40e5815f070e 0xbd4095832911f2) (w 0x1c9a028c1590a7a 0x339400080b316d6 0x16600481d280ab 0xaa41ac80dd0b8d)) (q (w 0xe0456b40638a7a 0x28c10d406b8716 0x1a466b8c150bb2 0x7dc13180351872) (w 0x41c08980df0a5a 0x12ec005406f8012 0x1a430d861d0146 0x14b403785db09da))) (q (q (w 0x18f45f140698226 0x261c4f5805480df 0x1c3c41789510e6a 0x2b5c4bb87090e1a) (w 0x18c29e80d100de 0x14f4168806300d6 0x23b202ac8f1115a 0x1fe4077805900d2)) (q (w 0x23e4448800f00aa 0x54007803d00a2 0xf600780011182 0x2d8c01a84ef0979) (w 0x6cc096840703ee 0xd7c4488107039e 0x128400787d90236 0xd601e80150012)))) (q (q (q (w 0x19c30a83bd0b1d 0x11140eb87390986 0x2b5c6668a4b0ada 0x1d044c389b301be) (w 0xd3c32586bd0ebe 0x1e5c3cc84f30692 0x25045f0879b0f2a 0x14f449a84a11212)) (q (w 0x1d4a028c6350346 0x2a8c4668569005a 0x2dd4028402d8a7a 0x224408388f1115a) (w 0x33e43fc80ef0846 0x2431a853d11ca 0x1564018de680a3 0xd4007853d00a2))) (q (q (w 0xf4032803d002a 0xf633d811c806b 0x5b2028c0090fa2 0x6f40038051007a) (w 0x12201ec035002a 0x6d405b8007162a 0xf601a800f007a 0x1260da816f0f89)) (q (w 0xe1c358816f0c7d 0xd4007853d0092 0x3045f04049807a 0x2042028c6351282) (w 0x1b943628025005a 0xdc028838111c6 0x24d40d1800b0886 0x64407789ab0636)))))))) (q (q (q (q (q (q (w 0x11e4444888d1116 0x15421186350086 0x1c0da80090a7a 0xd400a8049001e) (w 0x12fc1d44025807a 0x7440138362805b 0x3c211801d0046 0x3c0168049000e)) (q (w 0x1e0128035002a 0x3e0038093001d 0x236c00781b5110d 0x32c6224007800e) (w 0x2400b867f08fe 0x155c182819c801f 0x3e170800f04f2 0x24003895f11c9))) (q (q (w 0x5e4af8006802b 0x78c0058c9b0005 0x16fc0f0826f03ea 0x11c46ee400b8cfe) (w 0x4bc33f83050cc6 0x89c0e682e4803b 0x2c09782b1003a 0x12c476400b801a)) (q (w 0x2c631800d8b66 0x2e00a8007037a 0x230458b84ef02c5 0x14c3fc83c306ba) (w 0x116200ec16f000e 0x22443fc8021180a 0x25400380531032 0x32005c00b003a)))) (q (q (q (w 0x2c00a800703ba 0x2e00380450412 0x3a2006c67f001d 0xc13c81e50212) (w 0xea001c04f00fa 0xe02780030296 0x11c53e86210035 0x3e23f81d507ce)) (q (w 0x1c0a681eb0005 0x6e00f81c48007 0x44c4e882e50279 0x86200ec67f0a4e) (w 0x16cc0df88ed0156 0x34170801d0032 0x1344af867f08fe 0x115400381590ac6))) (q (q (w 0x540038563009a 0x5ec0d6400d8016 0x14cc54c844d0692 0xe0c62285cb04fa) (w 0x192401784110a4a 0x1c23f80bf0c6a 0x49c06340198012 0xcc41b8773098a)) (q (w 0x7541f382190dd2 0x2423f805f017e 0x19342e6841e803b 0x1ad449689510043) (w 0x3272011c6350d6e 0x15d45f0844d02f6 0x9600385330ae2 0x86496879b0041))))) (q (q (q (q (w 0x2e6c1218cd3052d 0x173c1468040804f 0x22cc5f0850b09f2 0x23b2016ca990192) (w 0x2f6c61885330ab6 0x124c25b8c39003e 0x173c38488c112a2 0x13bc28584f90a12)) (q (w 0xd746008a99073a 0x7e4568635071a 0x25444968cf7083d 0x1ed403087090e16) (w 0x23b400c80250376 0x18d423f801d00be 0xe440c888ad11e2 0x141c448812303f2))) (q (q (w 0x54003819f1182 0x86402d8056805f 0x158c01785b311da 0x230445688f1002a) (w 0x20644488007033e 0x172017c00b001a 0x37a019c37916f2 0x240a783d503ca)) (q (w 0x1084551803e8013 0xcc2a885490012 0x67c0ac805b080a 0xe44091800703f2) (w 0x1c0401040098c6a 0x56c0b286870df6 0x940dd87b50012 0x17c47680190046)))) (q (q (q (w 0x23c431a847f003a 0x1c0cf88c1115a 0x206409181f90722 0x224458b835b0692) (w 0x8a43434009802a 0x1e6c3848701187e 0x9c299837902fa 0x16cc47681d50432)) (q (w 0x54003802f0012 0x2244091800d02b2 0x23b2004c00b1032 0x2400185b3001e) (w 0xb2001c007002a 0x18d41ae8c0103f2 0x23c444883910246 0x7c3fc8819115a))) (q (q (w 0x2c00187f91032 0x1c4af8015001a 0x303a001c007087a 0x11fc014400986ba) (w 0x240de400b813a 0xac3fc88190016 0x1f640f084bf000e 0x6bc0fd87f88017)) (q (w 0xc3ec80071032 0x2e001800b1182 0x2244006c35f0005 0xe200ac1eb001f) (w 0x59c058801b041a 0x13404e89e10cfe 0x6625f80070ac6 0xd7404780ef0ff1)))))) (q (q (q (w 0x4608380110692 0x5400c800d1122 0x12240c9400d8006 0x6431a800d1182) (w 0x2e001800b002a 0xe346348a271121 0x302c40c87b503d2 0x1c33f809d13c2)) (q (w 0x73c008400d897e 0x73c04080128023 0x1ed43fc879f0fb2 0x23040038a59035e) (w 0x206400187d90022 0x1f6400681bd001e 0x24fa006c00b0006 0x6fc159809700da))) (q (q (w 0x2c40b381a1000a 0x2743ac801b0b02 0x23e2002c47f0cfe 0x163fc80050012) (w 0x39c47c84871681 0x1c00280070062 0x1640c8159097e 0x1446080990001)) (q (w 0x3400580031032 0x2e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h60 h63 h64 h79 h100 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2901 120)⟩,⟨⟨(R u100 Z185 100),Z4052,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1129,(R u100 Z2055 100),(R u120 Z3307 120)⟩,⟨Z495,Z1372,Z2343,Z3579⟩,⟨(R Z639 u5 5),(R u63 (R u32 Z1557 32) 63),(R Z2487 u108 108),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,Z1905,(R u121 Z2942 121)⟩,⟨⟨Z333,Z4087,Z333,Z333⟩,(R u85 Z1170 85),Z2117,Z3341⟩,⟨Z517,Z1440,Z2368,Z3651⟩,⟨Z713,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2620 u59 59),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1037 u116 116),Z1957,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),(R Z4121 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),Z2188,Z3445⟩,⟨Z541,(R u85 Z1488 85),(R u63 Z2390 63),Z3719⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37),Z3922⟩⟩,⟨⟨⟨Z149,Z4029,Z149,Z149⟩,(R u85 Z1069 85),(R u101 Z1999 101),Z3200⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3522⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1519,(R (R Z2434 u79 79) u127 127),Z3787⟩,⟨Z901,(R u100 Z1796 100),Z2804,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3968 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u37 Z1875 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z261,Z4057,Z261,Z261⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z3319⟩,⟨Z499,(R Z1391 u123 123),Z2348,Z3614⟩,⟨Z651,(R u32 Z1561 32),Z2541,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u52 Z996 52),(R u37 Z1910 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,(R u32 Z1193 32),(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨Z521,(R Z1445 u96 96),Z2372,Z3666⟩,⟨Z720,(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u116 116) u123 123),Z3904⟩⟩,⟨⟨⟨Z113,Z4013,Z113,Z113⟩,(R Z1041 u116 116),(R u37 Z1961 37),Z3158⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨Z548,Z1500,(R u63 Z2398 63),Z3735⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3927⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R u21 Z1078 21),Z2026,(R Z3207 u122 122)⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,Z1328,(R u101 Z2320 101),Z3546⟩,⟨Z599,Z1536,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3810⟩,⟨Z922,(R u100 Z1800 100),(R u63 Z2826 63),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3973 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨Z291,(R Z4062 u60 60),Z291,Z291⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3325⟩,⟨Z503,Z1423,Z2356,Z3619⟩,⟨Z671,(R u63 Z1572 63),(R (R Z2588 u116 116) u122 122),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u101 Z1932 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,(R u120 Z1215 120),Z2150,Z3424⟩,⟨Z528,(R u21 Z1452 21),Z2379,Z3694⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,(R u121 Z1274 121),(R (R Z2220 u108 108) u123 123),Z3488⟩,⟨(R Z560 u79 79),Z1507,(R u63 Z2402 63),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,(R Z2776 u56 56),Z3932⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4041,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1104 85),(R u120 Z2045 120),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z480,(R Z4156 u60 60),Z480,Z480⟩,(R Z1339 u122 122),Z2330,Z3564⟩,⟨(R Z613 u108 108),Z1546,Z2464,Z3824⟩,⟨Z927,Z1811,(R u120 Z2842 120),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3978 u60 60) u79 79),Z35,Z35⟩,Z982,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3333⟩,⟨Z512,Z1430,Z2362,Z3637⟩,⟨Z690,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2594,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1026,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1227 120),(R (R Z2167 u108 108) u122 122),Z3434⟩,⟨Z532,(R u85 Z1475 85),Z2386,Z3713⟩,⟨Z816,Z1729,Z2700,Z3918⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z3188⟩,⟨⟨Z466,Z4136,Z466,Z466⟩,Z1288,(R u37 Z2287 37),Z3515⟩,⟨Z565,(R u32 Z1514 32),(R Z2429 u127 127),Z3762⟩,⟨Z894,Z1782,(R u120 Z2793 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z181,Z4045,Z181,Z181⟩,(R u85 Z1109 85),(R u100 Z2050 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z488,(R Z4165 u60 60),Z488,Z488⟩,(R (R Z1364 u28 28) u59 59),Z2339,Z3572⟩,⟨(R Z617 u108 108),(R Z1552 u96 96),(R Z2482 u108 108),Z3840⟩,⟨Z933,(R u100 Z1851 100),(R u120 Z2893 120),(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3964 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2905 120)⟩,⟨⟨(R u100 Z186 100),Z4054,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1130 21),(R u120 (R u100 Z2056 100) 120),(R (R Z3313 u96 96) u127 127)⟩,⟨Z496,Z1375,Z2344,Z3589⟩,⟨(R Z642 u5 5),(R u32 Z1558 32),(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4088,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1182,Z2135,Z3351⟩,⟨Z518,(R Z1441 u96 96),Z2369,Z3661⟩,⟨Z717,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2632,Z3898⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1038 u116 116),Z1958,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨Z542,(R u85 Z1490 85),(R u63 Z2392 63),Z3722⟩,⟨(R (R Z828 u79 79) u96 96),(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3923⟩⟩,⟨⟨⟨Z152,(R Z4031 u60 60),Z152,Z152⟩,(R u85 (R Z1075 u69 69) 85),Z2009,Z3204⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,Z1316,(R u101 Z2313 101),Z3524⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1525,Z2435,Z3794⟩,⟨Z903,(R u100 Z1797 100),Z2806,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3970 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u37 Z1878 37),(R u120 Z2909 120)⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3321⟩,⟨Z500,(R Z1392 u123 123),Z2349,Z3615⟩,⟨Z654,(R u63 (R u32 Z1562 32) 63),(R u52 Z2557 52),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u52 Z1002 52),(R u37 Z1911 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z396,Z4093,Z396,Z396⟩,(R u32 Z1196 32),(R Z2142 u58 58),Z3403⟩,⟨Z522,(R Z1446 u96 96),Z2373,Z3668⟩,⟨Z721,(R u37 (R u1 Z1677 1) 37),(R (R Z2642 u116 116) u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),(R u37 Z1962 37),Z3178⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),(R Z2196 u59 59),Z3460⟩,⟨Z554,(R u32 Z1501 32),(R u63 Z2399 63),Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),Z2753,Z3929⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4037,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),(R Z3209 u122 122)⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,(R Z1336 u122 122),(R u101 Z2322 101),Z3551⟩,⟨Z605,Z1543,(R (R Z2459 u16 16) u64 64),Z3816⟩,⟨Z923,(R u100 Z1801 100),(R Z2829 u56 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3974 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨(R Z295 u69 69),Z4063,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1145 21),(R u121 Z2093 121),Z3327⟩,⟨Z504,Z1424,Z2358,Z3620⟩,⟨Z677,(R u63 Z1573 63),(R (R Z2589 u116 116) u122 122),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u101 Z1933 101),Z3105⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R u120 Z1218 120),Z2161,Z3427⟩,⟨Z529,(R u21 Z1455 21),Z2382,Z3707⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1703 65) 101),(R u52 Z2651 52),Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R Z3182 u64 64)⟩,⟨⟨Z462,Z4133,Z462,Z462⟩,(R u121 Z1277 121),(R (R Z2221 u108 108) u123 123),Z3500⟩,⟨(R Z561 u79 79),(R u32 Z1511 32),Z2404,Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,(R u120 Z2790 120),Z3933⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u120 Z2047 120),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z481,(R Z4157 u60 60),Z481,Z481⟩,(R Z1340 u122 122),Z2332,Z3566⟩,⟨(R Z614 u108 108),(R Z1547 u96 96),Z2470,Z3825⟩,⟨Z929,Z1817,Z2851,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3979 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3337⟩,⟨Z513,Z1434,Z2365,Z3641⟩,⟨(R Z697 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2604 52),Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u101 Z1938 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1229 u96 96),(R Z2168 u122 122),Z3437⟩,⟨Z533,(R u85 Z1481 85),Z2387,Z3715⟩,⟨Z818,Z1732,(R u37 (R u21 Z2710 21) 37),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z3192⟩,⟨⟨Z469,(R Z4138 u60 60),Z469,Z469⟩,(R (R Z1310 u28 28) u58 58),Z2299,Z3517⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1515 32),(R (R Z2431 u79 79) u127 127),Z3763⟩,⟨Z896,Z1783,(R u120 Z2794 120),Z3938⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4047 u60 60),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1111 85),(R u120 Z2051 120),(R u120 Z3301 120)⟩,⟨Z489,(R (R Z1365 u28 28) u59 59),Z2340,Z3574⟩,⟨Z618,Z1553,(R Z2483 u108 108),Z3841⟩,⟨Z934,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2895 120),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u100 Z187 100),Z4055,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1131 21),(R u120 Z2057 120),Z3317⟩,⟨Z497,(R Z1389 u123 123),Z2345,Z3602⟩,⟨(R Z643 u5 5),(R u32 Z1559 32),(R u121 Z2516 121),Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,Z990,(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4089,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1187 32),(R (R Z2138 u44 44) u58 58),Z3384⟩,⟨Z519,(R Z1442 u96 96),Z2370,Z3663⟩,⟨Z718,Z1659,Z2636,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u116 116),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),Z3447⟩,⟨Z546,(R u85 Z1493 85),(R u63 Z2394 63),Z3724⟩,⟨Z830,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3924⟩⟩,⟨⟨⟨Z153,Z4032,Z153,Z153⟩,Z1076,Z2011,(R Z3205 u122 122)⟩,⟨⟨Z474,(R Z4145 u60 60),Z474,Z474⟩,Z1317,(R u101 Z2316 101),Z3525⟩,⟨Z594,Z1532,(R (R Z2456 u44 44) u64 64),Z3799⟩,⟨Z906,(R u100 Z1798 100),(R u63 Z2823 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3971 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u37 Z1879 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z287,Z4059,Z287,Z287⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3322⟩,⟨Z501,(R Z1393 u123 123),Z2353,Z3616⟩,⟨(R (R Z668 u69 69) u79 79),(R u63 (R u32 Z1563 32) 63),Z2560,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u52 Z1008 52),(R u37 Z1912 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z402,(R Z4097 u60 60),Z402,Z402⟩,(R u32 Z1199 32),(R (R Z2143 u44 44) u58 58),Z3412⟩,⟨Z524,Z1447,Z2374,Z3670⟩,⟨Z722,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u116 116) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3465⟩,⟨Z558,(R u32 Z1503 32),Z2400,Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2770,Z3930⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R Z3210 u122 122)⟩,⟨⟨Z478,(R Z4151 u60 60),Z478,Z478⟩,(R Z1337 u122 122),Z2325,Z3557⟩,⟨Z608,Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3820⟩,⟨Z924,Z1808,(R u120 Z2838 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3975 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4081,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3328⟩,⟨Z505,Z1428,Z2359,Z3632⟩,⟨Z678,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z2591 u116 116) u122 122),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R u101 Z1934 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R (R Z2164 u108 108) u122 122),Z3432⟩,⟨Z530,(R u21 Z1458 21),Z2383,Z3708⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1704 65) 101),(R (R (R u52 (R Z2668 u36 36) 52) u56 56) u60 60),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,(R u121 Z1280 121),Z2276,Z3505⟩,⟨(R Z563 u79 79),(R u32 Z1512 32),Z2409,Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1763,(R u120 Z2791 120),Z3934⟩⟩,⟨⟨⟨Z179,Z4043,Z179,Z179⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z484,Z4158,Z484,Z484⟩,Z1341,Z2333,Z3569⟩,⟨(R Z615 u108 108),(R Z1549 u96 96),Z2471,Z3833⟩,⟨Z930,(R u100 Z1845 100),(R Z2858 u127 127),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨(R Z323 u5 5),Z4085,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3339⟩,⟨Z515,Z1435,Z2366,Z3644⟩,⟨Z708,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2606,Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u101 Z1939 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z429,Z4118,Z429,Z429⟩,Z1235,(R (R Z2169 u108 108) u122 122),Z3439⟩,⟨Z534,(R u85 Z1482 85),(R u63 Z2388 63),Z3716⟩,⟨Z821,(R Z1734 u36 36),(R u37 (R u21 Z2716 21) 37),Z3920⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3198⟩,⟨⟨Z470,Z4139,Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3519⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1516 32),(R (R Z2432 u79 79) u127 127),Z3764⟩,⟨Z897,Z1785,Z2796,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4048,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1112 85),Z2052,Z3302⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),Z2341,Z3575⟩,⟨Z621,(R u32 Z1554 32),(R Z2484 u108 108),Z3854⟩,⟨Z936,(R (R u100 Z1866 100) u108 108),(R u120 Z2899 120),(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3967 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u37 Z1873 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z188,Z4056,Z188,Z188⟩,(R u21 Z1132 21),Z2064,Z3318⟩,⟨Z498,(R Z1390 u123 123),Z2346,Z3613⟩,⟨Z650,(R u63 (R u32 Z1560 32) 63),Z2537,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u32 Z1190 32),(R (R Z2140 u44 44) u58 58),Z3385⟩,⟨Z520,(R Z1443 u96 96),Z2371,Z3665⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),Z2639,Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u116 116),(R u37 Z1960 37),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨Z547,Z1496,Z2395,Z3733⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3926⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,(R u21 Z1077 21),Z2020,(R Z3206 u122 122)⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,Z1325,(R u101 Z2317 101),Z3545⟩,⟨Z597,Z1533,(R (R Z2457 u16 16) u44 44),Z3800⟩,⟨Z920,(R u100 Z1799 100),(R u63 Z2824 63),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3972 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z3323⟩,⟨Z502,Z1422,Z2354,Z3618⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 Z1569 63),(R Z2566 u58 58),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1010 u28 28),(R u37 Z1913 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z403,(R Z4098 u60 60),Z403,Z403⟩,(R Z1205 u56 56),Z2148,Z3417⟩,⟨Z525,(R u21 Z1449 21),Z2375,Z3689⟩,⟨Z723,(R u101 (R u65 Z1692 65) 101),(R (R Z2645 u116 116) u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z459,(R Z4130 u60 60),Z459,Z459⟩,(R u121 Z1271 121),(R (R Z2219 u108 108) u123 123),Z3467⟩,⟨(R Z559 u79 79),(R u32 Z1504 32),(R u63 Z2401 63),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,Z2771,Z3931⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u85 Z1103 85),(R u120 (R u100 Z2043 100) 120),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R Z1338 u122 122),Z2329,Z3563⟩,⟨Z612,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3823⟩,⟨Z925,Z1809,(R u120 Z2839 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3976 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3331⟩,⟨Z506,Z1429,Z2361,Z3635⟩,⟨Z681,(R u32 Z1608 32),(R (R Z2593 u116 116) u122 122),Z3883⟩⟩,⟨⟨⟨Z88,Z3999,Z88,Z88⟩,Z1023,(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z411 1),Z4115,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1224 120),(R (R Z2166 u108 108) u122 122),Z3433⟩,⟨Z531,Z1470,(R u63 Z2385 63),Z3710⟩,⟨Z814,Z1712,(R (R (R u52 (R Z2672 u36 36) 52) u56 56) u60 60),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),Z3186⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,Z1282,(R u37 Z2278 37),Z3510⟩,⟨(R Z564 u79 79),(R u32 Z1513 32),Z2413,Z3760⟩,⟨Z883,Z1765,(R u120 Z2792 120),Z3935⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2049 100) 120),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3570⟩,⟨(R Z616 u108 108),(R Z1550 u96 96),Z2475,Z3835⟩,⟨Z932,(R u100 Z1848 100),(R u120 Z2887 120),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z332,Z4086,Z332,Z332⟩,(R u85 Z1168 85),Z2112,Z3340⟩,⟨Z516,Z1436,Z2367,Z3645⟩,⟨Z711,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2613,Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),Z2170,Z3441⟩,⟨Z538,(R u85 Z1487 85),Z2389,Z3718⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1735 u36 36),(R u37 (R u21 Z2719 21) 37),Z3921⟩⟩,⟨⟨⟨Z147,Z4028,Z147,Z147⟩,(R u85 Z1068 85),(R u101 Z1998 101),Z3199⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3521⟩,⟨(R (R Z589 u28 28) u44 44),Z1518,(R (R Z2433 u79 79) u127 127),Z3776⟩,⟨Z898,(R Z1788 u36 36),Z2797,Z3941⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1128,(R u120 (R u100 Z2054 100) 120),(R u120 Z3304 120)⟩,⟨Z492,Z1369,Z2342,Z3578⟩,⟨Z622,(R u32 Z1556 32),(R Z2486 u108 108),Z3861⟩,⟨Z941,(R (R u100 Z1867 100) u116 116),(R u120 Z2900 120),(R Z3962 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
